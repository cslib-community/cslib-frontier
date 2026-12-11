/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover
public import CslibFrontier.Computability.Communication.Nondeterministic.UniqueDisjointness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Combinatorics.LovaszSteinCover
import CslibFrontier.Foundations.Data.Code.HammingCode
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper bounds on the partition rank and covering rank of unique disjointness

This module formalizes Igor S. Sergeev's upper bounds on the SUM-rank (partition cover number
`partitionCoverNumber`) and OR-rank (rectangle covering number `coverNumber`) of the unique
disjointness relation `uniqueDisjointnessRel` [Sergeev2026UniqueDisjointness]:

1. **SUM-rank / partition cover number ([Sergeev2026UniqueDisjointness, §2, Theorem 1, pp. 3–4])**:
   Partitioning inputs `(a, b)` of `uniqueDisjointnessRel α` (`|α| = n`) by their weights
   `p = |a|` and `q = |b|` (`p + q ≤ n`) and choosing the smaller of row singletons (`C(n, p)`),
   column singletons (`C(n, q)`), and the Hamming `3`-code partition over `(p + q)`-subsets `S`
   (`≤ max 1 (2 n) C(n, p + q)`) bounds the partition cover number by
   `(n + 1) ^ 3 * C(n, ⌊n / 3⌋)` (`partitionCoverNumber_uniqueDisjointnessRel_le`). Since
   `4 ^ n C(n, ⌊n / 3⌋) ^ 3 ≤ 27 ^ n`, this yields `(n + 1) ^ 3 (3 / 4 ^ (1 / 3)) ^ n` for every
   `n` (`exists_partitionCoverNumber_uniqueDisjointnessRel_le_rpow`) and strictly less than
   `(189 / 100) ^ n` (`1.89 ^ n`) for all sufficiently large `n`
   (`eventually_partitionCoverNumber_uniqueDisjointnessRel_lt`). An original refinement sums by
   the least of three shifted weights and reduces the polynomial prefactor on `C(n, ⌊n/3⌋)` to
   `O(n^(1/3))`, keeping the same partition constructions.
2. **OR-rank / covering number ([Sergeev2026UniqueDisjointness, §3, Theorem 2, pp. 4–6])**:
   Combining the Sapozhenko–Lovász–Stein greedy covering bound
   (`Cslib.exists_cover_card_le_of_const_hit`) with variable separation and Hamming `3`-code
   partitions across the weight regimes `2 (p + q) ≤ n`, `n < 2 (p + q)` with `2 p ≤ n`, and
   `n < 2 p` proves that `coverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ` is at most
   `8 (n + 1) ^ 7 (3 / 2) ^ n` (`exists_coverNumber_uniqueDisjointnessRel_le`), matching the
   Kaibel–Weltge `(3 / 2) ^ n` lower bound
   (`three_pow_le_two_pow_mul_coverNumber_uniqueDisjointnessRel`) up to a polynomial factor
   (`exists_poly_coverNumber_uniqueDisjointnessRel`).

## Main results

* `Cslib.Communication.Nondeterministic.partitionCoverNumber_uniqueDisjointnessRel_le_shifted`:
  `30 · 2^h · C(n, ⌊n/3⌋)` with `h = ⌊(n + ⌈log₂(n+1)⌉)/3⌋ − ⌊n/3⌋`.
* `Cslib.Communication.Nondeterministic.partitionCoverNumber_uniqueDisjointnessRel_cube_le`:
  the cubed partition bound with a linear prefactor on `C(n, ⌊n/3⌋)^3`.
* `Cslib.Communication.Nondeterministic.partitionCoverNumber_uniqueDisjointnessRel_le`:
  `partitionCoverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ ≤
    (Fintype.card α + 1) ^ 3 * (Fintype.card α).choose (Fintype.card α / 3)`.
* `Cslib.Communication.Nondeterministic.exists_partitionCoverNumber_uniqueDisjointnessRel_le_rpow`:
  real form `(r : ℝ) ≤ (|α| + 1) ^ 3 * (3 / 4 ^ (1 / 3)) ^ |α|` of Theorem 1.
* `Cslib.Communication.Nondeterministic.eventually_partitionCoverNumber_uniqueDisjointnessRel_lt`:
  asymptotic `rk_+ U_n < (189 / 100) ^ n` form of Theorem 1.
* `Cslib.Communication.Nondeterministic.exists_coverNumber_uniqueDisjointnessRel_le`,
  `Cslib.Communication.Nondeterministic.two_pow_mul_coverNumber_uniqueDisjointnessRel_le`:
  explicit `8 (|α| + 1) ^ 7 (3 / 2) ^ |α|` upper bound on `coverNumber` (Theorem 2).
* `Cslib.Communication.Nondeterministic.exists_poly_coverNumber_uniqueDisjointnessRel`:
  two-sided tightness `(3 / 2) ^ n ≤ r ≤ C * n ^ k * (3 / 2) ^ n` combining Kaibel–Weltge and
  Sergeev's Theorem 2.

## References

* [V. Kaibel, S. Weltge, *A short proof that the extension complexity of the correlation polytope
  grows exponentially*][KaibelWeltge2015], §2 (proof of Theorem 1, p. 3) and §3 (p. 3)
* [I. S. Sergeev, *Upper Bounds for the Monotone Rank of the Unique Disjointness Matrix*]
  [Sergeev2026UniqueDisjointness], §2 (Theorem 1) and §3 (Theorem 2)
-/

public section

namespace Cslib.Communication

namespace Nondeterministic

open Finset

section Helpers

/-- Zero-extended Hamming syndrome of `a ⊆ S`, typed cleanly in `BitString k` without dependent
casts on `S.card`. When `Nat.clog 2 (S.card + 1) ≤ k`, `BitString.zeroExtend_injective` recovers
equality of `Code.finsetHammingSyndrome S`. -/
private noncomputable def synPad {α : Type*} [DecidableEq α] (k : ℕ) (S a : Finset α) :
    BitString k :=
  BitString.zeroExtend (Code.finsetHammingSyndrome S a)

/-- Core geometric observation of [Sergeev2026UniqueDisjointness, §2, p. 4]: if `a, a' ⊆ S` have
the same cardinality and satisfy `a ≠ a' → 3 ≤ #(symmDiff a a')`, then `#(a ∩ (S \ a')) ≠ 1`
(it is `0` when `a = a'` and at least `2` when `a ≠ a'`). -/
private theorem card_inter_sdiff_ne_one_of_three_le_symmDiff {α : Type*} [DecidableEq α]
    {S a a' : Finset α} (haS : a ⊆ S) (hcard : a.card = a'.card)
    (hd : a ≠ a' → 3 ≤ (symmDiff a a').card) :
    (a ∩ (S \ a')).card ≠ 1 := by
  rw [← inter_sdiff_assoc, inter_eq_left.2 haS]
  by_cases heq : a = a'
  · simp [heq]
  · have h3 := hd heq
    rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff] at h3
    have h1 := card_sdiff_add_card_inter a a'
    have h2 := card_sdiff_add_card_inter a' a
    rw [inter_comm] at h2
    omega

private theorem card_inter_sdiff_ne_one_of_synPad_eq {α : Type*} [DecidableEq α]
    {k : ℕ} {S a a' : Finset α} (hk : Nat.clog 2 (S.card + 1) ≤ k)
    (haS : a ⊆ S) (ha'S : a' ⊆ S) (hcard : a.card = a'.card)
    (hsyn : synPad k S a = synPad k S a') :
    (a ∩ (S \ a')).card ≠ 1 :=
  card_inter_sdiff_ne_one_of_three_le_symmDiff haS hcard fun hne =>
    Code.three_le_card_symmDiff_of_finsetHammingSyndrome_eq haS ha'S hne
      (BitString.zeroExtend_injective hk hsyn)

/-- Subsets of `α` of fixed cardinality `k`. -/
private def weightSlice (α : Type*) (k : ℕ) : Set (Finset α) :=
  {s | s.card = k}

private def cardFin (α : Type*) [Fintype α] (s : Finset α) : Fin (Fintype.card α + 1) :=
  ⟨s.card, Nat.lt_succ_of_le s.card_le_univ⟩

private theorem weightSlice_eq_univ_inter_preimage {α : Type*} [Fintype α]
    (p : Fin (Fintype.card α + 1)) :
    (Set.univ : Set (Finset α)) ∩ cardFin α ⁻¹' {p} = weightSlice α p.val := by
  ext s
  simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_preimage, Set.mem_singleton_iff,
    cardFin, Fin.ext_iff, weightSlice, Set.mem_ofPred_eq]

private theorem partitionCoverNumber_weightSlice_eq_zero_of_lt {α : Type*} [Fintype α]
    [DecidableEq α] {p q : ℕ} (hlt : Fintype.card α < p + q) :
    partitionCoverNumber true (uniqueDisjointnessRel α)
      (weightSlice α p) (weightSlice α q) = 0 := by
  refine nonpos_iff_eq_zero.1 (partitionCoverNumber_le_iff (r := 0).2
    ⟨Fin.elim0, fun i => i.elim0, fun a ha b hb hnd => ?_⟩)
  simp only [Bool.not_true, uniqueDisjointnessRel, Bool.false_eq_true, ↓reduceIte, not_not] at hnd
  have hunion : (a ∪ b).card ≤ Fintype.card α := card_le_univ (a ∪ b)
  rw [card_union_of_disjoint hnd, ha, hb] at hunion
  omega

private theorem uniqueDisjointnessRel_comm {α : Type*} [DecidableEq α] (a b : Finset α)
    (z : Bool) : uniqueDisjointnessRel α a b z ↔ uniqueDisjointnessRel α b a z := by
  rw [uniqueDisjointnessRel, uniqueDisjointnessRel, inter_comm, disjoint_comm]

private theorem partitionCoverNumber_weightSlice_symm {α : Type*} [DecidableEq α] (p q : ℕ) :
    partitionCoverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) =
      partitionCoverNumber true (uniqueDisjointnessRel α) (weightSlice α q) (weightSlice α p) := by
  have hle : ∀ u v,
      partitionCoverNumber true (uniqueDisjointnessRel α) (weightSlice α u) (weightSlice α v) ≤
        partitionCoverNumber true (uniqueDisjointnessRel α)
          (weightSlice α v) (weightSlice α u) := fun u v =>
    le_partitionCoverNumber_iff.2 fun r C hC =>
      partitionCoverNumber_le_iff.2 ⟨fun i => ((C i).2, (C i).1),
        fun i a ha haC b hb hbC => (uniqueDisjointnessRel_comm ..).1 (hC.1 i b hb hbC a ha haC),
        fun a ha b hb hnd => (existsUnique_congr fun _ => and_comm).1
          (hC.2 b hb a ha ((uniqueDisjointnessRel_comm ..).not.1 hnd))⟩
  exact le_antisymm (hle p q) (hle q p)

private theorem coverNumber_weightSlice_symm {α : Type*} [DecidableEq α] (p q : ℕ) :
    coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) =
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α q) (weightSlice α p) := by
  have hle : ∀ u v,
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α u) (weightSlice α v) ≤
        coverNumber true (uniqueDisjointnessRel α) (weightSlice α v) (weightSlice α u) :=
    fun u v => le_coverNumber_iff.2 fun r C hC =>
      coverNumber_le_iff.2 ⟨fun i => ((C i).2, (C i).1),
        fun i a ha haC b hb hbC => (uniqueDisjointnessRel_comm ..).1 (hC.1 i b hb hbC a ha haC),
        fun a ha b hb hnd => (hC.2 b hb a ha ((uniqueDisjointnessRel_comm ..).not.1 hnd)).imp
          fun _ h => h.symm⟩
  exact le_antisymm (hle p q) (hle q p)

end Helpers

/-! ### Section 2: Theorem 1 — SUM-rank / Partition Cover Number Upper Bound -/

section Theorem1

private theorem partitionCoverNumber_weightSlice_le_choose_left {α : Type*} [Fintype α]
    [DecidableEq α] (p q : ℕ) :
    partitionCoverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤
      ((Fintype.card α).choose p : ℕ) := by
  let κ := (univ : Finset α).powersetCard p
  let C : κ → Set (Finset α) × Set (Finset α) :=
    fun a₀ => ({a₀.val}, {b | Disjoint a₀.val b})
  have hcov : IsPartitionCover true (uniqueDisjointnessRel α)
      (weightSlice α p) (weightSlice α q) C := by
    refine ⟨fun a₀ a _ ha b _ hb => ?_, fun a ha b _ hnd => ?_⟩
    · rw [Set.mem_singleton_iff] at ha
      subst ha
      simp only [uniqueDisjointnessRel, ↓reduceIte]
      rw [disjoint_iff_inter_eq_empty.1 hb, card_empty]
      decide
    · simp only [Bool.not_true, uniqueDisjointnessRel, Bool.false_eq_true, ↓reduceIte,
        not_not] at hnd
      let a₀ : κ := ⟨a, mem_powersetCard.2 ⟨subset_univ a, ha⟩⟩
      refine ⟨a₀, ⟨rfl, hnd⟩, ?_⟩
      rintro ⟨a', ha'⟩ ⟨ha_eq, -⟩
      exact Subtype.ext ha_eq.symm
  refine hcov.partitionCoverNumber_le.trans_eq ?_
  congr 1
  simp only [κ, Fintype.card_coe, card_powersetCard, card_univ]

private theorem partitionCoverNumber_weightSlice_le_choose_right {α : Type*} [Fintype α]
    [DecidableEq α] (p q : ℕ) :
    partitionCoverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤
      ((Fintype.card α).choose q : ℕ) := by
  rw [partitionCoverNumber_weightSlice_symm]
  exact partitionCoverNumber_weightSlice_le_choose_left q p

private theorem partitionCoverNumber_weightSlice_le_code {α : Type*} [Fintype α] [DecidableEq α]
    {p q : ℕ} (hpq : p + q ≤ Fintype.card α) :
    partitionCoverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤
      (2 ^ Nat.clog 2 (Fintype.card α + 1) * (Fintype.card α).choose (p + q) : ℕ) := by
  set k := Nat.clog 2 (p + q + 1)
  let κ := (univ : Finset α).powersetCard (p + q) × BitString k
  let Y (S : Finset α) (syn : BitString k) : Set (Finset α) :=
    {a | a ⊆ S ∧ a.card = p ∧ synPad k S a = syn}
  let C : κ → Set (Finset α) × Set (Finset α) :=
    fun ⟨S, syn⟩ => (Y S.val syn, {b | ∃ a' ∈ Y S.val syn, b = S.val \ a'})
  have hcov : IsPartitionCover true (uniqueDisjointnessRel α)
      (weightSlice α p) (weightSlice α q) C := by
    refine ⟨fun ⟨S, syn⟩ a _ ha b _ hb => ?_, fun a ha b hb hnd => ?_⟩
    · obtain ⟨a', ha', rfl⟩ := hb
      have hScard : S.val.card = p + q := (mem_powersetCard.1 S.property).2
      simp only [uniqueDisjointnessRel, ↓reduceIte]
      exact card_inter_sdiff_ne_one_of_synPad_eq (by rw [hScard]) ha.1 ha'.1
        (ha.2.1.trans ha'.2.1.symm) (ha.2.2.trans ha'.2.2.symm)
    · simp only [Bool.not_true, uniqueDisjointnessRel, Bool.false_eq_true, ↓reduceIte,
        not_not] at hnd
      have hunion_card : (a ∪ b).card = p + q := by
        rw [card_union_of_disjoint hnd, ha, hb]
      let S₀ : (univ : Finset α).powersetCard (p + q) :=
        ⟨a ∪ b, mem_powersetCard.2 ⟨subset_univ _, hunion_card⟩⟩
      let syn₀ : BitString k := synPad k S₀.val a
      have haY : a ∈ Y S₀.val syn₀ := ⟨subset_union_left, ha, rfl⟩
      have hbC : b ∈ (C ⟨S₀, syn₀⟩).2 := ⟨a, haY, (union_sdiff_cancel_left hnd).symm⟩
      refine ⟨⟨S₀, syn₀⟩, ⟨haY, hbC⟩, ?_⟩
      rintro ⟨S', syn'⟩ ⟨haY', a', _, hb_eq⟩
      have hS'_sub : a ∪ b ⊆ S'.val := union_subset haY'.1 (hb_eq ▸ sdiff_subset)
      have hS'_card : S'.val.card = p + q := (mem_powersetCard.1 S'.property).2
      have hS'_eq : S'.val = S₀.val :=
        (eq_of_subset_of_card_le hS'_sub (by rw [hS'_card, hunion_card])).symm
      have hS_sub_eq : S' = S₀ := Subtype.ext hS'_eq
      subst hS_sub_eq
      exact Prod.ext rfl haY'.2.2.symm
  have hcard : Fintype.card κ = (Fintype.card α).choose (p + q) * 2 ^ k := by
    rw [Fintype.card_prod, BitString.card]
    simp only [Fintype.card_coe, card_powersetCard, card_univ]
  refine hcov.partitionCoverNumber_le.trans ?_
  rw [hcard, mul_comm]
  exact ENat.natCast_le_natCast.mpr (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.clog_mono_right 2 (Nat.add_le_add_right hpq 1))))

/-- Minimum of the three available partition sizes for a feasible pair of weights. -/
private def sliceCost (n p q : ℕ) : ℕ :=
  min (n.choose p) (min (n.choose q) (2 ^ Nat.clog 2 (n + 1) * n.choose (n - (p + q))))

private theorem partitionCoverNumber_uniqueDisjointnessRel_le_sum {α : Type*} [Fintype α]
    [DecidableEq α] :
    let n := Fintype.card α
    partitionCoverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ ≤
      ((∑ x : Fin (n + 1) × Fin (n + 1) with x.1.val + x.2.val ≤ n,
        sliceCost n x.1.val x.2.val : ℕ) : ℕ∞) := by
  intro n
  refine (partitionCoverNumber_le_sum_fibers (cardFin α) (cardFin α)).trans ?_
  rw [← Fintype.sum_prod_type', Nat.cast_sum, sum_filter]
  refine sum_le_sum fun ⟨p, q⟩ _ => ?_
  rw [weightSlice_eq_univ_inter_preimage, weightSlice_eq_univ_inter_preimage]
  split_ifs with h
  · rw [sliceCost, Nat.mono_cast.map_min, Nat.mono_cast.map_min, Nat.choose_symm h]
    exact le_min (partitionCoverNumber_weightSlice_le_choose_left p.val q.val)
      (le_min (partitionCoverNumber_weightSlice_le_choose_right p.val q.val)
        (partitionCoverNumber_weightSlice_le_code h))
  · exact le_of_eq (partitionCoverNumber_weightSlice_eq_zero_of_lt (lt_of_not_ge h))

/-- The ratios of consecutive binomial coefficients cross 2 at `⌊n/3⌋`. -/
private theorem choose_mul_two_pow_third_le (n j : ℕ) :
    n.choose j * 2 ^ (n / 3) ≤ n.choose (n / 3) * 2 ^ j := by
  rcases le_total j (n / 3) with hj | hj
  · have h := Nat.pow_mul_choose_sub_le_choose_of_mul_le
      (m := n) (ℓ := n / 3) (s := n / 3 - j) (q := 2) (by omega) (by omega)
    rw [show n / 3 - (n / 3 - j) = j by omega] at h
    calc n.choose j * 2 ^ (n / 3) = (2 ^ (n / 3 - j) * n.choose j) * 2 ^ j := by
           rw [mul_comm (2 ^ (n / 3 - j)), mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
      _ ≤ _ := Nat.mul_le_mul_right _ h
  · induction hj using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have hstep : n.choose (i + 1) ≤ n.choose i * 2 := by
        refine Nat.le_of_mul_le_mul_right (c := i + 1) ?_ (Nat.succ_pos _)
        rw [Nat.choose_succ_right_eq, mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      calc n.choose (i + 1) * 2 ^ (n / 3)
          ≤ n.choose i * 2 * 2 ^ (n / 3) := Nat.mul_le_mul_right _ hstep
        _ = n.choose i * 2 ^ (n / 3) * 2 := mul_right_comm ..
        _ ≤ n.choose (n / 3) * 2 ^ i * 2 := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ, mul_assoc]

/-- Shift the third weight by the number of syndrome bits before taking the minimum. -/
private def leastWeight (N p q : ℕ) : ℕ := min p (min q (N - (p + q)))

private theorem sliceCost_mul_two_pow_third_le {n p q : ℕ} (h : p + q ≤ n) :
    sliceCost n p q * 2 ^ (n / 3) ≤
      n.choose (n / 3) * 2 ^ leastWeight (n + Nat.clog 2 (n + 1)) p q := by
  let L := Nat.clog 2 (n + 1)
  have hp : sliceCost n p q * 2 ^ (n / 3) ≤ n.choose (n / 3) * 2 ^ p :=
    (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (choose_mul_two_pow_third_le n p)
  have hq : sliceCost n p q * 2 ^ (n / 3) ≤ n.choose (n / 3) * 2 ^ q :=
    (Nat.mul_le_mul_right _ ((min_le_right _ _).trans (min_le_left _ _))).trans
      (choose_mul_two_pow_third_le n q)
  have hz : sliceCost n p q * 2 ^ (n / 3) ≤ n.choose (n / 3) * 2 ^ (n + L - (p + q)) :=
    calc sliceCost n p q * 2 ^ (n / 3)
        ≤ 2 ^ L * n.choose (n - (p + q)) * 2 ^ (n / 3) :=
          Nat.mul_le_mul_right _ ((min_le_right _ _).trans (min_le_right _ _))
      _ ≤ 2 ^ L * (n.choose (n / 3) * 2 ^ (n - (p + q))) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _ (choose_mul_two_pow_third_le _ _)
      _ = _ := by rw [show n + L - (p + q) = L + (n - (p + q)) by omega, pow_add,
                      mul_left_comm]
  simp only [leastWeight, min_def]
  split_ifs <;> assumption

/-- A triple with sum `N` and minimum `k` lies on the boundary of a triangle with
side length `s = N - 3k`. Number the three sides consecutively, assigning ties to the
first eligible side. This counts `3s` points for `s > 0` and one for `s = 0`. -/
private theorem card_leastWeight_fiber_le {m N k : ℕ} (S : Finset (Fin m × Fin m))
    (hS : ∀ x ∈ S, x.1.val + x.2.val ≤ N) :
    #{x ∈ S | leastWeight N x.1.val x.2.val = k} ≤ 9 * (N / 3 - k) + 6 := by
  let s := N - 3 * k
  let idx (x : Fin m × Fin m) :=
    if x.1.val = k then x.2.val - k
    else if x.2.val = k then s + (x.1.val - k) else 2 * s + (x.1.val - k)
  have coords (x : Fin m × Fin m)
      (hx : x ∈ S.filter fun y => leastWeight N y.1.val y.2.val = k) :
      k ≤ x.1.val ∧ k ≤ x.2.val ∧ x.1.val + x.2.val + k ≤ N ∧
        (x.1.val = k ∨ x.2.val = k ∨ x.1.val + x.2.val + k = N) := by
    obtain ⟨hxS, he⟩ := mem_filter.mp hx
    have := hS x hxS
    unfold leastWeight at he
    omega
  refine (card_le_card_of_injOn (t := range (9 * (N / 3 - k) + 6)) idx ?_ ?_).trans_eq
    (card_range _)
  · intro x hx
    obtain ⟨_, _, _, _⟩ := coords x hx
    apply mem_range.mpr
    unfold idx s
    split_ifs <;> omega
  · intro x hx y hy he
    obtain ⟨_, _, _, _⟩ := coords x hx
    obtain ⟨_, _, _, _⟩ := coords y hy
    unfold idx s at he
    have hxy : x.1.val = y.1.val ∧ x.2.val = y.2.val := by
      split_ifs at he <;> omega
    exact Prod.ext (Fin.ext hxy.1) (Fin.ext hxy.2)

private theorem sum_leastWeight_le {m N : ℕ} (S : Finset (Fin m × Fin m))
    (hS : ∀ x ∈ S, x.1.val + x.2.val ≤ N) :
    ∑ x ∈ S, 2 ^ leastWeight N x.1.val x.2.val ≤ 30 * 2 ^ (N / 3) := by
  have hsum (t : ℕ) :
      (∑ k ∈ range (t + 1), (9 * (t - k) + 6) * 2 ^ k) + (9 * t + 24) = 30 * 2 ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, pow_succ, Nat.sub_zero, pow_zero, mul_one,
        ← mul_assoc, ← sum_mul]
      omega
  have hmem (x) (hx : x ∈ S) :
      leastWeight N x.1.val x.2.val ∈ range (N / 3 + 1) := by
    have := hS x hx
    rw [mem_range, leastWeight]
    omega
  rw [← sum_fiberwise_of_maps_to' hmem (fun k => (2 : ℕ) ^ k)]
  refine le_trans (b := ∑ k ∈ range (N / 3 + 1), (9 * (N / 3 - k) + 6) * 2 ^ k)
    (sum_le_sum fun k _ => ?_) (by have := hsum (N / 3); omega)
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_leastWeight_fiber_le S hS)

/-- Original refinement of the SUM-rank bound for unique disjointness. With `L = ⌈log₂(n+1)⌉`
syndrome bits, summing by the minimum of `p, q, n + L - p - q` gives a prefactor `30 · 2^h`.
It grows as `O(n^(1/3))` since `3h ≤ L+2` and `2^L ≤ 2n` for `n > 0`. -/
theorem partitionCoverNumber_uniqueDisjointnessRel_le_shifted {α : Type*} [Fintype α]
    [DecidableEq α] :
    let n := Fintype.card α
    let h := (n + Nat.clog 2 (n + 1)) / 3 - n / 3
    partitionCoverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ ≤
      ((30 * 2 ^ h * n.choose (n / 3) : ℕ) : ℕ∞) := by
  intro n h
  let S := (univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun x => x.1.val + x.2.val ≤ n
  let N := n + Nat.clog 2 (n + 1)
  have hS (x) (hx : x ∈ S) : x.1.val + x.2.val ≤ N :=
    (mem_filter.mp hx).2.trans (Nat.le_add_right _ _)
  refine (partitionCoverNumber_uniqueDisjointnessRel_le_sum (α := α)).trans
    (ENat.natCast_le_natCast.mpr ?_)
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ (n / 3)) ?_ (by positivity)
  calc (∑ x ∈ S, sliceCost n x.1.val x.2.val) * 2 ^ (n / 3)
      ≤ ∑ x ∈ S, n.choose (n / 3) * 2 ^ leastWeight N x.1.val x.2.val := by
        rw [sum_mul]
        exact sum_le_sum fun x hx => sliceCost_mul_two_pow_third_le (mem_filter.mp hx).2
    _ ≤ n.choose (n / 3) * (30 * 2 ^ (N / 3)) := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (sum_leastWeight_le S hS)
    _ = 30 * 2 ^ h * n.choose (n / 3) * 2 ^ (n / 3) := by
        rw [show N / 3 = h + n / 3 by dsimp [N, h]; omega, pow_add]
        ring

/-- Cubing the refined partition bound leaves only a linear factor in the dimension
in front of the cubed binomial coefficient. -/
theorem partitionCoverNumber_uniqueDisjointnessRel_cube_le {α : Type*} [Fintype α]
    [DecidableEq α] :
    let n := Fintype.card α
    partitionCoverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ ^ 3 ≤
      ((30 ^ 3 * max 1 (8 * n) * n.choose (n / 3) ^ 3 : ℕ) : ℕ∞) := by
  intro n
  have hcube (m : ℕ) :
      (2 ^ ((m + Nat.clog 2 (m + 1)) / 3 - m / 3)) ^ 3 ≤ max 1 (8 * m) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rw [← pow_mul]
    refine le_trans (b := 2 ^ (Nat.clog 2 (m + 1) + 2))
      (Nat.pow_le_pow_right (by decide) (by omega)) ?_
    rw [pow_add]
    have := Code.two_pow_clog_succ_le_max m
    omega
  refine (pow_le_pow_left₀ bot_le
    (partitionCoverNumber_uniqueDisjointnessRel_le_shifted (α := α)) 3).trans ?_
  rw [← Nat.cast_pow, mul_pow, mul_pow]
  exact ENat.natCast_le_natCast.mpr
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hcube n)))

/-- **SUM-rank (partition cover number) upper bound for unique disjointness**
([Sergeev2026UniqueDisjointness, §2, Theorem 1, pp. 3–4]): on any finite ground type `α` of size
`n = |α|`, `uniqueDisjointnessRel α` has a partition `1`-cover by at most
`(n + 1) ^ 3 * C(n, ⌊n / 3⌋)` rectangles. -/
theorem partitionCoverNumber_uniqueDisjointnessRel_le {α : Type*} [Fintype α] [DecidableEq α] :
    partitionCoverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ ≤
      (((Fintype.card α + 1) ^ 3 * (Fintype.card α).choose (Fintype.card α / 3) : ℕ) : ℕ∞) := by
  set n := Fintype.card α
  by_cases hn : n ≤ 3
  · refine (partitionCoverNumber_uniqueDisjointnessRel_le_sum (α := α)).trans
      (ENat.natCast_le_natCast.mpr ?_)
    have hsmall : n.choose (n / 2) ≤ n + 1 := by
      have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases h with h | h | h | h <;> rw [h] <;> decide
    have hcost (p q : ℕ) : sliceCost n p q ≤ n + 1 :=
      ((min_le_left _ _).trans (Nat.choose_le_middle p n)).trans hsmall
    refine le_trans (sum_le_card_nsmul _ _ (n + 1) (fun x _ => hcost x.1.val x.2.val)) ?_
    rw [smul_eq_mul]
    refine le_trans (Nat.mul_le_mul_right _ (card_filter_le _ _)) ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_two, ← pow_succ]
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
  have hL : 1 < Nat.clog 2 (n + 1) :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by norm_num; omega)
  have hp : 2 ^ ((n + Nat.clog 2 (n + 1)) / 3 - n / 3) ≤ n :=
    Nat.le_of_lt_succ (Nat.pow_lt_of_lt_clog (by omega))
  refine (partitionCoverNumber_uniqueDisjointnessRel_le_shifted (α := α)).trans
    (ENat.natCast_le_natCast.mpr (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 30 hp).trans ?_)))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
  rw [hk]
  ring_nf
  omega

private theorem exists_eq_natCast_of_le {x : ℕ∞} {m : ℕ} (h : x ≤ m) :
    ∃ r : ℕ, x = r ∧ r ≤ m := by
  obtain ⟨r, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top m) h)
  exact ⟨r, rfl, by exact_mod_cast h⟩

private theorem choose_third_cube_le (n : ℕ) :
    (n.choose (n / 3) : ℝ) ^ 3 ≤ (27 / 4 : ℝ) ^ n := by
  have hle : (n.choose (n / 3) * 2 ^ n : ℝ) ≤ 2 ^ (n / 3) * 3 ^ n := by
    exact_mod_cast (Nat.mul_le_mul_right _ (single_le_sum (fun _ _ => Nat.zero_le _)
      (mem_range.2 (Nat.lt_succ_self _)))).trans (Cslib.sum_range_choose_mul_pow_le 2 n (n / 3))
  have h2 : ((2 : ℝ) ^ (n / 3)) ^ 3 ≤ 2 ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self n 3)
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have h27 : (27 : ℝ) ^ n = 3 ^ n * 3 ^ n * 3 ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
  have key : (n.choose (n / 3) : ℝ) ^ 3 * 4 ^ n * 2 ^ n ≤ 27 ^ n * 2 ^ n :=
    calc (n.choose (n / 3) : ℝ) ^ 3 * 4 ^ n * 2 ^ n = (n.choose (n / 3) * 2 ^ n : ℝ) ^ 3 := by
          rw [h4]; ring
      _ ≤ (2 ^ (n / 3) * 3 ^ n) ^ 3 := pow_le_pow_left₀ (by positivity) hle 3
      _ = ((2 : ℝ) ^ (n / 3)) ^ 3 * 27 ^ n := by rw [h27]; ring
      _ ≤ 27 ^ n * 2 ^ n := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right key (by positivity)

/-- **Real exponential form of Sergeev's Theorem 1**
([Sergeev2026UniqueDisjointness, §2, Theorem 1, p. 3]): on any finite ground type `α`,
`partitionCoverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ` is a finite natural number
`r ≤ (|α| + 1) ^ 3 * (3 / 4 ^ (1 / 3)) ^ |α|`. -/
theorem exists_partitionCoverNumber_uniqueDisjointnessRel_le_rpow {α : Type*} [Fintype α]
    [DecidableEq α] :
    ∃ r : ℕ,
      partitionCoverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ = r ∧
        (r : ℝ) ≤ (Fintype.card α + 1 : ℝ) ^ 3 * (3 / (4 : ℝ) ^ (1 / 3 : ℝ)) ^ Fintype.card α := by
  set n := Fintype.card α
  obtain ⟨r, hr, hr_nat⟩ :=
    exists_eq_natCast_of_le (partitionCoverNumber_uniqueDisjointnessRel_le (α := α))
  refine ⟨r, hr, ?_⟩
  have h4_3 : ((4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hch : (n.choose (n / 3) : ℝ) ≤ (3 / (4 : ℝ) ^ (1 / 3 : ℝ)) ^ n := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) three_ne_zero, ← pow_mul,
      mul_comm n 3, pow_mul, div_pow, h4_3, show (3 : ℝ) ^ 3 / 4 = 27 / 4 by norm_num]
    exact choose_third_cube_le n
  calc (r : ℝ) ≤ (n + 1 : ℝ) ^ 3 * n.choose (n / 3) := by exact_mod_cast hr_nat
    _ ≤ (n + 1 : ℝ) ^ 3 * (3 / (4 : ℝ) ^ (1 / 3 : ℝ)) ^ n := by gcongr

/-- **Asymptotic `1.89 ^ n` upper bound on the SUM-rank of unique disjointness**
([Sergeev2026UniqueDisjointness, §2, Theorem 1, p. 3]): for all sufficiently large `n`,
`partitionCoverNumber true (uniqueDisjointnessRel (Fin n)) Set.univ Set.univ` is strictly less than
`(189 / 100) ^ n`. -/
theorem eventually_partitionCoverNumber_uniqueDisjointnessRel_lt :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ r : ℕ,
        partitionCoverNumber true (uniqueDisjointnessRel (Fin n)) Set.univ Set.univ = r ∧
          (r : ℝ) < (189 / 100 : ℝ) ^ n := by
  let c : ℝ := (189 / 100 : ℝ) ^ 3 / (27 / 4 : ℝ)
  have hc : 1 < c := by norm_num [c]
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 ((tendsto_pow_const_div_const_pow_of_one_lt 9 hc
    ).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / c)))
  refine Filter.eventually_atTop.2 ⟨M₀, fun n hn => ?_⟩
  have hle := partitionCoverNumber_uniqueDisjointnessRel_le (α := Fin n)
  rw [Fintype.card_fin] at hle
  obtain ⟨r, hr, hr_nat⟩ := exists_eq_natCast_of_le hle
  refine ⟨r, hr, ?_⟩
  have hpoly : (n + 1 : ℝ) ^ 9 < c ^ n := by
    have h1 : (((n + 1 : ℕ) : ℝ) ^ 9) / c ^ (n + 1) < 1 / c := hM₀ (n + 1) (by omega)
    rw [div_lt_iff₀ (by positivity), pow_succ' c n, one_div,
      inv_mul_cancel_left₀ (zero_lt_one.trans hc).ne'] at h1
    exact_mod_cast h1
  rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) three_ne_zero]
  calc (r : ℝ) ^ 3 ≤ ((n + 1 : ℝ) ^ 3 * n.choose (n / 3)) ^ 3 := by
        gcongr; exact_mod_cast hr_nat
    _ = (n + 1 : ℝ) ^ 9 * (n.choose (n / 3) : ℝ) ^ 3 := by ring
    _ ≤ (n + 1 : ℝ) ^ 9 * (27 / 4 : ℝ) ^ n := by gcongr; exact choose_third_cube_le n
    _ < c ^ n * (27 / 4 : ℝ) ^ n := by gcongr
    _ = ((189 / 100 : ℝ) ^ n) ^ 3 := by
      rw [← mul_pow, show c * (27 / 4 : ℝ) = (189 / 100 : ℝ) ^ 3 by simp [c], ← pow_mul,
        mul_comm 3 n, pow_mul]

end Theorem1

/-! ### Section 3: Theorem 2 — Tight `(3 / 2) ^ n` Covering-Rank Upper Bound -/

section Theorem2

/-- Hypergeometric mode inequality via Vandermonde's identity: if `m₁ + m₂ = n` and `w` satisfies
the integer mode conditions for `i ↦ C(m₁, i) C(m₂, k - i)`, then
`C(n, k) ≤ (k + 1) C(m₁, w) C(m₂, k - w)`. -/
private theorem hypergeom_choose_le {n m₁ m₂ k w : ℕ} (hm : m₁ + m₂ = n) (hwk : w ≤ k)
    (hwm₁ : w ≤ m₁) (hkwm₂ : k - w ≤ m₂)
    (h_hi : (m₁ - w) * (k - w) ≤ (w + 1) * (m₂ - (k - w) + 1))
    (h_lo : w * (m₂ - (k - w)) ≤ (m₁ - w + 1) * (k - w + 1)) :
    n.choose k ≤ (k + 1) * (m₁.choose w * m₂.choose (k - w)) := by
  let g : ℕ → ℕ := fun i => m₁.choose i * m₂.choose (k - i)
  have hstep : ∀ i < k, i < m₁ → k - i - 1 < m₂ →
      g (i + 1) * ((i + 1) * (m₂ - (k - i - 1))) = g i * ((m₁ - i) * (k - i)) := by
    intro i hik him₁ _hkim₂
    have h1 := Nat.choose_succ_right_eq m₁ i
    have h2 := Nat.choose_succ_right_eq m₂ (k - i - 1)
    rw [show k - i - 1 + 1 = k - i by omega] at h2
    dsimp only [g]
    rw [show k - (i + 1) = k - i - 1 by omega]
    calc m₁.choose (i + 1) * m₂.choose (k - i - 1) * ((i + 1) * (m₂ - (k - i - 1)))
        = (m₁.choose (i + 1) * (i + 1)) * (m₂.choose (k - i - 1) * (m₂ - (k - i - 1))) := by ring
      _ = (m₁.choose i * (m₁ - i)) * (m₂.choose (k - i) * (k - i)) := by rw [h1, ← h2]
      _ = m₁.choose i * m₂.choose (k - i) * ((m₁ - i) * (k - i)) := by ring
  have hdown : ∀ i, w ≤ i → i < k → g (i + 1) ≤ g i := by
    intro i hwi hik
    rcases le_or_gt m₁ i with hm₁i | him₁
    · simp only [g, Nat.choose_eq_zero_of_lt (show m₁ < i + 1 by omega), zero_mul, Nat.zero_le]
    · have hkim₂ : k - i - 1 < m₂ := by omega
      have hpos : 0 < (i + 1) * (m₂ - (k - i - 1)) := Nat.mul_pos (by omega) (by omega)
      have hcmp : (m₁ - i) * (k - i) ≤ (i + 1) * (m₂ - (k - i - 1)) :=
        calc (m₁ - i) * (k - i)
            ≤ (m₁ - w) * (k - w) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (w + 1) * (m₂ - (k - w) + 1) := h_hi
          _ ≤ (i + 1) * (m₂ - (k - i - 1)) := Nat.mul_le_mul (by omega) (by omega)
      have heq := hstep i hik him₁ hkim₂
      exact Nat.le_of_mul_le_mul_right (heq ▸ Nat.mul_le_mul_left (g i) hcmp) hpos
  have hup : ∀ i < w, g i ≤ g (i + 1) := by
    intro i hiw
    rcases lt_or_ge m₂ (k - i) with hm₂ki | hkim₂
    · simp only [g, Nat.choose_eq_zero_of_lt hm₂ki, mul_zero, Nat.zero_le]
    · have hik : i < k := by omega
      have him₁ : i < m₁ := by omega
      have hpos : 0 < (m₁ - i) * (k - i) := Nat.mul_pos (by omega) (by omega)
      have hcmp : (i + 1) * (m₂ - (k - i - 1)) ≤ (m₁ - i) * (k - i) :=
        calc (i + 1) * (m₂ - (k - i - 1))
            ≤ w * (m₂ - (k - w)) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (m₁ - w + 1) * (k - w + 1) := h_lo
          _ ≤ (m₁ - i) * (k - i) := Nat.mul_le_mul (by omega) (by omega)
      have heq := hstep i hik him₁ (by omega)
      exact Nat.le_of_mul_le_mul_right (heq ▸ Nat.mul_le_mul_left (g (i + 1)) hcmp) hpos
  have hle_mode : ∀ i ≤ k, g i ≤ g w := by
    intro i hik
    rcases le_total i w with hiw | hwi
    · exact monotoneOn_of_le_add_one Set.ordConnected_Iic (fun j _ _ hj => hup j hj)
        (Set.mem_Iic.2 hiw) (Set.mem_Iic.2 le_rfl) hiw
    · exact antitoneOn_of_add_one_le Set.ordConnected_Icc (fun j _ hj hj1 => hdown j hj.1 hj1.2)
        ⟨le_rfl, hwk⟩ ⟨hwi, hik⟩ hwi
  calc n.choose k
      = (m₁ + m₂).choose k := by rw [hm]
    _ = ∑ ij ∈ antidiagonal k, m₁.choose ij.1 * m₂.choose ij.2 := Nat.add_choose_eq m₁ m₂ k
    _ = ∑ i ∈ range (k + 1), g i := Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => m₁.choose i * m₂.choose j) k
    _ ≤ ∑ _i ∈ range (k + 1), g w :=
          sum_le_sum fun i hi => hle_mode i (Nat.lt_succ_iff.1 (mem_range.1 hi))
    _ = (k + 1) * (m₁.choose w * m₂.choose (k - w)) := by
          rw [sum_const, card_range, smul_eq_mul]

/-- Counting `(u, syn) : U × Y` where `syn` is uniquely pinned down when `good u` holds. -/
private theorem card_filter_prod_unique_syn {ι Y : Type*} [Fintype Y] {U : Finset ι}
    (P : U × Y → Prop) [DecidablePred P] (good : ι → Prop) [DecidablePred good]
    (synOf : ι → Y) (hiff : ∀ (u : U) (syn : Y), P (u, syn) ↔ good u.val ∧ syn = synOf u.val) :
    (univ.filter P).card = (U.filter good).card := by
  refine card_bij (fun x _ => x.1.val) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun u hu => ?_)
  · exact mem_filter.2 ⟨x.1.property, ((hiff x.1 x.2).1 (mem_filter.1 hx).2).1⟩
  · refine Prod.ext (Subtype.ext h) ?_
    rw [((hiff x.1 x.2).1 (mem_filter.1 hx).2).2, ((hiff y.1 y.2).1 (mem_filter.1 hy).2).2, h]
  · obtain ⟨huU, hg⟩ := mem_filter.1 hu
    exact ⟨(⟨u, huU⟩, synOf u), mem_filter.2 ⟨mem_univ _, (hiff _ _).2 ⟨hg, rfl⟩⟩, rfl⟩

/-- Disjoint subset pairs `(a, b)` of weights `(p, q)` (the `1`-entries of `U_n^{p, q}`). -/
private def disjointWeightPairs (α : Type*) [Fintype α] [DecidableEq α] (p q : ℕ) :
    Finset (Finset α × Finset α) :=
  ((univ : Finset α).powersetCard p ×ˢ (univ : Finset α).powersetCard q).filter
    fun ab => Disjoint ab.1 ab.2

private theorem mem_disjointWeightPairs {α : Type*} [Fintype α] [DecidableEq α]
    {p q : ℕ} {a b : Finset α} :
    (a, b) ∈ disjointWeightPairs α p q ↔ a.card = p ∧ b.card = q ∧ Disjoint a b := by
  simp only [disjointWeightPairs, mem_filter, mem_product, mem_powersetCard, subset_univ,
    true_and, and_assoc]

/-- Permutation symmetry of [Sergeev2026UniqueDisjointness, §3]: if a family `D` of
configurations and a predicate `good` are invariant under relabelling by permutations, then the
number of configurations that are `good` for a disjoint weight pair does not depend on the pair. -/
private theorem card_filter_eq_of_perm_invariant {α β : Type*} [Fintype α] [DecidableEq α]
    (D : Finset β) (act : Equiv.Perm α → β → β) (hD : ∀ σ, ∀ t ∈ D, act σ t ∈ D)
    (hact : ∀ σ t, act σ.symm (act σ t) = t) (good : β → Finset α → Finset α → Prop)
    [∀ t a b, Decidable (good t a b)]
    (hgood : ∀ σ t a b, good (act σ t) (a.map σ.toEmbedding) (b.map σ.toEmbedding) ↔ good t a b)
    {p q : ℕ} {a₁ b₁ a₂ b₂ : Finset α}
    (hw₁ : (a₁, b₁) ∈ disjointWeightPairs α p q) (hw₂ : (a₂, b₂) ∈ disjointWeightPairs α p q) :
    (D.filter fun t => good t a₁ b₁).card = (D.filter fun t => good t a₂ b₂).card := by
  obtain ⟨ha₁, hb₁, hd₁⟩ := mem_disjointWeightPairs.1 hw₁
  obtain ⟨ha₂, hb₂, hd₂⟩ := mem_disjointWeightPairs.1 hw₂
  obtain ⟨σ, rfl, rfl⟩ :=
    Equiv.Perm.exists_map_disjoint_eq (ha₁.trans ha₂.symm) (hb₁.trans hb₂.symm) hd₁ hd₂
  have hinv : ∀ t, act σ (act σ.symm t) = t := fun t => by simpa using hact σ.symm t
  let e : Equiv.Perm β := ⟨act σ, act σ.symm, hact σ, hinv⟩
  refine card_equiv e fun t => ?_
  simp only [mem_filter]
  refine and_congr ⟨hD σ t, fun h => ?_⟩ (hgood σ t a₁ b₁).symm
  simpa only [hact] using hD σ.symm (act σ t) h

private theorem card_disjointWeightPairs {α : Type*} [Fintype α] [DecidableEq α] (p q : ℕ) :
    (disjointWeightPairs α p q).card =
      (Fintype.card α).choose p * (Fintype.card α - p).choose q := by
  let dom := ((univ : Finset α).powersetCard p).sigma fun a => (univ \ a).powersetCard q
  have hcard : dom.card = (Fintype.card α).choose p * (Fintype.card α - p).choose q := by
    rw [card_sigma]
    have hcongr : ∀ a ∈ (univ : Finset α).powersetCard p,
        ((univ \ a).powersetCard q).card = (Fintype.card α - p).choose q := by
      intro a ha
      rw [card_powersetCard, card_sdiff_of_subset (subset_univ a), card_univ,
        (mem_powersetCard.1 ha).2]
    rw [sum_congr rfl hcongr, sum_const, card_powersetCard, card_univ, smul_eq_mul]
  rw [← hcard]
  refine (card_bij (fun x _ => (x.1, x.2)) (fun x hx => ?_)
    (fun x₁ _ x₂ _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
    (fun ⟨a, b⟩ hab => ?_)).symm
  · rw [mem_sigma, mem_powersetCard, mem_powersetCard] at hx
    exact mem_disjointWeightPairs.2 ⟨hx.1.2, hx.2.2, disjoint_sdiff_self_right.mono_right hx.2.1⟩
  · obtain ⟨ha, hb, hd⟩ := mem_disjointWeightPairs.1 hab
    refine ⟨⟨a, b⟩, mem_sigma.2 ⟨mem_powersetCard.2 ⟨subset_univ a, ha⟩,
      mem_powersetCard.2 ⟨subset_sdiff.2 ⟨subset_univ b, hd.symm⟩, hb⟩⟩, rfl⟩

private theorem card_disjointWeightPairs_eq_choose_add {α : Type*} [Fintype α] [DecidableEq α]
    (p q : ℕ) :
    (disjointWeightPairs α p q).card =
      (Fintype.card α).choose (p + q) * (p + q).choose p := by
  rw [card_disjointWeightPairs p q]
  have h := Nat.choose_mul (n := Fintype.card α) (k := p + q) (s := p) (by omega)
  simpa only [Nat.add_sub_cancel_left] using h.symm

private theorem disjointWeightPairs_subset_disjointPairs {α : Type*} [Fintype α] [DecidableEq α]
    (p q : ℕ) : disjointWeightPairs α p q ⊆ disjointPairs (univ : Finset α) := by
  intro ⟨a, b⟩ hab
  exact mem_disjointPairs.2 ⟨subset_univ a, subset_univ b, (mem_disjointWeightPairs.1 hab).2.2⟩

private theorem one_add_log_card_disjointWeightPairs_le {α : Type*} [Fintype α] [DecidableEq α]
    (p q : ℕ) :
    1 + Real.log (disjointWeightPairs α p q).card ≤ 2 * (Fintype.card α + 1 : ℝ) := by
  rcases Nat.eq_zero_or_pos (disjointWeightPairs α p q).card with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    linarith [(Nat.cast_nonneg (Fintype.card α) : (0 : ℝ) ≤ Fintype.card α)]
  · have hle3 : ((disjointWeightPairs α p q).card : ℝ) ≤ (3 : ℝ) ^ Fintype.card α := by
      have hsub := card_le_card (disjointWeightPairs_subset_disjointPairs (α := α) p q)
      rw [card_disjointPairs, card_univ] at hsub
      exact_mod_cast hsub
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hlog_le : Real.log (disjointWeightPairs α p q).card ≤ 2 * Fintype.card α := by
      calc Real.log (disjointWeightPairs α p q).card
          ≤ Real.log ((3 : ℝ) ^ Fintype.card α) :=
              Real.log_le_log (by exact_mod_cast hpos) hle3
        _ = Fintype.card α * Real.log 3 := Real.log_pow 3 (Fintype.card α)
        _ ≤ Fintype.card α * 2 :=
              mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg _)
        _ = 2 * Fintype.card α := by ring
    linarith

private theorem two_pow_half_le_three_div_two_pow (n : ℕ) :
    ((2 ^ (n / 2) : ℕ) : ℝ) ≤ (3 / 2 : ℝ) ^ n :=
  calc ((2 ^ (n / 2) : ℕ) : ℝ) = (2 : ℝ) ^ (n / 2) := by norm_num
    _ ≤ ((3 / 2 : ℝ) ^ 2) ^ (n / 2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (3 / 2 : ℝ) ^ (2 * (n / 2)) := (pow_mul _ _ _).symm
    _ ≤ (3 / 2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le n 2)

private theorem two_mul_div_le_eight_mul_pow_five {n W S M : ℕ} (hM0 : 0 < M)
    (hW_le : W * S ≤ 2 * (n + 1) ^ 2 * 2 ^ (n / 2) * M) :
    2 * (n + 1 : ℝ) * W * S / M ≤ 8 * (n + 1 : ℝ) ^ 5 * (3 / 2 : ℝ) ^ n := by
  have h2 := two_pow_half_le_three_div_two_pow n
  have hW_real : (W : ℝ) * S ≤ 2 * (n + 1 : ℝ) ^ 2 * ((2 ^ (n / 2) : ℕ) : ℝ) * M := by
    exact_mod_cast hW_le
  have h1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [div_le_iff₀ (by exact_mod_cast hM0)]
  calc 2 * (n + 1 : ℝ) * W * S = 2 * (n + 1) * (W * S) := by ring
    _ ≤ 2 * (n + 1) * (2 * (n + 1 : ℝ) ^ 2 * ((2 ^ (n / 2) : ℕ) : ℝ) * M) := by gcongr
    _ = 4 * (n + 1) ^ 3 * ((2 ^ (n / 2) : ℕ) : ℝ) * M := by ring
    _ ≤ 8 * (n + 1) ^ 5 * (3 / 2 : ℝ) ^ n * M := by gcongr <;> norm_num

private theorem mul_le_sum_card_filter_of_card_filter_eq {S β γ : Type*} [Fintype S]
    (W : Finset β) (D : Finset γ) (hitS : S → β → Prop) (hitD : γ → β → Prop)
    [DecidableRel hitS] [DecidableRel hitD] {Cprod : ℕ}
    (hhit : ∀ w ∈ W, (univ.filter (hitS · w)).card = (D.filter (hitD · w)).card)
    (hper : ∀ d ∈ D, Cprod ≤ (W.filter (hitD d ·)).card) :
    D.card * Cprod ≤ ∑ s : S, (W.filter (hitS s ·)).card := by
  have hswap : ∑ s : S, (W.filter (hitS s ·)).card = ∑ d ∈ D, (W.filter (hitD d ·)).card := by
    calc ∑ s : S, (W.filter (hitS s ·)).card
        = ∑ w ∈ W, (univ.filter (hitS · w)).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow hitS
      _ = ∑ w ∈ W, (D.filter (hitD · w)).card := sum_congr rfl fun w hw => hhit w hw
      _ = ∑ d ∈ D, (W.filter (hitD d ·)).card :=
          (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow hitD).symm
  rw [hswap]
  simpa only [Nat.nsmul_eq_mul] using D.card_nsmul_le_sum _ Cprod hper

/-- Shared bridge from Lovász–Stein on `disjointWeightPairs α p q` to `coverNumber` on
`(weightSlice α p, weightSlice α q)`. -/
private theorem exists_coverNumber_weightSlice_le_of_const_hit {α S : Type*} [Fintype α]
    [DecidableEq α] [Fintype S] [Nonempty S] {p q : ℕ} (hpq : p + q ≤ Fintype.card α)
    (row col : S → Finset (Finset α))
    (hmono : ∀ s, ∀ a ∈ row s, ∀ b ∈ col s, (a ∩ b).card ≠ 1)
    (hconst : ∀ w₁ ∈ disjointWeightPairs α p q, ∀ w₂ ∈ disjointWeightPairs α p q,
      (univ.filter fun s : S => w₁.1 ∈ row s ∧ w₁.2 ∈ col s).card =
        (univ.filter fun s : S => w₂.1 ∈ row s ∧ w₂.2 ∈ col s).card)
    {M : ℕ} (hM0 : 0 < M)
    (hM : M ≤ ∑ s : S, ((disjointWeightPairs α p q).filter
      fun w => w.1 ∈ row s ∧ w.2 ∈ col s).card) :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤ r ∧
        (r : ℝ) ≤
          2 * (Fintype.card α + 1 : ℝ) * (disjointWeightPairs α p q).card * Fintype.card S / M := by
  let W := disjointWeightPairs α p q
  have hWpos : 0 < W.card := by
    rw [card_disjointWeightPairs p q]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hWne : W.Nonempty := card_pos.1 hWpos
  let hit : S → Finset α × Finset α → Prop := fun s w => w.1 ∈ row s ∧ w.2 ∈ col s
  have hMreal : (M : ℝ) ≤ ∑ s : S, ((W.filter (hit s ·)).card : ℝ) := by exact_mod_cast hM
  obtain ⟨G, hGcov, hGcard⟩ := Cslib.exists_cover_card_le_of_const_hit hWne hit hconst
    (by exact_mod_cast hM0) hMreal
  have hisCov : IsCover true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q)
      (fun s : G => ((row s.val : Set (Finset α)), (col s.val : Set (Finset α)))) := by
    refine ⟨fun s a _ ha b _ hb => ?_, fun a ha b hb hnd => ?_⟩
    · simp only [uniqueDisjointnessRel, ↓reduceIte]
      exact hmono s.val a ha b hb
    · simp only [Bool.not_true, uniqueDisjointnessRel, Bool.false_eq_true, ↓reduceIte,
        not_not] at hnd
      obtain ⟨s, hsG, hhit⟩ := hGcov (a, b) (mem_disjointWeightPairs.2 ⟨ha, hb, hnd⟩)
      exact ⟨⟨s, hsG⟩, hhit.1, hhit.2⟩
  refine ⟨G.card, hisCov.coverNumber_le.trans_eq (by rw [Fintype.card_coe]), ?_⟩
  refine hGcard.trans ?_
  have hlog := one_add_log_card_disjointWeightPairs_le (α := α) p q
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _))
      (Nat.cast_nonneg _))
    (Nat.cast_nonneg M)

/-- A union `s ∪ t` with `s ⊆ u` and `t` disjoint from `u` meets `u` exactly in `s`. -/
private theorem union_inter_eq_left_of_disjoint {α : Type*} [DecidableEq α] {s t u : Finset α}
    (hs : s ⊆ u) (ht : Disjoint t u) : (s ∪ t) ∩ u = s := by
  rw [union_inter_distrib_right, inter_eq_left.2 hs, disjoint_iff_inter_eq_empty.1 ht, union_empty]

/-- The rectangle families of [Sergeev2026UniqueDisjointness, §3] are indexed by `(t, y) ∈ D × Y`:
a configuration `t` of disjoint blocks and a label `y` (a code syndrome, or nothing). If a disjoint
weight pair `(a, b)` hits `(t, y)` exactly when `good t a b` holds and `y = synOf t a b`, the
configurations and `good` are invariant under relabelling `α`, and every configuration is good for
at least `C > 0` pairs, then every pair is hit equally often and Lovász–Stein covers
`U_n^{p, q}` by at most `2 (n + 1) |W| |Y| / C` rectangles. -/
private theorem exists_coverNumber_weightSlice_le_of_perm_invariant {α ι Y : Type*} [Fintype α]
    [DecidableEq α] [Fintype Y] [Nonempty Y] {p q : ℕ} (hpq : p + q ≤ Fintype.card α)
    (D : Finset ι) (hD0 : D.Nonempty) (act : Equiv.Perm α → ι → ι)
    (hD : ∀ σ, ∀ t ∈ D, act σ t ∈ D) (hact : ∀ σ t, act σ.symm (act σ t) = t)
    (good : ι → Finset α → Finset α → Prop) [∀ t a b, Decidable (good t a b)]
    (hgood : ∀ σ t a b, good (act σ t) (a.map σ.toEmbedding) (b.map σ.toEmbedding) ↔ good t a b)
    (row col : D × Y → Finset (Finset α))
    (hmono : ∀ s, ∀ a ∈ row s, ∀ b ∈ col s, (a ∩ b).card ≠ 1)
    (synOf : ι → Finset α → Finset α → Y)
    (hhit : ∀ (t : D) (y : Y) (a b : Finset α), (a, b) ∈ disjointWeightPairs α p q →
      (a ∈ row (t, y) ∧ b ∈ col (t, y) ↔ good t a b ∧ y = synOf t a b))
    {C : ℕ} (hC : 0 < C)
    (hper : ∀ t ∈ D, C ≤ ((disjointWeightPairs α p q).filter fun w => good t w.1 w.2).card) :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤ r ∧
        (r : ℝ) ≤
          2 * (Fintype.card α + 1 : ℝ) * (disjointWeightPairs α p q).card * Fintype.card Y / C := by
  have := hD0.coe_sort
  have hhit_card : ∀ w ∈ disjointWeightPairs α p q,
      (univ.filter fun s : D × Y => w.1 ∈ row s ∧ w.2 ∈ col s).card =
        (D.filter fun t => good t w.1 w.2).card := fun w hw =>
    card_filter_prod_unique_syn _ _ (fun t => synOf t w.1 w.2) fun t y => hhit t y w.1 w.2 hw
  obtain ⟨r, hcov, hr⟩ := exists_coverNumber_weightSlice_le_of_const_hit hpq row col hmono
    (fun w₁ hw₁ w₂ hw₂ => by
      rw [hhit_card w₁ hw₁, hhit_card w₂ hw₂]
      exact card_filter_eq_of_perm_invariant D act hD hact good hgood hw₁ hw₂)
    (Nat.mul_pos hD0.card_pos hC)
    (mul_le_sum_card_filter_of_card_filter_eq (disjointWeightPairs α p q) D
      (fun s w => w.1 ∈ row s ∧ w.2 ∈ col s) (fun t w => good t w.1 w.2) hhit_card hper)
  refine ⟨r, hcov, hr.trans_eq ?_⟩
  have hD0' : (D.card : ℝ) ≠ 0 := by exact_mod_cast hD0.card_pos.ne'
  rw [Fintype.card_prod, Fintype.card_coe]
  push_cast
  field_simp

/-! #### Case III of [Sergeev2026UniqueDisjointness]: `2 * (p + q) ≤ n` -/

private theorem exists_coverNumber_weightSlice_case3 {α : Type*} [Fintype α] [DecidableEq α]
    {p q : ℕ} (hs_pos : 1 ≤ p + q) (h2s : 2 * (p + q) ≤ Fintype.card α) :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤ r ∧
        (r : ℝ) ≤ 8 * (Fintype.card α + 1 : ℝ) ^ 5 * (3 / 2 : ℝ) ^ Fintype.card α := by
  set n := Fintype.card α
  set s := p + q
  set m₁ : ℕ := (n * p) / s
  set m₂ : ℕ := n - m₁
  have hpm₁ : p ≤ m₁ := (Nat.le_div_iff_mul_le hs_pos).2 (by nlinarith)
  have hm₁n : m₁ ≤ n := Nat.div_le_of_le_mul (by
    rw [mul_comm s n]
    exact Nat.mul_le_mul_left n (Nat.le_add_right p q))
  have hsm₁ : m₁ * s ≤ n * p := Nat.div_mul_le_self (n * p) s
  have hsm₁_gt : n * p < (m₁ + 1) * s := by
    rw [mul_comm (m₁ + 1) s]
    exact Nat.lt_mul_div_succ (n * p) hs_pos
  have h2pm₁ : 2 * p ≤ m₁ := (Nat.le_div_iff_mul_le hs_pos).2 (by nlinarith)
  have hm : m₁ + m₂ = n := Nat.add_sub_cancel' hm₁n
  have hqm₂ : q ≤ m₂ := by
    have hsq : s * q ≤ s * m₂ := by
      have hspq : s = p + q := rfl
      nlinarith
    exact Nat.le_of_mul_le_mul_left hsq hs_pos
  -- Rectangles `X.powersetCard p × (univ \ X).powersetCard q` over the `m₁`-subsets `X`.
  let D := (univ : Finset α).powersetCard m₁
  let C := m₁.choose p * m₂.choose q
  have hC : 0 < C := Nat.mul_pos (Nat.choose_pos hpm₁) (Nat.choose_pos hqm₂)
  have hmono : ∀ s : D × Unit, ∀ a ∈ s.1.val.powersetCard p,
      ∀ b ∈ (univ \ s.1.val).powersetCard q, (a ∩ b).card ≠ 1 := by
    intro s a ha b hb
    have hd : Disjoint a b :=
      disjoint_sdiff_self_right.mono (mem_powersetCard.1 ha).1 (mem_powersetCard.1 hb).1
    rw [disjoint_iff_inter_eq_empty.1 hd, card_empty]
    decide
  have hhit : ∀ (X : D) (y : Unit) (a b : Finset α), (a, b) ∈ disjointWeightPairs α p q →
      (a ∈ X.val.powersetCard p ∧ b ∈ (univ \ X.val).powersetCard q ↔
        (a ⊆ X.val ∧ Disjoint b X.val) ∧ y = ()) := by
    intro X y a b hab
    obtain ⟨ha, hb, -⟩ := mem_disjointWeightPairs.1 hab
    simp [mem_powersetCard, subset_sdiff, ha, hb]
  have hper : ∀ X ∈ D,
      C ≤ ((disjointWeightPairs α p q).filter fun w => w.1 ⊆ X ∧ Disjoint w.2 X).card := by
    intro X hX
    have hXc : X.card = m₁ := (mem_powersetCard.1 hX).2
    calc C = (X.powersetCard p ×ˢ (univ \ X).powersetCard q).card := by
          rw [card_product, card_powersetCard, card_powersetCard, card_univ_sdiff, hXc]
      _ ≤ _ := card_le_card fun ⟨a, b⟩ hab => by
          simp only [mem_product, mem_powersetCard, subset_sdiff, subset_univ, true_and] at hab
          exact mem_filter.2 ⟨mem_disjointWeightPairs.2 ⟨hab.1.2, hab.2.2,
            (hab.2.1.mono_right hab.1.1).symm⟩, hab.1.1, hab.2.1⟩
  obtain ⟨r, hcov, hr_le⟩ := exists_coverNumber_weightSlice_le_of_perm_invariant (by omega) D
    (powersetCard_nonempty.2 (by rw [card_univ]; exact hm₁n)) (fun σ X => X.map σ.toEmbedding)
    (fun σ X hX => by simpa only [D, mem_powersetCard, subset_univ, true_and, card_map] using hX)
    (fun σ X => by simp [map_map]) (fun X a b => a ⊆ X ∧ Disjoint b X)
    (fun σ X a b => by simp only [map_subset_map, disjoint_map]) _ _ hmono (fun _ _ _ => ())
    hhit hC hper
  refine ⟨r, hcov, hr_le.trans (two_mul_div_le_eight_mul_pow_five hC ?_)⟩
  have hhyp : n.choose s ≤ (s + 1) * C := by
    change n.choose s ≤ (s + 1) * (m₁.choose p * m₂.choose q)
    have hks : s - p = q := by omega
    have hspq : s = p + q := rfl
    rw [← hks]
    refine hypergeom_choose_le hm (by omega) hpm₁ (by rw [hks]; exact hqm₂) ?_ ?_
    · rw [hks]
      zify [hpm₁, hqm₂] at hsm₁ hm hspq ⊢
      nlinarith
    · rw [hks]
      zify [hpm₁, hqm₂] at hsm₁_gt h2pm₁ hm hspq ⊢
      nlinarith
  have hsp : s.choose p ≤ 2 ^ (n / 2) :=
    (Nat.choose_le_two_pow s p).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hs1 : s + 1 ≤ 2 * (n + 1) ^ 2 := by nlinarith
  rw [Fintype.card_unit, mul_one, card_disjointWeightPairs_eq_choose_add]
  calc n.choose s * s.choose p ≤ (2 * (n + 1) ^ 2 * C) * 2 ^ (n / 2) :=
        Nat.mul_le_mul (hhyp.trans (Nat.mul_le_mul_right _ hs1)) hsp
    _ = 2 * (n + 1) ^ 2 * 2 ^ (n / 2) * C := by ring

/-! #### Case II of [Sergeev2026UniqueDisjointness]: `n < 2 * (p + q)` and `2 * p ≤ n` -/

private theorem exists_coverNumber_weightSlice_case2 {α : Type*} [Fintype α] [DecidableEq α]
    {p q : ℕ} (hqp : q ≤ p) (hgt : Fintype.card α < 2 * (p + q))
    (h2p : 2 * p ≤ Fintype.card α) :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤ r ∧
        (r : ℝ) ≤ 8 * (Fintype.card α + 1 : ℝ) ^ 5 * (3 / 2 : ℝ) ^ Fintype.card α := by
  set n := Fintype.card α
  set x₀ : ℕ := p + q - n / 2
  have hx₀_pos : 1 ≤ x₀ := by omega
  have hx₀_q : x₀ ≤ q := by omega
  set m₁ : ℕ := p - x₀
  set m₂ : ℕ := q - x₀
  have hsum_half : x₀ + m₁ + m₂ = n / 2 := by omega
  set k : ℕ := Nat.clog 2 (2 * x₀ + 1)
  -- Configurations: pairwise disjoint blocks `(X₀, X₁, X₂)` of sizes `2 x₀, 2 m₁, 2 m₂`.
  let T : Finset (Finset α × Finset α × Finset α) :=
    ((univ : Finset α).powersetCard (2 * x₀) ×ˢ
      ((univ : Finset α).powersetCard (2 * m₁) ×ˢ
        (univ : Finset α).powersetCard (2 * m₂))).filter
      fun t => Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2
  have mem_T : ∀ {X₀ X₁ X₂ : Finset α}, (X₀, X₁, X₂) ∈ T ↔ X₀.card = 2 * x₀ ∧
      X₁.card = 2 * m₁ ∧ X₂.card = 2 * m₂ ∧ Disjoint X₀ X₁ ∧ Disjoint X₀ X₂ ∧ Disjoint X₁ X₂ := by
    intro X₀ X₁ X₂
    simp only [T, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and, and_assoc]
  have hTne : T.Nonempty := by
    obtain ⟨X₀, -, hX₀⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := 2 * x₀)
      (by rw [card_univ]; omega)
    obtain ⟨X₁, hX₁, hX₁c⟩ := exists_subset_card_eq (s := univ \ X₀) (n := 2 * m₁)
      (by rw [card_univ_sdiff, hX₀]; omega)
    have hd01 : Disjoint X₀ X₁ := (subset_sdiff.1 hX₁).2.symm
    obtain ⟨X₂, hX₂, hX₂c⟩ := exists_subset_card_eq (s := univ \ (X₀ ∪ X₁)) (n := 2 * m₂)
      (by rw [card_univ_sdiff, card_union_of_disjoint hd01, hX₀, hX₁c]; omega)
    rw [subset_sdiff, disjoint_union_right] at hX₂
    exact ⟨_, mem_T.2 ⟨hX₀, hX₁c, hX₂c, hd01, hX₂.2.1.symm, hX₂.2.2.symm⟩⟩
  -- Rectangle `((X₀, X₁, X₂), y)`: rows inside `X₀ ∪ X₁` whose trace on `X₀` is in the syndrome
  -- class `y`, columns inside `X₀ ∪ X₂` whose complement in `X₀` is in that class.
  let codeFib (X₀ : Finset α) (y : BitString k) : Finset (Finset α) :=
    (X₀.powersetCard x₀).filter fun a₀ => synPad k X₀ a₀ = y
  let row (s : T × BitString k) : Finset (Finset α) :=
    univ.filter fun a => a ⊆ s.1.val.1 ∪ s.1.val.2.1 ∧ a ∩ s.1.val.1 ∈ codeFib s.1.val.1 s.2
  let col (s : T × BitString k) : Finset (Finset α) :=
    univ.filter fun b => b ⊆ s.1.val.1 ∪ s.1.val.2.2 ∧ s.1.val.1 \ b ∈ codeFib s.1.val.1 s.2
  have hmono : ∀ s, ∀ a ∈ row s, ∀ b ∈ col s, (a ∩ b).card ≠ 1 := by
    rintro ⟨⟨⟨X₀, X₁, X₂⟩, ht⟩, y⟩ a ha b hb
    obtain ⟨hX₀c, -, -, -, -, hd12⟩ := mem_T.1 ht
    simp only [row, col, codeFib, mem_filter, mem_univ, true_and, mem_powersetCard] at ha hb
    have hab : a ∩ b = (a ∩ X₀) ∩ (X₀ \ (X₀ \ b)) := by
      ext x
      have h1 : x ∈ a → x ∈ X₀ ∪ X₁ := fun h => ha.1 h
      have h2 : x ∈ b → x ∈ X₀ ∪ X₂ := fun h => hb.1 h
      have h3 : x ∈ X₁ → x ∉ X₂ := fun h => Finset.disjoint_left.1 hd12 h
      simp only [mem_inter, mem_sdiff, mem_union] at h1 h2 ⊢
      tauto
    rw [hab]
    exact card_inter_sdiff_ne_one_of_synPad_eq (by rw [hX₀c]) ha.2.1.1 hb.2.1.1
      (ha.2.1.2.trans hb.2.1.2.symm) (ha.2.2.trans hb.2.2.symm)
  let good (t : Finset α × Finset α × Finset α) (a b : Finset α) : Prop :=
    a ⊆ t.1 ∪ t.2.1 ∧ b ⊆ t.1 ∪ t.2.2 ∧ (a ∩ t.1).card = x₀ ∧ t.1 \ b = a ∩ t.1
  have hhit : ∀ (t : T) (y : BitString k) (a b : Finset α), (a, b) ∈ disjointWeightPairs α p q →
      (a ∈ row (t, y) ∧ b ∈ col (t, y) ↔ good t a b ∧ y = synPad k t.val.1 (a ∩ t.val.1)) := by
    rintro ⟨⟨X₀, X₁, X₂⟩, ht⟩ y a b hab
    have hdab := (mem_disjointWeightPairs.1 hab).2.2
    simp only [row, col, codeFib, good, mem_filter, mem_univ, true_and, mem_powersetCard,
      inter_subset_right, sdiff_subset]
    constructor
    · rintro ⟨⟨ha, hc, rfl⟩, hb, hc', hy⟩
      have h : a ∩ X₀ = X₀ \ b := eq_of_subset_of_card_le
        (subset_sdiff.2 ⟨inter_subset_right, hdab.mono_left inter_subset_left⟩)
        (hc'.trans hc.symm).le
      exact ⟨⟨ha, hb, hc, h.symm⟩, rfl⟩
    · rintro ⟨⟨ha, hb, hc, h⟩, rfl⟩
      exact ⟨⟨ha, hc, rfl⟩, hb, by rw [h, hc], by rw [h]⟩
  let C : ℕ := (2 * x₀).choose x₀ * (2 * m₁).choose m₁ * (2 * m₂).choose m₂
  have hper : ∀ t ∈ T, C ≤ ((disjointWeightPairs α p q).filter fun w => good t w.1 w.2).card := by
    rintro ⟨X₀, X₁, X₂⟩ ht
    obtain ⟨hX₀c, hX₁c, hX₂c, hd01, hd02, hd12⟩ := mem_T.1 ht
    have hsrc : (X₀.powersetCard x₀ ×ˢ X₁.powersetCard m₁ ×ˢ X₂.powersetCard m₂).card = C := by
      rw [card_product, card_product, card_powersetCard, card_powersetCard, card_powersetCard,
        hX₀c, hX₁c, hX₂c, ← mul_assoc]
    rw [← hsrc]
    -- `(a₀, a₁, b₂) ↦ (a₀ ∪ a₁, (X₀ \ a₀) ∪ b₂)`, inverted by intersecting with the blocks
    refine card_le_card_of_injOn (fun u => (u.1 ∪ u.2.1, (X₀ \ u.1) ∪ u.2.2))
      (fun ⟨a₀, a₁, b₂⟩ hu => ?_) (Set.LeftInvOn.injOn
        (f₁' := fun w => (w.1 ∩ X₀, w.1 ∩ X₁, w.2 ∩ X₂)) fun ⟨a₀, a₁, b₂⟩ hu => ?_) <;>
      simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hu <;>
      obtain ⟨⟨ha₀, ha₀c⟩, ⟨ha₁, ha₁c⟩, hb₂, hb₂c⟩ := hu
    · have ha : (a₀ ∪ a₁) ∩ X₀ = a₀ :=
        union_inter_eq_left_of_disjoint ha₀ (hd01.mono_right ha₁).symm
      have hb : X₀ \ (X₀ \ a₀ ∪ b₂) = a₀ := by
        rw [sdiff_union_distrib, sdiff_sdiff_right_self, inter_eq_right.2 ha₀,
          sdiff_eq_self_of_disjoint (hd02.mono_right hb₂), inter_eq_left.2 ha₀]
      simp only [mem_coe, mem_filter, mem_disjointWeightPairs, good, ha, hb, ha₀c]
      refine ⟨⟨?_, ?_, ?_⟩, union_subset_union ha₀ ha₁, union_subset_union sdiff_subset hb₂,
        trivial, trivial⟩
      · rw [card_union_of_disjoint (hd01.mono ha₀ ha₁), ha₀c, ha₁c]
        omega
      · rw [card_union_of_disjoint (hd02.mono sdiff_subset hb₂), card_sdiff_of_subset ha₀, hX₀c,
          ha₀c, hb₂c]
        omega
      · exact disjoint_union_left.2
          ⟨disjoint_union_right.2 ⟨disjoint_sdiff_self_right, hd02.mono ha₀ hb₂⟩,
           disjoint_union_right.2 ⟨(hd01.mono sdiff_subset ha₁).symm, hd12.mono ha₁ hb₂⟩⟩
    · dsimp only
      rw [union_inter_eq_left_of_disjoint ha₀ (hd01.mono_right ha₁).symm, union_comm,
        union_inter_eq_left_of_disjoint ha₁ (hd01.mono_left ha₀), union_comm,
        union_inter_eq_left_of_disjoint hb₂ (hd02.mono_left sdiff_subset)]
  have hC : 0 < C := Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega))
    (Nat.choose_pos (by omega))) (Nat.choose_pos (by omega))
  obtain ⟨r, hcov, hr_le⟩ := exists_coverNumber_weightSlice_le_of_perm_invariant (by omega) T hTne
    (fun σ t => (t.1.map σ.toEmbedding, t.2.1.map σ.toEmbedding, t.2.2.map σ.toEmbedding))
    (fun σ t ht => by
      simpa only [T, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and, card_map,
        disjoint_map] using ht)
    (fun σ t => by simp [map_map]) good
    (fun σ t a b => by
      simp only [good, ← map_inter, ← map_union, ← map_sdiff, card_map, map_subset_map, map_inj])
    row col hmono (fun t a _ => synPad k t.1 (a ∩ t.1)) hhit hC hper
  refine ⟨r, hcov, hr_le.trans ?_⟩
  -- `2 ^ n ≤ 2 * 4 ^ (x₀ + m₁ + m₂)`, and each `4 ^ m ≤ (2 m + 1) C(2 m, m)`.
  have hc : ∀ m, 4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := fun m => by
    simpa only [Nat.centralBinom_eq_two_mul_choose] using
      Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  have htwo_pow : 2 ^ n ≤ 2 * (n + 1) ^ 3 * C :=
    calc 2 ^ n ≤ 2 ^ (1 + 2 * (x₀ + m₁ + m₂)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 * (4 ^ x₀ * 4 ^ m₁ * 4 ^ m₂) := by rw [pow_add, pow_mul]; ring
      _ ≤ 2 * ((2 * x₀ + 1) * (2 * x₀).choose x₀ * ((2 * m₁ + 1) * (2 * m₁).choose m₁) *
            ((2 * m₂ + 1) * (2 * m₂).choose m₂)) := by gcongr <;> exact hc _
      _ ≤ 2 * ((n + 1) * (2 * x₀).choose x₀ * ((n + 1) * (2 * m₁).choose m₁) *
            ((n + 1) * (2 * m₂).choose m₂)) := by gcongr <;> omega
      _ = 2 * (n + 1) ^ 3 * C := by simp only [C]; ring
  have hk_le : 2 ^ k ≤ 2 * (n + 1) :=
    (Code.two_pow_clog_succ_le_two_mul (by omega : 1 ≤ 2 * x₀)).trans (by omega)
  have hW3 : (disjointWeightPairs α p q).card ≤ 3 ^ n := by
    simpa only [card_disjointPairs, card_univ] using
      card_le_card (disjointWeightPairs_subset_disjointPairs (α := α) p q)
  have hnat : 2 * (n + 1) * (disjointWeightPairs α p q).card * 2 ^ k * 2 ^ n ≤
      8 * (n + 1) ^ 5 * 3 ^ n * C :=
    calc _ ≤ 2 * (n + 1) * 3 ^ n * (2 * (n + 1)) * (2 * (n + 1) ^ 3 * C) := by gcongr
      _ = 8 * (n + 1) ^ 5 * 3 ^ n * C := by ring
  rw [BitString.card, div_le_iff₀ (by exact_mod_cast hC), div_pow, mul_div_assoc',
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact_mod_cast hnat

/-! #### Case IV of [Sergeev2026UniqueDisjointness]: `n < 2 * p` and `p < n` -/

private theorem exists_coverNumber_weightSlice_case4 {α : Type*} [Fintype α] [DecidableEq α]
    {p q : ℕ} (hpq : p + q ≤ Fintype.card α) (h2p : Fintype.card α < 2 * p)
    (hpn : p < Fintype.card α) :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤ r ∧
        (r : ℝ) ≤ 8 * (Fintype.card α + 1 : ℝ) ^ 5 * (3 / 2 : ℝ) ^ Fintype.card α := by
  set n := Fintype.card α
  set z₀ : ℕ := (p * q) / (n - p)
  have hnp_pos : 1 ≤ n - p := by omega
  have hqz₀ : q ≤ z₀ := by
    have : q * (n - p) ≤ p * q := by
      rw [mul_comm]
      exact Nat.mul_le_mul_right q (by omega)
    exact (Nat.le_div_iff_mul_le hnp_pos).2 this
  have hz₀p : z₀ ≤ p := Nat.div_le_of_le_mul (by
    rw [mul_comm (n - p) p]
    exact Nat.mul_le_mul_left p (by omega))
  set m₁ : ℕ := q + z₀
  have hm₁_eq : m₁ = (n * q) / (n - p) := by
    have hadd := Nat.add_mul_div_right (p * q) q hnp_pos
    have hnum : p * q + q * (n - p) = n * q := by
      zify [show p ≤ n by omega]
      ring
    rw [hnum] at hadd
    omega
  have hm₁n : m₁ ≤ n := by
    rw [hm₁_eq]
    exact Nat.div_le_of_le_mul (by
      rw [mul_comm (n - p) n]
      exact Nat.mul_le_mul_left n (by omega))
  set m₂ : ℕ := n - m₁
  have hpm₂ : p - z₀ ≤ m₂ := by omega
  set k : ℕ := Nat.clog 2 (m₁ + 1)
  -- Rectangle `(X, y)`: columns are the `q`-subsets of `X` in the syndrome class `y`, rows the
  -- sets whose complement in `X` is such a column.
  let D := (univ : Finset α).powersetCard m₁
  let col (s : D × BitString k) : Finset (Finset α) :=
    (s.1.val.powersetCard q).filter fun b => synPad k s.1.val b = s.2
  let row (s : D × BitString k) : Finset (Finset α) := univ.filter fun a => s.1.val \ a ∈ col s
  have hmono : ∀ s, ∀ a ∈ row s, ∀ b ∈ col s, (a ∩ b).card ≠ 1 := by
    rintro ⟨X, y⟩ a ha b hb
    have hXc : X.val.card = m₁ := (mem_powersetCard.1 X.property).2
    simp only [row, col, mem_filter, mem_univ, true_and, mem_powersetCard] at ha hb
    have h := card_inter_sdiff_ne_one_of_synPad_eq (by rw [hXc]) hb.1.1 ha.1.1
      (hb.1.2.trans ha.1.2.symm) (hb.2.trans ha.2.symm)
    rwa [sdiff_sdiff_right_self, ← inter_assoc, inter_eq_left.2 hb.1.1,
      inter_comm] at h
  have hhit : ∀ (X : D) (y : BitString k) (a b : Finset α), (a, b) ∈ disjointWeightPairs α p q →
      (a ∈ row (X, y) ∧ b ∈ col (X, y) ↔ X.val \ a = b ∧ y = synPad k X.val b) := by
    intro X y a b hab
    obtain ⟨-, hb, hdab⟩ := mem_disjointWeightPairs.1 hab
    simp only [row, col, mem_filter, mem_univ, true_and, mem_powersetCard, sdiff_subset]
    constructor
    · rintro ⟨⟨hc, -⟩, ⟨hbX, -⟩, hy⟩
      exact ⟨(eq_of_subset_of_card_le (subset_sdiff.2 ⟨hbX, hdab.symm⟩) (hc.trans hb.symm).le).symm,
        hy.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨hb, rfl⟩, ⟨sdiff_subset, hb⟩, rfl⟩
  let C : ℕ := m₁.choose z₀ * m₂.choose (p - z₀)
  have hC : 0 < C := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos hpm₂)
  have hper : ∀ X ∈ D, C ≤ ((disjointWeightPairs α p q).filter fun w => X \ w.1 = w.2).card := by
    intro X hX
    have hXc : X.card = m₁ := (mem_powersetCard.1 hX).2
    have hsrc : (X.powersetCard q ×ˢ (univ \ X).powersetCard (p - z₀)).card = C := by
      rw [card_product, card_powersetCard, card_powersetCard, card_univ_sdiff, hXc,
        Nat.choose_symm_of_eq_add (rfl : m₁ = q + z₀)]
    rw [← hsrc]
    -- `(b, a₁) ↦ ((X \ b) ∪ a₁, b)`, inverted by `(a, b) ↦ (b, a \ X)`
    refine card_le_card_of_injOn (fun u => ((X \ u.1) ∪ u.2, u.1)) (fun ⟨b, a₁⟩ hu => ?_)
      (Set.LeftInvOn.injOn (f₁' := fun w => (w.2, w.1 \ X)) fun ⟨b, a₁⟩ hu => ?_) <;>
      simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard, subset_sdiff, subset_univ,
        true_and] at hu <;>
      obtain ⟨⟨hbX, hbc⟩, ha₁X, ha₁c⟩ := hu
    · refine mem_filter.2 ⟨mem_disjointWeightPairs.2 ⟨?_, hbc, ?_⟩, ?_⟩
      · rw [card_union_of_disjoint (ha₁X.symm.mono_left sdiff_subset), card_sdiff_of_subset hbX,
          hXc, hbc, ha₁c]
        omega
      · exact disjoint_union_left.2 ⟨disjoint_sdiff_self_left, ha₁X.mono_right hbX⟩
      · rw [sdiff_union_distrib, sdiff_sdiff_right_self, inter_eq_right.2 hbX,
          sdiff_eq_self_of_disjoint ha₁X.symm, inter_eq_left.2 hbX]
    · simp [union_sdiff_distrib, sdiff_eq_self_of_disjoint ha₁X]
  obtain ⟨r, hcov, hr_le⟩ := exists_coverNumber_weightSlice_le_of_perm_invariant hpq D
    (powersetCard_nonempty.2 (by rw [card_univ]; exact hm₁n)) (fun σ X => X.map σ.toEmbedding)
    (fun σ X hX => by simpa only [D, mem_powersetCard, subset_univ, true_and, card_map] using hX)
    (fun σ X => by simp [map_map]) (fun X a b => X \ a = b)
    (fun σ X a b => by simp only [← map_sdiff, map_inj]) row col hmono (fun X _ b => synPad k X b)
    hhit hC hper
  refine ⟨r, hcov, hr_le.trans (two_mul_div_le_eight_mul_pow_five hC ?_)⟩
  have hz₀_le : z₀ * (n - p) ≤ p * q := Nat.div_mul_le_self (p * q) (n - p)
  have hz₀_gt : p * q < (z₀ + 1) * (n - p) := by
    rw [mul_comm (z₀ + 1)]
    exact Nat.lt_mul_div_succ (p * q) hnp_pos
  have hhyp : n.choose p ≤ (p + 1) * C := by
    have hm : m₁ + m₂ = n := Nat.add_sub_cancel' hm₁n
    have hm₁z : m₁ - z₀ = q := by omega
    have hm₂pz : m₂ - (p - z₀) = n - p - q := by omega
    refine hypergeom_choose_le hm hz₀p (by omega) hpm₂ ?_ ?_
    · rw [hm₁z, hm₂pz]
      zify [hz₀p, show q ≤ n - p by omega, show p ≤ n by omega] at hz₀_gt hqz₀ ⊢
      nlinarith
    · rw [hm₁z, hm₂pz]
      zify [hz₀p, show q ≤ n - p by omega, show p ≤ n by omega] at hz₀_le ⊢
      nlinarith
  have hk_le : 2 ^ k ≤ 2 * (n + 1) := by
    have hk0 : 2 ^ k ≤ max 1 (2 * m₁) := Code.two_pow_clog_succ_le_max m₁
    omega
  have hnp_choose : (n - p).choose q ≤ 2 ^ (n / 2) :=
    (Nat.choose_le_two_pow (n - p) q).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [card_disjointWeightPairs p q, BitString.card]
  calc n.choose p * (n - p).choose q * 2 ^ k ≤ ((n + 1) * C) * 2 ^ (n / 2) * (2 * (n + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (hhyp.trans (Nat.mul_le_mul_right _ (by omega)))
          hnp_choose) hk_le
    _ = 2 * (n + 1) ^ 2 * 2 ^ (n / 2) * C := by ring

/-! #### Assembling all weight slices `(p, q)` -/

private theorem exists_coverNumber_weightSlice_le {α : Type*} [Fintype α] [DecidableEq α]
    (p q : ℕ) :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤ r ∧
        (r : ℝ) ≤ 8 * (Fintype.card α + 1 : ℝ) ^ 5 * (3 / 2 : ℝ) ^ Fintype.card α := by
  set n := Fintype.card α
  have hwlog : ∀ u v, v ≤ u →
      ∃ r : ℕ,
        coverNumber true (uniqueDisjointnessRel α) (weightSlice α u) (weightSlice α v) ≤ r ∧
          (r : ℝ) ≤ 8 * (n + 1 : ℝ) ^ 5 * (3 / 2 : ℝ) ^ n := by
    intro u v hvu
    rcases lt_or_ge n (u + v) with hgt | huv
    · refine ⟨0, ?_, by rw [Nat.cast_zero]; positivity⟩
      have h0 := partitionCoverNumber_weightSlice_eq_zero_of_lt (α := α) hgt
      exact coverNumber_le_partitionCoverNumber.trans h0.le
    · rcases Nat.eq_zero_or_pos v with rfl | hv_pos
      · refine ⟨1, ?_, ?_⟩
        · have h1 := partitionCoverNumber_weightSlice_le_choose_right (α := α) u 0
          rw [Nat.choose_zero_right] at h1
          exact coverNumber_le_partitionCoverNumber.trans h1
        · have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 5 :=
            one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          rw [Nat.cast_one]
          nlinarith
      · rcases le_or_gt (2 * u) n with h2u | h2u
        · rcases le_or_gt (2 * (u + v)) n with h2uv | h2uv
          · exact exists_coverNumber_weightSlice_case3 (by omega) h2uv
          · exact exists_coverNumber_weightSlice_case2 hvu h2uv h2u
        · exact exists_coverNumber_weightSlice_case4 huv h2u (by omega)
  rcases le_total q p with hqp | hpq
  · exact hwlog p q hqp
  · obtain ⟨r, hr, hbound⟩ := hwlog q p hpq
    rw [coverNumber_weightSlice_symm]
    exact ⟨r, hr, hbound⟩

/-- **Covering-rank (OR-rank) upper bound for unique disjointness**
([Sergeev2026UniqueDisjointness, §3, Theorem 2, pp. 4–6]): on any finite ground type `α`,
`coverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ` is a finite natural number
`r ≤ 8 * (|α| + 1) ^ 7 * (3 / 2) ^ |α|`. -/
theorem exists_coverNumber_uniqueDisjointnessRel_le {α : Type*} [Fintype α] [DecidableEq α] :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ = r ∧
        (r : ℝ) ≤ 8 * (Fintype.card α + 1 : ℝ) ^ 7 * (3 / 2 : ℝ) ^ Fintype.card α := by
  set n := Fintype.card α
  choose r_pq hr_pq using fun (p q : Fin (n + 1)) =>
    exists_coverNumber_weightSlice_le (α := α) p.val q.val
  have hsum_cov : coverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ ≤
      ((∑ p : Fin (n + 1), ∑ q : Fin (n + 1), r_pq p q : ℕ) : ℕ∞) := by
    calc coverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ
        ≤ ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
            coverNumber true (uniqueDisjointnessRel α)
              (Set.univ ∩ cardFin α ⁻¹' {p}) (Set.univ ∩ cardFin α ⁻¹' {q}) :=
          coverNumber_le_sum_fibers (cardFin α) (cardFin α)
      _ ≤ ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), (r_pq p q : ℕ∞) := by
          refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
          rw [weightSlice_eq_univ_inter_preimage, weightSlice_eq_univ_inter_preimage]
          exact (hr_pq p q).1
      _ = ((∑ p : Fin (n + 1), ∑ q : Fin (n + 1), r_pq p q : ℕ) : ℕ∞) := by
          push_cast; rfl
  obtain ⟨r, hr⟩ :=
    ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hsum_cov)
  refine ⟨r, hr.symm, ?_⟩
  have hr_nat : r ≤ ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), r_pq p q := by
    exact_mod_cast hr.le.trans hsum_cov
  calc (r : ℝ)
      ≤ ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), (r_pq p q : ℝ) := by
          exact_mod_cast hr_nat
    _ ≤ ∑ _p : Fin (n + 1), ∑ _q : Fin (n + 1),
          8 * (n + 1 : ℝ) ^ 5 * (3 / 2 : ℝ) ^ n :=
          sum_le_sum fun p _ => sum_le_sum fun q _ => (hr_pq p q).2
    _ = 8 * (n + 1 : ℝ) ^ 7 * (3 / 2 : ℝ) ^ n := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring

/-- **Exact `ℕ∞` form of Sergeev's Theorem 2** (matching the `ℕ∞` shape of Kaibel–Weltge's
`three_pow_le_two_pow_mul_coverNumber_uniqueDisjointnessRel`):
`2 ^ |α| * coverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ ≤
  8 * (|α| + 1) ^ 7 * 3 ^ |α|`. -/
theorem two_pow_mul_coverNumber_uniqueDisjointnessRel_le {α : Type*} [Fintype α] [DecidableEq α] :
    (2 ^ Fintype.card α : ℕ∞) *
      coverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ ≤
      ((8 * (Fintype.card α + 1) ^ 7 * 3 ^ Fintype.card α : ℕ) : ℕ∞) := by
  set n := Fintype.card α
  obtain ⟨r, hr_eq, hr_le⟩ := exists_coverNumber_uniqueDisjointnessRel_le (α := α)
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)] at hr_le
  have hnat : 2 ^ n * r ≤ 8 * (n + 1) ^ 7 * 3 ^ n := Nat.cast_le (α := ℝ).mp (by cast_linarith)
  rw [hr_eq]
  calc (2 ^ n : ℕ∞) * (r : ℕ∞)
      = ((2 ^ n * r : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((8 * (n + 1) ^ 7 * 3 ^ n : ℕ) : ℕ∞) := by exact_mod_cast hnat

/-- **Polynomial-factor tightness of `(3 / 2) ^ n` for the covering rank of unique disjointness**
([KaibelWeltge2015, §3, p. 3, via the proof of Theorem 1 in §2, p. 3];
[Sergeev2026UniqueDisjointness, §3, Theorem 2, p. 4]): there exist
explicit constants `C, k : ℕ` (`C = 1024, k = 7`) such that for every `n ≥ 1`,
`coverNumber true (uniqueDisjointnessRel (Fin n)) Set.univ Set.univ` is a finite natural number `r`
satisfying `(3 / 2) ^ n ≤ r ≤ C * n ^ k * (3 / 2) ^ n`. -/
theorem exists_poly_coverNumber_uniqueDisjointnessRel :
    ∃ C k : ℕ, ∀ n ≥ 1, ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel (Fin n)) Set.univ Set.univ = r ∧
        (3 / 2 : ℝ) ^ n ≤ r ∧ (r : ℝ) ≤ C * (n : ℝ) ^ k * (3 / 2 : ℝ) ^ n := by
  refine ⟨1024, 7, fun n hn => ?_⟩
  obtain ⟨r, hr_eq, hr_le⟩ := exists_coverNumber_uniqueDisjointnessRel_le (α := Fin n)
  simp only [Fintype.card_fin] at hr_le
  have hlow : (3 / 2 : ℝ) ^ n ≤ r := by
    simpa only [Fintype.card_fin] using
      three_div_two_pow_le_of_coverNumber_uniqueDisjointnessRel_le (K := ℝ) hr_eq.le
  have hn1 : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by cast_linarith
  have hpow7 : (n + 1 : ℝ) ^ 7 ≤ 128 * (n : ℝ) ^ 7 := by
    calc (n + 1 : ℝ) ^ 7 ≤ (2 * (n : ℝ)) ^ 7 := pow_le_pow_left₀ (by positivity) hn1 7
      _ = 128 * (n : ℝ) ^ 7 := by ring
  refine ⟨r, hr_eq, hlow, hr_le.trans ?_⟩
  push_cast
  calc 8 * (n + 1 : ℝ) ^ 7 * (3 / 2 : ℝ) ^ n
      ≤ 8 * (128 * (n : ℝ) ^ 7) * (3 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow7 (by norm_num)) (by positivity)
    _ = 1024 * (n : ℝ) ^ 7 * (3 / 2 : ℝ) ^ n := by ring

end Theorem2

end Nondeterministic

end Cslib.Communication
