/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover
public import CslibFrontier.Computability.Communication.Nondeterministic.UniqueDisjointness
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Code.HammingCode
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partition-rank (SUM-rank) upper bound for unique disjointness

This module formalizes the shared weight-slice and Hamming-syndrome infrastructure together with
Theorem 1 of Igor S. Sergeev [Sergeev2026UniqueDisjointness, §2, pp. 3–4]: partitioning inputs
`(a, b)` of `uniqueDisjointnessRel α` (`|α| = n`) by their weights `p = |a|` and `q = |b|`
(`p + q ≤ n`) and choosing the smaller of row singletons (`C(n, p)`), column singletons
(`C(n, q)`), and the Hamming `3`-code partition over `(p + q)`-subsets `S`
(`≤ 2 ^ ⌈log₂ (n + 1)⌉ * C(n, p + q)`) bounds `partitionCoverNumber` by
`(n + 1) ^ 3 * C(n, ⌊n / 3⌋)`. An original refinement sums by the least of three shifted weights
and reduces the polynomial prefactor on `C(n, ⌊n/3⌋)` to `O(n^(1/3))`, keeping the same partition
constructions.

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

## References

* [I. S. Sergeev, *Upper Bounds for the Monotone Rank of the Unique Disjointness Matrix*]
  [Sergeev2026UniqueDisjointness], §2 (Theorem 1)
-/

public section

namespace Cslib.Communication

namespace Nondeterministic

open Finset

section Helpers

/-- Zero-extended Hamming syndrome of `a ⊆ S`, typed cleanly in `BitString k` without dependent
casts on `S.card`. When `Nat.clog 2 (S.card + 1) ≤ k`, `BitString.zeroExtend_injective` recovers
equality of `Code.finsetHammingSyndrome S`. -/
noncomputable def synPad {α : Type*} [DecidableEq α] (k : ℕ) (S a : Finset α) :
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

/-- Two equal-cardinality subsets of `S` with the same zero-extended Hamming syndrome satisfy
`#(a ∩ (S \ a')) ≠ 1`. -/
theorem card_inter_sdiff_ne_one_of_synPad_eq {α : Type*} [DecidableEq α]
    {k : ℕ} {S a a' : Finset α} (hk : Nat.clog 2 (S.card + 1) ≤ k)
    (haS : a ⊆ S) (ha'S : a' ⊆ S) (hcard : a.card = a'.card)
    (hsyn : synPad k S a = synPad k S a') :
    (a ∩ (S \ a')).card ≠ 1 :=
  card_inter_sdiff_ne_one_of_three_le_symmDiff haS hcard fun hne =>
    Code.three_le_card_symmDiff_of_finsetHammingSyndrome_eq haS ha'S hne
      (BitString.zeroExtend_injective hk hsyn)

/-- Subsets of `α` of fixed cardinality `k`. -/
@[expose] def weightSlice (α : Type*) (k : ℕ) : Set (Finset α) :=
  {s | s.card = k}

/-- Cardinality of a subset of `α` viewed as an index in `Fin (Fintype.card α + 1)`. -/
def cardFin (α : Type*) [Fintype α] (s : Finset α) : Fin (Fintype.card α + 1) :=
  ⟨s.card, Nat.lt_succ_of_le s.card_le_univ⟩

private theorem weightSlice_eq_univ_inter_preimage {α : Type*} [Fintype α]
    (p : Fin (Fintype.card α + 1)) :
    (Set.univ : Set (Finset α)) ∩ cardFin α ⁻¹' {p} = weightSlice α p.val := by
  ext s
  simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_preimage, Set.mem_singleton_iff,
    cardFin, Fin.ext_iff, weightSlice, Set.mem_ofPred_eq]

/-- Bounds a subadditive cover quantity on `Set.univ × Set.univ` by summing per-weight-slice
bounds over all cardinality pairs `(p, q)`. -/
theorem le_sum_weightSlice {α : Type*} [Fintype α]
    (μ : Set (Finset α) → Set (Finset α) → ℕ∞)
    (hfiber : μ Set.univ Set.univ ≤
      ∑ p : Fin (Fintype.card α + 1), ∑ q : Fin (Fintype.card α + 1),
        μ (Set.univ ∩ cardFin α ⁻¹' {p}) (Set.univ ∩ cardFin α ⁻¹' {q}))
    (g : Fin (Fintype.card α + 1) → Fin (Fintype.card α + 1) → ℕ∞)
    (hbound : ∀ p q, μ (weightSlice α p.val) (weightSlice α q.val) ≤ g p q) :
    μ Set.univ Set.univ ≤
      ∑ p : Fin (Fintype.card α + 1), ∑ q : Fin (Fintype.card α + 1), g p q :=
  hfiber.trans <| sum_le_sum fun p _ => sum_le_sum fun q _ => by
    rw [weightSlice_eq_univ_inter_preimage, weightSlice_eq_univ_inter_preimage]
    exact hbound p q

/-- When `p + q > |α|`, no disjoint `(p, q)`-pair exists, so the partition cover number vanishes. -/
theorem partitionCoverNumber_weightSlice_eq_zero_of_lt {α : Type*} [Fintype α]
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

private theorem uniqueDisjointnessRel_mono_swap {α ι : Type*} [DecidableEq α]
    {A B : Set (Finset α)} {C : ι → Set (Finset α) × Set (Finset α)}
    (hmono : ∀ i, ∀ a ∈ A, a ∈ (C i).1 → ∀ b ∈ B, b ∈ (C i).2 →
      uniqueDisjointnessRel α a b true) :
    ∀ i, ∀ a ∈ B, a ∈ (C i).2 → ∀ b ∈ A, b ∈ (C i).1 →
      uniqueDisjointnessRel α a b true :=
  fun i a ha haC b hb hbC => (uniqueDisjointnessRel_comm ..).1 (hmono i b hb hbC a ha haC)

private theorem weightSlice_symm_of_le {α : Type*}
    (μ : Set (Finset α) → Set (Finset α) → ℕ∞)
    (hle : ∀ u v, μ (weightSlice α u) (weightSlice α v) ≤
      μ (weightSlice α v) (weightSlice α u))
    (p q : ℕ) :
    μ (weightSlice α p) (weightSlice α q) = μ (weightSlice α q) (weightSlice α p) :=
  le_antisymm (hle p q) (hle q p)

private theorem partitionCoverNumber_weightSlice_symm {α : Type*} [DecidableEq α] (p q : ℕ) :
    partitionCoverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) =
      partitionCoverNumber true (uniqueDisjointnessRel α) (weightSlice α q) (weightSlice α p) :=
  weightSlice_symm_of_le (partitionCoverNumber true (uniqueDisjointnessRel α)) (fun _ _ =>
    le_partitionCoverNumber_iff.2 fun _ C hC =>
      partitionCoverNumber_le_iff.2 ⟨fun i => ((C i).2, (C i).1),
        uniqueDisjointnessRel_mono_swap hC.1,
        fun a ha b hb hnd => (existsUnique_congr fun _ => and_comm).1
          (hC.2 b hb a ha ((uniqueDisjointnessRel_comm ..).not.1 hnd))⟩) p q

/-- Symmetry of the covering number of `uniqueDisjointnessRel α` on weight slices `(p, q)`. -/
theorem coverNumber_weightSlice_symm {α : Type*} [DecidableEq α] (p q : ℕ) :
    coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) =
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α q) (weightSlice α p) :=
  weightSlice_symm_of_le (coverNumber true (uniqueDisjointnessRel α)) (fun _ _ =>
    le_coverNumber_iff.2 fun _ C hC =>
      coverNumber_le_iff.2 ⟨fun i => ((C i).2, (C i).1),
        uniqueDisjointnessRel_mono_swap hC.1,
        fun a ha b hb hnd => (hC.2 b hb a ha ((uniqueDisjointnessRel_comm ..).not.1 hnd)).imp
          fun _ h => h.symm⟩) p q

/-- Extracts a finite natural-number witness from an `ℕ∞` upper bound by a natural number. -/
theorem exists_eq_natCast_of_le {x : ℕ∞} {m : ℕ} (h : x ≤ m) :
    ∃ r : ℕ, x = r ∧ r ≤ m := by
  obtain ⟨r, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top m) h)
  exact ⟨r, rfl, by exact_mod_cast h⟩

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

/-- Column-singleton partition upper bound `C(|α|, q)` on the `(p, q)` weight slice. -/
theorem partitionCoverNumber_weightSlice_le_choose_right {α : Type*} [Fintype α]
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
  refine (le_sum_weightSlice _ (partitionCoverNumber_le_sum_fibers (cardFin α) (cardFin α))
    (fun p q => ((if p.val + q.val ≤ n then sliceCost n p.val q.val else 0 : ℕ) : ℕ∞))
    fun p q => ?_).trans_eq ?_
  · split_ifs with h
    · rw [sliceCost, Nat.mono_cast.map_min, Nat.mono_cast.map_min, Nat.choose_symm h]
      exact le_min (partitionCoverNumber_weightSlice_le_choose_left p.val q.val)
        (le_min (partitionCoverNumber_weightSlice_le_choose_right p.val q.val)
          (partitionCoverNumber_weightSlice_le_code h))
    · exact le_of_eq (partitionCoverNumber_weightSlice_eq_zero_of_lt (lt_of_not_ge h))
  · rw [← Fintype.sum_prod_type', ← Nat.cast_sum, ← sum_filter]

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
  · induction j, hj using Nat.le_induction with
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
  have hmono : Monotone fun k => n.choose (n / 3) * 2 ^ k := fun _ _ hab =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hab)
  rw [leastWeight, hmono.map_min, hmono.map_min]
  refine le_min
    ((Nat.mul_le_mul_right _ (min_le_left _ _)).trans (choose_mul_two_pow_third_le n p))
    (le_min
      ((Nat.mul_le_mul_right _ ((min_le_right _ _).trans (min_le_left _ _))).trans
        (choose_mul_two_pow_third_le n q)) ?_)
  calc sliceCost n p q * 2 ^ (n / 3)
      ≤ 2 ^ Nat.clog 2 (n + 1) * n.choose (n - (p + q)) * 2 ^ (n / 3) :=
        Nat.mul_le_mul_right _ ((min_le_right _ _).trans (min_le_right _ _))
    _ ≤ 2 ^ Nat.clog 2 (n + 1) * (n.choose (n / 3) * 2 ^ (n - (p + q))) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (choose_mul_two_pow_third_le _ _)
    _ = _ := by
        rw [show n + Nat.clog 2 (n + 1) - (p + q) = Nat.clog 2 (n + 1) + (n - (p + q)) by omega,
          pow_add, mul_left_comm]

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
  refine (card_le_card_of_injOn (t := range (9 * (N / 3 - k) + 6)) idx ?_ ?_).trans_eq
    (card_range _)
  · intro x hx
    obtain ⟨hxS, he⟩ := mem_filter.mp hx
    have := hS x hxS
    simp only [mem_coe, mem_range, idx, s, leastWeight] at he ⊢
    split_ifs <;> omega
  · intro x hx y hy he
    obtain ⟨hxS, hx'⟩ := mem_filter.mp hx
    obtain ⟨hyS, hy'⟩ := mem_filter.mp hy
    have := hS x hxS
    have := hS y hyS
    simp only [idx, s, leastWeight] at he hx' hy'
    have hxy : x.1.val = y.1.val ∧ x.2.val = y.2.val := by split_ifs at he <;> omega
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
  have hmem (x) (hx : x ∈ S) : leastWeight N x.1.val x.2.val ∈ range (N / 3 + 1) := by
    have := hS x hx
    rw [mem_range, leastWeight]
    omega
  rw [← sum_fiberwise_of_maps_to' hmem (fun k => (2 : ℕ) ^ k)]
  refine (sum_le_sum fun k _ => ?_).trans (Nat.le_of_add_right_le (hsum (N / 3)).le)
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_leastWeight_fiber_le S hS)

/-- Original refinement of the SUM-rank bound for unique disjointness. With `L = ⌈log₂(n+1)⌉`
syndrome bits, summing by the minimum of `p, q, n + L - p - q` gives a prefactor `30 · 2^h`.
It grows as `O(n^(1/3))` since `3h ≤ L+2` and `2^L ≤ 2n` for `n > 0`. -/
theorem partitionCoverNumber_uniqueDisjointnessRel_le_shifted {α : Type*} [Fintype α]
    [DecidableEq α] :
    partitionCoverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ ≤
      ((30 * 2 ^ ((Fintype.card α + Nat.clog 2 (Fintype.card α + 1)) / 3 - Fintype.card α / 3) *
        (Fintype.card α).choose (Fintype.card α / 3) : ℕ) : ℕ∞) := by
  set n := Fintype.card α
  set N := n + Nat.clog 2 (n + 1)
  set h := N / 3 - n / 3
  refine (partitionCoverNumber_uniqueDisjointnessRel_le_sum (α := α)).trans
    (ENat.natCast_le_natCast.mpr (Nat.le_of_mul_le_mul_right (c := 2 ^ (n / 3)) ?_ (by positivity)))
  calc (∑ x : Fin (n + 1) × Fin (n + 1) with x.1.val + x.2.val ≤ n,
          sliceCost n x.1.val x.2.val) * 2 ^ (n / 3)
      ≤ ∑ x : Fin (n + 1) × Fin (n + 1) with x.1.val + x.2.val ≤ n,
          n.choose (n / 3) * 2 ^ leastWeight N x.1.val x.2.val := by
        rw [sum_mul]
        exact sum_le_sum fun x hx => sliceCost_mul_two_pow_third_le (mem_filter.mp hx).2
    _ ≤ n.choose (n / 3) * (30 * 2 ^ (N / 3)) := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (sum_leastWeight_le _ fun x hx =>
          (mem_filter.mp hx).2.trans (Nat.le_add_right _ _))
    _ = 30 * 2 ^ h * n.choose (n / 3) * 2 ^ (n / 3) := by
        rw [show N / 3 = h + n / 3 by omega, pow_add]
        ring

/-- Cubing the refined partition bound leaves only a linear factor in the dimension
in front of the cubed binomial coefficient. -/
theorem partitionCoverNumber_uniqueDisjointnessRel_cube_le {α : Type*} [Fintype α]
    [DecidableEq α] :
    partitionCoverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ ^ 3 ≤
      ((30 ^ 3 * max 1 (8 * Fintype.card α) *
        (Fintype.card α).choose (Fintype.card α / 3) ^ 3 : ℕ) : ℕ∞) := by
  set n := Fintype.card α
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
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
  have hp : 2 ^ ((n + Nat.clog 2 (n + 1)) / 3 - n / 3) ≤ n :=
    Nat.lt_add_one_iff.mp (Nat.pow_lt_of_lt_clog (by omega))
  refine (partitionCoverNumber_uniqueDisjointnessRel_le_shifted (α := α)).trans
    (ENat.natCast_le_natCast.mpr (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 30 hp).trans ?_)))
  have h4 : 4 * n ≤ n * n := by nlinarith
  nlinarith

private theorem choose_third_cube_le (n : ℕ) :
    (n.choose (n / 3) : ℝ) ^ 3 ≤ (27 / 4 : ℝ) ^ n := by
  have hle : (n.choose (n / 3) * 2 ^ n : ℝ) ≤ 2 ^ (n / 3) * 3 ^ n := by
    exact_mod_cast (Nat.mul_le_mul_right _ (single_le_sum (fun _ _ => Nat.zero_le _)
      (mem_range.2 (Nat.lt_succ_self _)))).trans (Cslib.sum_range_choose_mul_pow_le 2 n (n / 3))
  have h2 : ((2 : ℝ) ^ (n / 3)) ^ 3 ≤ 2 ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self n 3)
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    norm_num
  have h27 : (27 : ℝ) ^ n = 3 ^ n * 3 ^ n * 3 ^ n := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  have key : (n.choose (n / 3) : ℝ) ^ 3 * 4 ^ n * 2 ^ n ≤ 27 ^ n * 2 ^ n :=
    calc (n.choose (n / 3) : ℝ) ^ 3 * 4 ^ n * 2 ^ n = (n.choose (n / 3) * 2 ^ n : ℝ) ^ 3 := by
          rw [h4]
          ring
      _ ≤ (2 ^ (n / 3) * 3 ^ n) ^ 3 := pow_le_pow_left₀ (by positivity) hle 3
      _ = ((2 : ℝ) ^ (n / 3)) ^ 3 * 27 ^ n := by
          rw [h27]
          ring
      _ ≤ 27 ^ n * 2 ^ n := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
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
        gcongr
        exact_mod_cast hr_nat
    _ = (n + 1 : ℝ) ^ 9 * (n.choose (n / 3) : ℝ) ^ 3 := by ring
    _ ≤ (n + 1 : ℝ) ^ 9 * (27 / 4 : ℝ) ^ n := by
        gcongr
        exact choose_third_cube_le n
    _ < c ^ n * (27 / 4 : ℝ) ^ n := by gcongr
    _ = ((189 / 100 : ℝ) ^ n) ^ 3 := by
      rw [← mul_pow, show c * (27 / 4 : ℝ) = (189 / 100 : ℝ) ^ 3 by simp [c], ← pow_mul,
        mul_comm 3 n, pow_mul]

end Theorem1

end Nondeterministic

end Cslib.Communication
