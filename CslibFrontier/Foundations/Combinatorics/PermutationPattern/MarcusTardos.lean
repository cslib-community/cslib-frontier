/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# The Marcus–Tardos linear extremal bound for permutation-avoiding matrices

This module proves the Marcus–Tardos theorem ([MarcusTardos2004]): every `n × n` binary matrix
(represented as a finite point set `S : Finset (Fin n × Fin n)`) avoiding a fixed `k × k`
permutation pattern `p : Equiv.Perm (Fin k)` has at most `C(k) * n` entries, for the explicit
constant `permutationLinearConstant k = (2 * s ^ 2 * (k - 1) * Nat.choose s k + 1) * s` with
`s = (k - 1) ^ 2 + 1` (rather than Marcus–Tardos's `2 k^4 C(k^2, k)`).

The proof follows the block-contraction method of [MarcusTardos2004], using the slightly smaller
block side `s = (k - 1)^2 + 1` instead of `k^2`. Partitioning `Fin (N * s) × Fin (N * s)` into
`N × N` cells of side `s`, wide cells (using at least `k` columns) and tall cells (using at least
`k` rows) occur at most `(k - 1) * C(s, k) * N` times each (with the tall bound derived by
coordinate swap from the wide bound), while every remaining nonempty cell holds at most `(k - 1)^2`
points. Rounding arbitrary `n` to the next power of `s` closes the linear bound for `k ≥ 2`. At
`k = 0`, no subset of `Fin n × Fin n` (not even `∅`) avoids `p`, so `permutationExtremal p n = 0`
via Lean's empty-supremum convention `Finset.sup ∅ Finset.card = 0`, whereas for `1 ≤ k`, `∅`
avoids `p` and the maximum is attained (for `k = 1`, only `∅` avoids `p`, giving `0`).

## Main definitions

* `Cslib.PermutationPattern.permutationExtremal`: maximum cardinality of a point set in
  `Fin n × Fin n` avoiding `p`.
* `Cslib.PermutationPattern.permutationBlockSize`,
  `Cslib.PermutationPattern.permutationBlockAdditive`,
  `Cslib.PermutationPattern.permutationLinearConstant`: explicit parameters in the block recurrence
  and linear upper bound.

## Main results

* `Cslib.PermutationPattern.permutationExtremal_block_recurrence`: block-contraction recurrence at
  dimension `permutationBlockSize k * N`.
* `Cslib.PermutationPattern.permutationExtremal_le_linear`: the Marcus–Tardos theorem
  `permutationExtremal p n ≤ permutationLinearConstant k * n` for all `k, n : ℕ`.
* `Cslib.PermutationPattern.card_le_permutationLinearConstant_mul_dimension`: point-count bound for
  `S : Finset (Fin n × Fin n)`.
* `Cslib.PermutationPattern.card_le_permutationLinearConstant_mul_of_card_le`: compressed linear
  bound for arbitrary `S : Finset (α × β)` using at most `m` columns and `m` rows.

## References

* [A. Marcus and G. Tardos, *Excluded permutation matrices and the Stanley–Wilf conjecture*,
  J. Combin. Theory Ser. A 107(1), 153–160, 2004][MarcusTardos2004] (explicit block side
  `(k - 1)^2 + 1` variant).
-/

public section

namespace Cslib.PermutationPattern

/-! ### Private block-recurrence and block-partition helpers -/

private theorem block_recurrence_bound_at_powers {F : ℕ → ℕ} {s a B C : ℕ}
    (hbase : F 1 ≤ C) (hstep : ∀ N : ℕ, F (s * N) ≤ a * F N + B * N)
    (hcoef : a * C + B ≤ s * C) (d : ℕ) : F (s ^ d) ≤ C * s ^ d := by
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    rw [pow_succ']
    calc
      F (s * s ^ d) ≤ a * F (s ^ d) + B * s ^ d := hstep (s ^ d)
      _ ≤ a * (C * s ^ d) + B * s ^ d :=
        Nat.add_le_add_right (Nat.mul_le_mul_left a ih) _
      _ = (a * C + B) * s ^ d := by ring
      _ ≤ (s * C) * s ^ d := Nat.mul_le_mul_right (s ^ d) hcoef
      _ = C * (s * s ^ d) := by ring

private theorem block_recurrence_linear_bound {F : ℕ → ℕ} {s a B C : ℕ}
    (hs : 1 < s) (hmono : Monotone F) (hzero : F 0 = 0)
    (hbase : F 1 ≤ C) (hstep : ∀ N : ℕ, F (s * N) ≤ a * F N + B * N)
    (hcoef : a * C + B ≤ s * C) (n : ℕ) : F n ≤ C * s * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hzero]
  · let d := Nat.log s n + 1
    have hnd : n ≤ s ^ d := (Nat.lt_pow_succ_log_self hs n).le
    have hdn : s ^ d ≤ s * n := by
      rw [show s ^ d = s * s ^ Nat.log s n by exact pow_succ' s _]
      exact Nat.mul_le_mul_left s (Nat.pow_log_le_self s (Nat.ne_of_gt hn))
    calc
      F n ≤ F (s ^ d) := hmono hnd
      _ ≤ C * s ^ d := block_recurrence_bound_at_powers hbase hstep hcoef d
      _ ≤ C * (s * n) := Nat.mul_le_mul_left C hdn
      _ = C * s * n := by ring

private theorem card_rowGroups_le_sub_one_of_common_columns
    {k h w N s : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (Fin w × Fin h))
    (havoid : AvoidsPermutation p S) (group : Fin h → Fin N) (hgroup : Monotone group)
    (col : Fin s ↪o Fin w) (C : Finset (Fin s)) (hC : C.card = k) (R : Finset (Fin N))
    (hcommon : ∀ b ∈ R, ∀ j ∈ C, ∃ r : Fin h, group r = b ∧ (col j, r) ∈ S) :
    R.card ≤ k - 1 := by
  have hlt : R.card < k := by
    by_contra hnot
    obtain ⟨R', hR'R, hR'⟩ := Finset.exists_subset_card_eq (le_of_not_gt hnot)
    let rows := R'.orderEmbOfFin hR'
    let cols := C.orderEmbOfFin hC
    have hchoices : ∀ i : Fin k, ∃ r : Fin h,
        group r = rows i ∧ (col (cols (p i)), r) ∈ S := fun i =>
      hcommon (rows i) (hR'R (R'.orderEmbOfFin_mem hR' i))
        (cols (p i)) (C.orderEmbOfFin_mem hC (p i))
    choose r hrgroup hrmem using hchoices
    have hrmono : StrictMono r := fun i j hij => by
      have hgrlt : group (r i) < group (r j) := by
        rw [hrgroup i, hrgroup j]; exact rows.strictMono hij
      exact lt_of_not_ge fun hji => (not_le_of_gt hgrlt) (hgroup hji)
    exact havoid ⟨r, fun j => col (cols j), hrmono, col.strictMono.comp cols.strictMono, hrmem⟩
  omega

private theorem card_wide_rowGroups_le_sub_one_mul_choose
    {k h w N s : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (Fin w × Fin h))
    (havoid : AvoidsPermutation p S) (group : Fin h → Fin N) (hgroup : Monotone group)
    (col : Fin s ↪o Fin w) (columns : Fin N → Finset (Fin s)) (W : Finset (Fin N))
    (hwide : ∀ b ∈ W, k ≤ (columns b).card)
    (hwitness : ∀ b ∈ W, ∀ j ∈ columns b, ∃ r : Fin h, group r = b ∧ (col j, r) ∈ S) :
    W.card ≤ (k - 1) * Nat.choose s k := by
  classical
  let chosen : Fin N → Finset (Fin s) := fun b =>
    if hb : b ∈ W then Classical.choose (Finset.exists_subset_card_eq (hwide b hb)) else ∅
  have hchosen : ∀ b ∈ W, chosen b ⊆ columns b ∧ (chosen b).card = k := fun b hb => by
    simpa only [chosen, dite_eq_left hb] using
      Classical.choose_spec (Finset.exists_subset_card_eq (hwide b hb))
  let choices : Finset (Finset (Fin s)) := Finset.univ.powersetCard k
  have hmaps : ∀ b ∈ W, chosen b ∈ choices := fun b hb =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hchosen b hb).2⟩
  have hfiber : ∀ C ∈ choices, (W.filter fun b => chosen b = C).card ≤ k - 1 := by
    intro C hCmem
    apply card_rowGroups_le_sub_one_of_common_columns p S havoid group hgroup col C
      (Finset.mem_powersetCard.mp hCmem).2
    intro b hb j hj
    obtain ⟨hbW, hbeq⟩ := Finset.mem_filter.mp hb
    exact hwitness b hbW j ((hchosen b hbW).1 (hbeq ▸ hj))
  simpa only [choices, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_mul_card_image_of_maps_to hmaps (k - 1) hfiber

private def matrixBlockCoords {N s : ℕ} (q : Fin (N * s) × Fin (N * s)) : Fin N × Fin N :=
  (q.1.divNat, q.2.divNat)

private def matrixBlockCell {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s)))
    (b : Fin N × Fin N) : Finset (Fin (N * s) × Fin (N * s)) :=
  S.filter fun q => matrixBlockCoords q = b

private def matrixBlockCols {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s)))
    (b : Fin N × Fin N) : Finset (Fin s) :=
  (matrixBlockCell S b).image fun q => q.1.modNat

private def matrixBlockRows {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s)))
    (b : Fin N × Fin N) : Finset (Fin s) :=
  (matrixBlockCell S b).image fun q => q.2.modNat

private def matrixBlockContract {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s))) :
    Finset (Fin N × Fin N) :=
  S.image matrixBlockCoords

private def matrixWideBlocks {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s))) (k : ℕ) :
    Finset (Fin N × Fin N) :=
  (matrixBlockContract S).filter fun b => k ≤ (matrixBlockCols S b).card

private def matrixTallBlocks {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s))) (k : ℕ) :
    Finset (Fin N × Fin N) :=
  (matrixBlockContract S).filter fun b => k ≤ (matrixBlockRows S b).card

private def matrixBlockEmbedding {N s : ℕ} (b : Fin N) : Fin s ↪o Fin (N * s) :=
  OrderEmbedding.ofStrictMono (fun j => finProdFinEquiv (b, j)) fun _ _ hij =>
    Nat.add_lt_add_right hij _

private theorem matrixBlock_divNat_monotone {N s : ℕ} :
    Monotone (fun q : Fin (N * s) => q.divNat) :=
  fun _ _ hqr => Nat.div_le_div_right hqr

private theorem block_source_eq_embedding {N s : ℕ} {q : Fin (N * s)} {b : Fin N} {j : Fin s}
    (hdiv : q.divNat = b) (hmod : q.modNat = j) : q = matrixBlockEmbedding b j := by
  apply finProdFinEquiv.symm.injective
  change (q.divNat, q.modNat) = finProdFinEquiv.symm (finProdFinEquiv (b, j))
  rw [finProdFinEquiv.symm_apply_apply]
  exact Prod.ext hdiv hmod

private theorem matrixBlockCell_card_le_cols_mul_rows {N s : ℕ}
    (S : Finset (Fin (N * s) × Fin (N * s))) (b : Fin N × Fin N) :
    (matrixBlockCell S b).card ≤ (matrixBlockCols S b).card * (matrixBlockRows S b).card := by
  let residues := fun q : Fin (N * s) × Fin (N * s) => (q.1.modNat, q.2.modNat)
  have hinj : Set.InjOn residues (matrixBlockCell S b : Set _) := by
    intro q hq r hr heq
    have hcoords : matrixBlockCoords q = matrixBlockCoords r :=
      (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr).2.symm
    have hdivc : q.1.divNat = r.1.divNat := congrArg Prod.fst hcoords
    have hdivr : q.2.divNat = r.2.divNat := congrArg Prod.snd hcoords
    have hmodc : q.1.modNat = r.1.modNat := congrArg Prod.fst heq
    have hmodr : q.2.modNat = r.2.modNat := congrArg Prod.snd heq
    apply Prod.ext
    · apply finProdFinEquiv.symm.injective
      exact Prod.ext hdivc hmodc
    · apply finProdFinEquiv.symm.injective
      exact Prod.ext hdivr hmodr
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_product]
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨q, hq, rfl⟩, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩

private theorem matrixWideBlocks_card_le {k N s : ℕ} (p : Equiv.Perm (Fin k))
    (S : Finset (Fin (N * s) × Fin (N * s))) (havoid : AvoidsPermutation p S) :
    (matrixWideBlocks S k).card ≤ (k - 1) * Nat.choose s k * N := by
  have hcard := Finset.card_le_mul_card_image_of_maps_to
    (f := Prod.fst) (s := matrixWideBlocks S k) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) ((k - 1) * Nat.choose s k) ?_
  · simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  intro c _
  have hbij : ((matrixWideBlocks S k).filter fun b => b.1 = c).card =
      (Finset.univ.filter fun r : Fin N => (c, r) ∈ matrixWideBlocks S k).card := by
    refine Finset.card_bij (fun b _ => b.2) ?_ ?_ ?_
    · intro b hb
      obtain ⟨hbB, hbc⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc ▸ hbB⟩
    · intro b hb d hd heq
      exact Prod.ext ((Finset.mem_filter.mp hb).2.trans (Finset.mem_filter.mp hd).2.symm) heq
    · intro r hr
      exact ⟨(c, r), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, rfl⟩, rfl⟩
  rw [hbij]
  refine card_wide_rowGroups_le_sub_one_mul_choose p S havoid
    (fun q => q.divNat) matrixBlock_divNat_monotone (matrixBlockEmbedding c)
    (fun r => matrixBlockCols S (c, r)) _ ?_ ?_
  · intro r hr
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2).2
  · intro r _ j hj
    obtain ⟨q, hq, hqmod⟩ := Finset.mem_image.mp hj
    obtain ⟨hqS, hqcoords⟩ := Finset.mem_filter.mp hq
    exact ⟨q.2, congrArg Prod.snd hqcoords,
      by rwa [← block_source_eq_embedding (congrArg Prod.fst hqcoords) hqmod]⟩

private theorem matrixBlockCols_swap {N s : ℕ}
    (S : Finset (Fin (N * s) × Fin (N * s))) (c r : Fin N) :
    matrixBlockCols (S.image Prod.swap) (r, c) = matrixBlockRows S (c, r) := by
  ext j
  constructor
  · intro hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hqS, hqc⟩ := Finset.mem_filter.mp hq
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hqS
    refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨huv, ?_⟩, rfl⟩
    exact Prod.ext (congrArg Prod.snd hqc) (congrArg Prod.fst hqc)
  · intro hj
    obtain ⟨⟨u, v⟩, hq, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨huv, hqc⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_image.mpr ⟨(v, u), Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩, ?_⟩, rfl⟩
    exact Prod.ext (congrArg Prod.snd hqc) (congrArg Prod.fst hqc)

private theorem matrixTallBlocks_eq_swap_wide {N s : ℕ}
    (S : Finset (Fin (N * s) × Fin (N * s))) (k : ℕ) :
    matrixTallBlocks S k = (matrixWideBlocks (S.image Prod.swap) k).image Prod.swap := by
  ext ⟨c, r⟩
  constructor
  · intro h
    obtain ⟨hc, hcard⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨u, v⟩, huv, huvc⟩ := Finset.mem_image.mp hc
    refine Finset.mem_image.mpr ⟨(r, c), Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(v, u), Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩,
        Prod.ext (congrArg Prod.snd huvc) (congrArg Prod.fst huvc)⟩
    · rwa [matrixBlockCols_swap]
  · intro h
    obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp h
    cases congrArg Prod.fst heq
    cases congrArg Prod.snd heq
    obtain ⟨hc, hcard⟩ := Finset.mem_filter.mp hab
    obtain ⟨q, hq, hqc⟩ := Finset.mem_image.mp hc
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u, v), huv, ?_⟩, ?_⟩
    · exact Prod.ext (congrArg Prod.snd hqc) (congrArg Prod.fst hqc)
    · rwa [matrixBlockCols_swap] at hcard

private theorem matrixTallBlocks_card_le {k N s : ℕ} (p : Equiv.Perm (Fin k))
    (S : Finset (Fin (N * s) × Fin (N * s))) (havoid : AvoidsPermutation p S) :
    (matrixTallBlocks S k).card ≤ (k - 1) * Nat.choose s k * N := by
  rw [matrixTallBlocks_eq_swap_wide, Finset.card_image_of_injective _ Prod.swap_injective]
  exact matrixWideBlocks_card_le p.symm (S.image Prod.swap)
    (avoidsPermutation_swap_symm p S havoid)

private theorem sum_le_card_mul_add_of_two_exception_sets {ι : Type*}
    (D W T : Finset ι) (f : ι → ℕ) (q M : ℕ) (hW : W ⊆ D) (hT : T ⊆ D)
    (hlarge : ∀ b ∈ D, f b ≤ M) (hsmall : ∀ b ∈ D, b ∉ W → b ∉ T → f b ≤ q) :
    ∑ b ∈ D, f b ≤ q * D.card + M * W.card + M * T.card := by
  classical
  have hpoint : ∀ b ∈ D,
      f b ≤ q + (if b ∈ W then M else 0) + (if b ∈ T then M else 0) := by
    intro b hb
    by_cases hbW : b ∈ W
    · have := hlarge b hb; simp only [hbW, ite_true]; omega
    · by_cases hbT : b ∈ T
      · have := hlarge b hb; simp only [hbW, hbT, ite_false, ite_true]; omega
      · simpa only [hbW, hbT, ite_false, add_zero] using hsmall b hb hbW hbT
  have hsum : ∀ E : Finset ι, E ⊆ D → (∑ b ∈ D, if b ∈ E then M else 0) = M * E.card := by
    intro E hE
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hE,
      Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  calc
    ∑ b ∈ D, f b ≤ ∑ b ∈ D, (q + (if b ∈ W then M else 0) + (if b ∈ T then M else 0)) :=
      Finset.sum_le_sum hpoint
    _ = q * D.card + M * W.card + M * T.card := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum W hW, hsum T hT,
        Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

private theorem card_le_block_recurrence_of_avoidsPermutation {k N s : ℕ}
    (p : Equiv.Perm (Fin k)) (S : Finset (Fin (N * s) × Fin (N * s)))
    (havoid : AvoidsPermutation p S) :
    S.card ≤ (k - 1) ^ 2 * (matrixBlockContract S).card +
      2 * s ^ 2 * (k - 1) * Nat.choose s k * N := by
  have hsum : S.card = ∑ b ∈ matrixBlockContract S, (matrixBlockCell S b).card :=
    Finset.card_eq_sum_card_image matrixBlockCoords S
  have hlarge : ∀ b ∈ matrixBlockContract S, (matrixBlockCell S b).card ≤ s * s := fun b _ =>
    (matrixBlockCell_card_le_cols_mul_rows S b).trans <| Nat.mul_le_mul
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin s))
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin s))
  have hsmall : ∀ b ∈ matrixBlockContract S,
      b ∉ matrixWideBlocks S k → b ∉ matrixTallBlocks S k →
      (matrixBlockCell S b).card ≤ (k - 1) * (k - 1) := by
    intro b hb hw ht
    have hc : (matrixBlockCols S b).card < k :=
      not_le.mp fun h => hw (Finset.mem_filter.mpr ⟨hb, h⟩)
    have hr : (matrixBlockRows S b).card < k :=
      not_le.mp fun h => ht (Finset.mem_filter.mpr ⟨hb, h⟩)
    exact (matrixBlockCell_card_le_cols_mul_rows S b).trans
      (Nat.mul_le_mul (by omega) (by omega))
  have hcount := sum_le_card_mul_add_of_two_exception_sets
    (matrixBlockContract S) (matrixWideBlocks S k) (matrixTallBlocks S k)
    (fun b => (matrixBlockCell S b).card) ((k - 1) * (k - 1)) (s * s)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) hlarge hsmall
  rw [← hsum] at hcount
  calc
    S.card ≤ (k - 1) * (k - 1) * (matrixBlockContract S).card +
        (s * s) * (matrixWideBlocks S k).card + (s * s) * (matrixTallBlocks S k).card := hcount
    _ ≤ (k - 1) * (k - 1) * (matrixBlockContract S).card +
        (s * s) * ((k - 1) * Nat.choose s k * N) +
        (s * s) * ((k - 1) * Nat.choose s k * N) :=
      Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (matrixWideBlocks_card_le p S havoid)) _)
        (Nat.mul_le_mul_left _ (matrixTallBlocks_card_le p S havoid))
    _ = (k - 1) ^ 2 * (matrixBlockContract S).card +
        2 * s ^ 2 * (k - 1) * Nat.choose s k * N := by ring

/-! ### Public extremal function and Marcus–Tardos theorem -/

open scoped Classical in
/-- Maximum cardinality of a subset of `Fin n × Fin n` avoiding the permutation `p`. At `k = 0`,
no subset of `Fin n × Fin n` (not even `∅`) avoids `p`, so `permutationExtremal p n = 0` via Lean's
empty-supremum convention `Finset.sup ∅ Finset.card = 0`, whereas for `1 ≤ k`, `∅` avoids `p` and
the maximum is attained. -/
noncomputable def permutationExtremal {k : ℕ} (p : Equiv.Perm (Fin k)) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).powerset.filter (AvoidsPermutation p)).sup Finset.card

/-- Any `p`-avoiding subset of `Fin n × Fin n` has cardinality at most `permutationExtremal p n`. -/
theorem card_le_permutationExtremal {k n : ℕ} {p : Equiv.Perm (Fin k)}
    {S : Finset (Fin n × Fin n)} (h : AvoidsPermutation p S) :
    S.card ≤ permutationExtremal p n := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), h⟩)

/-- Upper-bound characterization of `permutationExtremal p n`. -/
theorem permutationExtremal_le {k n : ℕ} {p : Equiv.Perm (Fin k)} {B : ℕ}
    (h : ∀ S : Finset (Fin n × Fin n), AvoidsPermutation p S → S.card ≤ B) :
    permutationExtremal p n ≤ B := by
  classical
  exact Finset.sup_le fun S hS => h S (Finset.mem_filter.mp hS).2

/-- On the empty grid, `permutationExtremal p 0 = 0`. -/
@[simp] theorem permutationExtremal_zero {k : ℕ} (p : Equiv.Perm (Fin k)) :
    permutationExtremal p 0 = 0 :=
  Nat.eq_zero_of_le_zero <| permutationExtremal_le fun S _ =>
    (Finset.card_le_univ S).trans_eq (by simp)

/-- On the `1 × 1` grid, `permutationExtremal p 1 ≤ 1`. -/
private theorem permutationExtremal_one_le {k : ℕ} (p : Equiv.Perm (Fin k)) :
    permutationExtremal p 1 ≤ 1 :=
  permutationExtremal_le fun S _ => (Finset.card_le_univ S).trans_eq (by simp)

/-- For `k ≤ 1`, `permutationExtremal p n = 0` for every dimension `n`. At `k = 0`, no subset of
`Fin n × Fin n` (not even `∅`) avoids `p`, so `permutationExtremal p n = 0` via Lean's
empty-supremum convention `Finset.sup ∅ Finset.card = 0`, whereas for `k = 1`, `∅` avoids `p` and
the maximum is attained at `0`. -/
theorem permutationExtremal_eq_zero_of_le_one {k : ℕ} (hk : k ≤ 1)
    (p : Equiv.Perm (Fin k)) (n : ℕ) : permutationExtremal p n = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact Nat.eq_zero_of_le_zero <| permutationExtremal_le fun S hS =>
      (hS (containsPermutation_zero p S)).elim
  · exact Nat.eq_zero_of_le_zero <| permutationExtremal_le fun S hS => by
      simp [eq_empty_of_avoidsPermutation_one hS]

/-- `permutationExtremal p` is monotone in the grid dimension. -/
theorem permutationExtremal_monotone {k : ℕ} (p : Equiv.Perm (Fin k)) :
    Monotone (permutationExtremal p) := by
  intro n m hnm
  apply permutationExtremal_le
  intro S hS
  let f : Fin n → Fin m := Fin.castLE hnm
  have hf : StrictMono f := fun _ _ hij => hij
  have hinj : Function.Injective fun q : Fin n × Fin n => (f q.1, f q.2) := fun _ _ hab =>
    Prod.ext (hf.injective (congrArg Prod.fst hab)) (hf.injective (congrArg Prod.snd hab))
  have hcard := card_le_permutationExtremal (avoidsPermutation_image_monotone hf.monotone
    hf.monotone hS)
  rwa [Finset.card_image_of_injective S hinj] at hcard

/-- Block side length `(k - 1)^2 + 1` used in the Marcus–Tardos block contraction. -/
@[expose] def permutationBlockSize (k : ℕ) : ℕ := (k - 1) ^ 2 + 1

/-- Additive coefficient from wide and tall blocks of side `permutationBlockSize k`. -/
@[expose] def permutationBlockAdditive (k : ℕ) : ℕ :=
  2 * (permutationBlockSize k) ^ 2 * (k - 1) * Nat.choose (permutationBlockSize k) k

/-- Explicit universal linear coefficient for avoiding any permutation of size `k`. -/
@[expose] def permutationLinearConstant (k : ℕ) : ℕ :=
  (permutationBlockAdditive k + 1) * permutationBlockSize k

/-- Block-contraction recurrence for `permutationExtremal p` at dimension
`permutationBlockSize k * N`. -/
theorem permutationExtremal_block_recurrence {k : ℕ} (p : Equiv.Perm (Fin k)) (N : ℕ) :
    permutationExtremal p (permutationBlockSize k * N) ≤
      (k - 1) ^ 2 * permutationExtremal p N + permutationBlockAdditive k * N := by
  rw [Nat.mul_comm (permutationBlockSize k) N]
  apply permutationExtremal_le
  intro S hS
  have hcontract : AvoidsPermutation p (matrixBlockContract S) :=
    avoidsPermutation_image_monotone matrixBlock_divNat_monotone matrixBlock_divNat_monotone hS
  exact (card_le_block_recurrence_of_avoidsPermutation p S hS).trans <|
    Nat.add_le_add_right
      (Nat.mul_le_mul_left ((k - 1) ^ 2) (card_le_permutationExtremal hcontract)) _

/-- **Marcus–Tardos theorem** ([MarcusTardos2004]): for every `k : ℕ` and every permutation
`p : Equiv.Perm (Fin k)`, the maximum size of a `p`-avoiding subset of `Fin n × Fin n` is at
most `permutationLinearConstant k * n`. Note that the proved constant is
`permutationLinearConstant k = (2 * s ^ 2 * (k - 1) * Nat.choose s k + 1) * s` with
`s = (k - 1) ^ 2 + 1`, rather than Marcus–Tardos's `2 k^4 C(k^2, k)`. -/
theorem permutationExtremal_le_linear {k : ℕ} (p : Equiv.Perm (Fin k)) (n : ℕ) :
    permutationExtremal p n ≤ permutationLinearConstant k * n := by
  by_cases hk : k ≤ 1
  · rw [permutationExtremal_eq_zero_of_le_one hk p n]
    exact Nat.zero_le _
  · have hsub : 1 ≤ k - 1 := by omega
    have hsq : 1 ≤ (k - 1) ^ 2 := by simpa [pow_two] using Nat.mul_le_mul hsub hsub
    have hs : 1 < permutationBlockSize k := by unfold permutationBlockSize; omega
    have hbase : permutationExtremal p 1 ≤ permutationBlockAdditive k + 1 :=
      (permutationExtremal_one_le p).trans (by omega)
    have hcoef : (k - 1) ^ 2 * (permutationBlockAdditive k + 1) + permutationBlockAdditive k ≤
        permutationBlockSize k * (permutationBlockAdditive k + 1) := by
      calc
        _ ≤ (k - 1) ^ 2 * (permutationBlockAdditive k + 1) + (permutationBlockAdditive k + 1) :=
          Nat.add_le_add_left (by omega) _
        _ = permutationBlockSize k * (permutationBlockAdditive k + 1) := by
          unfold permutationBlockSize; ring
    exact block_recurrence_linear_bound hs (permutationExtremal_monotone p)
      (permutationExtremal_zero p) hbase (permutationExtremal_block_recurrence p) hcoef n

/-- Every `p`-avoiding subset of `Fin n × Fin n` has at most `permutationLinearConstant k * n`
points. -/
theorem card_le_permutationLinearConstant_mul_dimension {k n : ℕ}
    {p : Equiv.Perm (Fin k)} {S : Finset (Fin n × Fin n)} (havoid : AvoidsPermutation p S) :
    S.card ≤ permutationLinearConstant k * n :=
  (card_le_permutationExtremal havoid).trans (permutationExtremal_le_linear p n)

/-- Every `p`-avoiding finite point set using at most `m` distinct columns and at most `m` distinct
rows has at most `permutationLinearConstant k * m` points. -/
theorem card_le_permutationLinearConstant_mul_of_card_le {α β : Type*}
    [LinearOrder α] [LinearOrder β] [DecidableEq α] [DecidableEq β]
    {k : ℕ} {p : Equiv.Perm (Fin k)} {S : Finset (α × β)} (m : ℕ)
    (hc : (S.image Prod.fst).card ≤ m) (hr : (S.image Prod.snd).card ≤ m)
    (havoid : AvoidsPermutation p S) :
    S.card ≤ permutationLinearConstant k * m := by
  obtain ⟨T, hcard, hiff⟩ := exists_fin_compression S m hc hr
  rw [← hcard]
  exact card_le_permutationLinearConstant_mul_dimension (fun h => havoid ((hiff k p).mp h))

end Cslib.PermutationPattern
