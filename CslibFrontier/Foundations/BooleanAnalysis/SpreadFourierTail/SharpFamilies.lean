/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.SpreadFourierTail
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Spread Families, Matching Floors, and `PR-1` / `PR-2` Certified Witnesses

Constructs explicit `SpreadFamily` instances witnessing tightness of the bounds in
`CslibFrontier.Foundations.BooleanAnalysis.SpreadFourierTail` and certifying the concrete
numerical separations across `q = 1/2`, `q ≪ 1/2`, and `q > 1/2`:

1. **Complete bipartite family `K_{r,r}` (`bipartiteFamily`):**
   An `r`-support-spread `2`-uniform family on `Fin r ⊕ Fin r` (`r^2` clauses of weight `1 / r^2`)
   matching BOTH `levelOneWeight_le_div_r` (`W_1 = 2 / r`) and the `m = 1` tail variance bound
   `directBBSum 2 2 1 r = 1 / r^2` with zero slack (`bipartiteFamily_levelOneWeight`,
   `bipartiteFamily_tail_sq_expect`).
2. **Disjoint-petal matching family (`disjointPetalFamily`):**
   `M` disjoint `w`-uniform clauses on `Fin M × Fin w` achieving exact Fourier-weight ratio
   `W_{≥ 2} / W_1 = (2^w - 1 - w) / w` (`disjointPetalFamily_tail_to_linear_ratio`). At `w = 2`,
   exact fiber counting (`disjointMatching_disagree_expect`) proves the exact disagreement
   probability between `1[normalizedEval ≥ 1]` and `1[fourierLow ≥ 1]` equals
   `matchingDisagreeCountN M / 4 ^ M`, certifying `11 / 64` (`M = 4`), `3001 / 16384` (`M = 8`),
   `3141419 / 16777216` (`M = 12`), and `203307177 / 1073741824` (`M = 16`).
3. **`PR-1` direct 2-line Bonami–Beckner vs. peeling & sub-`C_0` thresholds
   (`directBBSum_k66_and_sub_c0_witnesses`):**
   `m = 1` (`1 / 36`) and `m = 2` (`peelOp = 505 / 46656 < 1 / 16 = directBBSum^2`), plus strict
   `< 2^{-k}` thresholds at `C = (5, 16 / 5, 12 / 5, 2)` for `w = 4, m = 2`.
4. **`PR-2` biased `L² → L^{2m}` non-deflation & monotone `q = 9/10` sharpness:**
   Proves `f_spread = (1 / r) ∑ ξ_i^{(q)}` and `f_dict = (1 / √r) ξ_1^{(q)}` share identical
   `L²` norm `u_q / r` under `productBerPMF` while `𝔼[f_dict^{2m}]` strictly exceeds
   `peelOp 1 1 (u_q / r) (u_q / r) (2m) 0 0` by `> 4x` (`q = 1/10, r = 100, m = 4`) and `> 19x`
   (`q = 1/20, r = 200, m = 3`) (`biased_l2_separation_witnesses`), and certifies the `q = 9/10`
   monotone dictator refutation `73 / 729 > 28 / 729` vs. `≤ 4 / 27`
   (`monotone_dictator_q_nine_tenths`).

## Main definitions

* `Cslib.BitString.bipartiteFamily`: complete bipartite `2`-uniform `r`-spread family `K_{r,r}`.
* `Cslib.BitString.disjointPetalFamily`: `M` disjoint `w`-uniform petals on `Fin M × Fin w`.
* `Cslib.BitString.matchingDisagreeCountN`: exact `ℕ`-computable `w = 2` matching disagreement
  numerator over `4 ^ M` inputs.

## Main results

* `Cslib.BitString.bipartiteFamily_levelOneWeight`,
  `Cslib.BitString.bipartiteFamily_tail_sq_expect`: zero-slack `K_{r,r}` sharpness (`W_1 = 2 / r`,
  `m = 1` tail variance `1 / r^2`).
* `Cslib.BitString.disjointPetalFamily_tail_to_linear_ratio`,
  `Cslib.BitString.disjointMatching_disagree_expect`,
  `Cslib.BitString.disjointMatching_exact_floors`: exact `(2^w - 1 - w) / w` ratio and exact
  matching disagreement floors (`203307177 / 1073741824` at `M = 16`).
* `Cslib.BitString.directBBSum_k66_and_sub_c0_witnesses`,
  `Cslib.BitString.monotone_dictator_q_nine_tenths`,
  `Cslib.BitString.biased_l2_separation_witnesses`: certified `PR-1` and `PR-2` witnesses.

## References

* [A. Bonami, *Étude des coefficients de Fourier des fonctions de `L^p(G)`*][Bonami1970]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

noncomputable section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-! ### 1. Complete bipartite `2`-uniform `r`-spread family `K_{r,r}` -/

/-- Incidence-count bound for subsets of `Fin r ⊕ Fin r` inside bipartite edges `{inl a, inr b}`. -/
theorem card_bipartite_filter_le (r : ℕ) (T : Finset (Fin r ⊕ Fin r)) :
    (#(univ.filter fun p : Fin r × Fin r => T ⊆ ({Sum.inl p.1, Sum.inr p.2} : Finset _)) : ℝ) ≤
      (r : ℝ) ^ (2 - #T) * (if #T ≤ 2 then 1 else 0) := by
  set F := univ.filter fun p : Fin r × Fin r => T ⊆ ({Sum.inl p.1, Sum.inr p.2} : Finset _)
  by_cases h0 : #T = 0
  · have hTe : T = ∅ := card_eq_zero.1 h0
    rw [h0, ite_eq_left (by omega), mul_one]
    have hF : F = univ := by ext p; simp only [F, mem_filter, mem_univ, true_and, hTe, empty_subset]
    rw [hF, card_univ, Fintype.card_prod, Fintype.card_fin]; push_cast; ring_nf; exact le_rfl
  · by_cases h1 : #T = 1
    · obtain ⟨v, rfl⟩ := card_eq_one.1 h1
      rw [card_singleton, ite_eq_left (by omega), mul_one, pow_one]
      have hcard : #F ≤ r := by
        cases v with
        | inl a =>
          have hsub : F ⊆ univ.image (fun b : Fin r => (a, b)) := fun p hp => by
            have hmem : Sum.inl a ∈ ({Sum.inl p.1, Sum.inr p.2} : Finset (Fin r ⊕ Fin r)) :=
              singleton_subset_iff.1 (mem_filter.1 hp).2
            simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
            exact mem_image.2 ⟨p.2, mem_univ _, Prod.ext hmem rfl⟩
          exact (card_le_card hsub).trans (card_image_le.trans (by simp only [card_univ,
            Fintype.card_fin, le_rfl]))
        | inr b =>
          have hsub : F ⊆ univ.image (fun a : Fin r => (a, b)) := fun p hp => by
            have hmem : Sum.inr b ∈ ({Sum.inl p.1, Sum.inr p.2} : Finset (Fin r ⊕ Fin r)) :=
              singleton_subset_iff.1 (mem_filter.1 hp).2
            simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or] at hmem
            exact mem_image.2 ⟨p.1, mem_univ _, Prod.ext rfl hmem⟩
          exact (card_le_card hsub).trans (card_image_le.trans (by simp only [card_univ,
            Fintype.card_fin, le_rfl]))
      exact_mod_cast hcard
    · by_cases h2 : #T = 2
      · rw [h2, ite_eq_left (by omega), mul_one, Nat.sub_self, pow_zero]
        have hcard : #F ≤ 1 := card_le_one.2 fun p1 hp1 p2 hp2 => by
          have hs1 : T = {Sum.inl p1.1, Sum.inr p1.2} := eq_of_subset_of_card_le
            (mem_filter.1 hp1).2 (by rw [card_pair Sum.inl_ne_inr, h2])
          have hs2 : T = {Sum.inl p2.1, Sum.inr p2.2} := eq_of_subset_of_card_le
            (mem_filter.1 hp2).2 (by rw [card_pair Sum.inl_ne_inr, h2])
          have h12 : ({Sum.inl p1.1, Sum.inr p1.2} : Finset (Fin r ⊕ Fin r)) =
              {Sum.inl p2.1, Sum.inr p2.2} := hs1.symm.trans hs2
          have ha : Sum.inl p1.1 ∈ ({Sum.inl p2.1, Sum.inr p2.2} : Finset (Fin r ⊕ Fin r)) :=
            h12 ▸ mem_insert_self _ _
          have hb : Sum.inr p1.2 ∈ ({Sum.inl p2.1, Sum.inr p2.2} : Finset (Fin r ⊕ Fin r)) :=
            h12 ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
            or_false, false_or] at ha hb
          exact Prod.ext ha hb
        exact_mod_cast hcard
      · have hgt : 2 < #T := by omega
        rw [ite_eq_right (by omega), mul_zero]
        have hempty : F = ∅ := filter_eq_empty_iff.2 fun p _ hsub => by
          have := (card_le_card hsub).trans (card_le_two (a := Sum.inl p.1) (b := Sum.inr p.2))
          omega
        rw [hempty, card_empty, Nat.cast_zero]

/-- Complete bipartite `2`-uniform `r`-spread family `K_{r,r}` on `Fin r ⊕ Fin r`. -/
@[expose] def bipartiteFamily (r : ℕ) (hr : 1 ≤ r) :
    SpreadFamily (Fin r ⊕ Fin r) (r * r) 2 r where
  clauses := fun idx =>
    let p := finProdFinEquiv.symm idx
    { pos := {Sum.inl p.1, Sum.inr p.2}
      neg := ∅
      disjoint := disjoint_empty_right _
      coeff := 1 / ((r : ℝ) * r) }
  width_le := fun idx => by
    simp only [SignedConjunction.supp, union_empty]
    exact card_le_two
  r_pos := by exact_mod_cast (show 0 < r by omega)
  spread := fun T => by
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hsum : ∑ i ∈ univ.filter (fun i : Fin (r * r) =>
        T ⊆ ({Sum.inl (finProdFinEquiv.symm i).1, Sum.inr (finProdFinEquiv.symm i).2} : Finset _)),
        |(1 : ℝ) / ((r : ℝ) * r)| =
        (#(univ.filter fun p : Fin r × Fin r => T ⊆ ({Sum.inl p.1, Sum.inr p.2} : Finset _)) : ℝ) *
          (1 / ((r : ℝ) * r)) := by
      rw [sum_const, nsmul_eq_mul, abs_of_pos (by positivity)]
      congr 1
      have hcard : #(univ.filter (fun i : Fin (r * r) =>
          T ⊆ ({Sum.inl (finProdFinEquiv.symm i).1,
            Sum.inr (finProdFinEquiv.symm i).2} : Finset _))) =
          #(univ.filter fun p : Fin r × Fin r => T ⊆ ({Sum.inl p.1, Sum.inr p.2} : Finset _)) := by
        refine card_nbij (fun i => finProdFinEquiv.symm i) ?_ ?_ ?_
        · intro i hi; simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢; exact hi
        · intro i1 _ i2 _ heq; exact finProdFinEquiv.symm.injective heq
        · intro p hp
          refine ⟨finProdFinEquiv p, ?_, finProdFinEquiv.symm_apply_apply p⟩
          simp only [mem_coe, mem_filter, mem_univ, true_and,
            finProdFinEquiv.symm_apply_apply] at hp ⊢
          exact hp
      exact_mod_cast hcard
    simp only [SignedConjunction.supp, union_empty]
    rw [hsum]
    have hle := mul_le_mul_of_nonneg_right (card_bipartite_filter_le r T)
      (show 0 ≤ (1 : ℝ) / ((r : ℝ) * r) by positivity)
    refine hle.trans ?_
    by_cases hT : #T ≤ 2
    · rw [ite_eq_left hT, mul_one]
      have hpow : (r : ℝ) ^ (2 - #T) * (r : ℝ) ^ #T = (r : ℝ) * (r : ℝ) := by
        rw [← pow_add, Nat.sub_add_cancel hT, sq]
      rw [inv_pow]
      field_simp [hr_pos.ne']
      rw [hpow, sq]
    · rw [ite_eq_right hT, mul_zero, zero_mul]
      positivity

/-- Exact Fourier coefficient of `bipartiteFamily r hr` on any subset `S` with `#S ≥ k`. -/
private theorem fourierCoeff_bipartiteFamily {r k : ℕ} (hr : 1 ≤ r) (S : Finset (Fin r ⊕ Fin r)) :
    fourierCoeff (fourierTail (bipartiteFamily r hr) (1 / 2) k) S =
      if k ≤ #S then
        (#(univ.filter fun p : Fin r × Fin r =>
          S ⊆ ({Sum.inl p.1, Sum.inr p.2} : Finset _)) : ℝ) *
          (1 / ((r : ℝ) * r)) * (-1 : ℝ) ^ #S
      else 0 := by
  rw [fourierCoeff_fourierTail_half]
  split_ifs
  · simp only [bipartiteFamily, SignedConjunction.supp, union_empty, inter_empty, card_empty,
      pow_zero, mul_one, sum_const, nsmul_eq_mul]
    have hcard : #(univ.filter (fun i : Fin (r * r) =>
        S ⊆ ({Sum.inl (finProdFinEquiv.symm i).1,
          Sum.inr (finProdFinEquiv.symm i).2} : Finset _))) =
        #(univ.filter fun p : Fin r × Fin r => S ⊆ ({Sum.inl p.1, Sum.inr p.2} : Finset _)) := by
      refine card_nbij (fun i => finProdFinEquiv.symm i) ?_ ?_ ?_
      · intro i hi; simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢; exact hi
      · intro i1 _ i2 _ heq; exact finProdFinEquiv.symm.injective heq
      · intro p hp
        refine ⟨finProdFinEquiv p, ?_, finProdFinEquiv.symm_apply_apply p⟩
        simp only [mem_coe, mem_filter, mem_univ, true_and,
          finProdFinEquiv.symm_apply_apply] at hp ⊢
        exact hp
    rw [hcard]; ring
  · rfl

/-- Zero-slack `K_{r,r}` level-1 weight: `levelOneWeight (bipartiteFamily r hr) = 2 / r`. -/
theorem bipartiteFamily_levelOneWeight {r : ℕ} (hr : 1 ≤ r) :
    levelOneWeight (bipartiteFamily r hr) = 2 / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  unfold levelOneWeight
  have hterm : ∀ v : Fin r ⊕ Fin r,
      fourierCoeff (fourierTail (bipartiteFamily r hr) (1 / 2) 1) {v} ^ 2 = (1 / (r : ℝ)) ^ 2 := by
    intro v
    rw [fourierCoeff_bipartiteFamily hr {v}, ite_eq_left (by simp only [card_singleton, le_rfl])]
    have hcard : #(univ.filter fun p : Fin r × Fin r =>
        ({v} : Finset _) ⊆ {Sum.inl p.1, Sum.inr p.2}) = r := by
      cases v with
      | inl a =>
        refine (card_nbij (fun p : Fin r × Fin r => p.2) ?_ ?_ ?_).trans (by
          rw [card_univ, Fintype.card_fin])
        · intro _ _; exact mem_coe.2 (mem_univ _)
        · intro p1 hp1 p2 hp2 heq
          have h1 := singleton_subset_iff.1 (mem_filter.1 (mem_coe.1 hp1)).2
          have h2 := singleton_subset_iff.1 (mem_filter.1 (mem_coe.1 hp2)).2
          simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at h1 h2
          exact Prod.ext (h1.symm.trans h2) heq
        · intro b _
          exact ⟨(a, b), mem_coe.2 (mem_filter.2 ⟨mem_univ _,
            singleton_subset_iff.2 (mem_insert_self _ _)⟩), rfl⟩
      | inr b =>
        refine (card_nbij (fun p : Fin r × Fin r => p.1) ?_ ?_ ?_).trans (by
          rw [card_univ, Fintype.card_fin])
        · intro _ _; exact mem_coe.2 (mem_univ _)
        · intro p1 hp1 p2 hp2 heq
          have h1 := singleton_subset_iff.1 (mem_filter.1 (mem_coe.1 hp1)).2
          have h2 := singleton_subset_iff.1 (mem_filter.1 (mem_coe.1 hp2)).2
          simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or] at h1 h2
          exact Prod.ext heq (h1.symm.trans h2)
        · intro a _
          exact ⟨(a, b), mem_coe.2 (mem_filter.2 ⟨mem_univ _,
            singleton_subset_iff.2 (mem_insert_of_mem (mem_singleton_self _))⟩), rfl⟩
    rw [hcard, card_singleton]
    field_simp [hr_pos.ne']
  simp_rw [hterm]
  rw [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hr_pos.ne']; norm_num

/-- Zero-slack `K_{r,r}` `m = 1` tail variance:
`𝔼 x, fourierTail (bipartiteFamily r hr) (1 / 2) 2 x ^ 2 = 1 / r^2 = directBBSum 2 2 1 r`. -/
theorem bipartiteFamily_tail_sq_expect {r : ℕ} (hr : 1 ≤ r) :
    𝔼 x, fourierTail (bipartiteFamily r hr) (1 / 2) 2 x ^ 2 = 1 / (r : ℝ) ^ 2 := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [expect_sq_eq_sum_fourierCoeff_sq]
  let edges : Finset (Finset (Fin r ⊕ Fin r)) :=
    univ.image fun p : Fin r × Fin r => ({Sum.inl p.1, Sum.inr p.2} : Finset (Fin r ⊕ Fin r))
  have hzero : ∀ S ∉ edges,
      fourierCoeff (fourierTail (bipartiteFamily r hr) (1 / 2) 2) S ^ 2 = 0 := by
    intro S hS
    rw [fourierCoeff_bipartiteFamily hr S]
    split_ifs with h2
    · have hempty : (univ.filter fun p : Fin r × Fin r =>
          S ⊆ ({Sum.inl p.1, Sum.inr p.2} : Finset _)) = ∅ :=
        filter_eq_empty_iff.2 fun p _ hsub => by
        have heq : S = {Sum.inl p.1, Sum.inr p.2} :=
          eq_of_subset_of_card_le hsub ((card_le_two).trans h2)
        exact hS (mem_image.2 ⟨p, mem_univ _, heq.symm⟩)
      rw [hempty, card_empty]; ring
    · ring
  rw [← sum_subset (subset_univ edges) (fun S _ hS => hzero S hS)]
  have hval : ∀ S ∈ edges,
      fourierCoeff (fourierTail (bipartiteFamily r hr) (1 / 2) 2) S ^ 2 =
        (1 / ((r : ℝ) * r)) ^ 2 := fun S hS => by
    rcases mem_image.1 hS with ⟨p0, _, rfl⟩
    rw [fourierCoeff_bipartiteFamily hr _, card_pair Sum.inl_ne_inr, ite_eq_left le_rfl]
    have hfilt : (univ.filter fun p : Fin r × Fin r =>
        ({Sum.inl p0.1, Sum.inr p0.2} : Finset (Fin r ⊕ Fin r)) ⊆
          ({Sum.inl p.1, Sum.inr p.2} : Finset (Fin r ⊕ Fin r))) = {p0} := by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hsub
        have ha : Sum.inl p0.1 ∈ ({Sum.inl p.1, Sum.inr p.2} : Finset (Fin r ⊕ Fin r)) :=
          hsub (mem_insert_self _ _)
        have hb : Sum.inr p0.2 ∈ ({Sum.inl p.1, Sum.inr p.2} : Finset (Fin r ⊕ Fin r)) :=
          hsub (mem_insert_of_mem (mem_singleton_self _))
        simp only [mem_insert, mem_singleton, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          or_false, false_or] at ha hb
        exact Prod.ext ha.symm hb.symm
      · rintro rfl; exact Subset.rfl
    rw [hfilt, card_singleton]; ring
  rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
  have hinj : Function.Injective (fun p : Fin r × Fin r =>
      ({Sum.inl p.1, Sum.inr p.2} : Finset (Fin r ⊕ Fin r))) := fun p1 p2 heq => by
    dsimp only at heq
    have ha : Sum.inl p1.1 ∈ ({Sum.inl p2.1, Sum.inr p2.2} : Finset (Fin r ⊕ Fin r)) :=
      heq ▸ mem_insert_self _ _
    have hb : Sum.inr p1.2 ∈ ({Sum.inl p2.1, Sum.inr p2.2} : Finset (Fin r ⊕ Fin r)) :=
      heq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      or_false, false_or] at ha hb
    exact Prod.ext ha hb
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fin]
  push_cast; field_simp [hr_pos.ne']

/-! ### 2. Disjoint-petal matching family and exact `M = 16` floor `203307177 / 1073741824` -/

/-- Support petal `{(i, j) | j : Fin w}` of clause `i` in `disjointPetalFamily`. -/
@[expose] def petalSet {M w : ℕ} (i : Fin M) : Finset (Fin M × Fin w) :=
  univ.image fun j : Fin w => (i, j)

private theorem card_petalSet {M w : ℕ} (i : Fin M) : #(petalSet (w := w) i) = w := by
  rw [petalSet, card_image_of_injective _ fun j1 j2 h => (Prod.mk.inj h).2, card_univ,
    Fintype.card_fin]

private theorem subset_petalSet_unique {M w : ℕ} {S : Finset (Fin M × Fin w)} {i1 i2 : Fin M}
    (hS : S.Nonempty) (h1 : S ⊆ petalSet i1) (h2 : S ⊆ petalSet i2) : i1 = i2 := by
  rcases hS with ⟨p, hp⟩
  rcases mem_image.1 (h1 hp) with ⟨_, _, heq1⟩
  rcases mem_image.1 (h2 hp) with ⟨_, _, heq2⟩
  exact (Prod.mk.inj (heq1.trans heq2.symm)).1

/-- Disjoint-petal `w`-uniform matching family of `M` clauses on `Fin M × Fin w` with spread `r`
satisfying `1 ≤ r` and `r ^ w ≤ M`. -/
@[expose] def disjointPetalFamily (M w : ℕ) {r : ℝ} (hM : 1 ≤ M) (hr1 : 1 ≤ r)
    (hrw : r ^ w ≤ (M : ℝ)) : SpreadFamily (Fin M × Fin w) M w r where
  clauses := fun i =>
    { pos := petalSet i
      neg := ∅
      disjoint := disjoint_empty_right _
      coeff := 1 / (M : ℝ) }
  width_le := fun i => by simp only [SignedConjunction.supp, union_empty, card_petalSet, le_rfl]
  r_pos := by linarith
  spread := fun T => by
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    simp only [SignedConjunction.supp, union_empty, abs_of_pos (show (0 : ℝ) < 1 / M by positivity),
      sum_const, nsmul_eq_mul]
    by_cases hT : T = ∅
    · rw [hT, card_empty, pow_zero]
      have hf : (univ.filter fun i : Fin M => (∅ : Finset (Fin M × Fin w)) ⊆ petalSet i) = univ :=
        by ext i; simp only [mem_filter, mem_univ, empty_subset, and_self]
      rw [hf, card_univ, Fintype.card_fin]; field_simp [hM_pos.ne']; exact le_rfl
    · have hne : T.Nonempty := ne_empty_iff_nonempty.1 hT
      by_cases hTw : #T ≤ w
      · have hcard : #(univ.filter fun i : Fin M => T ⊆ petalSet i) ≤ 1 :=
          card_le_one.2 fun i1 hi1 i2 hi2 =>
            subset_petalSet_unique hne (mem_filter.1 hi1).2 (mem_filter.1 hi2).2
        have h1 : (#(univ.filter fun i : Fin M => T ⊆ petalSet i) : ℝ) * (1 / M) ≤ 1 / M := by
          have hc : (#(univ.filter fun i : Fin M => T ⊆ petalSet i) : ℝ) ≤ 1 := by
            exact_mod_cast hcard
          nlinarith [show (0 : ℝ) < 1 / M by positivity]
        refine h1.trans ?_
        have hpow : r ^ #T ≤ (M : ℝ) := (pow_le_pow_right₀ hr1 hTw).trans hrw
        rw [inv_pow, one_div]
        exact inv_anti₀ (pow_pos (by linarith) #T) hpow
      · have hempty : (univ.filter fun i : Fin M => T ⊆ petalSet i) = ∅ :=
          filter_eq_empty_iff.2 fun i _ hsub => by
            have := (card_le_card hsub).trans_eq (card_petalSet i)
            omega
        rw [hempty, card_empty, Nat.cast_zero, zero_mul]
        exact pow_nonneg (inv_nonneg.2 (by linarith)) #T

/-- Number of subsets of size `≥ 2` in a `w`-element petal equals `2^w - 1 - w`. -/
private theorem card_petal_ge_two_cast {M w : ℕ} (i : Fin M) :
    (#((petalSet (w := w) i).powerset.filter (2 ≤ #·)) : ℝ) = (2 : ℝ) ^ w - 1 - w := by
  have htot : #((petalSet (w := w) i).powerset) = 2 ^ w := by rw [card_powerset, card_petalSet]
  have hsplit1 : #((petalSet (w := w) i).powerset.filter (2 ≤ #·)) +
      #((petalSet (w := w) i).powerset.filter (¬ 2 ≤ #·)) = 2 ^ w := by
    rw [← htot]; exact card_filter_add_card_filter_not _
  have heq : (petalSet (w := w) i).powerset.filter (¬ 2 ≤ #·) =
      {∅} ∪ (petalSet (w := w) i).powersetCard 1 := by
    ext S; simp only [mem_filter, mem_powerset, not_le, mem_union, mem_singleton, mem_powersetCard]
    constructor
    · rintro ⟨hS, hlt⟩
      rcases (show #S = 0 ∨ #S = 1 by omega) with h0 | h1
      · exact Or.inl (card_eq_zero.1 h0)
      · exact Or.inr ⟨hS, h1⟩
    · rintro (rfl | ⟨hS, h1⟩)
      · exact ⟨empty_subset _, by simp only [card_empty]; omega⟩
      · exact ⟨hS, by omega⟩
  have hlt2 : #((petalSet (w := w) i).powerset.filter (¬ 2 ≤ #·)) = 1 + w := by
    rw [heq, card_union_of_disjoint (by
      rw [disjoint_singleton_left, mem_powersetCard]; intro h
      simp only [card_empty, zero_ne_one] at h; exact h.2),
      card_singleton, card_powersetCard, card_petalSet, Nat.choose_one_right]
  have hcast : (#((petalSet (w := w) i).powerset.filter (2 ≤ #·)) : ℝ) + (1 + (w : ℝ)) =
      (2 : ℝ) ^ w := by
    have hnat : #((petalSet (w := w) i).powerset.filter (2 ≤ #·)) + (1 + w) = 2 ^ w := by omega
    exact_mod_cast hnat
  linarith

/-- Squared Fourier coefficient of `disjointPetalFamily` on a nonempty subset of a single petal. -/
private theorem fourierCoeff_disjointPetal_sq {M w k : ℕ} {r : ℝ} (hM : 1 ≤ M) (hr1 : 1 ≤ r)
    (hrw : r ^ w ≤ (M : ℝ)) (i : Fin M) (S : Finset (Fin M × Fin w)) (hSi : S ⊆ petalSet i)
    (hk : k ≤ #S) (hne : S.Nonempty) :
    fourierCoeff (fourierTail (disjointPetalFamily M w hM hr1 hrw) (1 / 2) k) S ^ 2 =
      (1 / (M : ℝ)) ^ 2 := by
  rw [fourierCoeff_fourierTail_half, ite_eq_left hk]
  have hf : univ.filter (fun j : Fin M =>
      S ⊆ ((disjointPetalFamily M w hM hr1 hrw).clauses j).supp) = {i} := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, disjointPetalFamily,
      SignedConjunction.supp, union_empty]
    exact ⟨fun h => subset_petalSet_unique hne h hSi, fun h => h ▸ hSi⟩
  rw [hf, sum_singleton]
  simp only [disjointPetalFamily, inter_empty, card_empty, pow_zero, mul_one, mul_pow]
  rw [← pow_mul, mul_comm #S 2, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Exact Fourier weight ratio `W_{≥ 2} / W_1 = (2^w - 1 - w) / w` for `disjointPetalFamily`. -/
theorem disjointPetalFamily_tail_to_linear_ratio {M w : ℕ} {r : ℝ} (hM : 1 ≤ M) (hw : 1 ≤ w)
    (hr1 : 1 ≤ r) (hrw : r ^ w ≤ (M : ℝ)) :
    let F := disjointPetalFamily M w hM hr1 hrw
    levelOneWeight F = (w : ℝ) / M ∧
    𝔼 x, fourierTail F (1 / 2) 2 x ^ 2 = ((2 : ℝ) ^ w - 1 - w) / M ∧
    (𝔼 x, fourierTail F (1 / 2) 2 x ^ 2) / levelOneWeight F = ((2 : ℝ) ^ w - 1 - w) / w := by
  intro F
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hW1 : levelOneWeight F = (w : ℝ) / M := by
    unfold levelOneWeight
    have hpt : ∀ p : Fin M × Fin w,
        fourierCoeff (fourierTail F (1 / 2) 1) {p} ^ 2 = (1 / (M : ℝ)) ^ 2 := fun ⟨i, j⟩ =>
      fourierCoeff_disjointPetal_sq hM hr1 hrw i {(i, j)}
        (singleton_subset_iff.2 (mem_image.2 ⟨j, mem_univ _, rfl⟩))
        (by simp only [card_singleton, le_rfl]) (singleton_nonempty _)
    simp_rw [hpt]
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hM_pos.ne']
  have hW2 : 𝔼 x, fourierTail F (1 / 2) 2 x ^ 2 = ((2 : ℝ) ^ w - 1 - w) / M := by
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    let dom : Finset (Finset (Fin M × Fin w)) :=
      univ.biUnion fun i : Fin M => (petalSet i).powerset.filter (2 ≤ #·)
    have hzero : ∀ S ∉ dom, fourierCoeff (fourierTail F (1 / 2) 2) S ^ 2 = 0 := fun S hS => by
      rw [fourierCoeff_fourierTail_half]
      split_ifs with h2
      · have hempty : univ.filter (fun i : Fin M => S ⊆ (F.clauses i).supp) = ∅ :=
          filter_eq_empty_iff.2 fun i _ hsub => hS (mem_biUnion.2 ⟨i, mem_univ _,
            mem_filter.2 ⟨mem_powerset.2 (by simpa only [F, disjointPetalFamily,
              SignedConjunction.supp, union_empty] using hsub), h2⟩⟩)
        rw [hempty, sum_empty, zero_pow two_ne_zero]
      · exact zero_pow two_ne_zero
    rw [← sum_subset (subset_univ dom) fun S _ hS => hzero S hS]
    have hdisj : ((univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint
        (fun i => (petalSet (w := w) i).powerset.filter (2 ≤ #·)) := fun i1 _ i2 _ hne => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S hS1 hS2
      exact hne (subset_petalSet_unique (card_pos.1 (by have := (mem_filter.1 hS1).2; omega))
        (mem_powerset.1 (mem_filter.1 hS1).1) (mem_powerset.1 (mem_filter.1 hS2).1))
    rw [sum_biUnion hdisj]
    have hpetal_sum : ∀ i : Fin M,
        ∑ S ∈ (petalSet (w := w) i).powerset.filter (2 ≤ #·),
          fourierCoeff (fourierTail F (1 / 2) 2) S ^ 2 =
        ((2 : ℝ) ^ w - 1 - w) * (1 / (M : ℝ)) ^ 2 := fun i => by
      rw [sum_congr rfl fun S hS => fourierCoeff_disjointPetal_sq hM hr1 hrw i S
        (mem_powerset.1 (mem_filter.1 hS).1) (mem_filter.1 hS).2
        (card_pos.1 (by have := (mem_filter.1 hS).2; omega)),
        sum_const, nsmul_eq_mul, card_petal_ge_two_cast i]
    simp_rw [hpetal_sum]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hM_pos.ne']
  exact ⟨hW1, hW2, by rw [hW1, hW2]; field_simp [hM_pos.ne', hw_pos.ne']⟩

/-- Exact `ℕ`-computable numerator of the `w = 2` disjoint-matching linearization disagreement
probability over `4 ^ M` uniform inputs. -/
@[expose] def matchingDisagreeCountN (M : ℕ) : ℕ :=
  sumRangeN (M + 1) fun a =>
    sumRangeN (M + 1 - a) fun b =>
      if (decide (M ≤ 4 * b) != decide (a ≤ b)) then
        M.choose a * (M - a).choose b * 2 ^ (M - a - b)
      else 0

/-- Pairs where both bits are `false` on `Fin M × Fin 2 → Bool`. -/
private def zeroPairs {M : ℕ} (x : Fin M × Fin 2 → Bool) : Finset (Fin M) :=
  univ.filter fun i => x (i, 0) = false ∧ x (i, 1) = false

/-- Pairs where both bits are `true` on `Fin M × Fin 2 → Bool`. -/
private def twoPairs {M : ℕ} (x : Fin M × Fin 2 → Bool) : Finset (Fin M) :=
  univ.filter fun i => x (i, 0) = true ∧ x (i, 1) = true

/-- All-false pairs and all-true pairs are disjoint. -/
private theorem disjoint_zeroPairs_twoPairs {M : ℕ} (x : Fin M × Fin 2 → Bool) :
    Disjoint (zeroPairs x) (twoPairs x) := Finset.disjoint_left.2 fun _ h1 h2 => by
  have h1' := (mem_filter.1 h1).2.1
  have h2' := (mem_filter.1 h2).2.1
  rw [h1'] at h2'; exact Bool.false_ne_true h2'

/-- Bit-assignment injectivity on fibers with fixed `(zeroPairs, twoPairs)`. -/
private theorem pair_fiber_inj {M : ℕ} {A B : Finset (Fin M)}
    {x1 x2 : Fin M × Fin 2 → Bool} (h1A : zeroPairs x1 = A) (h1B : twoPairs x1 = B)
    (h2A : zeroPairs x2 = A) (h2B : twoPairs x2 = B)
    (heq : ∀ i : {i : Fin M // i ∉ A ∪ B}, x1 (i.val, 0) = x2 (i.val, 0)) : x1 = x2 := by
  funext ⟨i, j⟩
  have hj : j = 0 ∨ j = 1 := by omega
  have hconst : ∀ b : Bool,
      (x1 (i, 0) = b ∧ x1 (i, 1) = b) → (x2 (i, 0) = b ∧ x2 (i, 1) = b) → x1 (i, j) = x2 (i, j) :=
    fun _ h1 h2 => by
      rcases hj with rfl | rfl
      · exact h1.1.trans h2.1.symm
      · exact h1.2.trans h2.2.symm
  by_cases hiA : i ∈ A
  · exact hconst false (by rw [← h1A] at hiA; exact (mem_filter.1 hiA).2)
      (by rw [← h2A] at hiA; exact (mem_filter.1 hiA).2)
  · by_cases hiB : i ∈ B
    · exact hconst true (by rw [← h1B] at hiB; exact (mem_filter.1 hiB).2)
        (by rw [← h2B] at hiB; exact (mem_filter.1 hiB).2)
    · have hnot : i ∉ A ∪ B := by simp only [mem_union, not_or]; exact ⟨hiA, hiB⟩
      have h0 : x1 (i, 0) = x2 (i, 0) := heq ⟨i, hnot⟩
      have hne : ∀ x : Fin M × Fin 2 → Bool, zeroPairs x = A → twoPairs x = B →
          x (i, 0) ≠ x (i, 1) := fun x hA hB h => by
        cases hb : x (i, 0)
        · exact hiA (hA ▸ mem_filter.2 ⟨mem_univ _, hb, h.symm.trans hb⟩)
        · exact hiB (hB ▸ mem_filter.2 ⟨mem_univ _, hb, h.symm.trans hb⟩)
      have hne1 := hne x1 h1A h1B
      have hne2 := hne x2 h2A h2B
      rcases hj with rfl | rfl
      · exact h0
      · cases hb1 : x1 (i, 0) <;> cases hb2 : x1 (i, 1) <;> cases hb3 : x2 (i, 1) <;> simp_all

/-- For fixed disjoint `A, B ⊆ Fin M`, exactly `2 ^ (M - #A - #B)` inputs have
`zeroPairs x = A` and `twoPairs x = B`. -/
private theorem card_inputs_with_pair_sets {M : ℕ} (A B : Finset (Fin M)) (hAB : Disjoint A B) :
    #(univ.filter fun x : Fin M × Fin 2 → Bool => zeroPairs x = A ∧ twoPairs x = B) =
      2 ^ (M - #A - #B) := by
  let R : Type := {i : Fin M // i ∉ A ∪ B}
  let toFun : (Fin M × Fin 2 → Bool) → (R → Bool) := fun x i => x (i.val, 0)
  let invFun : (R → Bool) → (Fin M × Fin 2 → Bool) := fun f p =>
    if hA : p.1 ∈ A then false
    else if hB : p.1 ∈ B then true
    else if p.2 = 0 then f ⟨p.1, by simp only [mem_union, not_or]; exact ⟨hA, hB⟩⟩
    else !f ⟨p.1, by simp only [mem_union, not_or]; exact ⟨hA, hB⟩⟩
  have hbij : #(univ.filter fun x : Fin M × Fin 2 → Bool => zeroPairs x = A ∧ twoPairs x = B) =
      #(univ : Finset (R → Bool)) := by
    refine card_nbij toFun (fun _ _ => mem_coe.2 (mem_univ _)) ?_ ?_
    · intro x1 hx1 x2 hx2 heq
      rcases (mem_filter.1 (mem_coe.1 hx1)).2 with ⟨h1A, h1B⟩
      rcases (mem_filter.1 (mem_coe.1 hx2)).2 with ⟨h2A, h2B⟩
      exact pair_fiber_inj h1A h1B h2A h2B (congrFun heq)
    · intro f _
      refine ⟨invFun f, mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩), ?_⟩
      · ext i; simp only [zeroPairs, mem_filter, mem_univ, true_and, invFun]
        by_cases hiA : i ∈ A
        · simp only [hiA, ↓reduceDIte, and_self]
        · by_cases hiB : i ∈ B
          · simp only [hiA, hiB, ↓reduceDIte, Bool.true_eq_false, and_self]
          · simp only [hiA, hiB, ↓reduceDIte, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
              Bool.not_eq_false', iff_false]
            rintro ⟨h0, h1⟩; rw [h0] at h1; exact Bool.false_ne_true h1
      · ext i; simp only [twoPairs, mem_filter, mem_univ, true_and, invFun]
        by_cases hiB : i ∈ B
        · have hiA : i ∉ A := Finset.disjoint_right.1 hAB hiB
          simp only [hiA, hiB, ↓reduceDIte, and_self]
        · by_cases hiA : i ∈ A
          · simp only [hiA, ↓reduceDIte, Bool.false_eq_true, and_self, hiB]
          · simp only [hiA, hiB, ↓reduceDIte, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
              Bool.not_eq_true', iff_false]
            rintro ⟨h0, h1⟩; rw [h0] at h1; exact Bool.false_ne_true h1.symm
      · funext ⟨i, hi⟩
        have h1 : i ∉ A := fun h => hi (mem_union_left B h)
        have h2 : i ∉ B := fun h => hi (mem_union_right A h)
        simp only [toFun, invFun, h1, h2, ↓reduceDIte, ↓reduceIte]
  rw [hbij, card_univ, Fintype.card_fun, Fintype.card_bool]
  have hR : Fintype.card R = M - #A - #B := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin,
      card_union_of_disjoint hAB]
    omega
  rw [hR]

/-- Number of inputs on `Fin M × Fin 2 → Bool` with `#(zeroPairs x) = a` and `#(twoPairs x) = b`. -/
private theorem card_inputs_with_pair_counts {M : ℕ} (a b : ℕ) :
    #(univ.filter fun x : Fin M × Fin 2 → Bool => #(zeroPairs x) = a ∧ #(twoPairs x) = b) =
      M.choose a * (M - a).choose b * 2 ^ (M - a - b) := by
  set F := univ.filter fun x : Fin M × Fin 2 → Bool => #(zeroPairs x) = a ∧ #(twoPairs x) = b
  let dom : Finset (Finset (Fin M) × Finset (Fin M)) :=
    (univ.powersetCard a).biUnion fun A => ((univ \ A).powersetCard b).image fun B => (A, B)
  have hmaps : ∀ x ∈ F, (zeroPairs x, twoPairs x) ∈ dom := fun x hx => by
    rcases (mem_filter.1 hx).2 with ⟨ha, hb⟩
    have hdisj : Disjoint (zeroPairs x) (twoPairs x) := disjoint_zeroPairs_twoPairs x
    exact mem_biUnion.2 ⟨zeroPairs x, mem_powersetCard.2 ⟨subset_univ _, ha⟩,
      mem_image.2 ⟨twoPairs x, mem_powersetCard.2 ⟨subset_sdiff.2 ⟨subset_univ _, hdisj.symm⟩, hb⟩,
        rfl⟩⟩
  rw [card_eq_sum_card_fiberwise hmaps, sum_biUnion]
  · have hA : ∀ A ∈ (univ : Finset (Fin M)).powersetCard a,
        ∑ p ∈ ((univ \ A).powersetCard b).image (fun B => (A, B)),
          #(F.filter fun x => (zeroPairs x, twoPairs x) = p) =
        (M - a).choose b * 2 ^ (M - a - b) := fun A hA => by
      rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      have hAcard : #A = a := (mem_powersetCard.1 hA).2
      have hterm : ∀ B ∈ (univ \ A).powersetCard b,
          #(F.filter fun x => (zeroPairs x, twoPairs x) = (A, B)) = 2 ^ (M - a - b) := by
        intro B hB
        have hB' := mem_powersetCard.1 hB
        have hAB : Disjoint A B := (subset_sdiff.1 hB'.1).2.symm
        have heq : F.filter (fun x => (zeroPairs x, twoPairs x) = (A, B)) =
            univ.filter (fun x => zeroPairs x = A ∧ twoPairs x = B) := by
          ext x; simp only [F, mem_filter, mem_univ, true_and, Prod.mk.injEq]
          exact ⟨fun h => h.2, fun ⟨h1, h2⟩ => ⟨⟨h1 ▸ hAcard, h2 ▸ hB'.2⟩, h1, h2⟩⟩
        rw [heq, card_inputs_with_pair_sets A B hAB, hAcard, hB'.2]
      rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_sdiff_of_subset (subset_univ A),
        card_univ, Fintype.card_fin, hAcard, smul_eq_mul]
    rw [sum_congr rfl hA, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_assoc]
  · intro A1 _ A2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases mem_image.1 hp1 with ⟨_, _, rfl⟩
    rcases mem_image.1 hp2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- Subsets of cardinality `< 2` of a two-element set `{a, b}` are `∅`, `{a}`, and `{b}`. -/
theorem pair_powerset_filter_lt_two {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).powerset.filter (#· < 2) = {∅, {a}, {b}} := by
  ext S; simp only [mem_filter, mem_powerset, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hsub, hlt⟩
    rcases (show #S = 0 ∨ #S = 1 by omega) with h0 | h1
    · exact Or.inl (card_eq_zero.1 h0)
    · obtain ⟨p, rfl⟩ := card_eq_one.1 h1
      have hp := singleton_subset_iff.1 hsub
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨empty_subset _, by simp only [card_empty]; omega⟩
    · exact ⟨singleton_subset_iff.2 (mem_insert_self _ _), by simp only [card_singleton]; omega⟩
    · exact ⟨singleton_subset_iff.2 (mem_insert_of_mem (mem_singleton_self _)),
        by simp only [card_singleton]; omega⟩

/-- Explicit 2-element petal set and its `< 2` powerset filter. -/
private theorem petalSet_two_and_lt2 {M : ℕ} (i : Fin M) :
    petalSet (w := 2) i = {(i, 0), (i, 1)} ∧
    ({(i, (0 : Fin 2)), (i, 1)} : Finset (Fin M × Fin 2)).powerset.filter (#· < 2) =
      {∅, {(i, 0)}, {(i, 1)}} := by
  refine ⟨?_, pair_powerset_filter_lt_two (i, (0 : Fin 2)) (i, 1)⟩
  ext ⟨i', j⟩; simp only [petalSet, mem_image, mem_univ, true_and, mem_insert, mem_singleton,
      Prod.mk.injEq]
  constructor
  · rintro ⟨j', rfl, rfl⟩
    rcases (show j' = 0 ∨ j' = 1 by omega) with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩

/-- Exact values of `normalizedEval` and `fourierLow` on `disjointPetalFamily M 2`. -/
private theorem disjointMatching_eval_and_low {M : ℕ} {r : ℝ} (hM : 1 ≤ M) (hr1 : 1 ≤ r)
    (hr2 : r ^ 2 ≤ (M : ℝ)) (x : Fin M × Fin 2 → Bool) :
    let F := disjointPetalFamily M 2 hM hr1 hr2
    normalizedEval F (1 / 2) x = 4 * (#(twoPairs x) : ℝ) / M ∧
    fourierLow F (1 / 2) 2 x = 1 + (2 * (#(twoPairs x) : ℝ) - 2 * (#(zeroPairs x) : ℝ)) / M := by
  intro F
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hpair_ne : ∀ i : Fin M, (i, (0 : Fin 2)) ≠ (i, 1) := fun i h =>
    (by decide : (0 : Fin 2) ≠ 1) (Prod.mk.inj h).2
  constructor
  · unfold normalizedEval
    have hpt : ∀ i : Fin M,
        (F.clauses i).coeff * (F.clauses i).normalizedEval (1 / 2) x =
          if i ∈ twoPairs x then 4 / (M : ℝ) else 0 := fun i => by
      simp only [F, disjointPetalFamily, SignedConjunction.normalizedEval,
        (petalSet_two_and_lt2 i).1, prod_empty, mul_one, prod_pair (hpair_ne i), twoPairs,
        mem_filter, mem_univ, true_and]
      cases x (i, 0) <;> cases x (i, 1) <;> simp only [↓reduceIte, Bool.false_eq_true,
        and_self, and_false, false_and] <;> ring
    simp_rw [hpt]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]; ring
  · unfold fourierLow
    have hpt : ∀ i : Fin M,
        (F.clauses i).coeff * ∑ S ∈ (F.clauses i).supp.powerset.filter (#· < 2),
          (-((1 / 2 : ℝ) / (1 - 1 / 2))) ^ #(S ∩ (F.clauses i).neg) *
            ∏ v ∈ S, biasedXi (1 / 2) (x v) =
          (1 + (if i ∈ twoPairs x then (2 : ℝ) else 0) -
            (if i ∈ zeroPairs x then (2 : ℝ) else 0)) / M := fun i => by
      simp only [F, disjointPetalFamily, SignedConjunction.supp, union_empty,
        (petalSet_two_and_lt2 i).1, (petalSet_two_and_lt2 i).2, inter_empty, card_empty,
        pow_zero, one_mul]
      rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact
          ⟨(singleton_nonempty _).ne_empty.symm, (singleton_nonempty _).ne_empty.symm⟩),
        sum_pair (fun h => hpair_ne i (singleton_injective h))]
      simp only [prod_empty, prod_singleton, twoPairs, zeroPairs, mem_filter, mem_univ, true_and]
      cases x (i, 0) <;> cases x (i, 1) <;> simp only [↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, and_self, and_false, false_and, biasedXi] <;> ring
    simp_rw [hpt]
    rw [← sum_div, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← sum_filter, ← sum_filter, filter_mem_eq_inter, filter_mem_eq_inter,
      univ_inter, univ_inter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    field_simp [hM_pos.ne']; ring

/-- Pointwise disagreement indicator for `disjointPetalFamily M 2`. -/
private theorem disjointMatching_disagree_pt {M : ℕ} {r : ℝ} (hM : 1 ≤ M) (hr1 : 1 ≤ r)
    (hr2 : r ^ 2 ≤ (M : ℝ)) (x : Fin M × Fin 2 → Bool) :
    let F := disjointPetalFamily M 2 hM hr1 hr2
    |(if (1 : ℝ) ≤ normalizedEval F (1 / 2) x then (1 : ℝ) else 0) -
      (if (1 : ℝ) ≤ fourierLow F (1 / 2) 2 x then 1 else 0)| =
      if decide (M ≤ 4 * #(twoPairs x)) != decide (#(zeroPairs x) ≤ #(twoPairs x))
      then 1 else 0 := by
  intro F
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rcases disjointMatching_eval_and_low hM hr1 hr2 x with ⟨he, hl⟩
  have h1 : (1 : ℝ) ≤ normalizedEval F (1 / 2) x ↔ M ≤ 4 * #(twoPairs x) := by
    rw [he, le_div_iff₀ hM_pos, one_mul]; exact_mod_cast Iff.rfl
  have h2 : (1 : ℝ) ≤ fourierLow F (1 / 2) 2 x ↔ #(zeroPairs x) ≤ #(twoPairs x) := by
    rw [hl]
    have hdiv : (0 : ℝ) ≤ (2 * (#(twoPairs x) : ℝ) - 2 * (#(zeroPairs x) : ℝ)) / M ↔
        (#(zeroPairs x) : ℝ) ≤ (#(twoPairs x) : ℝ) := by
      rw [div_nonneg_iff]; constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith
      · intro h; exact Or.inl ⟨by linarith, hM_pos.le⟩
    constructor
    · intro h; exact_mod_cast hdiv.1 (by linarith)
    · intro h; have hc : (#(zeroPairs x) : ℝ) ≤ (#(twoPairs x) : ℝ) := by exact_mod_cast h
      linarith [hdiv.2 hc]
  by_cases hc1 : M ≤ 4 * #(twoPairs x) <;> by_cases hc2 : #(zeroPairs x) ≤ #(twoPairs x)
  · rw [ite_eq_left (h1.2 hc1), ite_eq_left (h2.2 hc2)]; simp [hc1, hc2]
  · rw [ite_eq_left (h1.2 hc1), ite_eq_right (mt h2.1 hc2)]; simp [hc1, hc2]
  · rw [ite_eq_right (mt h1.1 hc1), ite_eq_left (h2.2 hc2)]; simp [hc1, hc2]
  · rw [ite_eq_right (mt h1.1 hc1), ite_eq_right (mt h2.1 hc2)]; simp [hc1, hc2]

/-- Exact `w = 2` disjoint-matching disagreement probability between `1[normalizedEval ≥ 1]`
and `1[fourierLow ≥ 1]`: `𝔼 x, |g x - f x| = matchingDisagreeCountN M / 4 ^ M`. -/
theorem disjointMatching_disagree_expect {M : ℕ} {r : ℝ} (hM : 1 ≤ M) (hr1 : 1 ≤ r)
    (hr2 : r ^ 2 ≤ (M : ℝ)) :
    let F := disjointPetalFamily M 2 hM hr1 hr2
    𝔼 x, |(if (1 : ℝ) ≤ normalizedEval F (1 / 2) x then (1 : ℝ) else 0) -
          (if (1 : ℝ) ≤ fourierLow F (1 / 2) 2 x then 1 else 0)| =
      (matchingDisagreeCountN M : ℝ) / 4 ^ M := by
  intro F
  simp_rw [show ∀ x, |(if (1 : ℝ) ≤ normalizedEval F (1 / 2) x then (1 : ℝ) else 0) -
      (if (1 : ℝ) ≤ fourierLow F (1 / 2) 2 x then 1 else 0)| =
      if decide (M ≤ 4 * #(twoPairs x)) != decide (#(zeroPairs x) ≤ #(twoPairs x))
      then 1 else 0 from disjointMatching_disagree_pt hM hr1 hr2]
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_bool]
  have hpow4 : ((2 ^ (M * 2) : ℕ) : ℝ) = (4 : ℝ) ^ M := by
    push_cast; rw [mul_comm, pow_mul]; norm_num
  rw [hpow4]
  congr 1
  let box : Finset (ℕ × ℕ) :=
    (range (M + 1)).biUnion fun a => (range (M + 1 - a)).image fun b => (a, b)
  have hmaps : ∀ x ∈ (univ : Finset (Fin M × Fin 2 → Bool)),
      (#(zeroPairs x), #(twoPairs x)) ∈ box := fun x _ => by
    have hdisj : Disjoint (zeroPairs x) (twoPairs x) := disjoint_zeroPairs_twoPairs x
    have hle : #(zeroPairs x) + #(twoPairs x) ≤ M := by
      rw [← card_union_of_disjoint hdisj]
      exact (card_le_card (subset_univ _)).trans_eq (by simp only [card_univ, Fintype.card_fin])
    exact mem_biUnion.2 ⟨#(zeroPairs x), mem_range.2 (by omega),
      mem_image.2 ⟨#(twoPairs x), mem_range.2 (by omega), rfl⟩⟩
  rw [← sum_fiberwise_of_maps_to hmaps, sum_biUnion]
  · unfold matchingDisagreeCountN
    rw [sumRangeN_cast]
    refine sum_congr rfl fun a _ => ?_
    rw [sumRangeN_cast, sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    refine sum_congr rfl fun b _ => ?_
    have hEq : ∑ x ∈ univ.filter (fun x : Fin M × Fin 2 → Bool =>
        (#(zeroPairs x), #(twoPairs x)) = (a, b)),
        (if decide (M ≤ 4 * #(twoPairs x)) != decide (#(zeroPairs x) ≤ #(twoPairs x))
          then (1 : ℝ) else 0) =
        if decide (M ≤ 4 * b) != decide (a ≤ b) then
          (#(univ.filter fun x : Fin M × Fin 2 → Bool =>
            #(zeroPairs x) = a ∧ #(twoPairs x) = b) : ℝ)
        else 0 := by
      have hcongr : ∑ x ∈ univ.filter (fun x : Fin M × Fin 2 → Bool =>
          (#(zeroPairs x), #(twoPairs x)) = (a, b)),
          (if decide (M ≤ 4 * #(twoPairs x)) != decide (#(zeroPairs x) ≤ #(twoPairs x))
            then (1 : ℝ) else 0) =
          ∑ _ ∈ univ.filter (fun x : Fin M × Fin 2 → Bool =>
            #(zeroPairs x) = a ∧ #(twoPairs x) = b),
          (if decide (M ≤ 4 * b) != decide (a ≤ b) then (1 : ℝ) else 0) :=
        sum_congr (by ext x; simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq])
          fun x hx => by
            rcases (mem_filter.1 hx).2 with ⟨ha, hb⟩; rw [ha, hb]
      rw [hcongr, sum_const, nsmul_eq_mul]; split_ifs <;> ring
    rw [hEq, card_inputs_with_pair_counts a b]
    split_ifs <;> push_cast <;> rfl
  · intro a1 _ a2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro p hp1 hp2
    rcases mem_image.1 hp1 with ⟨_, _, rfl⟩
    rcases mem_image.1 hp2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- Exact `w = 2` matching linearization disagreement floors at `M ∈ {4, 8, 12, 16}`,
including `203307177 / 1073741824` at `M = 16` (`n = 32, r = 4`). -/
theorem disjointMatching_exact_floors :
    (matchingDisagreeCountN 4 : ℝ) / 4 ^ 4 = 11 / 64 ∧
    (matchingDisagreeCountN 8 : ℝ) / 4 ^ 8 = 3001 / 16384 ∧
    (matchingDisagreeCountN 12 : ℝ) / 4 ^ 12 = 3141419 / 16777216 ∧
    (matchingDisagreeCountN 16 : ℝ) / 4 ^ 16 = 203307177 / 1073741824 := by
  have h4 : matchingDisagreeCountN 4 = 44 := by decide
  have h8 : matchingDisagreeCountN 8 = 12004 := by decide
  have h12 : matchingDisagreeCountN 12 = 3141419 := by decide
  have h16 : matchingDisagreeCountN 16 = 813228708 := by decide
  rw [h4, h8, h12, h16]; norm_num

/-! ### 3. Certified `PR-1` and `PR-2` witnesses -/

/-- **`PR-2` Monotone `q = 9/10` Dictator Sharpness:** `biasedXiMoment (9/10) 4 = 73/729` strictly
exceeds the naive `u_q`-only bound `28/729 = peelOp 1 1 (1/9) (1/9) 4 0 0` while remaining bounded
above by the variable-exact operator `peelOp 1 1 (1/9) 1 4 0 0 = 4/27`. -/
theorem monotone_dictator_q_nine_tenths :
    biasedXiMoment (9 / 10) 4 = 73 / 729 ∧
    peelOp 1 1 (1 / 9) (1 / 9) 4 0 0 = 28 / 729 ∧
    peelOp 1 1 (1 / 9) (1 / 9) 4 0 0 < biasedXiMoment (9 / 10) 4 ∧
    biasedXiMoment (9 / 10) 4 ≤ peelOp 1 1 (1 / 9) 1 4 0 0 ∧
    peelOp 1 1 (1 / 9) 1 4 0 0 = 4 / 27 := by
  have hn_naive : peelOpN 1 1 1 1 9 4 0 0 = 252 := by decide
  have hn_exact : peelOpN 1 1 1 9 9 4 0 0 = 972 := by decide
  have hr_naive : peelOp 1 1 (1 / 9 : ℝ) (1 / 9) 4 0 0 = 28 / 729 := by
    have hc := peelOpN_div_eq_peelOp 1 1 1 1 9 (by norm_num) 4 0 0
    rw [hn_naive] at hc; norm_num at hc; exact hc.symm
  have hr_exact : peelOp 1 1 (1 / 9 : ℝ) 1 4 0 0 = 4 / 27 := by
    have hc := peelOpN_div_eq_peelOp 1 1 1 9 9 (by norm_num) 4 0 0
    rw [hn_exact] at hc; norm_num at hc; exact hc.symm
  rw [hr_naive, hr_exact]; norm_num [biasedXiMoment]

/-- **`PR-2` Information-Theoretic `L² → L^{2m}` Separation at `q ≪ 1/2`:**
`f_spread(x) = (1 / r) ∑_{i : Fin r} ξ_i^{(q)}` and `f_dict(x) = (1 / √r) ξ_0^{(q)}` have
identical `L²` norm `(1 - q) / q / r` under `productBerPMF`, while `𝔼[f_dict^{2m}]` equals
`r⁻¹ ^ m * biasedXiMoment q (2 * m)`, exceeding `peelOp 1 1 (u_q / r) (u_q / r) (2m) 0 0` by
`> 4x` at `(q = 1/10, r = 100, m = 4)` and `> 19x` at `(q = 1/20, r = 200, m = 3)`. -/
theorem biased_l2_separation_witnesses :
    (∀ (r : ℕ) (hr : 1 ≤ r) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1),
      let P := productBerPMF (ι := Fin r) hq0.le hq1.le
      let fSpread : (Fin r → Bool) → ℝ := fun x => (1 / (r : ℝ)) * ∑ i : Fin r, biasedXi q (x i)
      let fDict : (Fin r → Bool) → ℝ :=
        fun x => (1 / √(r : ℝ)) * biasedXi q (x ⟨0, hr⟩)
      ∑ x, (P x).toReal * fSpread x ^ 2 = (1 - q) / q / r ∧
      ∑ x, (P x).toReal * fDict x ^ 2 = (1 - q) / q / r ∧
      ∀ m : ℕ, ∑ x, (P x).toReal * fDict x ^ (2 * m) =
        ((r : ℝ)⁻¹) ^ m * biasedXiMoment q (2 * m)) ∧
    4 * peelOp 1 1 (9 / 100) (9 / 100) 8 0 0 < (100 : ℝ)⁻¹ ^ 4 * biasedXiMoment (1 / 10) 8 ∧
    19 * peelOp 1 1 (19 / 200) (19 / 200) 6 0 0 < (200 : ℝ)⁻¹ ^ 3 * biasedXiMoment (1 / 20) 6 := by
  refine ⟨fun r hr q hq0 hq1 => ?_, ?_, ?_⟩
  · intro P fSpread fDict
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have htw := product_bernoulli_tWiseBer (ι := Fin r) hq0.le hq1.le
    have hm2 : biasedXiMoment q 2 = (1 - q) / q := by
      unfold biasedXiMoment; field_simp [hq0.ne']; ring
    have hpair : ∀ i j : Fin r,
        ∑ x, (P x).toReal * (biasedXi q (x i) * biasedXi q (x j)) =
          if i = j then (1 - q) / q else 0 := fun i j => by
      by_cases hij : i = j
      · subst hij
        have h1 := htw 2 {i} (fun _ => 2) (by simp only [card_singleton]; omega)
        simp only [prod_singleton, sq, hm2] at h1
        rw [ite_eq_left rfl]; exact h1
      · have h1 := htw 2 {i, j} (fun _ => 1) (by rw [card_pair hij])
        simp only [prod_pair hij, pow_one, biasedXiMoment_one hq0.ne', mul_zero] at h1
        rw [ite_eq_right hij]; exact h1
    have hsp : ∑ x, (P x).toReal * fSpread x ^ 2 = (1 - q) / q / r := by
      have hexp : ∀ x, (P x).toReal * fSpread x ^ 2 =
          (1 / (r : ℝ)) ^ 2 * ∑ i : Fin r, ∑ j : Fin r,
            (P x).toReal * (biasedXi q (x i) * biasedXi q (x j)) := fun x => by
        simp only [fSpread, sq, sum_mul, mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      rw [← mul_sum, sum_comm (s := univ) (t := univ)]
      have hinner : ∑ i : Fin r, ∑ x, ∑ j : Fin r,
            (P x).toReal * (biasedXi q (x i) * biasedXi q (x j)) = (r : ℝ) * ((1 - q) / q) := by
        have hstep : ∀ i : Fin r,
            ∑ x, ∑ j : Fin r, (P x).toReal * (biasedXi q (x i) * biasedXi q (x j)) =
              (1 - q) / q := fun i => by
          rw [sum_comm]; simp_rw [hpair i]; simp only [sum_ite_eq, mem_univ, ↓reduceIte]
        simp_rw [hstep, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hinner]; field_simp [hr_pos.ne']
    have hdi : ∀ m : ℕ, ∑ x, (P x).toReal * fDict x ^ (2 * m) =
        ((r : ℝ)⁻¹) ^ m * biasedXiMoment q (2 * m) := fun m => by
      have h1 := htw (2 * m + 1) {⟨0, hr⟩} (fun _ => 2 * m) (by simp only [card_singleton]; omega)
      simp only [prod_singleton] at h1
      have hpow : (1 / √(r : ℝ)) ^ (2 * m) = ((r : ℝ)⁻¹) ^ m := by
        rw [pow_mul, div_pow, one_pow, Real.sq_sqrt hr_pos.le, one_div]
      simp_rw [fDict, mul_pow, hpow, mul_left_comm _ (((r : ℝ)⁻¹) ^ m)]
      rw [← mul_sum, h1]
    have hdi1 : ∑ x, (P x).toReal * fDict x ^ 2 = (1 - q) / q / r := by
      have h := hdi 1
      rw [mul_one, pow_one, hm2] at h
      rw [h, div_eq_mul_inv, div_eq_mul_inv]; ring
    exact ⟨hsp, hdi1, hdi⟩
  · have hn : peelOpN 1 1 9 9 100 8 0 0 = 98457403086900 := by decide
    have hc := peelOpN_div_eq_peelOp 1 1 9 9 100 (by norm_num) 8 0 0
    rw [hn] at hc; norm_num at hc; rw [← hc]; norm_num [biasedXiMoment]
  · have hn : peelOpN 1 1 19 19 200 6 0 0 = 953896219800 := by decide
    have hc := peelOpN_div_eq_peelOp 1 1 19 19 200 (by norm_num) 6 0 0
    rw [hn] at hc; norm_num at hc; rw [← hc]; norm_num [biasedXiMoment]

/-- **`PR-1` Direct 2-Line BB vs. Peeling & Sub-`C_0` Thresholds:** exact `K_{6,6}` values at
`m = 1` (`1 / 36`) and `m = 2` (`peelOp = 505 / 46656 < 1 / 16 = directBBSum^2`), plus strict
`< 2^{-k}` thresholds at `C = (5, 16 / 5, 12 / 5, 2) < (6, 4, 3, 5 / 2)` for `w = 4, m = 2`. -/
theorem directBBSum_k66_and_sub_c0_witnesses :
    directBBSum 2 2 1 6 = 1 / 36 ∧
    peelOp 2 2 (1 / 6) (1 / 6) 2 0 0 = 1 / 36 ∧
    peelOp 2 2 (1 / 6) (1 / 6) 4 0 0 = 505 / 46656 ∧
    directBBSum 2 2 2 6 ^ 2 = 1 / 16 ∧
    directBBSum 4 1 2 (5 * 2 * 4) < 1 / 2 ∧
    directBBSum 4 2 2 ((16 / 5) * 2 * 4) < 1 / 4 ∧
    directBBSum 4 3 2 ((12 / 5) * 2 * 4) < 1 / 8 ∧
    directBBSum 4 4 2 (2 * 2 * 4) < 1 / 16 := by
  have hn2 : peelOpN 2 2 1 1 6 2 0 0 = 36 := by decide
  have hn4 : peelOpN 2 2 1 1 6 4 0 0 = 18180 := by decide
  have hr2 : peelOp 2 2 (1 / 6 : ℝ) (1 / 6 : ℝ) 2 0 0 = 1 / 36 := by
    have hc := peelOpN_div_eq_peelOp 2 2 1 1 6 (by norm_num) 2 0 0
    rw [hn2] at hc; norm_num at hc; exact hc.symm
  have hr4 : peelOp 2 2 (1 / 6 : ℝ) (1 / 6 : ℝ) 4 0 0 = 505 / 46656 := by
    have hc := peelOpN_div_eq_peelOp 2 2 1 1 6 (by norm_num) 4 0 0
    rw [hn4] at hc; norm_num at hc; exact hc.symm
  refine ⟨by norm_num [directBBSum], hr2, hr4, by norm_num [directBBSum],
    by norm_num [directBBSum, Finset.sum_Icc_succ_top, Nat.choose],
    by norm_num [directBBSum, Finset.sum_Icc_succ_top, Nat.choose],
    by norm_num [directBBSum, Finset.sum_Icc_succ_top, Nat.choose],
    by norm_num [directBBSum]⟩

end Cslib.BitString
