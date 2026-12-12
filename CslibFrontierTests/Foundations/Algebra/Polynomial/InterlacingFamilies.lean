/-
Copyright (c) 2026 Samuel Schlesinger, Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Foundations.Algebra.Polynomial.InterlacingFamilies
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Algebra.Polynomial.ThreeTermOrthogonal
import CslibFrontier.Foundations.Data.Code.MRRW

/-!
# Interlacing families and three-term orthogonal polynomial tests

Consolidated tests for interlacing polynomial families and three-term recurrence orthogonal
polynomials.
-/

set_option linter.privateModule false

/-! ## Checked Witnesses for `InterlacingFamilies` -/
namespace CslibFrontierTests.Foundations.Algebra.Polynomial.InterlacingFamilies

open Cslib.InterlacingFamilies Finset
open scoped BigOperators

private noncomputable def lin (a : ℝ) : Polynomial ℝ :=
  Polynomial.X - Polynomial.C a

private noncomputable def quad (a b : ℝ) : Polynomial ℝ :=
  lin a * lin b

private theorem quad_isRealRooted_and_roots {a b : ℝ} (hab : a ≤ b) :
    IsRealRooted (quad a b) ∧ (quad a b).natDegree = 2 ∧
    orderedRoots (quad a b) = [a, b] ∧
    orderedRoot (quad a b) 0 = a ∧ orderedRoot (quad a b) 1 = b ∧
    minRoot (quad a b) = a ∧ maxRoot (quad a b) = b := by
  have hm : (quad a b).Monic := (Polynomial.monic_X_sub_C a).mul (Polynomial.monic_X_sub_C b)
  have hdeg : (quad a b).natDegree = 2 := by
    simp only [quad, lin]
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero
      (Polynomial.monic_X_sub_C b).ne_zero, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_X_sub_C]
  have hroots : (quad a b).roots = ({a, b} : Multiset ℝ) := by
    have hne : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) ≠ 0 := hm.ne_zero
    simp only [quad, lin]
    rw [Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hreal : IsRealRooted (quad a b) := ⟨hm, by rw [hroots, hdeg]; rfl⟩
  have hord : orderedRoots (quad a b) = [a, b] := by
    have hperm : (orderedRoots (quad a b)).Perm [a, b] := by
      rw [← Multiset.coe_eq_coe, orderedRoots, Multiset.sort_eq, hroots]
      rfl
    have hpair : ([a, b] : List ℝ).Pairwise (· ≤ ·) := by simp [hab]
    exact hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (Multiset.pairwise_sort _ _) hpair
  refine ⟨hreal, hdeg, hord, ?_, ?_, ?_, ?_⟩
  · simp [orderedRoot, hord]
  · simp [orderedRoot, hord]
  · simp [minRoot, hord]
  · simp [maxRoot, hord]

private theorem lin_isRealRooted_and_roots (a : ℝ) :
    IsRealRooted (lin a) ∧ (lin a).natDegree = 1 ∧ orderedRoot (lin a) 0 = a := by
  have hreal : IsRealRooted (lin a) := ⟨Polynomial.monic_X_sub_C a, by simp [lin]⟩
  have hdeg : (lin a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
  have hord : orderedRoots (lin a) = [a] := by simp [orderedRoots, lin]
  exact ⟨hreal, hdeg, by simp [orderedRoot, hord]⟩

private theorem interlaces_lin_quad {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    Interlaces (lin c) (quad a b) := by
  obtain ⟨hreal, hdeg, _, hr0, hr1, _, _⟩ := quad_isRealRooted_and_roots (hac.trans hcb)
  obtain ⟨hq, hdq, hq0⟩ := lin_isRealRooted_and_roots c
  refine ⟨hq, hreal, by omega, fun k hk => ?_⟩
  have hk0 : k = 0 := by omega
  subst hk0
  rw [hr0, hr1, hq0]
  exact ⟨hac, hcb⟩

/-! ### Concrete ordered-root, divisibility, interlacing, and Helly witnesses -/

/-- Ordered-root length, monotonicity, root membership, and extremal enclosure on `(X - 0)(X - 2)`.
-/
theorem orderedRoots_quad_witness :
    (orderedRoots ((Polynomial.X - Polynomial.C (0 : ℝ)) *
      (Polynomial.X - Polynomial.C 2))).length = 2 ∧
    orderedRoot ((Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C 2)) 0 ≤
      orderedRoot ((Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C 2)) 1 ∧
    orderedRoot ((Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C 2)) 0 ∈
      ((Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C 2)).roots ∧
    minRoot ((Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C 2)) ≤ 2 ∧
    2 ≤ maxRoot ((Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C 2)) := by
  change (orderedRoots (quad 0 2)).length = 2 ∧
    orderedRoot (quad 0 2) 0 ≤ orderedRoot (quad 0 2) 1 ∧
    orderedRoot (quad 0 2) 0 ∈ (quad 0 2).roots ∧
    minRoot (quad 0 2) ≤ 2 ∧ 2 ≤ maxRoot (quad 0 2)
  obtain ⟨hreal, hdeg, _, _, hr1, _, _⟩ := quad_isRealRooted_and_roots (a := 0) (b := 2)
    (by norm_num)
  have hlen := length_orderedRoots_of_isRealRooted hreal
  have hmono := orderedRoot_mono hreal (Nat.zero_le 1) (by omega)
  have hmem0 := mem_roots_orderedRoot hreal (by omega : 0 < (quad 0 2).natDegree)
  have hmem1 := mem_roots_orderedRoot hreal (by omega : 1 < (quad 0 2).natDegree)
  rw [hr1] at hmem1
  have henc := minRoot_le_and_le_maxRoot hmem1
  exact ⟨by omega, hmono, hmem0, henc.left, henc.right⟩

/-- Extremal root membership and real-rooted divisor inheritance on `(X - 0)(X - 2)`. -/
theorem divisor_and_extremal_roots_witness :
    minRoot ((Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C 2)) ∈
        ((Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C 2)).roots ∧
      maxRoot ((Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C 2)) ∈
        ((Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C 2)).roots ∧
      IsRealRooted (Polynomial.X - Polynomial.C (0 : ℝ)) ∧
      (Polynomial.X - Polynomial.C (0 : ℝ)).roots ≤
        ((Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C 2)).roots := by
  change minRoot (quad 0 2) ∈ (quad 0 2).roots ∧ maxRoot (quad 0 2) ∈ (quad 0 2).roots ∧
    IsRealRooted (lin 0) ∧ (lin 0).roots ≤ (quad 0 2).roots
  obtain ⟨hreal, hdeg, _, _, _, _, _⟩ := quad_isRealRooted_and_roots (a := 0) (b := 2) (by norm_num)
  have hext := mem_roots_minRoot_and_maxRoot hreal (by omega)
  have hdvd := isRealRooted_of_dvd hreal (Polynomial.monic_X_sub_C 0) ⟨lin 2, rfl⟩
  exact ⟨hext.left, hext.right.left, hdvd.left, hdvd.right⟩

/-- Concrete interlacing witness `(X - 1)` interlacing `(X - 0)(X - 2)` and `(X - 1)(X - 3)`. -/
theorem interlaces_quad_witness :
    Interlaces (Polynomial.X - Polynomial.C 1)
        ((Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 2)) ∧
      Interlaces (Polynomial.X - Polynomial.C 1)
        ((Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3)) :=
  ⟨interlaces_lin_quad (by norm_num) (by norm_num),
    interlaces_lin_quad (by norm_num) (by norm_num)⟩

/-- Sign alternation and common-factor preservation witness exercising
`eval_sign_nonneg_of_orderedRoot`, `interlaces_mul_X_sub_C`, and `interlaces_iff_countRootsLe`. -/
theorem sign_alternation_and_interlaces_mul_witness :
    0 ≤ (-1 : ℝ) ^ (2 - 1) *
      ((Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C 2)).eval 1 ∧
    Interlaces ((Polynomial.X - Polynomial.C 4) * (Polynomial.X - Polynomial.C 1))
      ((Polynomial.X - Polynomial.C 4) *
        ((Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 2))) ∧
    countRootsLe ((Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C 2)) 1 ≤
      countRootsLe (Polynomial.X - Polynomial.C (1 : ℝ)) 1 + 1 := by
  obtain ⟨hreal, hdeg, _, hr0, hr1, _, _⟩ := quad_isRealRooted_and_roots (a := 0) (b := 2)
    (by norm_num)
  have hsign : 0 ≤ (-1 : ℝ) ^ (2 - 1) * (quad 0 2).eval 1 :=
    eval_sign_nonneg_of_orderedRoot hreal hdeg
      (fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0
        rw [hr0]
        norm_num)
      (fun j hj1 hj2 => by
        have hj1' : j = 1 := by omega
        subst hj1'
        rw [hr1]
        norm_num)
  have hint : Interlaces (lin 1) (quad 0 2) := interlaces_lin_quad (by norm_num) (by norm_num)
  have hmul := interlaces_mul_X_sub_C hint 4
  have hcnt := ((interlaces_iff_countRootsLe hint.left hint.right.left hint.right.right.left).mp
    hint) 1
  exact ⟨hsign, hmul, hcnt.right⟩

/-- Positive Fell–Chudnovsky–Seymour witness and convex all-`k`-th-root sandwich on
`p₀ = (X - 0)(X - 2)` and `p₁ = (X - 1)(X - 3)`. -/
theorem fcs_positive_sandwich_witness :
    let p₀ := (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 2)
    let p₁ := (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3)
    let mid := Polynomial.C (1 / 2 : ℝ) * p₀ + Polynomial.C (1 / 2 : ℝ) * p₁
    HasCommonInterlacer (fun b : Bool => if b then p₁ else p₀) ∧
    IsRealRooted mid ∧
    (∃ b : Bool, orderedRoot (if b then p₁ else p₀) 0 ≤ orderedRoot mid 0) ∧
    (∃ b : Bool, orderedRoot mid 1 ≤ orderedRoot (if b then p₁ else p₀) 1) := by
  let ps : Bool → Polynomial ℝ := fun b => if b then quad 1 3 else quad 0 2
  obtain ⟨h0, hd0, _, h00, h01, _, _⟩ := quad_isRealRooted_and_roots (a := 0) (b := 2) (by norm_num)
  obtain ⟨h1, hd1, _, h10, h11, _, _⟩ := quad_isRealRooted_and_roots (a := 1) (b := 3) (by norm_num)
  have hreal : ∀ b, IsRealRooted (ps b) := fun b => by cases b <;> assumption
  have hdeg : ∀ b, (ps b).natDegree = 2 := fun b => by cases b <;> assumption
  have hci : HasCommonInterlacer ps := by
    rw [hasCommonInterlacer_iff_orderedRoot_le ps hreal hdeg]
    intro i j k hk
    have hk0 : k = 0 := by omega
    subst hk0
    cases i <;> cases j <;> simp only [ps, Bool.false_eq_true, ↓reduceIte, h00, h01, h10, h11] <;>
      norm_num
  have hconv := (hasCommonInterlacer_iff_convex_isRealRooted ps hdeg).mp hci
    (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (by norm_num)
  have havg_eq : Polynomial.C (∑ _ : Bool, (1 / 2 : ℝ))⁻¹ *
      ∑ b : Bool, Polynomial.C (1 / 2 : ℝ) * ps b =
      Polynomial.C (1 / 2 : ℝ) * quad 0 2 + Polynomial.C (1 / 2 : ℝ) * quad 1 3 := by
    simp only [Fintype.sum_bool, ps, ↓reduceIte, Bool.false_eq_true]
    norm_num
    ring
  rw [havg_eq] at hconv
  have hsum_eq : ∑ b : Bool, Polynomial.C (1 / 2 : ℝ) * ps b =
      Polynomial.C (1 / 2 : ℝ) * quad 0 2 + Polynomial.C (1 / 2 : ℝ) * quad 1 3 := by
    simp only [Fintype.sum_bool, ps, ↓reduceIte, Bool.false_eq_true]
    ring
  have hs0 := exists_orderedRoot_le_and_ge_of_hasCommonInterlacer hci hdeg
    (α := fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (by norm_num) (k := 0) (by decide)
  have hs1 := exists_orderedRoot_le_and_ge_of_hasCommonInterlacer hci hdeg
    (α := fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (by norm_num) (k := 1) (by decide)
  rw [hsum_eq] at hs0 hs1
  obtain ⟨b0, _, hb0⟩ := hs0.left
  obtain ⟨b1, _, hb1⟩ := hs1.right
  exact ⟨hci, hconv, ⟨b0, hb0⟩, ⟨b1, hb1⟩⟩

/-- Negative witness: `r₀ = (X - 0)(X - 1)` and `r₁ = (X - 2)(X - 3)` do not share a common
interlacer, and their midpoint `X² - 3X + 3` is not real-rooted. -/
theorem fcs_negative_witness :
    let r₀ := (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 1)
    let r₁ := (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 3)
    ¬ HasCommonInterlacer (fun b : Bool => if b then r₁ else r₀) ∧
    ¬ IsRealRooted (Polynomial.C (1 / 2 : ℝ) * r₀ + Polynomial.C (1 / 2 : ℝ) * r₁) := by
  let rs : Bool → Polynomial ℝ := fun b => if b then quad 2 3 else quad 0 1
  obtain ⟨h0, hd0, _, h00, h01, _, _⟩ := quad_isRealRooted_and_roots (a := 0) (b := 1) (by norm_num)
  obtain ⟨h1, hd1, _, h10, h11, _, _⟩ := quad_isRealRooted_and_roots (a := 2) (b := 3) (by norm_num)
  have hreal : ∀ b, IsRealRooted (rs b) := fun b => by cases b <;> assumption
  have hdeg : ∀ b, (rs b).natDegree = 2 := fun b => by cases b <;> assumption
  have hnot_ci : ¬ HasCommonInterlacer rs := by
    rw [hasCommonInterlacer_iff_orderedRoot_le rs hreal hdeg]
    intro h
    have := h true false 0 (by decide)
    simp only [rs, ↓reduceIte, Bool.false_eq_true, h10, h01] at this
    linarith
  have hnot_real : ¬ IsRealRooted
      (Polynomial.C (1 / 2 : ℝ) * quad 0 1 + Polynomial.C (1 / 2 : ℝ) * quad 2 3) := by
    intro hrr
    have hdeg_mid : (Polynomial.C (1 / 2 : ℝ) * quad 0 1 +
        Polynomial.C (1 / 2 : ℝ) * quad 2 3).natDegree = 2 := by
      have heq : Polynomial.C (1 / 2 : ℝ) * quad 0 1 + Polynomial.C (1 / 2 : ℝ) * quad 2 3 =
          Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + Polynomial.C 3 := by
        ext k
        rcases k with _ | _ | _ | k <;>
          simp [quad, lin, mul_sub, sub_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X] <;>
          norm_num
      rw [heq]
      have h1 : (Polynomial.X ^ 2 - Polynomial.C (3 : ℝ) * Polynomial.X + Polynomial.C 3).natDegree
          ≤ 2 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hc2 : (Polynomial.X ^ 2 - Polynomial.C (3 : ℝ) * Polynomial.X +
          Polynomial.C 3).coeff 2 = 1 := by simp [Polynomial.coeff_X_pow]
      exact le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero (by rw [hc2]; norm_num))
    have hmem := mem_roots_orderedRoot hrr (k := 0) (by omega)
    have hev := (Polynomial.mem_roots hrr.left.ne_zero).mp hmem
    set x := orderedRoot (Polynomial.C (1 / 2 : ℝ) * quad 0 1 +
      Polynomial.C (1 / 2 : ℝ) * quad 2 3) 0
    have hval : (Polynomial.C (1 / 2 : ℝ) * quad 0 1 +
        Polynomial.C (1 / 2 : ℝ) * quad 2 3).eval x = (x - 3 / 2) ^ 2 + 3 / 4 := by
      simp only [quad, lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [Polynomial.IsRoot, hval] at hev
    nlinarith [sq_nonneg (x - 3 / 2)]
  exact ⟨hnot_ci, hnot_real⟩

/-- Empty-index boundary witness: both equivalences hold without `[Nonempty ι]`. -/
theorem empty_index_commonInterlacer_witness :
    HasCommonInterlacer (Fin.elim0 : Fin 0 → Polynomial ℝ) :=
  (hasCommonInterlacer_iff_orderedRoot_le (n := 2) (ps := Fin.elim0)
    (fun i => i.elim0) (fun i => i.elim0)).mpr (fun i => i.elim0)

/-! ### Concrete 2-level weighted product-tree `IsInterlacingFamily` witness -/

private noncomputable def treePoly (σ : (j : Fin 2) → Bool) : Polynomial ℝ :=
  quad (if σ 0 then 1 else 0) (if σ 1 then 3 else 2)

private theorem treePoly_prefixAvg_zero
    (τ : (j : Fin 0) → Bool) (a : Bool) :
    prefixAvgPoly (fun _ : Fin 2 => Bool) (fun _ _ => (1 / 2 : ℝ)) treePoly
      (by decide : 1 ≤ 2) (extendPrefix (S := fun _ : Fin 2 => Bool) (by decide : 0 < 2) τ a) =
      quad (if a then 1 else 0) (5 / 2) := by
  have heq_sub : Fintype.card {j : Fin 2 // 1 ≤ j.val} = 1 := by decide
  let e : ((j : {j : Fin 2 // 1 ≤ j.val}) → Bool) ≃ Bool :=
    { toFun := fun rest => rest ⟨1, by decide⟩
      invFun := fun b _ => b
      left_inv := fun rest => funext fun ⟨j, hj⟩ => by
        have hjeq : j = 1 := by fin_cases j <;> omega
        subst hjeq
        rfl
      right_inv := fun _ => rfl }
  rw [prefixAvgPoly]
  calc ∑ rest : (j : {j : Fin 2 // 1 ≤ j.val}) → Bool,
        Polynomial.C (∏ _ : {j : Fin 2 // 1 ≤ j.val}, (1 / 2 : ℝ)) *
          treePoly (fun j => if h : j.val < 1 then
            extendPrefix (S := fun _ : Fin 2 => Bool) (by decide : 0 < 2) τ a ⟨j.val, h⟩
            else rest ⟨j, Nat.le_of_not_lt h⟩)
      = ∑ b : Bool, Polynomial.C (1 / 2 : ℝ) *
          quad (if a then 1 else 0) (if b then 3 else 2) := by
        refine Fintype.sum_equiv e _ _ fun rest => ?_
        have hprod : (∏ _ : {j : Fin 2 // 1 ≤ j.val}, (1 / 2 : ℝ)) = 1 / 2 := by
          rw [Finset.prod_const, Finset.card_univ, heq_sub, pow_one]
        rw [hprod]
        congr 1
    _ = quad (if a then 1 else 0) (5 / 2) := by
        rw [Fintype.sum_bool]
        ext k
        cases a <;> rcases k with _ | _ | _ | k <;>
          simp [quad, lin, mul_sub, sub_mul, Polynomial.coeff_X] <;> norm_num

private theorem treePoly_prefixAvg_one
    (τ : (j : Fin 1) → Bool) (a : Bool) :
    prefixAvgPoly (fun _ : Fin 2 => Bool) (fun _ _ => (1 / 2 : ℝ)) treePoly
      (by decide : 2 ≤ 2) (extendPrefix (S := fun _ : Fin 2 => Bool) (by decide : 1 < 2) τ a) =
      quad (if τ 0 then 1 else 0) (if a then 3 else 2) := by
  have hempty : IsEmpty {j : Fin 2 // 2 ≤ j.val} := ⟨fun ⟨j, hj⟩ => by omega⟩
  have huniq : Unique ((j : {j : Fin 2 // 2 ≤ j.val}) → Bool) :=
    { default := fun j => IsEmpty.elim hempty j
      uniq := fun g => funext fun j => IsEmpty.elim hempty j }
  rw [prefixAvgPoly, Fintype.sum_unique]
  have hprod : (∏ _ : {j : Fin 2 // 2 ≤ j.val}, (1 / 2 : ℝ)) = 1 := Fintype.prod_empty _
  rw [hprod, map_one, one_mul]
  rfl

private theorem treePoly_isInterlacingFamily :
    IsInterlacingFamily (fun _ : Fin 2 => Bool) (fun _ _ => (1 / 2 : ℝ)) treePoly 2 := by
  refine ⟨fun _ _ => by norm_num, fun _ => by norm_num, fun σ => ?_, fun r hr τ => ?_⟩
  · have hle : (if σ 0 then (1 : ℝ) else 0) ≤ (if σ 1 then (3 : ℝ) else 2) := by
      cases σ 0 <;> cases σ 1 <;> norm_num
    obtain ⟨hrr, hdeg, _⟩ := quad_isRealRooted_and_roots hle
    exact ⟨hrr, hdeg⟩
  · have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl
    · refine ⟨2, fun a => ?_, fun _ => ⟨lin 1, fun a => ?_⟩⟩
      · dsimp only
        rw [treePoly_prefixAvg_zero]
        have hle : (if a then (1 : ℝ) else 0) ≤ 5 / 2 := by cases a <;> norm_num
        obtain ⟨hrr, hdeg, _⟩ := quad_isRealRooted_and_roots hle
        exact ⟨hrr, hdeg⟩
      · dsimp only
        rw [treePoly_prefixAvg_zero]
        exact interlaces_lin_quad (by cases a <;> norm_num) (by norm_num)
    · refine ⟨2, fun a => ?_, fun _ => ⟨lin 2, fun a => ?_⟩⟩
      · dsimp only
        rw [treePoly_prefixAvg_one]
        have hle : (if τ 0 then (1 : ℝ) else 0) ≤ (if a then (3 : ℝ) else 2) := by
          cases τ 0 <;> cases a <;> norm_num
        obtain ⟨hrr, hdeg, _⟩ := quad_isRealRooted_and_roots hle
        exact ⟨hrr, hdeg⟩
      · dsimp only
        rw [treePoly_prefixAvg_one]
        exact interlaces_lin_quad (by cases τ 0 <;> norm_num) (by cases a <;> norm_num)

/-- Concrete 2-level weighted product-tree interlacing-family witness exercising
`expectedPoly_isRealRooted`, `exists_leaf_orderedRoot_le_and_ge`, and
`exists_leaf_maxRoot_le_and_minRoot_ge`. -/
theorem productTree_interlacingFamily_witness :
    let f := fun σ : (j : Fin 2) → Bool =>
      (Polynomial.X - Polynomial.C (if σ 0 then 1 else 0)) *
      (Polynomial.X - Polynomial.C (if σ 1 then 3 else 2))
    let E := expectedPoly (fun _ : Fin 2 => Bool) (fun _ _ => (1 / 2 : ℝ)) f
    IsRealRooted E ∧ E.natDegree = 2 ∧
    (∃ σ, maxRoot (f σ) ≤ maxRoot E) ∧
    (∃ σ, minRoot E ≤ minRoot (f σ)) ∧
    (∃ σ, orderedRoot (f σ) 0 ≤ orderedRoot E 0) := by
  have hfam := treePoly_isInterlacingFamily
  have hexp := hfam.expectedPoly_isRealRooted
  have hmm := hfam.exists_leaf_maxRoot_le_and_minRoot_ge (by decide)
  have hk0 := hfam.exists_leaf_orderedRoot_le_and_ge (k := 0) (by decide)
  exact ⟨hexp.left, hexp.right, hmm.left, hmm.right, hk0.left⟩

/-- Degree-`1` boundary witness for `exists_leaf_maxRoot_le_and_minRoot_ge`, where both `maxRoot`
and `minRoot` are actual roots (`∈ roots`) rather than `0` defaults on degree-`0` polynomials. -/
theorem degree_one_interlacingFamily_witness :
    let f : ((j : Fin 0) → Unit) → Polynomial ℝ := fun _ => Polynomial.X - Polynomial.C (1 : ℝ)
    let E := expectedPoly (fun _ : Fin 0 => Unit) (fun _ _ => 1) f
    maxRoot E ∈ E.roots ∧ minRoot E ∈ E.roots ∧
    (∃ σ, maxRoot (f σ) ≤ maxRoot E ∧ maxRoot (f σ) ∈ (f σ).roots) ∧
    (∃ σ, minRoot E ≤ minRoot (f σ) ∧ minRoot (f σ) ∈ (f σ).roots) := by
  let f : ((j : Fin 0) → Unit) → Polynomial ℝ := fun _ => Polynomial.X - Polynomial.C (1 : ℝ)
  have hfam : IsInterlacingFamily (fun _ : Fin 0 => Unit) (fun _ _ => (1 : ℝ)) f 1 :=
    ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun _ => ⟨(lin_isRealRooted_and_roots 1).left, (lin_isRealRooted_and_roots 1).right.left⟩,
      fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  obtain ⟨hexp_rr, hexp_deg⟩ := hfam.expectedPoly_isRealRooted
  obtain ⟨hexp_min_mem, hexp_max_mem, _, _⟩ :=
    mem_roots_minRoot_and_maxRoot hexp_rr hexp_deg.ge
  obtain ⟨⟨σ₁, hσ₁⟩, ⟨σ₂, hσ₂⟩⟩ := hfam.exists_leaf_maxRoot_le_and_minRoot_ge le_rfl
  obtain ⟨h1_rr, h1_deg⟩ := hfam.right.right.left σ₁
  obtain ⟨h2_rr, h2_deg⟩ := hfam.right.right.left σ₂
  exact ⟨hexp_max_mem, hexp_min_mem,
    ⟨σ₁, hσ₁, (mem_roots_minRoot_and_maxRoot h1_rr h1_deg.ge).right.left⟩,
    ⟨σ₂, hσ₂, (mem_roots_minRoot_and_maxRoot h2_rr h2_deg.ge).left⟩⟩

end CslibFrontierTests.Foundations.Algebra.Polynomial.InterlacingFamilies

/-! ## Concrete test instance for `Cslib.ThreeTermOrthogonal.DiscreteThreeTermFamily` -/
namespace CslibFrontierTests.ThreeTermOrthogonal

open Cslib.ThreeTermOrthogonal Finset Polynomial

/-- Degree-2 binary Krawtchouk family as a concrete `DiscreteThreeTermFamily 2`. -/
noncomputable def krawtchouk2 : DiscreteThreeTermFamily 2 where
  poly k :=
    if k = 0 then 1 else if k = 1 then C (-2) * X + C 2 else C 2 * X ^ 2 + C (-4) * X + C 1
  a k := if k = 0 then -1 / 2 else -1
  b _ := 1
  c k := if k = 1 then -1 else -1 / 2
  weight i := if i = 1 then 2 else 1
  dualWeight k := if k = 1 then 1 / 2 else 1
  poly_zero := rfl
  natDegree_poly k hk := by
    rcases k with _ | _ | _ | k
    · exact natDegree_one
    · simp only [Nat.zero_add, one_ne_zero, ↓reduceIte]
      rw [natDegree_add_C, natDegree_C_mul_X (-2) (by norm_num)]
    · simp only [Nat.reduceAdd, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
      rw [natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_C_mul_X_pow 2 2 (by norm_num)
      · exact (natDegree_C_mul_le _ _).trans_lt
          (by rw [natDegree_C_mul_X_pow 2 2 (by norm_num)]; simp)
    · omega
  eval_zero_pos k hk := by rcases k with _ | _ | _ | k <;> [norm_num; norm_num; norm_num; omega]
  weight_nonneg i hi := by rcases i with _ | _ | _ | i <;> [norm_num; norm_num; norm_num; omega]
  weight_zero_pos := by norm_num
  orth_poly {k Q} hk hQ := by
    have hdeg : ∀ x : ℝ, Q.eval x = Q.coeff 0 + Q.coeff 1 * x := fun x => by
      rw [eval_eq_sum_range]
      rcases h0 : Q.natDegree with _ | d
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < 1)]
      · have hd : d = 0 := by have := hQ.trans_le hk; omega
        subst hd; simp [sum_range_succ]
    rcases k with _ | _ | _ | k
    · omega
    · simp only [sum_range_succ, sum_range_zero, zero_add, hdeg,
        coeff_eq_zero_of_natDegree_lt hQ]; norm_num
    · simp only [sum_range_succ, sum_range_zero, zero_add, hdeg]; norm_num; ring
    · omega
  dualWeight_zero := rfl
  dualWeight_pos k hk := by rcases k with _ | _ | _ | k <;> [norm_num; norm_num; norm_num; omega]
  a_neg k hk := by rcases k with _ | _ | k <;> [norm_num; norm_num; omega]
  c_neg k hk1 hk := by rcases k with _ | _ | _ | k <;> [omega; norm_num; norm_num; omega]
  three_term_zero _ := by
    have h2 : C (2 : ℝ) = 2 := map_ofNat C 2
    have h2n : C (-2 : ℝ) = -2 := by rw [C_neg, h2]
    have ha : C (-1 / 2 : ℝ) * 2 = -1 := by rw [← h2, ← C_mul]; norm_num
    simp only [↓reduceIte, one_ne_zero, C_1, h2n, h2]
    linear_combination (X - 1) * ha
  three_term k hk1 hk := by
    rcases k with _ | _ | k
    · omega
    · have h2 : C (2 : ℝ) = 2 := map_ofNat C 2
      have h2n : C (-2 : ℝ) = -2 := by rw [C_neg, h2]
      have h4n : C (-4 : ℝ) = -4 := by rw [C_neg, map_ofNat C 4]
      simp only [Nat.zero_add, one_ne_zero, ↓reduceIte, Nat.reduceAdd, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one, Nat.sub_self, C_neg, C_1, h2, h2n, h4n]
      ring
    · omega
  dualWeight_mul_c k hk := by rcases k with _ | _ | k <;> [norm_num; norm_num; omega]

example :
    (krawtchouk2.poly 2).roots.card = 2 ∧ (krawtchouk2.poly 2).roots.Nodup ∧
      smallestRoot krawtchouk2.poly 2 < smallestRoot krawtchouk2.poly 1 :=
  ⟨(krawtchouk2.roots_card_and_Ioo le_rfl).1, krawtchouk2.nodup_roots le_rfl,
    krawtchouk2.smallestRoot_succ_lt le_rfl (by omega)⟩

example :
    (krawtchouk2.poly 2).eval (1 / 2) < 0 ∧
      smallestRoot krawtchouk2.poly 2 * 2 ≤
        2 - 2 * Real.sqrt (krawtchouk2.a 0 * krawtchouk2.c 1) := by
  have hr1 : smallestRoot krawtchouk2.poly 1 = 1 :=
    le_antisymm
      (krawtchouk2.smallestRoot_le_of_isRoot le_rfl (by omega) (by dsimp [krawtchouk2]; norm_num))
      (krawtchouk2.one_le_smallestRoot_of_eval_one_nonneg le_rfl (by omega) fun j _ hj => by
        obtain rfl : j = 1 := by omega
        dsimp [krawtchouk2]; norm_num)
  have hr2 : smallestRoot krawtchouk2.poly 2 < 1 / 2 := by
    by_contra hle
    have hpos := krawtchouk2.eval_pos_of_lt_smallestRoot (by omega) le_rfl
      (lt_of_lt_of_le (by norm_num : (2 / 5 : ℝ) < 1 / 2) (not_lt.mp hle))
    have hval : (krawtchouk2.poly 2).eval (2 / 5 : ℝ) = -7 / 25 := by
      dsimp [krawtchouk2]; norm_num
    linarith
  have hneg := krawtchouk2.eval_neg_of_mem_Ioo_smallestRoot le_rfl (by omega)
    ⟨hr2, by rw [hr1]; norm_num⟩
  have hray := krawtchouk2.rayleigh_bound (t := 2) (by omega) le_rfl (fun _ => 1)
  have hb0 : krawtchouk2.b 0 = 1 := rfl
  have hb1 : krawtchouk2.b 1 = 1 := rfl
  simp only [sum_range_succ, sum_range_zero, zero_add, one_pow, mul_one, hb0, hb1] at hray
  exact ⟨hneg, by linarith⟩

/-- Cross-module unfolding check for `@[expose] noncomputable def krawtchoukSmallestRoot` and
`one_le_krawtchoukSmallestRoot`: at `k = 0`, `krawtchouk 2 0 = 1` has no real roots so the
smallest root defaults to `0` (hence `1 ≤ r₁(2, 0)` fails without `1 ≤ k`), while at `k = 1`,
`1 ≤ krawtchoukSmallestRoot 2 1`. -/
example :
    Cslib.Code.krawtchoukSmallestRoot 2 0 = 0 ∧
      1 ≤ Cslib.Code.krawtchoukSmallestRoot 2 1 := by
  refine ⟨?_, Cslib.Code.one_le_krawtchoukSmallestRoot (by decide) (by decide)⟩
  dsimp only [Cslib.Code.krawtchoukSmallestRoot, Cslib.ThreeTermOrthogonal.smallestRoot]
  rw [Cslib.Code.krawtchouk_zero, Polynomial.roots_one]
  simp

end CslibFrontierTests.ThreeTermOrthogonal
