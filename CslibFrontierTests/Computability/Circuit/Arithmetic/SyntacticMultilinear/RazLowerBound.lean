/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear.RazLowerBound
import CslibFrontier.Foundations.Data.Matrix.Permanent
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for Raz's Superpolynomial Syntactically Multilinear Formula Lower Bound

Concrete positive and negative witnesses for `Formula.IsSyntacticallyMultilinear` (`det_2`,
`perm_2`, and `x₀ * x₀`), `routedBlock4` and `exists_passive_specialization_det_perm` at `m = 1`,
a non-vacuous instantiation of `exists_partition_rank_razMatrix_le` at `r = 10`, and concrete
numerical evaluations of the quantitative size and depth bounds over `ℚ` and `ZMod 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.SyntacticMultilinear.RazLowerBound

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial

/-! ### Positive and negative witnesses for `Formula.IsSyntacticallyMultilinear` -/

/-- Concrete syntactically multilinear formula of size `5` computing `(detFamily K).poly 2 =
X 0 * X 3 + C (-1) * (X 1 * X 2)`. -/
private def det2Formula (K : Type*) [Ring K] : Formula (arithSignature K) (2 * 2) :=
  .gate .add
    ![.gate .mul ![.input 0, .input 3],
      .gate .mul ![.gate (.const (-1 : K)) Fin.elim0, .gate .mul ![.input 1, .input 2]]]

/-- Concrete syntactically multilinear formula of size `3` computing `(permFamily K).poly 2 =
X 0 * X 3 + X 1 * X 2`. -/
private def perm2Formula (K : Type*) [Semiring K] : Formula (arithSignature K) (2 * 2) :=
  .gate .add
    ![.gate .mul ![.input 0, .input 3],
      .gate .mul ![.input 1, .input 2]]

/-- Non-syntactically-multilinear formula computing `x₀ * x₀`. -/
private def sqFormula : Formula (arithSignature ℚ) 2 :=
  .gate .mul ![.input 0, .input 0]

example : ¬ sqFormula.IsSyntacticallyMultilinear := by
  intro ⟨hmul, _⟩
  have hdisj := hmul rfl (show (0 : Fin 2) ≠ 1 by decide)
  exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self 0) (Finset.mem_singleton_self 0)

example :
    (det2Formula ℚ).size = 5 ∧
      (det2Formula ℚ).IsSyntacticallyMultilinear ∧
      (det2Formula ℚ).toCircuit.IsSyntacticallyMultilinear ∧
      (det2Formula ℚ).arithPoly = (detFamily ℚ).poly 2 ∧
      (det2Formula (ZMod 2)).IsSyntacticallyMultilinear ∧
      (det2Formula (ZMod 2)).arithPoly = (detFamily (ZMod 2)).poly 2 ∧
      (perm2Formula ℚ).size = 3 ∧
      (perm2Formula ℚ).IsSyntacticallyMultilinear ∧
      (perm2Formula (ZMod 2)).IsSyntacticallyMultilinear ∧
      (perm2Formula (ZMod 2)).arithPoly = (permFamily (ZMod 2)).poly 2 := by
  have hml_det : ∀ (K : Type) [CommRing K], (det2Formula K).IsSyntacticallyMultilinear := by
    intro K _
    refine ⟨(fun h => by cases h), fun a => ?_⟩
    fin_cases a
    · refine ⟨(fun _ i j hij => ?_), fun b => by fin_cases b <;> trivial⟩
      fin_cases i <;> fin_cases j <;> simp_all
    · refine ⟨(fun _ i j hij => ?_), fun b => ?_⟩
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simp [supportInterpretation]
        · simp [supportInterpretation]
        · exact absurd rfl hij
      · fin_cases b
        · exact ⟨(fun h => by cases h), fun c => c.elim0⟩
        · refine ⟨(fun _ i j hij => ?_), fun c => by fin_cases c <;> trivial⟩
          fin_cases i <;> fin_cases j <;> simp_all
  have hml_perm : ∀ (K : Type) [CommRing K], (perm2Formula K).IsSyntacticallyMultilinear := by
    intro K _
    refine ⟨(fun h => by cases h), fun a => ?_⟩
    fin_cases a
    · refine ⟨(fun _ i j hij => ?_), fun b => by fin_cases b <;> trivial⟩
      fin_cases i <;> fin_cases j <;> simp_all
    · refine ⟨(fun _ i j hij => ?_), fun b => by fin_cases b <;> trivial⟩
      fin_cases i <;> fin_cases j <;> simp_all
  have hpoly_det : ∀ (K : Type) [CommRing K], (det2Formula K).arithPoly = (detFamily K).poly 2 := by
    intro K _
    simp only [det2Formula, Formula.arithPoly, Formula.eval_gate,
      arithInterpretationWith, detFamily, genericMatrix, Matrix.det_fin_two, Matrix.of_apply]
    simp [map_neg, map_one,
      show finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = 0 from rfl,
      show finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = 1 from rfl,
      show finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = 2 from rfl,
      show finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = 3 from rfl]
    ring
  have hpoly_perm : ∀ (K : Type) [CommRing K],
      (perm2Formula K).arithPoly = (permFamily K).poly 2 := by
    intro K _
    simp only [perm2Formula, Formula.arithPoly, Formula.eval_gate,
      arithInterpretationWith, permFamily, genericMatrix]
    rw [Matrix.permanent_succ_row_zero, Fin.sum_univ_two]
    simp only [Matrix.permanent_succ_row_zero, Matrix.submatrix_apply, Matrix.of_apply]
    dsimp only [Fin.succAbove]
    simp [Matrix.permanent_isEmpty,
      show finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = 0 from rfl,
      show finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = 1 from rfl,
      show finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = 2 from rfl,
      show finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = 3 from rfl]
  exact ⟨by decide, hml_det ℚ,
    (Formula.isSyntacticallyMultilinear_iff_toCircuit _).mp (hml_det ℚ),
    hpoly_det ℚ, hml_det (ZMod 2), hpoly_det (ZMod 2), by decide, hml_perm ℚ,
    hml_perm (ZMod 2), hpoly_perm (ZMod 2)⟩

/-! ### Concrete routing and master-partition non-vacuity checks -/

example : (routedBlock4 (2 : ℚ) 3).det = -5 ∧ (routedBlock4 (2 : ℚ) 3).permanent = 7 := by
  rw [det_routedBlock4, permanent_routedBlock4]
  norm_num

example : (routedBlock4 (1 : ZMod 2) 1).det = 0 ∧ (routedBlock4 (1 : ZMod 2) 1).permanent = 0 := by
  rw [det_routedBlock4, permanent_routedBlock4]
  decide

/-- Non-vacuous concrete instantiation of `exists_passive_specialization_det_perm` at
`m = 1, n = 4`. -/
example :
    let e : Fin 1 ⊕ Fin 1 ≃ Fin (2 * 1) := finSumFinEquiv.trans (finCongr (by decide))
    ∃ c : Fin (4 * 4) → ℚ,
      aeval (evalInactive (activeEntry 1 4 (le_refl 4)) c) ((detFamily ℚ).poly 4) =
        pairedProdPoly ℚ (-1) e ∧
      aeval (evalInactive (activeEntry 1 4 (le_refl 4)) c) ((permFamily ℚ).poly 4) =
        pairedProdPoly ℚ 1 e :=
  exists_passive_specialization_det_perm ℚ (le_refl 4) (finSumFinEquiv.trans (finCongr (by decide)))

/-- Non-vacuous concrete instantiation of `exists_partition_rank_razMatrix_le` at `r = 10`. -/
example :
    ∃ A : Finset (Fin (2 * 2 ^ 60)), A.card = 2 ^ 60 ∧
      ∀ c : Fin (2 * 2 ^ 60) → ℚ,
        (razMatrix A Aᶜ
          (evalSub id c (Formula.input ⟨0, by positivity⟩))).rank ≤
          ((Formula.input (σ := arithSignature ℚ) (⟨0, by positivity⟩ : Fin (2 * 2 ^ 60))).size +
            1) * 2 ^ (2 ^ 60 - 2 ^ 10) := by
  have hsize :
      (Formula.input (σ := arithSignature ℚ) (⟨0, by positivity⟩ : Fin (2 * 2 ^ 60))).size + 1 ≤
        2 ^ (10 ^ 2 / 4) := by
    simp only [Formula.size_input, zero_add]
    exact Nat.one_le_two_pow
  exact exists_partition_rank_razMatrix_le (r := 10) (m := 2 ^ 60) (le_refl 10) rfl
    Function.injective_id
    (F := Formula.input (σ := arithSignature ℚ) (⟨0, by positivity⟩ : Fin (2 * 2 ^ 60)))
    trivial hsize

/-! ### Concrete numerical evaluation at the threshold `n = 2 ^ 62` -/

/-- At `n = 2 ^ 62`, the quantitative lower bound gives `33554432 = 2 ^ 25 ≤ F.size` and
`25 < c.depth` over both `ℚ` and `ZMod 2`. -/
example :
    (∀ F : Formula (arithSignature ℚ) (2 ^ 62 * 2 ^ 62),
      F.IsSyntacticallyMultilinear → F.arithPoly = (detFamily ℚ).poly (2 ^ 62) →
      33554432 ≤ F.size) ∧
    (∀ F : Formula (arithSignature (ZMod 2)) (2 ^ 62 * 2 ^ 62),
      F.IsSyntacticallyMultilinear → F.arithPoly = (permFamily (ZMod 2)).poly (2 ^ 62) →
      33554432 ≤ F.size) ∧
    (∀ c : Circuit (arithSignature (ZMod 2)) (2 ^ 62 * 2 ^ 62) 1,
      c.IsSyntacticallyMultilinear → c.polynomial 0 = (detFamily (ZMod 2)).poly (2 ^ 62) →
      25 < c.depth) ∧
    (∀ c : Circuit (arithSignature ℚ) (2 ^ 62 * 2 ^ 62) 1,
      c.IsSyntacticallyMultilinear → c.polynomial 0 = (permFamily ℚ).poly (2 ^ 62) →
      25 < c.depth) := by
  have hlog : Nat.log 2 (2 ^ 62 / 4) = 60 := by
    have hdiv : (2 : ℕ) ^ 62 / 4 = 2 ^ 60 := by norm_num
    rw [hdiv]
    exact Nat.log_pow (by decide) 60
  refine ⟨fun F hF hFP => ?_, fun F hF hFP => ?_, fun c hc hcp => ?_, fun c hc hcp => ?_⟩
  · have h := two_pow_log_sq_le_size_of_detFamily (le_refl (2 ^ 62)) hF hFP
    rw [hlog] at h
    norm_num at h
    exact h
  · have h := two_pow_log_sq_le_size_of_permFamily (le_refl (2 ^ 62)) hF hFP
    rw [hlog] at h
    norm_num at h
    exact h
  · have h := log_sq_lt_depth_of_syntacticallyMultilinear_detFamily (le_refl (2 ^ 62)) hc hcp
    rw [hlog] at h
    norm_num at h
    exact h
  · have h := log_sq_lt_depth_of_syntacticallyMultilinear_permFamily (le_refl (2 ^ 62)) hc hcp
    rw [hlog] at h
    norm_num at h
    exact h

end CslibFrontierTests.Computability.Circuit.Arithmetic.SyntacticMultilinear.RazLowerBound
