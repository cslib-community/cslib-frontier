/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.QuaternionicExpectation
import Mathlib.Tactic.NormNum

/-! # Tests for Multivariate Dual-Number Expectations for Quaternionic Pencils -/

public section

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.QuaternionicExpectation

open Cslib.QuatMatrix Cslib.RealStable Polynomial MvPolynomial

/-- Concrete `D = 2, M = 1` expectation identity, dual operators, and `negFlipPoly` witness. -/
example :
    let prob : Fin 1 → Bool → ℝ := fun _ _ => 1 / 2
    let vec : Fin 1 → Bool → Fin 2 → Quaternion ℝ := fun _ b => if b then ![1, 0] else ![0, 1]
    let H : Fin 1 → Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
      fun i => ∑ a : Bool, prob i a • quatOuter (vec i a) (vec i a)
    (∑ f : Fin 1 → Bool, (∏ i : Fin 1, prob i (f i)) •
        qdetCharPoly (0 + ∑ i : Fin 1, quatOuter (vec i (f i)) (vec i (f i)))) =
      negFlipPoly 2 (mvLine (((List.finRange 1).map Fin.succ).foldr
        (fun k q => q + MvPolynomial.pderiv k q) (qdetMvPoly 0 (Fin.cons 1 H))) 0 0) ∧
      (negFlipPoly 2 (Polynomial.X ^ 2 - 1)).eval 3 = 8 ∧
      evalZeroVar 0 (X 0 + MvPolynomial.C 2 : MvPolynomial (Fin 1) ℝ) = MvPolynomial.C 2 ∧
      oneAddZeroLM 0 (X 0 + MvPolynomial.C 2 : MvPolynomial (Fin 1) ℝ) = MvPolynomial.C 3 := by
  intro prob vec H
  have hB₀ : IsQuatHerm (0 : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) := by
    simpa using isQuatHerm_smul (0 : ℝ) (isQuatHerm_one 2)
  have hexp := expect_qdetCharPoly_eq_fold hB₀ prob (fun _ => by simp [prob]) vec
  have hfold := mvLine_listOneAddZero_eq_foldr ((List.finRange 1).map Fin.succ)
    (by decide) (by decide) (qdetMvPoly 0 (Fin.cons 1 H))
  have hflip := (negFlipPoly_spec 2 (p := Polynomial.X ^ 2 - 1)
    (by simpa using (Polynomial.monic_X_pow 2).sub_of_left (by simp))
    (by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp),
      Polynomial.natDegree_X_pow])).2.2 3
  rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hflip
  norm_num at hflip
  refine ⟨hexp.trans (congrArg (negFlipPoly 2) hfold), hflip, ?_, ?_⟩
  · simp [evalZeroVar]
  · simp only [oneAddZeroLM, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, Derivation.coeFn_coe, map_add, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_C, add_zero, evalZeroVar, MvPolynomial.aeval_X, ↓reduceIte, map_one,
      MvPolynomial.algHom_C, zero_add, MvPolynomial.algebraMap_eq]
    rw [← MvPolynomial.C_1, ← map_add]; norm_num

/--
info: 'Cslib.QuatMatrix.mvLine_listOneAddZero_eq_foldr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.mvLine_listOneAddZero_eq_foldr

/--
info: 'Cslib.QuatMatrix.oneAddZeroLM_qdetMvPoly_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.oneAddZeroLM_qdetMvPoly_sum

/--
info: 'Cslib.QuatMatrix.negFlipPoly_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.negFlipPoly_spec

/--
info: 'Cslib.QuatMatrix.expect_qdetCharPoly_eq_fold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.expect_qdetCharPoly_eq_fold

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.QuaternionicExpectation
