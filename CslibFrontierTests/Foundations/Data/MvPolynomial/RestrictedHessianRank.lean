/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Data.MvPolynomial.RestrictedHessianRank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Restricted Hessian rank: concrete checks

Exercises `MvPolynomial.hessianBilin`, `MvPolynomial.hessianRestrict`,
`MvPolynomial.hessianRankOn`, `MvPolynomial.coordSubspace`, and the rank-drop and algebraic
bounds on `X 0 * X 1 : MvPolynomial (Fin 2) K` over `ℚ` and `ZMod 2`.
-/

public section

namespace CslibFrontierTests.RestrictedHessianRank

open MvPolynomial

/-- Evaluating `hessianBilin (X 0 * X 1)` on standard basis vectors over `ZMod 2`. -/
example :
    hessianBilin (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)) ![1, 0] ![0, 1] = 1 := by
  simp [hessianBilin, hessian_mul, Matrix.vecMulVec_apply, gradient, pderiv_X]

/-- Restricting `X 0 * X 1` to `coordSubspace ℚ {0}` drops the Hessian rank to `0`,
showing equality in `hessianRankOn_subspace_drop` (factor `2` is sharp). -/
example :
    hessianRankOn (coordSubspace ℚ ({0} : Set (Fin 2))) (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
      0 := by
  have hZero :
      hessianRestrict (coordSubspace ℚ ({0} : Set (Fin 2)))
        (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
    ext u v
    have hu1 : u.val 1 = 0 := u.property 1 (by simp)
    have hv1 : v.val 1 = 0 := v.property 1 (by simp)
    change hessianBilin (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) u.val v.val = 0
    simp only [hessianBilin, hessian_mul, hessian_X, eval_X, smul_zero, zero_add,
      Matrix.add_apply, Matrix.vecMulVec_apply, gradient, pderiv_X, Pi.single_apply,
      Fin.sum_univ_two, hu1, hv1]
    simp
  dsimp only [hessianRankOn]
  rw [hZero, LinearMap.range_zero, finrank_bot]

/-- Over `ZMod 2`, `hessianRankOn ⊤ (X 0 * X 1) = 2`, matching `hessianRankOn_mul_le_two`. -/
example :
    hessianRankOn (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2))
      (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)) = 2 := by
  have hLe : hessianRankOn (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2))
      (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)) ≤ 2 :=
    hessianRankOn_mul_le_two _ (by simp) (by simp)
  have hSurj : LinearMap.range
      (hessianRestrict (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2))
        (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2))) = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    refine ⟨⟨![φ ⟨![0, 1], trivial⟩, φ ⟨![1, 0], trivial⟩], trivial⟩, ?_⟩
    ext ⟨v, _⟩
    change hessianBilin (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2))
      ![φ ⟨![0, 1], trivial⟩, φ ⟨![1, 0], trivial⟩] v = φ ⟨v, trivial⟩
    have hV : (⟨v, trivial⟩ : (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2))) =
        v 0 • ⟨![1, 0], trivial⟩ + v 1 • ⟨![0, 1], trivial⟩ := by
      ext i; fin_cases i <;> simp
    rw [hV, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [hessianBilin, hessian_mul, hessian_X, eval_X, smul_zero, zero_add,
      Matrix.add_apply, Matrix.vecMulVec_apply, gradient, pderiv_X, Pi.single_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp [mul_comm, add_comm]
  refine le_antisymm hLe ?_
  dsimp only [hessianRankOn]
  rw [hSurj, finrank_top, Subspace.dual_finrank_eq, finrank_top, Module.finrank_fin_fun]

/-- Negation and cancellation check via `hessianRankOn_neg` and `hessianRankOn_zero`. -/
example :
    hessianRankOn (⊤ : Submodule ℚ (Fin 2 → ℚ))
      (-(X 0 * X 1) + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = 0 ∧
    hessianRankOn (⊤ : Submodule ℚ (Fin 2 → ℚ)) (-(X 0 * X 1) : MvPolynomial (Fin 2) ℚ) =
      hessianRankOn (⊤ : Submodule ℚ (Fin 2 → ℚ)) (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) := by
  refine ⟨?_, hessianRankOn_neg _ _⟩
  rw [neg_add_cancel]
  exact hessianRankOn_zero _

end CslibFrontierTests.RestrictedHessianRank
