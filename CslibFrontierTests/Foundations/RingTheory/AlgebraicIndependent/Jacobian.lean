/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.Jacobian

/-!
# Tests for `CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.Jacobian`

Concrete instances exercising `MvPolynomial.jacobianMatrix`, `MvPolynomial.totalDegree_pderiv_lt`,
`MvPolynomial.eq_rename_some_of_forall_none_eq_zero`, and
`MvPolynomial.algebraicIndependent_iff_exists_jacobian_minor_ne_zero` over `ℚ`.
-/

public section

namespace CslibFrontierTests.Foundations.RingTheory.AlgebraicIndependent.Jacobian

open MvPolynomial

/-- The elementary symmetric polynomials `X 0 + X 1` and `X 0 * X 1` are algebraically
independent over `ℚ` by Jacobi's Jacobian criterion. -/
example :
    AlgebraicIndependent ℚ
      ![(X 0 + X 1 : MvPolynomial (Fin 2) ℚ), X 0 * X 1] := by
  rw [algebraicIndependent_iff_exists_jacobian_minor_ne_zero]
  refine ⟨Function.Embedding.refl (Fin 2), ?_⟩
  have hdet :
      ((jacobianMatrix ![(X 0 + X 1 : MvPolynomial (Fin 2) ℚ), X 0 * X 1]).submatrix id
        (Function.Embedding.refl (Fin 2))).det = X 0 - X 1 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, Function.Embedding.refl_apply, jacobianMatrix,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, pderiv_X,
      Pi.single_apply, Fin.reduceEq, ↓reduceIte, add_zero, zero_add, Derivation.leibniz,
      smul_eq_mul, mul_one, mul_zero]
    ring
  rw [hdet]
  intro h0
  have hval := congrArg (aeval ![1, (0 : ℚ)]) h0
  simp at hval

/-- The pair `(X 0, X 0 ^ 2)` in two variables is algebraically dependent over `ℚ` since every
`2 × 2` Jacobian minor vanishes. -/
example :
    ¬ AlgebraicIndependent ℚ
      ![(X 0 : MvPolynomial (Fin 2) ℚ), X 0 ^ 2] := by
  rw [algebraicIndependent_iff_exists_jacobian_minor_ne_zero]
  rintro ⟨ι, hdet⟩
  apply hdet
  rw [Matrix.det_fin_two]
  have h01 : ι 0 ≠ ι 1 := fun h => absurd (ι.injective h) (by decide)
  have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by
    rcases x with ⟨k, hk⟩
    match k with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
  rcases hfin2 (ι 0) with h0 | h0 <;> rcases hfin2 (ι 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) h01
  · simp [jacobianMatrix, pderiv_X, h0, h1]
  · simp [jacobianMatrix, pderiv_X, h0, h1]
  · exact absurd (h0.trans h1.symm) h01

/-- Differentiating `X 0 ^ 2` strictly decreases `totalDegree`. -/
example :
    (pderiv (0 : Fin 2) (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ)).totalDegree <
      (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).totalDegree := by
  refine totalDegree_pderiv_lt ?_
  intro h0
  have hval := congrArg (aeval (fun _ => (1 : ℚ))) h0
  simp at hval

/-- A polynomial in `Option (Fin 1)` without `none` lies in the image of `rename some`. -/
example :
    ∃ g' : MvPolynomial (Fin 1) ℚ,
      rename some g' = (X (some 0) + C 1 : MvPolynomial (Option (Fin 1)) ℚ) := by
  refine eq_rename_some_of_forall_none_eq_zero fun d hd => ?_
  rcases Finset.mem_union.mp (support_add hd) with hX | hC
  · rw [support_X, Finset.mem_singleton] at hX
    subst hX
    simp
  · rw [mem_support_iff, coeff_C] at hC
    split_ifs at hC with hd0
    · subst hd0
      simp
    · exact absurd rfl hC

end CslibFrontierTests.Foundations.RingTheory.AlgebraicIndependent.Jacobian
