/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal
import CslibFrontier.Foundations.Data.Matrix.Permanent
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for `CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal`

Concrete non-vacuity and boundary witnesses covering:

* Exact border determinantal complexity `borderDeterminantalComplexity (genericMatrix ℚ 2).permanent
  = 2`, and the Landsberg–Manivel–Ressayre lower bound `n² ≤ 2 · borderDeterminantalComplexity`
  over `ℚ` (characteristic zero) and `ZMod 5` (`2! ≠ 0`, ruling out size `4` for `perm₃`).
* Sharp characteristic-2 witness over `ZMod 2`: `borderDeterminantalComplexity
  (genericMatrix (ZMod 2) 3).permanent ≤ 3`, violating `3² ≤ 2 · 3` where `(3 - 1)! = 0`.
* Landsberg–Manivel–Ressayre `3 × 3` boundary witness `lmrBoundaryPoly ℚ` (`P_Λ`): genuine `X⁻¹`
  pole in `lmrBoundaryMatrix ℚ 0 1`, exact cancellation `det B(X) = P_Λ + X² · det S`, exact
  `borderDeterminantalComplexity (lmrBoundaryPoly ℚ) = 3`, and Laurent-polynomial truncation.
* Smooth-zero Hessian bound applied to a concrete quadratic polynomial `X 0 * X 1 - X 2 * X 3`
  at the smooth zero `(1, 0, 0, 0)`, plus border-formula universality.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.BorderDeterminantal

open Cslib.Circuits.Arithmetic MvPolynomial
open scoped LaurentSeries LaurentPolynomial

/-! ### 1. Landsberg–Manivel–Ressayre bounds over `ℚ` and `ZMod 5` -/

private theorem hasDetRep_perm2 :
    HasDeterminantalRepresentation (genericMatrix ℚ 2).permanent 2 := by
  refine ⟨!![X 0, -X 1; X 2, X 3], fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [totalDegree_neg]
  · rw [Matrix.det_fin_two_of, Matrix.permanent_succ_row_zero, Fin.sum_univ_two,
      Matrix.permanent_succ_row_zero, Matrix.permanent_succ_row_zero, Fin.sum_univ_one,
      Fin.sum_univ_one]
    simp [Matrix.permanent, genericMatrix, finProdFinEquiv]

/-- `dc_bar(perm₂) = 2` over `ℚ`: upper bound from the exact `2 × 2` representation and lower
bound from Landsberg–Manivel–Ressayre. -/
example : borderDeterminantalComplexity (genericMatrix ℚ 2).permanent = 2 := by
  refine le_antisymm
    (borderDeterminantalComplexity_le hasDetRep_perm2.hasBorderDeterminantalRepresentation) ?_
  refine le_borderDeterminantalComplexity_iff.2 fun m hm => ?_
  have := sq_le_two_mul_of_hasBorderDeterminantalRepresentation_permanent (K := ℚ) (by norm_num) hm
  exact_mod_cast (show 2 ≤ m by omega)

/-- Over `ℚ`, the `3 × 3` permanent has no border determinantal representation of size `4`, and
satisfies `5 ≤ dc_bar(perm₃) ≤ 7`. -/
example : ¬ HasBorderDeterminantalRepresentation (genericMatrix ℚ 3).permanent 4 := fun h => by
  have := sq_le_two_mul_of_hasBorderDeterminantalRepresentation_permanent (K := ℚ) (by norm_num) h
  omega

example : (5 : ℕ∞) ≤ borderDeterminantalComplexity (genericMatrix ℚ 3).permanent ∧
    borderDeterminantalComplexity (genericMatrix ℚ 3).permanent ≤ 7 := by
  refine ⟨le_borderDeterminantalComplexity_iff.2 fun m hm => ?_,
    (borderDeterminantalComplexity_le_determinantalComplexity _).trans
      (by simpa using determinantalComplexity_permanent_le (K := ℚ) 3)⟩
  have := sq_le_two_mul_of_hasBorderDeterminantalRepresentation_permanent (K := ℚ) (by norm_num) hm
  exact_mod_cast (show 5 ≤ m by omega)

private local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Over `ZMod 5` (`(3 - 1)! = 2 ≠ 0`), `3² ≤ 2 · dc_bar(perm₃)` still holds. -/
example :
    (3 : ℕ∞) ^ 2 ≤ 2 * borderDeterminantalComplexity (genericMatrix (ZMod 5) 3).permanent :=
  sq_le_two_mul_borderDeterminantalComplexity_permanent (by decide)

/-! ### 2. Sharp characteristic-2 witness -/

/-- Over `ZMod 2`, `(2 : ZMod 2) = 0`, so `dc_bar(perm₃) ≤ 3`, showing that `(n - 1)! ≠ 0`
cannot be dropped from the Landsberg–Manivel–Ressayre lower bound. -/
example : borderDeterminantalComplexity (genericMatrix (ZMod 2) 3).permanent ≤ 3 ∧
    ¬ 3 ^ 2 ≤ 2 * 3 ∧ (((3 - 1).factorial : ℕ) : ZMod 2) = 0 :=
  ⟨borderDeterminantalComplexity_permanent_le_of_two_eq_zero (by decide) 3, by omega, by decide⟩

/-! ### 3. Landsberg–Manivel–Ressayre `3 × 3` boundary witness `P_Λ` -/

/-- `lmrBoundaryMatrix ℚ 0 1` has a genuine `X⁻¹` pole, yet `det B(X) = P_Λ + X² · det S` cancels
every negative power of `X` and yields exact `dc_bar(P_Λ) = 3`. -/
example :
    (((lmrBoundaryMatrix ℚ 0 1).coeff (Finsupp.single 0 1)).coeff (-1)) = 1 ∧
    borderDeterminantalComplexity (lmrBoundaryPoly ℚ) = 3 :=
  ⟨lmrBoundaryMatrix_pole, borderDeterminantalComplexity_lmrBoundaryPoly⟩

/-- Laurent-polynomial truncation produces a matrix over `ℚ[T;T⁻¹]` for `lmrBoundaryPoly ℚ`. -/
example :
    ∃ A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 9) ℚ[T;T⁻¹]),
      (∀ i j, (A i j).totalDegree ≤ 1) ∧
        Approximates (MvPolynomial.map LaurentPolynomial.toLaurentSeries A.det)
          (lmrBoundaryPoly ℚ) :=
  hasBorderDeterminantalRepresentation_iff_exists_laurentPolynomial.1
    hasBorderDeterminantalRepresentation_lmrBoundaryPoly

/-! ### 4. Smooth-zero Hessian bound and border-formula universality -/

/-- Concrete smooth-zero Hessian bound on `q = X 0 * X 1 - X 2 * X 3` at `x₀ = ![1, 0, 0, 0]`:
any size-`m` border determinantal representation of `q` satisfies `(hessian x₀ q).rank ≤ 2 * m`. -/
example (m : ℕ) (h : HasBorderDeterminantalRepresentation
    (X 0 * X 1 - X 2 * X 3 : MvPolynomial (Fin 4) ℚ) m) :
    (hessian (![1, 0, 0, 0] : Fin 4 → ℚ) (X 0 * X 1 - X 2 * X 3 : MvPolynomial (Fin 4) ℚ)).rank ≤
      2 * m := by
  have hzero : eval (![1, 0, 0, 0] : Fin 4 → ℚ) (X 0 * X 1 - X 2 * X 3) = 0 := by
    simp
  have hsmooth : eval (![1, 0, 0, 0] : Fin 4 → ℚ)
      (pderiv (1 : Fin 4) (X 0 * X 1 - X 2 * X 3)) ≠ 0 := by
    simp [pderiv_X]
  exact rank_hessian_le_two_mul_of_hasBorderDeterminantalRepresentation h hzero hsmooth

/-- A size-`1` border formula `X 0 + X 1` over `ℚ⸨X⸩` gives `dc_bar(X 0 + X 1) ≤ 2`. -/
example :
    borderDeterminantalComplexity ((X 0 + X 1 : MvPolynomial (Fin 2) ℚ)) ≤ 2 := by
  let F : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℚ⸨X⸩) 2 :=
    .gate .add ![.input 0, .input 1]
  have hF : Approximates (F.eval (Cslib.Circuits.arithInterpretationWith ℚ⸨X⸩ C) X)
      (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) := by
    have hmap : F.eval (Cslib.Circuits.arithInterpretationWith ℚ⸨X⸩ C) X =
        MvPolynomial.map (HahnSeries.C : ℚ →+* ℚ⸨X⸩) (X 0 + X 1) := by
      simp [F, Cslib.Circuits.Formula.eval, Cslib.Circuits.arithInterpretationWith]
    rw [hmap]
    exact approximates_map_C _
  simpa [F, Cslib.Circuits.Formula.size, Fin.sum_univ_two, one_add_one_eq_two] using
    borderDeterminantalComplexity_le_of_approximates_formula F hF

/-- Mulmuley–Sohoni homogeneous padded characterization yields a homogeneous `2 × 2` linear-form
determinant approximating `perm₂` (padded to degree `2`). -/
example :
    ∃ B : Matrix (Fin 2) (Fin 2) (MvPolynomial (Option (Fin (2 * 2))) ℚ⸨X⸩),
      (∀ i j, (B i j).IsHomogeneous 1) ∧
        Approximates B.det (X none ^ (2 - 2) * rename some (genericMatrix ℚ 2).permanent) :=
  (hasBorderDeterminantalRepresentation_iff_exists_homogeneous_padded
    (isHomogeneous_permanent_genericMatrix 2) le_rfl).1
    hasDetRep_perm2.hasBorderDeterminantalRepresentation

end CslibFrontierTests.Computability.Circuit.Arithmetic.BorderDeterminantal
