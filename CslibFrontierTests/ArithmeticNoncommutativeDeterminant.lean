/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.DeterminantBounds

/-!
# The non-commutative determinant and permanent

For `n = 2` the variable `2 * i + j` of `FreeAlgebra ℚ (Fin (2 * 2))` is the entry `(i, j)`, the
non-commutative permanent is `x₀ x₃ + x₁ x₂` and the determinant is `x₀ x₃ - x₁ x₂`, the factors in
row order. The word `x₂ x₁` has coefficient `0` in both, and with commuting variables the
determinant is `x₀ x₃ - x₁ x₂` of the generic matrix. The matrix `M_{1,1}` has rank `2 = C(2, 1)`,
so the least size of an ABP for either is `2 ^ 2`, and the formulas `x₀ x₃ + x₁ x₂` and
`x₀ x₃ + (-1) (x₁ x₂)` have `4` and `5` leaves, against the bound `2 ^ 2 ≤ 2 * ℓ`. The determinant
differs from the permanent but is weakly equivalent to it.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ArithmeticNoncommutativeDeterminant

open Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.Circuits.Formula
  Equiv FreeAlgebra

/-- The permanent of a `2 × 2` matrix, the factors in row order. -/
private theorem noncommPermanent_two :
    noncommPermanent ℚ 2 = ι ℚ (0 : Fin (2 * 2)) * ι ℚ 3 + ι ℚ 1 * ι ℚ 2 := by
  have h : (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide +kernel
  have e00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin (2 * 2)) := by decide
  have e11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = (3 : Fin (2 * 2)) := by decide
  have e01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin (2 * 2)) := by decide
  have e10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = (2 : Fin (2 * 2)) := by decide
  rw [noncommPermanent, h, Finset.sum_pair (by decide)]
  simp [FreeMonoid.ofFn, List.ofFn_succ, e00, e11, e01, e10]

/-- The determinant of a `2 × 2` matrix, the factors in row order. -/
private theorem cayleyDeterminant_two :
    cayleyDeterminant ℚ 2 = ι ℚ (0 : Fin (2 * 2)) * ι ℚ 3 - ι ℚ 1 * ι ℚ 2 := by
  have h : (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide +kernel
  have e00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin (2 * 2)) := by decide
  have e11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = (3 : Fin (2 * 2)) := by decide
  have e01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin (2 * 2)) := by decide
  have e10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = (2 : Fin (2 * 2)) := by decide
  rw [cayleyDeterminant, h, Finset.sum_pair (by decide)]
  simp [FreeMonoid.ofFn, List.ofFn_succ, e00, e11, e01, e10, sub_eq_add_neg]

/-- The word of the transposition is `x₁ x₂`, and the determinant has coefficient `-1` there. -/
example : coeff (FreeMonoid.ofFn (permWord (swap (0 : Fin 2) 1))) (cayleyDeterminant ℚ 2) =
    -1 := by
  rw [coeff_cayleyDeterminant_permWord, Perm.sign_swap (by decide)]
  simp

example : coeff (FreeMonoid.ofFn (permWord (swap (0 : Fin 2) 1))) (noncommPermanent ℚ 2) = 1 :=
  coeff_noncommPermanent_permWord _

/-- The word `x₂ x₁`, in column order. -/
private def colWord : FreeMonoid (Fin (2 * 2)) := FreeMonoid.ofList [2, 1]

/-- The word `x₂ x₁` is the word of no permutation: its coefficient is `0` in both. -/
private theorem forall_ne_colWord : ∀ σ : Perm (Fin 2), FreeMonoid.ofFn (permWord σ) ≠ colWord :=
  fun σ h => by
  have h0 := congrArg (fun w : FreeMonoid (Fin (2 * 2)) => w.toList[0]?) h
  have : finProdFinEquiv ((0 : Fin 2), σ 0) = 2 := by
    simpa [colWord, FreeMonoid.ofFn, List.ofFn_succ] using h0
  generalize σ 0 = a at this
  revert a
  decide

example : coeff colWord (noncommPermanent ℚ 2) = 0 :=
  coeff_noncommPermanent_of_forall_ne forall_ne_colWord

example : coeff colWord (cayleyDeterminant ℚ 2) = 0 :=
  coeff_cayleyDeterminant_of_forall_ne forall_ne_colWord

/-- With commuting variables the determinant of the generic `2 × 2` matrix is `x₀ x₃ - x₁ x₂`. -/
example : FreeAlgebra.lift ℚ (MvPolynomial.X : Fin (2 * 2) → MvPolynomial (Fin (2 * 2)) ℚ)
    (cayleyDeterminant ℚ 2) =
      MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 := by
  rw [lift_X_cayleyDeterminant, Matrix.det_fin_two]
  simp [genericMatrix]
  rfl

/-! ### Weak equivalence -/

/-- The determinant and the permanent are different polynomials that are weakly equivalent. -/
example : cayleyDeterminant ℚ 2 ≠ noncommPermanent ℚ 2 ∧
    WeaklyEquivalent (cayleyDeterminant ℚ 2) (noncommPermanent ℚ 2) := by
  refine ⟨fun h => ?_, weaklyEquivalent_cayleyDeterminant_noncommPermanent⟩
  have := congrArg (coeff (FreeMonoid.ofFn (permWord (swap (0 : Fin 2) 1)))) h
  rw [coeff_cayleyDeterminant_permWord, coeff_noncommPermanent_permWord,
    Perm.sign_swap (by decide)] at this
  norm_num at this

/-- Weak equivalence is symmetric and transitive: the permanent is weakly equivalent to itself
through the determinant. -/
example : WeaklyEquivalent (noncommPermanent ℚ 2) (noncommPermanent ℚ 2) :=
  (weaklyEquivalent_cayleyDeterminant_noncommPermanent (K := ℚ) (n := 2)).symm.trans
    weaklyEquivalent_cayleyDeterminant_noncommPermanent

/-! ### Ranks -/

example : (nisanMatrix 1 (2 - 1) (noncommPermanent ℚ 2)).rank = 2 := by
  simpa using rank_nisanMatrix_noncommPermanent (K := ℚ) (n := 2) (k := 1) (by norm_num)

example : (nisanMatrix 1 (2 - 1) (cayleyDeterminant ℚ 2)).rank = 2 := by
  simpa using rank_nisanMatrix_cayleyDeterminant (K := ℚ) (n := 2) (k := 1) (by norm_num)

/-! ### Algebraic branching programs -/

example : IsLeast {s | ∃ A : NoncommABP ℚ (Fin (2 * 2)) 2,
    A.polynomial = noncommPermanent ℚ 2 ∧ A.size = s} 4 := by
  simpa using NoncommABP.isLeast_size_noncommPermanent (K := ℚ) (n := 2) (by norm_num)

example : IsLeast {s | ∃ A : NoncommABP ℚ (Fin (2 * 2)) 2,
    A.polynomial = cayleyDeterminant ℚ 2 ∧ A.size = s} 4 := by
  simpa using NoncommABP.isLeast_size_cayleyDeterminant (K := ℚ) (n := 2) (by norm_num)

example : IsLeast {s | ∃ P : LabelledBP (NoncommAffineForm ℚ (Fin (2 * 2))) s,
    P.value NoncommAffineForm.value = noncommPermanent ℚ 2} 4 := by
  simpa using LabelledBP.isLeast_nodes_noncommPermanent (K := ℚ) (n := 2) (by norm_num)

example : IsLeast {s | ∃ P : LabelledBP (NoncommAffineForm ℚ (Fin (2 * 2))) s,
    P.value NoncommAffineForm.value = cayleyDeterminant ℚ 2} 4 := by
  simpa using LabelledBP.isLeast_nodes_cayleyDeterminant (K := ℚ) (n := 2) (by norm_num)

/-! ### Formulas -/

private abbrev F4 := Formula (arithSignature ℚ) (2 * 2)

private def add (a b : F4) : F4 := .gate ArithOp.add ![a, b]

private def mul (a b : F4) : F4 := .gate ArithOp.mul ![a, b]

private def x (i : Fin (2 * 2)) : F4 := .input i

private def negOne : F4 := .gate (ArithOp.const (-1 : ℚ)) ![]

/-- The formula `x₀ x₃ + x₁ x₂` for the permanent of a `2 × 2` matrix. -/
private def permF : F4 := add (mul (x 0) (x 3)) (mul (x 1) (x 2))

/-- The formula `x₀ x₃ + (-1) (x₁ x₂)` for the determinant of a `2 × 2` matrix. -/
private def detF : F4 := add (mul (x 0) (x 3)) (mul negOne (mul (x 1) (x 2)))

private theorem noncommPolynomial_permF : permF.noncommPolynomial = noncommPermanent ℚ 2 := by
  rw [noncommPermanent_two]
  simp [permF, add, mul, x]

private theorem noncommPolynomial_detF : detF.noncommPolynomial = cayleyDeterminant ℚ 2 := by
  rw [cayleyDeterminant_two]
  simp [detF, add, mul, x, negOne, sub_eq_add_neg]

example : permF.leafCount = 4 ∧ detF.leafCount = 5 := by decide +kernel

/-- The permanent formula has `2 ^ 2 ≤ 2 * ℓ`, the number of leaves being `4`. -/
example : 2 ^ 2 ≤ 2 * permF.leafCount :=
  two_pow_le_two_mul_leafCount_of_weaklyEquivalent_noncommPermanent permF
    (noncommPolynomial_permF ▸ WeaklyEquivalent.refl _)

example : 2 ^ 2 ≤ 2 * detF.leafCount :=
  two_pow_le_two_mul_leafCount_of_weaklyEquivalent_cayleyDeterminant detF
    (noncommPolynomial_detF ▸ WeaklyEquivalent.refl _)

/-- The same in operation nodes: the permanent formula has three. -/
example : permF.size = 3 ∧ 2 ^ 2 ≤ 2 * permF.size + 2 :=
  ⟨by decide +kernel, two_pow_le_two_mul_size_add_two_of_weaklyEquivalent_noncommPermanent permF
    (noncommPolynomial_permF ▸ WeaklyEquivalent.refl _)⟩

example : 2 ^ 2 ≤ 2 * detF.size + 2 :=
  two_pow_le_two_mul_size_add_two_of_weaklyEquivalent_cayleyDeterminant detF
    (noncommPolynomial_detF ▸ WeaklyEquivalent.refl _)

end CslibFrontierTests.ArithmeticNoncommutativeDeterminant
