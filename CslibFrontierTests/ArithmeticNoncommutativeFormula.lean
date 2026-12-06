/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Formula

/-!
# Non-commutative formulas

The formula `x₀ x₀ + x₁ x₁` over two variables computes the palindrome `Pal_2`. It has four leaves,
so a formula for `Pal_2` has at least `2 ^ 1 / 2` leaves, some homogeneous layered ABP of at most
`2 * (4 + 1)` vertices computes it, and its non-commutative polynomial is that of the circuit of the
formula. The formula `x₀ (x₀ x₀ + x₁ x₁) x₀ + x₁ (x₀ x₀ + x₁ x₁) x₁` for `Pal_4` has twelve
leaves, against the lower bound `2 ^ 2 / 2`; a formula for `Pal_{2m}` over two variables needs
`2 ^ m / 2` leaves, and the formula with that shape doubles its leaves at every step.
-/

namespace CslibFrontierTests.ArithmeticNoncommutativeFormula

open Cslib.Automata.Weighted Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.Circuits.Formula
  FreeAlgebra

private abbrev F2 := Formula (arithSignature ℚ) 2

private def add (a b : F2) : F2 := .gate ArithOp.add ![a, b]

private def mul (a b : F2) : F2 := .gate ArithOp.mul ![a, b]

private def x (i : Fin 2) : F2 := .input i

private theorem noncommPolynomial_add' (a b : F2) :
    (add a b).noncommPolynomial = a.noncommPolynomial + b.noncommPolynomial := by
  simp [add]

private theorem noncommPolynomial_mul' (a b : F2) :
    (mul a b).noncommPolynomial = a.noncommPolynomial * b.noncommPolynomial := by
  simp [mul]

private theorem noncommPolynomial_x (i : Fin 2) : (x i).noncommPolynomial = ι ℚ i := by
  simp [x]

/-- The palindrome `Pal_2 = x₀ x₀ + x₁ x₁`. -/
private def pal2 : F2 := add (mul (x 0) (x 0)) (mul (x 1) (x 1))

/-- The palindrome `Pal_4 = ∑_i x_i Pal_2 x_i`. -/
private def pal4 : F2 := add (mul (mul (x 0) pal2) (x 0)) (mul (mul (x 1) pal2) (x 1))

private theorem noncommPolynomial_pal2 : pal2.noncommPolynomial = palindrome ℚ (Fin 2) 1 := by
  rw [palindrome_succ, palindrome_zero, Fin.sum_univ_two]
  simp [pal2, noncommPolynomial_add', noncommPolynomial_mul', noncommPolynomial_x]

private theorem noncommPolynomial_pal4 : pal4.noncommPolynomial = palindrome ℚ (Fin 2) 2 := by
  rw [palindrome_succ, Fin.sum_univ_two]
  simp [pal4, noncommPolynomial_add', noncommPolynomial_mul', noncommPolynomial_x,
    noncommPolynomial_pal2, mul_assoc]

example : pal2.leaves = 4 ∧ pal2.size = 3 := by decide +kernel

example : pal4.leaves = 12 := by decide +kernel

/-- A formula for `Pal_2` has `2 ^ 1 ≤ 2 * ℓ`; the real number of leaves is `4`. -/
example : 2 ^ 1 ≤ 2 * pal2.leaves :=
  pow_le_two_mul_leaves_of_eq_palindrome pal2 noncommPolynomial_pal2

/-- The formula for `Pal_4` obeys the bound `2 ^ 2 ≤ 2 * 12`, and the bound in operation nodes. -/
example : 2 ^ 2 ≤ 2 * pal4.size + 2 :=
  pow_le_two_mul_size_add_two_of_eq_palindrome pal4 noncommPolynomial_pal4

/-- Nisan's Lemma 1.1 on the formula for `Pal_2`: some homogeneous layered ABP of degree `2`
with at most `2 * (4 + 1)` vertices computes it. -/
example : ∃ A : NoncommABP ℚ (Fin 2) 2,
    A.polynomial = palindrome ℚ (Fin 2) 1 ∧ A.size ≤ 2 * (pal2.leaves + 1) := by
  have h : pal2.noncommPolynomial.IsHomogeneous 2 := by
    rw [noncommPolynomial_pal2]
    exact isHomogeneous_palindrome
  have h0 : pal2.noncommPolynomial ≠ 0 := by
    rw [noncommPolynomial_pal2]
    exact palindrome_ne_zero
  simpa [noncommPolynomial_pal2] using exists_noncommABP_size_le pal2 h h0 (by norm_num)

/-- Every Nisan matrix of the formula for `Pal_2` has rank at most `2 * 4`. -/
example : (nisanMatrix 1 1 pal2.noncommPolynomial).rank ≤ 2 * 4 :=
  rank_nisanMatrix_le_two_mul_leaves pal2 1 1

/-- In operation nodes: the coefficients of the formula for `Pal_2` (three operation nodes) are the
series of a linear representation of dimension `2 * 3 + 2`, and the ranks of its Nisan matrices add
up to at most `2 * 3 + 2`. -/
example : RatLe (2 * pal2.size + 2) fun o : List (Fin 2) =>
    coeff (FreeMonoid.ofList o) pal2.noncommPolynomial :=
  ratLe_coeff_noncommPolynomial_size pal2

example : ∑ k ∈ Finset.range (2 + 1), (nisanMatrix k (2 - k) pal2.noncommPolynomial).rank ≤
    2 * pal2.size + 2 := by
  refine sum_rank_nisanMatrix_le_two_mul_size_add_two pal2 ?_
  rw [noncommPolynomial_pal2]
  exact isHomogeneous_palindrome

/-- The circuit of a formula has the polynomial of the formula. -/
example : pal2.toCircuit.noncommPolynomial 0 = palindrome ℚ (Fin 2) 1 := by
  rw [noncommPolynomial_toCircuit, noncommPolynomial_pal2]

end CslibFrontierTests.ArithmeticNoncommutativeFormula
