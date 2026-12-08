/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Formula

/-!
# Non-commutative formulas

The formula `x₀ x₀ + x₁ x₁` over two variables computes the palindrome `Pal_2`. It has four leaves
and three operation nodes, some homogeneous layered ABP of at most `2 * (4 + 1)` vertices computes
it (Nisan's Lemma 1.1), and its non-commutative polynomial is that of the circuit of the formula.
The formula `x₀ (x₀ x₀ + x₁ x₁) x₀ + x₁ (x₀ x₀ + x₁ x₁) x₁` for `Pal_4` has twelve leaves. A
constant counts as a leaf of `Formula.leafCount` but not of `Formula.leafSize`.
-/

set_option linter.privateModule false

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

example : pal2.leafCount = 4 ∧ pal2.size = 3 := by decide +kernel

example : pal4.leafCount = 12 := by decide +kernel

/-- A constant is a leaf of `leafCount` but not of `leafSize`: `x₀ * 2` has two leaves and one input
leaf. -/
private def const2 : F2 := .gate (ArithOp.const (2 : ℚ)) Fin.elim0

example : (mul (x 0) const2).leafCount = 2 ∧ (mul (x 0) const2).leafSize = 1 := by
  simp [mul, x, const2, ArithOp.arity, Fin.sum_univ_two]

/-- Nisan's Lemma 1.1 on the formula for `Pal_2`: some homogeneous layered ABP of degree `2`
with at most `2 * (4 + 1)` vertices computes it. -/
example : ∃ A : NoncommABP ℚ (Fin 2) 2,
    A.polynomial = palindrome ℚ (Fin 2) 1 ∧ A.size ≤ 2 * (pal2.leafCount + 1) := by
  have h : pal2.noncommPolynomial.IsHomogeneous 2 := by
    rw [noncommPolynomial_pal2]
    exact isHomogeneous_palindrome
  simpa [noncommPolynomial_pal2] using exists_noncommABP_size_le pal2 h (by norm_num)

end CslibFrontierTests.ArithmeticNoncommutativeFormula
