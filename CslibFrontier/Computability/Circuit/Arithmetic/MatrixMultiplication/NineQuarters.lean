/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Round
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Characteristic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The matrix multiplication exponent is at most `9/4`

Over every field and for each `ε > 0`, square matrix multiplication has circuits of size
`O(n ^ (9/4 + ε))`. The outputs are formal identities in the matrix entries. The original
complex upper bound is due to [OpenAI][OpenAI2026MatrixMultiplication], Theorem 1.1.
[Lü][Lu2026] gave a separation by interpolation in arbitrary characteristic, and
[Amanov, van den Berg and Zuiddam][AmanovVanDenBergZuiddam2026], Theorem 1.1, proved
the upper bound over every field. Their rank exponent equals the formal division-free circuit
exponent used here by `omega_eq_rankExponent`.

The proof uses the polynomial packings of [Pass][Pass2026], Theorem 1.1. In an algebraic closure,
distinct field elements supply the interpolation grids for polynomial products, separation of the
left inputs (Lemma 3.4), and Bini's conversion (Lemma 2.4). The round (Lemma 4.2) gives a finite
rank identity below every exponent greater than `9/4` (Theorem 4.3 and Corollary 4.4).
Block recursion and invariance of the exponent under field extension give the result over the
base field. Addition, multiplication and constant gates each cost one. Pass's integer algorithm
and its bit complexity use additional arguments in §4.3.

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.admissibleExponent_nine_quarters`
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega_le_nine_quarters`

## References

* [R. Pass, *Matrix Multiplication from Polynomial Packings: A Constructive and Elementary
  Proof of ω ≤ 9/4*][Pass2026], Theorem 1.1
* [A. Amanov, M. van den Berg and J. Zuiddam, *Multiplying matrices via polynomials*]
  [AmanovVanDenBergZuiddam2026], Theorem 1.1
* [H. Lü, *Polynomial Separation of a Shared Tensor Leg and Matrix Multiplication in Arbitrary
  Characteristic*][Lu2026]
* [OpenAI, *An Upper Bound of 9/4 for the Matrix Multiplication
  Exponent*][OpenAI2026MatrixMultiplication]
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor

variable (K : Type*) [Field K]

/-- **The matrix multiplication exponent is at most `9/4` over every field**
([Amanov, van den Berg and Zuiddam][AmanovVanDenBergZuiddam2026], Theorem 1.1). -/
theorem omega_le_nine_quarters : omega K ≤ 9 / 4 := by
  rw [← omega_eq_of_algebra K (AlgebraicClosure K)]
  by_contra! h
  obtain ⟨n, r, hn, hs, hr⟩ := exists_rank_mm_lt_rpow (K := AlgebraicClosure K) h
  exact lt_irrefl _ ((omega_lt_iff_exists_rank _).mpr ⟨n, r, hn, hr, hs⟩)

/-- Over every field, for each `ε > 0` square matrix multiplication admits nonuniform circuits
of size `O(n ^ (9/4 + ε))` computing the product as formal polynomials. -/
theorem admissibleExponent_nine_quarters : AdmissibleExponent K (9 / 4) :=
  admissibleExponent_iff_omega_le.mpr (omega_le_nine_quarters K)

end Cslib.Circuits.Arithmetic.MatrixMultiplication
