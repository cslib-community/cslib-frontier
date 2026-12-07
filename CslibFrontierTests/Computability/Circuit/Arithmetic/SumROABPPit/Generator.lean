/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Generator

/-!
# Tests for the Shpilka–Volkovich generator and simplex grid

Concrete tests for `lagrangeBasis`, `lagrangeScale`, `svGen`, `svGenEval`, `simplexFinset`,
`svHittingSet`, `aeval_svGen_ne_zero_of_low_support`, and `irreducible_f2Quad`.
-/

public section

namespace CslibFrontierTests.SumROABPPit.Generator

open Cslib.Circuits.Arithmetic.SumROABPPit MvPolynomial

/-- Sample evaluation points `(0, 1) : Fin 2 → ℚ`. -/
def sampleAlpha (i : Fin 2) : ℚ := (i : ℚ)

theorem sampleAlpha_injective : Function.Injective sampleAlpha := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [sampleAlpha]

example : lagrangeScale sampleAlpha 0 = -1 := by
  have h : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [lagrangeScale, h, Finset.prod_singleton]
  simp [sampleAlpha]

example : (lagrangeBasis sampleAlpha 0).eval (sampleAlpha 1) = 0 :=
  lagrangeBasis_eval_ne sampleAlpha (by decide)

example : (simplexFinset 2 2).card = 6 := by
  rw [card_simplexFinset]
  decide

example :
    (svHittingSet sampleAlpha 1 2 ({0, 1, 2} : Finset ℚ) Nat.cast).card ≤ 16 := by
  have h := card_svHittingSet_poly_bound sampleAlpha (K := 1) (D := 2) (d := 1)
    ({0, 1, 2} : Finset ℚ) Nat.cast (by omega) (by omega) (by omega) (by decide)
  simpa using h

example :
    MvPolynomial.aeval (fun i => MvPolynomial.map (algebraMap ℚ ℚ) (svGen sampleAlpha 2 i))
      (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hm : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ).coeff m ≠ 0 := by
    have hmul : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.monomial m 1 := by
      simp only [m, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul, MvPolynomial.coeff_monomial]
    simp
  have hsupp : m.support.card ≤ 2 :=
    (Finset.card_le_univ _).trans (by simp)
  exact aeval_svGen_ne_zero_of_low_support sampleAlpha_injective hm hsupp

example : Irreducible f2Quad := irreducible_f2Quad

example : f2Quad.eval 0 = 1 := by
  simp [f2Quad]

end CslibFrontierTests.SumROABPPit.Generator
