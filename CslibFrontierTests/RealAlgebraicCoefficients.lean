/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.RealAlgebraic.CharacteristicCoefficients
import CslibFrontier.Computability.Complexity.RealAlgebraic.CoefficientEvaluation
import CslibFrontier.Computability.Complexity.RealAlgebraic.Controlled
import CslibFrontier.Computability.Complexity.RealAlgebraic.FormulaGateCoordinateEvaluation
import CslibFrontier.Computability.Complexity.RealAlgebraic.MultivariateCoefficients

/-!
# Edge-case tests for real-algebraic modular evaluators

Covers zero-variable grids, missing exponent entries, zero-modulus total evaluation,
and small characteristic-polynomial / trace-exponential boundary cases.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.RealAlgebraicCoefficients

open Cslib.Complexity.RealAlgebraic MvPolynomial Turing.MultiTapeTM

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

-- Zero-variable grid, unary coefficient extraction, degree overflow, and missing exponent default.
example : multivariateCoefficientResidue 5 0 [] (fun _ => 3) = 3 := rfl
example : coefficientResidue 5 1 (fun z => (2 * z + 3) % 5) = 2 := rfl
example : coefficientResidue 5 3 (fun z => (2 * z + 3) % 5) = 0 := rfl
example : multivariateCoefficientResidue 5 1 [] (fun z => (2 * z[0]?.getD 0 + 3) % 5) = 3 := rfl
example : (formulaWordGateKroneckerCoordinates (List.replicate 17 false) () 5 2 1
    (fun q => q.innerValue + 2 * q.outerValue + q.index)).take 2 = [0, 1] := rfl

-- Zero modulus is an admitted total-evaluator boundary input.
private noncomputable def coordinate :
    Controlled (fun _ : ℕ => X (0 : Fin 1) : ℕ → MvPolynomial (Fin 1) ℤ) encNat 0 :=
  Controlled.coordinate (.const 1) (fun _ => 0) (.const 0)

private noncomputable def powers :
    Controlled (fun w : ℕ => X (0 : Fin 1) ^ w) encNat 0 :=
  coordinate.pow id ComputableInPolyTime.id'

example : powers.evaluate (10, 0, [2]) = 1 := by
  simp [powers, Controlled.pow, powMod]

-- Trace logarithm/exponential boundary cases: zero slot, above dimension, empty matrix, 1×1 id.
example (t : ℕ) : traceLogarithmResidue 2 0 t = 0 := by simp [traceLogarithmResidue]
example (p : ℕ) (t : ℕ → ℕ) : traceExponentialCoefficient p 0 1 t = 0 := by
  simp [traceExponentialCoefficient]

example (t : ℕ → ℕ) : traceExponentialCoefficient 2 0 0 t = 1 := by
  have h := traceExponentialCoefficient_eq_charpoly
    (p := 2) (0 : Matrix (Fin 0) (Fin 0) (ZMod 2)) (by decide) 0 t
    (by intro k hk h; simp only [Fintype.card_fin] at h; omega)
  simpa [Matrix.charpoly_isEmpty, ZMod.val_one_eq_one_mod] using h

example : traceExponentialCoefficient 3 1 0 (fun _ => 1) = 2 := by
  have h := traceExponentialCoefficient_eq_charpoly
    (p := 3) (1 : Matrix (Fin 1) (Fin 1) (ZMod 3)) (by decide) 0 (fun _ => 1)
    (by intro k _ _; simp)
  simpa [Matrix.charpoly_one, ZMod.val_neg_one] using h

end CslibFrontierTests.RealAlgebraicCoefficients
