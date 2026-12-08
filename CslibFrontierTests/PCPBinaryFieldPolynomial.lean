/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

-- The executable example unfolds the evaluator and its term fold.
import all CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial
import CslibFrontier.Computability.PolyTime.BinaryFieldInterpolation
import Mathlib.Tactic.FinCases

/-! A checked binary-field constraint evaluation with repeated and absent variables, and
interpolation with a missing value. -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPBinaryFieldPolynomial

open Cslib Cslib.BinaryField

-- In GF(4), at variables X and 1, evaluate x₀² + x₁ + 1 + x₃₀₀.
-- The absent variable contributes zero and X² reduces to X + 1.
example :
    evalPolynomialWords (powerMulTable [true, true, true])
      [⟨[true], [0, 0]⟩, ⟨[true], [1]⟩, ⟨[true], []⟩, ⟨[true], [300]⟩]
      [[false, true], [true]] = [true, true] := rfl

-- Interpolate at zero and the generator of GF(4), then evaluate at the generator by Horner.
-- The missing second value defaults to zero.
example :
    fieldOfBits (modulusBasis [true, true]) (evalCoefficientWords [true, true]
      (interpolateWords [true, true] [[], [false, true]] [[true]]) [false, true]) = 0 := by
  let _ : Fact (Irreducible (polyOfBits ([true, true] ++ [true]))) := ⟨by
    change Irreducible (polyOfBits (7 : ℕ).bits)
    rw [polyOfBits_bits]
    exact (isIrreducibleCode_iff 7).mp (by decide)⟩
  have hnodes : Function.Injective (fun i : Fin 2 =>
      fieldOfBits (modulusBasis [true, true]) ([[], [false, true]].getD i [])) := by
    intro i j hij
    have hcoord := congrArg (fun x => (modulusBasis [true, true]).repr x (1 : Fin 2)) hij
    rw [repr_fieldOfBits, repr_fieldOfBits] at hcoord
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact ((by decide : ¬ _) hcoord).elim
  have heval := eval_interpolateWords [true, true] [[], [false, true]] [[true]] hnodes 1
  change _ = fieldOfBits (modulusBasis [true, true]) [] at heval
  rw [fieldOfBits_nil] at heval
  rw [fieldOfBits_evalCoefficientWords]
  exact heval

end CslibFrontierTests.PCPBinaryFieldPolynomial
