/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

-- The executable example unfolds the evaluator and its term fold.
import all CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial

/-! Checked binary-field constraint evaluation and powering with a binary exponent. -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPBinaryFieldPolynomial

open Cslib Cslib.BinaryField Turing.MultiTapeTM

-- In GF(4), at variables X and 1, evaluate x₀² + x₁ + 1 + x₃₀₀.
-- The absent variable contributes zero and X² reduces to X + 1.
example :
    evalPolynomialWords (powerMulTable [true, true, true])
      [⟨[true], [0, 0]⟩, ⟨[true], [1]⟩, ⟨[true], []⟩, ⟨[true], [300]⟩]
      [[false, true], [true]] = [true, true] := rfl

-- Over GF(4), X has order three and 2^40 + 1 has remainder two. The high coordinate in
-- the supplied word is ignored. The empty word to exponent zero gives the unit word.
example :
    let table := powerMulTable [true, true, true]
    powerWordBinary table [false, true, true] (2 ^ 40 + 1) = [true, true] ∧
      powerWordBinary table [] 0 = [true] := by
  decide +kernel

example : ComputableInPolyTime
    (fun e => powerWordBinary (powerMulTable [true, true, true]) [false, true] e)
    encNat encBits := by
  fun_prop

end CslibFrontierTests.PCPBinaryFieldPolynomial
