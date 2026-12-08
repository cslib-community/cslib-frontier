/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

-- The executable example unfolds the evaluator and its term fold.
import all CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial

/-! A checked binary-field constraint evaluation with repeated and absent variables. -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPBinaryFieldPolynomial

open Cslib.BinaryField

-- In GF(4), at variables X and 1, evaluate x₀² + x₁ + 1 + x₃₀₀.
-- The absent variable contributes zero and X² reduces to X + 1.
example :
    evalPolynomialWords (powerMulTable [true, true, true])
      [⟨[true], [0, 0]⟩, ⟨[true], [1]⟩, ⟨[true], []⟩, ⟨[true], [300]⟩]
      [[false, true], [true]] = [true, true] := rfl

end CslibFrontierTests.PCPBinaryFieldPolynomial
