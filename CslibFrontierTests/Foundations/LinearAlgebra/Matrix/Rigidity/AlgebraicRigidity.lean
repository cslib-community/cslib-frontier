/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.AlgebraicRigidity
import Mathlib.Tactic.NormNum

open Matrix

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.Rigidity.AlgebraicRigidity

/-- Concrete non-vacuity check for `Matrix.sqrtPrimeMatrix` and
    `Matrix.le_rigidity_sqrtPrimeMatrix` over `ℝ`. -/
example : (4 : ℕ) ≤ (sqrtPrimeMatrix ℝ 2).rigidity 0 := by
  have h := le_rigidity_sqrtPrimeMatrix ℝ 2 0
  exact h

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.Rigidity.AlgebraicRigidity
