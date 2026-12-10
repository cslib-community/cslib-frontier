/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.ExplicitJustesen
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs

/-!
# Tests for Explicit Justesen Matroid Girth Lower Bound
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB

open Cslib.Circuits.Linear.MatroidGirthLB

/-- Test that explicit_punctured_justesen_girth can be instantiated for j = 25. -/
example :
    let j := 25
    let n := 15 * j * 2 ^ (3 * j - 3)
    ∃ (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      (7 * (n : ℝ)) / 600 ≤ (matroidGirth M : ℝ) := by
  exact @explicit_punctured_justesen_girth 25 (by decide)

end CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB
