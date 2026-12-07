/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Foundations.Quantum.SubsystemLocality

/-!
# Tests for SubsystemLocality

Tests exercising public definitions and theorems
in `CslibFrontier.Foundations.Quantum.SubsystemLocality`.
-/

namespace CslibFrontierTests.Quantum

open Cslib.Quantum

/-- Simple test ensuring `bravyiSubsystemConst`
is well-behaved and positive for valid parameters. -/
example : 0 < bravyiSubsystemConst 2 1 1 := by
  dsimp [bravyiSubsystemConst]
  omega

end CslibFrontierTests.Quantum
