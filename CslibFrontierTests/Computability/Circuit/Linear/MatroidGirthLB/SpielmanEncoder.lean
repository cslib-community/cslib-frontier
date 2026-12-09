/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.SpielmanEncoder

/-!
# Tests for Spielman Encoder
-/

namespace Cslib.Circuits.Linear.MatroidGirthLB.Tests

/-- Smoke test for Spielman encoder constants and definitions. -/
example : 0 < spielmanM0 := by
  have := spielmanM0_eq
  omega

end Cslib.Circuits.Linear.MatroidGirthLB.Tests
