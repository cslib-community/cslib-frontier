/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core

/-!
# Tests for EDCS Core module

Tests instantiation of `balancedParams` and Word-RAM EDCS specification parameters.
-/

namespace CslibFrontierTests.Algorithms.WordRAM.DynamicMatching.EDCS.Core

open Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

/-- Test parameter instantiation for balancedParams. -/
example : (balancedParams 100 100 10 10 (by decide)).nL = 100 := by rfl

end CslibFrontierTests.Algorithms.WordRAM.DynamicMatching.EDCS.Core
