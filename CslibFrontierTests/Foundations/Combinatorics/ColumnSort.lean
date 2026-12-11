/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.ColumnSort

/-!
# Tests for `Cslib.ColumnSort`
-/

namespace CslibFrontierTests.ColumnSort

open Cslib.ColumnSort

/-- `deal` and `align` agree with the expected cyclic deal and row-major alignment on a 2×4 grid. -/
example : deal 2 2 (0, 1) = (1, 0) ∧ deal 2 2 (1, 2) = (0, 3) := by
  decide

example : align 2 2 (1, 0) = (0, 2) ∧ align 2 2 (1, 3) = (1, 3) := by
  decide

end CslibFrontierTests.ColumnSort
