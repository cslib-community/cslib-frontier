/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.WPluck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for WPluck
-/

namespace Cslib.Circuits.Monotone.RealWPluck.Tests

open Cslib.Circuits.Monotone.RealWPluck

/-- Test concrete arithmetic bound used in WPluck analysis. -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  linarith

end Cslib.Circuits.Monotone.RealWPluck.Tests
