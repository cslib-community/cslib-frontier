/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.AltTradingMacroBarrier

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.TimeSpace.AltTradingMacroBarrier`
-/

open Cslib.Complexity

/-- Concrete rational bracket test: `9 / 5 < 2 * Real.cos (Real.pi / 7)`. -/
example : (9 : ℝ) / 5 < 2 * Real.cos (Real.pi / 7) := by
  linarith [nine_fifths_lt_two_cos_pi_div_seven]

/-- Concrete cubic root test for `2 * Real.cos (Real.pi / 7)`. -/
example : (2 * Real.cos (Real.pi / 7)) ^ 3 - (2 * Real.cos (Real.pi / 7)) ^ 2 -
    2 * (2 * Real.cos (Real.pi / 7)) + 1 = 0 := by
  exact two_cos_pi_div_seven_cubic
