/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Depth3Scale

/-!
# Tests for Doubly-Exponential Scale Sequence for Depth-3 Matroid-Girth Barriers

Exercises `d3_scale_one_ge`, `d3_scaleLen_pos`, and basic bounds on concrete instances (`n = 10^8`).
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB

open Cslib.Circuits.Linear.MatroidGirthLB

/-- Test that `d3Scale (10^8) 1` is at least 39. -/
theorem test_depth3_scale_instance :
    39 ≤ d3Scale (10 ^ 8) 1 := by
  have hn : (10 ^ 8 : ℕ) ≤ 10 ^ 8 := le_refl _
  exact (d3_scale_one_ge hn).1

/-- Test that `d3ScaleLen` is at least 1 for `n = 10^8`. -/
theorem test_depth3_scale_len_pos :
    1 ≤ d3ScaleLen (n := 10 ^ 8) (by decide) := by
  exact d3_scaleLen_pos (by decide)

end CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB
