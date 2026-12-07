/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazApprox

/-!
# Tests for Harnik–Raz Circuit Approximation

Exercises geometric sum bounds and approximation invariants.
-/

public section

namespace Cslib.Tests.Computability.Circuit.Monotone.RealWPluck

open Cslib.Circuits.Monotone.RealWPluck

theorem test_geom_sum_eighth_le : (∑ j ∈ Finset.range 3, ((1 : ℝ) / 8) ^ j) ≤ (8 : ℝ) / 7 := by
  exact geom_sum_eighth_le 3

end Cslib.Tests.Computability.Circuit.Monotone.RealWPluck
