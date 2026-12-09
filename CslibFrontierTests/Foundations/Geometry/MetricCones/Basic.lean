/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Geometry.MetricCones.Basic

/-!
# Tests for Metric Cones Basic
-/

namespace Cslib.Geometry.MetricCones

open Finset

example : subsetCutNat ({true} : Finset Bool) true false = 1 := by decide

example : subsetCutNat ({true} : Finset Bool) true true = 0 := by decide

example : subsetCutMetric ({true} : Finset Bool) true false = 1 := by
  rw [← cast_subsetCutNat]
  simp [subsetCutNat]

end Cslib.Geometry.MetricCones
