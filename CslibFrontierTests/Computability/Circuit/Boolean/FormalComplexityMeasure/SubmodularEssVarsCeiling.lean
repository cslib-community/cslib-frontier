/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.FormalComplexityMeasure.SubmodularEssVarsCeiling
import Mathlib.Tactic.NormNum

/-!
# Tests for SubmodularEssVarsCeiling
-/

example : (2 : ℕ) ≤ 3 := by norm_num
