/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.LocalToGlobal
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.HighDimExpander.LocalToGlobal`

Sanity checks on explicit constants (`cosysAlpha`, `cosysDistFactor`, `cosysThreshold`,
`cosysSpectralBound`) and their basic properties.
-/

public section

namespace CslibFrontierTests.Foundations.Combinatorics.HighDimExpander.LocalToGlobal

open Cslib.HighDimExpander

example : cosysAlpha = 1 / 40000000 := rfl

example : 0 < cosysAlpha := cosysAlpha_pos

example : 0 < cosysDistFactor := cosysDistFactor_pos

example : (10 : ℝ) / 3 ≤ cosysDistFactor := ten_div_three_le_cosysDistFactor

example : cosysThreshold 1 = 1 / 3200000000 := by
  unfold cosysThreshold cosysAlpha
  norm_num

end CslibFrontierTests.Foundations.Combinatorics.HighDimExpander.LocalToGlobal
