/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.BooleanAnalysis.PeresExactConstant
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for exact asymptotic constant 2 / \pi in Peres's theorem for LTFs -/

public section

namespace CslibFrontierTests.Foundations.BooleanAnalysis.PeresExactConstant

open Cslib Cslib.BitString

-- Test basic constant bounds or imports
example : (2 : ℝ) / Real.pi > 0 := by
  apply div_pos (by norm_num) Real.pi_pos

end CslibFrontierTests.Foundations.BooleanAnalysis.PeresExactConstant
