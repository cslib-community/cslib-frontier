/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.PeresBlockMoments

/-!
# Tests: Peres block moments and binomial weight bounds
-/

namespace CslibFrontierTests.PeresBlockMoments

open Cslib.BitString

example : binomWeight 3 2 = 1 / 2 := by
  unfold binomWeight
  norm_num

example : binomWeight 1 1 = 1 := by
  unfold binomWeight
  norm_num

end CslibFrontierTests.PeresBlockMoments
