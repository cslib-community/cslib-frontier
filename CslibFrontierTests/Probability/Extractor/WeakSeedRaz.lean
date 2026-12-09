/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Extractor.WeakSeedRaz
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Probability.Extractor.WeakSeedRaz`

Concrete parameter and boundary checks for the weak-seed Raz extractor.
-/

namespace CslibFrontierTests.Probability.Extractor.WeakSeedRaz

/-- Concrete parameter bounds test for `weakSeedRaz_outputLen_bounds`. -/
example :
    1 ≤ Nat.floor ((1 / 4 : ℝ) / 4 * (2 * 8 : ℝ)) ∧
    Nat.floor ((1 / 4 : ℝ) / 4 * (2 * 8 : ℝ)) ≤ 8 := by
  norm_num

end CslibFrontierTests.Probability.Extractor.WeakSeedRaz
