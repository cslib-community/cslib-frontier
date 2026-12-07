/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.BlockSampling

/-!
# Tests for Block Sampling and Spiky Rank Rigidity
-/

namespace CslibFrontierTests

/-- Concrete sanity check on finite sum over a range. -/
example : (∑ i ∈ Finset.range 4, (i : ℝ)) = 6 := by
  simp [Finset.sum_range_succ]
  norm_num

end CslibFrontierTests
