/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Matrix.TotallyRegular

/-!
# Total regularity of scaled Cauchy matrices
-/

register_result "scaled-cauchy-total-regularity" where
  title := "Every square submatrix of a scaled Cauchy matrix is nonsingular"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.9(2)", locator := "Ch. 5, Problems, p. 168" }
  ]
  theorems := [Cslib.ForMathlib.Matrix.isTotallyRegular_scaled_cauchy]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex source check and whole-change review of Roth \
    Problem 5.9(2): https://github.com/cslib-community/cslib-frontier/pull/23010#issuecomment-8104020681"
  scope := "The row and column locators are distinct within each list and disjoint across \
    the two lists. The scaling factors are nonzero. Every square submatrix on distinct \
    rows and columns has nonzero determinant. The small-minor characterization in part 3 \
    is outside this entry."
