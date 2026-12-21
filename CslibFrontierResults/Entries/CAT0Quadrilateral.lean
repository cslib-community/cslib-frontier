/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Geometry.CAT0.Quadrilateral

register_result "cat0-quadrilateral-midpoint-defect" where
  title := "The CAT(0) midpoint bound with quadrilateral defect"
  topic := "metric geometry"
  sources := [
    { paper := OpenAI2026HamiltonianPermanent,
      theorem := "Equation (6.1)",
      locator := "openai/math 3344da5, build/product.tex#L53-L62" }
  ]
  theorems := [Cslib.CAT0.dist_mid_mid_sq_le_quadDefect]
  review := .agentReviewed
  reviewNote := "Independent reviewer codex-quadrilateral-revised-20261205 checked Equation (6.1) \
    at openai/math 3344da5 against 8c41c21a45, including the cyclic order, midpoint pairs and \
    coefficients. See \
    https://github.com/cslib-community/cslib-frontier/pull/11021#pullrequestreview-6205498593."
  scope := "For four points a, b, e, c in cyclic order in a complete CAT(0) space, the squared \
    distance between the midpoints of ac and be is at most the mean of the squared lengths of \
    ab and ce minus one quarter of the defect. The defect is the sum of squared side lengths \
    minus the sum of squared diagonal lengths."
