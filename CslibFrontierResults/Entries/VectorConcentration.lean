/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.SubGaussian.Vector

/-!
# Gaussian and subgaussian norm bounds
-/

register_result "subgaussian-vector-norm" where
  title := "Gaussian mean norm and sub-Gaussian norm concentration"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 4.3",
      locator := "CUP prepublication 2024-08-16, p. 85 (PDF p. 110)" }
  ]
  theorems := [
    Cslib.Probability.measure_norm_gt_of_subgaussian,
    Cslib.Probability.norm_multivariateGaussian
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 rechecked commit \
    ba961fec2b5c07a011fb3a26fab904f23aef62d1 \
    (https://github.com/cslib-community/cslib-frontier/pull/26396#independent-source-check)."
  scope := "Finite Euclidean dimension and positive semidefinite proxy, including singular \
    matrices."
