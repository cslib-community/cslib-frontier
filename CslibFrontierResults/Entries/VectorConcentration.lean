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
    b6057ac2748a743420db6f7236e954d69e0ac781 \
    (https://github.com/cslib-community/cslib-frontier/pull/26396#independent-source-check)."
  scope := "Finite Euclidean dimension. General directional moment bound. Gaussian \
    covariance is positive semidefinite, possibly singular."
