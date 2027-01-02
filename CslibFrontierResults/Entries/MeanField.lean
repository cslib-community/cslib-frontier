/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.MeanField

/-!
# Mean-field optimization
-/

register_result "ising-mean-field-equations" where
  title := "Mean-field equations and a suboptimal fixed point"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 4.1, corrected",
      locator := "CUP prepublication 2024-08-16, pp. 75–76 (PDF pp. 100–101)" }
  ]
  theorems := [
    Cslib.Probability.PMF.conditionalSnd_binaryEnergy,
    Cslib.Probability.PMF.isGreatest_log_partition,
    Cslib.Probability.PMF.meanField_eq,
    Cslib.Probability.PMF.meanField_le_log_partition,
    Cslib.Probability.PMF.meanField_eq_sigmoid,
    Cslib.Probability.PMF.exists_meanField_maximizer,
    Cslib.Probability.PMF.exists_meanField_midpoint_lt
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    5b3b152083a07f872ecead4780b72fc1a4643747 \
    (https://github.com/cslib-community/cslib-frontier/pull/26343#independent-source-check)."
  scope := "Symmetric zero-diagonal interactions. Original suboptimal fixed point example."
