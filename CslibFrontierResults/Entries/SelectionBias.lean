/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MutualInformation.ConditionalScore

/-!
# Information and selection bias
-/

register_result "selection-bias-information" where
  title := "Dependence and centered selection bias"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "(4.27), Exercises I.55 and I.56, corrected",
      locator := "CUP prepublication 2024-08-16, pp. 82, 85, 188 (PDF pp. 107, 110, 213)" }
  ]
  theorems := [
    Cslib.Probability.integral_sub_le_measureMutualInfo,
    Cslib.Probability.abs_integral_sub_prod_le_sqrt_measureMutualInfo,
    Cslib.Probability.abs_integral_selected_sub_mean_le
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    7d2667e7e4b1b03bcf83ff0a7f9f38b730a87c5f \
    (https://github.com/cslib-community/cslib-frontier/pull/26364#independent-source-check)."
  scope := "Finite information for bias. Center each coordinate before selection."
