/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MutualInformation.GaussianChannel

/-!
# Gaussian channels under moment constraints
-/

register_result "gaussian-reference-and-moment-limit" where
  title := "Gaussian reference optimization and nonattainment with excess fourth moment"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remark 4.1 and Example 5.1",
      locator := "CUP prepublication 2024-08-16, pp. 68 and 98–99 (PDF pp. 93 and 123–124)" }
  ]
  theorems := [
    Cslib.Probability.isLeast_gaussianNoise_reference,
    Cslib.Probability.gaussianNoise_fourth_moment
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    57444a7135f87515babf2f953ac245acff72a532 \
    (https://github.com/cslib-community/cslib-frontier/pull/26366#independent-source-check)."
  scope := "Positive noise variance. The fourth-moment constraint requires positive power and \
    strict excess."
