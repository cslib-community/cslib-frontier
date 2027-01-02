/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MutualInformation.GaussianSum

/-!
# Gaussian estimation under mixing
-/

register_result "gaussian-estimation-mixing" where
  title := "Information derivatives under independent Gaussian channel mixing"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 3.16, derivative comparison in the proof",
      locator := "CUP prepublication 2024-08-16, pp. 64–65 (PDF pp. 89–90)" }
  ]
  theorems := [
    Cslib.Probability.le_deriv_measureMutualInfo_gaussian_mix,
    Cslib.Probability.norm_deriv_gaussianChannelInfo_le,
    Cslib.Probability.concaveOn_gaussianChannelInfo
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    381761a08f61b171cc5a4d580d159b7b0b212e4a \
    (https://github.com/cslib-community/cslib-frontier/pull/26371#independent-source-check)."
  scope := "Intermediate comparison for square-integrable inputs. Positive signal-to-noise ratio."
