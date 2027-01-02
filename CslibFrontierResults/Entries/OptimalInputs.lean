/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MutualInformation.Nonunique

/-!
# Nonunique capacity inputs and outputs
-/

register_result "nonunique-capacity-inputs" where
  title := "Optimal input and output laws for two discrete channels"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remark 5.3",
      locator := "CUP prepublication 2024-08-16, p. 95 (PDF p. 120)" }
  ]
  theorems := [
    Cslib.Probability.exists_ne_optimal_id,
    Cslib.Probability.PMF.maskFirstBit_product,
    Cslib.Probability.PMF.infoCapacity_maskFirstBit,
    Cslib.Probability.PMF.maskFirstBit_optimal_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    e36b7b5aa452f01e981dd69a2764bd5b292036bb \
    (https://github.com/cslib-community/cslib-frontier/pull/26363#independent-source-check)."
  scope := "The noiseless integer example has infinite capacity. The masked channel has \
    capacity one bit with a fresh fair mask given the entire input pair."
