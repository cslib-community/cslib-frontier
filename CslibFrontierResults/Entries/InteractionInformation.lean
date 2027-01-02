/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MutualInformation.Conditioning

/-!
# Interaction information and conditioning
-/

register_result "conditioning-fair-bits" where
  title := "Conditioning can change mutual information by one bit in either direction"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remarks 3.1 and 3.2",
      locator := "CUP prepublication 2024-08-16, pp. 46–47 and 52–53 (PDF pp. 71–72 and 77–78)" }
  ]
  theorems := [
    Cslib.Probability.PMF.mutualInfo_add_uniform_mask,
    Cslib.Probability.PMF.mutualInfo_conditioning_fairBits,
    Cslib.Probability.PMF.mutualInfo_sub_condMutualInfo_map
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    8312f21274778ce4293bb2524d02dedeb75d31cb \
    (https://github.com/cslib-community/cslib-frontier/pull/26154#independent-source-check)."
  scope := "Finite alphabets, information in bits. Strict decrease needs positive initial \
    information."
