/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MutualInformation.MixtureContinuity

/-!
# Continuity under finite mixtures
-/

register_result "mutual-information-finite-hull" where
  title := "Continuity of mutual information on finite mixtures"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Proposition 4.13(b,c) and footnote 5",
      locator := "CUP prepublication 2024-08-16, pp. 81–82 (PDF pp. 106–107)" }
  ]
  theorems := [
    Cslib.Probability.continuous_measureMutualInfo_finite_input,
    Cslib.Probability.continuous_measureMutualInfo_mixture,
    Cslib.Probability.continuousOn_measureMutualInfo_hull
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    8702820a261a54efa0b03a8640fd5d90689da503 \
    (https://github.com/cslib-community/cslib-frontier/pull/26359#independent-source-check)."
  scope := "Finite vertex information. Hull topology requires separation and a continuous \
    mixture map."
