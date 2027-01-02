/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MutualInformation.Tail

/-!
# Information in the tail sigma-algebra
-/

register_result "mutual-information-tail" where
  title := "Information under decreasing observations"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "(4.32) and corrected fair-bit example",
      locator := "CUP prepublication 2024-08-16, p. 83 (PDF p. 108)" }
  ]
  theorems := [
    Cslib.Probability.tendsto_measureMutualInfo_of_antitone,
    Cslib.Probability.coinFlips_tail_information,
    Cslib.Probability.coinFlips_comap_ne_tail
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    424066f5f726987cf893d88f14ab7280ee0b6eb4 \
    (https://github.com/cslib-community/cslib-frontier/pull/26368#independent-source-check)."
  scope := "Exact tail generator, with countably generated targets or countable input. \
    The original fair-bit correction uses \
    tail observables. An exact generator with measurable equality cannot exist."
