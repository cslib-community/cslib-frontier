/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MutualInformation.FiniteInput

/-!
# Capacity for finite input alphabets
-/

register_result "finite-input-capacity-attainment" where
  title := "Capacity attainment and active rows for finite channels with arbitrary outputs"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Corollary 5.7",
      locator := "CUP prepublication 2024-08-16, pp. 96–97 (PDF pp. 121–122)" }
  ]
  theorems := [
    Cslib.Probability.exists_isMaxOn_measureMutualInfo,
    Cslib.Probability.isGreatest_klDiv_of_isMaxOn
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 rechecked commit \
    5185c8bea38808f3c66dfbc0c32f5d23bfea8390 \
    (https://github.com/cslib-community/cslib-frontier/pull/26391#independent-source-check)."
  scope := "Finite nonempty input with measurable singletons and arbitrary measurable output."
