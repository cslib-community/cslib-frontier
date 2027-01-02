/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Divergence.Disintegration

/-!
# Conditional divergence and information
-/

register_result "independent-copy-divergence" where
  title := "Independence with singular conditional laws at every input"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 2.5",
      locator := "CUP prepublication 2024-08-16, pp. 30–31 (PDF pp. 55–56)" }
  ]
  theorems := [
    Cslib.Probability.copy_eq_independent_of_null_singletons
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    beef831411738c749ae68392f239b8d92c780690 \
    (https://github.com/cslib-community/cslib-frontier/pull/25945#independent-source-check)."
  scope := "Null singletons and countable or cocountable output events. Includes the uniform \
    interval."
