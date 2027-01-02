/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.PACBayes

/-!
# PAC-Bayes inequalities for joint scores
-/

register_result "pac-bayes-joint-scores" where
  title := "Simultaneous and joint PAC-Bayes bounds"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Proposition 4.14, (4.33) and (4.34)",
      locator := "CUP prepublication 2024-08-16, p. 84 (PDF p. 109)" }
  ]
  theorems := [
    Cslib.Probability.pacBayes,
    Cslib.Probability.pacBayes_joint
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 rechecked commit \
    e070a27bb42605aaae4758ff65beedc6941036e6 \
    (https://github.com/cslib-community/cslib-frontier/pull/26382#independent-source-check)."
  scope := "Measurable scores. Infinite KL permits a totalized left side."
