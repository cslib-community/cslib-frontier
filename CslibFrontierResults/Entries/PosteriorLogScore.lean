/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MutualInformation.PosteriorBound

/-!
# Posterior bounds on mutual information
-/

register_result "posterior-log-score" where
  title := "Lower bounds on mutual information from proposed posteriors"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 4.4 and Remark 4.2",
      locator := "CUP prepublication 2024-08-16, p. 70 (PDF p. 95)" }
  ]
  theorems := [
    Cslib.Probability.posteriorLogScore_le,
    Cslib.Probability.posteriorLogScore_eq_sub,
    Cslib.Probability.isGreatest_posteriorLogScore
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    36277d07e3f87d14712ec8f15bf049fba8f817a4 \
    (https://github.com/cslib-community/cslib-frontier/pull/26334#independent-source-check)."
  scope := "Countable observations or countably generated input. The bound allows \
    singular proposals. Finite information gives the gap identity. Attainment over \
    dominated proposals uses standard Borel inputs. At infinite information the \
    totalized score represents an expectation only when defined."
