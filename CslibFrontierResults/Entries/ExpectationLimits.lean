/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Divergence.Expectation

/-!
# Convergence of expectations under vanishing divergence
-/

register_result "expectation-kl-convergence" where
  title := "Convergence of expectations under vanishing relative entropy"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remark 4.4(1,3), qualified",
      locator := "CUP prepublication 2024-08-16, p. 73 (PDF p. 98)" }
  ]
  theorems := [
    Cslib.Probability.tendsto_integral_of_tendsto_klDiv_zero,
    Cslib.Probability.exists_tendsto_klDiv_zero_integral_sub_one,
    Cslib.Probability.convexOn_log_integral_exp
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    35c3de9d06eddf1a487fcc49a56ef2fea04b6ceb \
    (https://github.com/cslib-community/cslib-frontier/pull/26367#independent-source-check)."
  scope := "Two-sided exponential control. Convexity on the finite log partition domain."
