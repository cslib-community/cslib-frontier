/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Divergence.FiniteContinuity
import CslibFrontier.Probability.Entropy.FiniteContinuity
import CslibFrontier.Probability.MutualInformation.DataProcessing

/-!
# Continuity of divergence and mutual information
-/

register_result "finite-divergence-continuity" where
  title := "Continuity at a full-support reference and Bernoulli boundary failure"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Proposition 4.8 and warning",
      locator := "CUP prepublication 2024-08-16, p. 78 (PDF p. 103)" }
  ]
  theorems := [
    Cslib.Probability.PMF.tendsto_klDiv_toMeasure,
    Cslib.Probability.PMF.tendsto_klDiv_coin_inv_pow,
    Cslib.Probability.PMF.not_continuousAt_klDiv_coin_zero
  ]
  corollaries := [
    Cslib.Probability.PMF.tendsto_entropy_map
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    16961e74dfa58af04a7804007d9c6dd914f400c1 \
    (https://github.com/cslib-community/cslib-frontier/pull/26303#independent-source-check)."
  scope := "Both laws may vary. Entropy uses the identity marginal. Divergence is in nats."

register_result "finite-mutual-information-continuity" where
  title := "Continuity of mutual information in the finite joint law"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Proposition 4.13(a)",
      locator := "CUP prepublication 2024-08-16, p. 81 (PDF p. 106)" }
  ]
  theorems := [
    Cslib.Probability.PMF.tendsto_mutualInfo
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    16961e74dfa58af04a7804007d9c6dd914f400c1 \
    (https://github.com/cslib-community/cslib-frontier/pull/26303#independent-source-check)."
  scope := "Information in bits, with pointwise convergence of masses along filters."
