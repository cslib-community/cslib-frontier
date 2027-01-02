/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.PACBayes.SubGaussian
import CslibFrontier.Probability.SubGaussian.VarianceProxy

/-!
# Subgaussian tails and PAC-Bayes generalization
-/

register_result "subgaussian-variance-proxies" where
  title := "Sub-Gaussian variance proxies and tail estimates"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Definition 4.15 and discussion",
      locator := "CUP prepublication 2024-08-16, pp. 85–86 (PDF pp. 110–111)" }
  ]
  theorems := [
    Cslib.Probability.hasSubgaussianMGF_gaussianReal_iff,
    Cslib.Probability.rademacher_tail_not_hasSubgaussianMGF,
    Cslib.Probability.hasSubgaussianMGF_of_tail
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    5a96a61639f80bfcb7f5150b71a285c2fef33a54 \
    (https://github.com/cslib-community/cslib-frontier/pull/26360#independent-source-check)."
  scope := "Centered laws. The original tail converse gives a sufficient proxy 18c for c > 0."

register_result "pac-bayes-subgaussian-gap" where
  title := "Simultaneous PAC-Bayes bounds for bounded and sub-Gaussian losses"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 4.16, (4.37)",
      locator := "CUP prepublication 2024-08-16, p. 88 (PDF p. 113)" }
  ]
  theorems := [
    Cslib.MachineLearning.PACBayes.measure_pi_exists_integral_gap_gt_of_subgaussian,
    Cslib.MachineLearning.PACBayes.measure_pi_exists_integral_risk_gt_polyanskiyWu
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    5a96a61639f80bfcb7f5150b71a285c2fef33a54 \
    (https://github.com/cslib-community/cslib-frontier/pull/26360#independent-source-check)."
  scope := "Finite-divergence posteriors. For unbounded losses the bound integrates the gap."
