/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Divergence.ELBO

/-!
# Evidence lower bounds
-/

register_result "recognition-log-evidence" where
  title := "Recognition laws and Monte Carlo estimates of log evidence"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Equation (4.16), rightmost objective, and Example 4.2",
      locator := "CUP prepublication 2024-08-16, pp. 76–77 (PDF pp. 101–102)" }
  ]
  theorems := [
    Cslib.Probability.evidenceLowerBound_eq,
    Cslib.Probability.isGreatest_sum_evidenceLowerBound,
    Cslib.Probability.exists_gaussian_evidenceLowerBound_eq,
    Cslib.Probability.integral_sum_logLikelihood_sub_llr,
    Cslib.Probability.tendsto_sum_logLikelihood_sub_llr,
    Cslib.Probability.hasLaw_diagonalGaussian,
    Cslib.Probability.integral_sub_llr_diagonalGaussian
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    724c44593f574c082c99ea262bed9446d610db5a \
    (https://github.com/cslib-community/cslib-frontier/pull/26344#independent-source-check)."
  scope := "Positive finite evidence at each sample. Arbitrary recognition laws at fixed \
    decoder, including singular choices. The Monte Carlo formulas assume finite divergence \
    to the prior, integrable log likelihood and prior-integrable likelihood. \
    An original Gaussian example shows unboundedness. No training convergence claim."
