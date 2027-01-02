/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Gaussian.Posterior

/-!
# Gaussian posterior moments and scores
-/

register_result "gaussian-posterior-score" where
  title := "Score and Hessian of Gaussian-smoothed densities"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Lemma 3.15, (3.27)–(3.29)",
      locator := "CUP prepublication 2024-08-16, p. 60 (PDF p. 85)" }
  ]
  theorems := [
    Cslib.Probability.gaussianPosterior_ae_eq,
    Cslib.Probability.hasGradientAt_log_gaussianShift_density,
    Cslib.Probability.norm_gaussianShift_score_le,
    Cslib.Probability.hasDerivAt_gaussianShift_score
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    aa87c410910be9c72ca0024c334eadaa2714c1ed \
    (https://github.com/cslib-community/cslib-frontier/pull/26210#independent-source-check)."
  scope := "At positive width the score identity and Hessian in arbitrary direction pairs \
    require no prior moments. With a finite first moment, the score bound improves both \
    constants to one."
