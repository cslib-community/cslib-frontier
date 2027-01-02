/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MutualInformation.GaussianError
import CslibFrontier.Probability.MutualInformation.GaussianMMSE

/-!
# Derivatives of Gaussian channel information
-/

register_result "information-gaussian-derivative" where
  title := "First derivative of Gaussian channel information"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 3.14, (3.22)",
      locator := "CUP prepublication 2024-08-16, p. 59 (PDF p. 84)" }
  ]
  theorems := [
    Cslib.Probability.hasDerivAt_measureMutualInfo_sqrt_smul_add
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    8ba2629867e28d422d9e4fb6335b4e20170704c6 \
    (https://github.com/cslib-community/cslib-frontier/pull/26269#independent-source-check)."
  scope := "Finite second moment and positive signal-to-noise ratio. Information in nats."

register_result "information-gaussian-curvature" where
  title := "Second derivative of Gaussian channel information"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 3.14, (3.23)",
      locator := "CUP prepublication 2024-08-16, p. 59 (PDF p. 84)" }
  ]
  theorems := [
    Cslib.Probability.hasDerivAt_deriv_measureMutualInfo_sqrt_smul_add
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    45e6fd1215ce57083f1b736601ef61b124461c83 \
    (https://github.com/cslib-community/cslib-frontier/pull/26333#independent-source-check)."
  scope := "Finite second moment. The Frobenius sum uses an arbitrary orthonormal basis."
