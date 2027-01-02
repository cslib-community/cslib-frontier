/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MutualInformation.MixtureContinuity

/-!
# Concavity and continuity of posterior entropy
-/

register_result "posterior-entropy-concavity" where
  title := "Concavity and finite-input continuity of posterior entropy"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 5.2",
      locator := "CUP prepublication 2024-08-16, p. 92 (PDF p. 117)" }
  ]
  theorems := [
    Cslib.Probability.le_kernelConditionalEntropy_posterior_smul_add_smul
  ]
  corollaries := [
    Cslib.Probability.PMF.tsum_mul_extendedEntropy_le_extendedEntropy_bind,
    Cslib.Probability.continuous_kernelConditionalEntropy_posterior
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 rechecked commit \
    b220fb11198fca33147a6c57b78cf18416f6a666 \
    (https://github.com/cslib-community/cslib-frontier/pull/26387#independent-source-check)."
  scope := "Countable discrete inputs and arbitrary output. Continuity for finite inputs."
