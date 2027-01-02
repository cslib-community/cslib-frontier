/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Divergence.Discontinuity
import CslibFrontier.Probability.MutualInformation.LowerSemicontinuity

/-!
# Divergence and mutual information under weak convergence
-/

register_result "divergence-weak-discontinuity" where
  title := "Weak discontinuity of divergence at the standard Gaussian"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remark 4.5",
      locator := "CUP prepublication 2024-08-16, p. 78 (PDF p. 103)" }
  ]
  theorems := [
    Cslib.Probability.tendsto_normalizedSignSum,
    Cslib.Probability.klDiv_normalizedSignSum_gaussianReal,
    Cslib.Probability.not_continuousAt_klDiv_gaussianReal
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    ce82a677fbb35a6b77af204e8c721afae6d34f34 \
    (https://github.com/cslib-community/cslib-frontier/pull/26328#independent-source-check)."
  scope := "Normalized sums of independent uniform signs converge weakly to the standard Gaussian. \
    Divergence in either direction stays infinite, whereas self-divergence is zero."

register_result "mutual-information-weak-limits" where
  title := "Mutual information at a weak limit"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "(4.28)",
      locator := "CUP prepublication 2024-08-16, p. 82 (PDF p. 107)" }
  ]
  theorems := [
    Cslib.Probability.measureMutualInfo_le_liminf_of_tendsto
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    e445b38c5cc8ff8636eb7c2b695de2641c8aad26 \
    (https://github.com/cslib-community/cslib-frontier/pull/26328#independent-source-check)."
  scope := "Second-countable regular spaces. Information may be infinite."
