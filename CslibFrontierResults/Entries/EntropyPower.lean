/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.DifferentialEntropy.Power

/-!
# Entropy power inequalities
-/

register_result "entropy-power-positive-noise" where
  title := "Concavity of entropy power at positive Gaussian noise variance"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remark 3.8, positive variance",
      locator := "CUP prepublication 2024-08-16, p. 64 (PDF p. 89)" }
  ]
  theorems := [
    Cslib.Probability.extendedDiffEntropy_gaussianShift,
    Cslib.Probability.entropyPower_gaussianShift,
    Cslib.Probability.concaveOn_entropyPower_gaussianShift
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    2701c227f47035c74c66cd0bc26880ddcf01e97d \
    (https://github.com/cslib-community/cslib-frontier/pull/26370#independent-source-check)."
  scope := "Finite second moment in positive finite dimension. Strictly positive variance."
