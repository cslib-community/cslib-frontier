/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MutualInformation.Contraction

/-!
# Divergence contraction and binary symmetric channels
-/

register_result "information-contraction-transfer" where
  title := "Data processing from divergence contraction"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remarks 3.4–3.5",
      locator := "CUP prepublication 2024-08-16, p. 53 (PDF p. 78)" }
  ]
  theorems := [
    Cslib.Probability.lintegral_divergence_comp_le,
    Cslib.Probability.measureMutualInfo_comp_le,
    Cslib.Probability.klDiv_binarySymmetric_le
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    fe0e7fd423e45950424f1523eaa7c730b9c83691 \
    (https://github.com/cslib-community/cslib-frontier/pull/26177#independent-source-check)."
  scope := "Mutual information uses a countable source or countably generated channel alphabets. \
    Generic transfer uses a finite coefficient. KL transfer also allows infinity."

register_result "binary-divergence-contractions" where
  title := "Sharp binary symmetric channel contraction coefficients"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Definition 33.3, Examples 33.1–33.2",
      locator := "CUP prepublication 2024-08-16, pp. 629–630, 633 (PDF pp. 654–655, 658)" }
  ]
  theorems := [
    Cslib.Probability.divergenceContraction_le_iff,
    Cslib.Probability.divergenceContraction_binarySymmetric,
    Cslib.Probability.etvDist_contraction_binarySymmetric,
    Cslib.Probability.hellinger_contraction_binarySymmetric
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    fe0e7fd423e45950424f1523eaa7c730b9c83691 \
    (https://github.com/cslib-community/cslib-frontier/pull/26177#independent-source-check)."
  scope := "All crossover probabilities. Total variation normalization cancels."
