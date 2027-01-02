/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.DifferentialEntropy.Chain
import CslibFrontier.Probability.DifferentialEntropy.Conditioning
import CslibFrontier.Probability.DifferentialEntropy.Submodularity
import CslibFrontier.Probability.MutualInformation.Differential

/-!
# Differential entropy and information identities
-/

register_result "differential-entropy-conditioning" where
  title := "Conditioning decreases finite differential entropy"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 2.7(c)",
      locator := "CUP prepublication 2024-08-16, pp. 27–28 (PDF pp. 52–53)" }
  ]
  theorems := [
    Cslib.Probability.diffEntropy_sub_conditional_eq_klDiv
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    86d14c821ddcd5d2c8a73989ea892450d4e4c074 \
    (https://github.com/cslib-community/cslib-frontier/pull/25960#independent-source-check)."
  scope := "The side information may have any law."

register_result "differential-entropy-chain-rule" where
  title := "Chain rule for differential entropy of a finite sequence"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 2.7(d)",
      locator := "CUP prepublication 2024-08-16, pp. 27–28 (PDF pp. 52–53)" }
  ]
  theorems := [
    Cslib.Probability.diffEntropy_joint_eq_add,
    Cslib.Probability.diffEntropy_eq_sum_conditional
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    86d14c821ddcd5d2c8a73989ea892450d4e4c074 \
    (https://github.com/cslib-community/cslib-frontier/pull/25960#independent-source-check)."
  scope := "Each conditional density has an integrable log under the joint law."

register_result "differential-entropy-submodularity" where
  title := "Submodularity and Han’s inequality for differential entropy"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 2.7(e,f)",
      locator := "CUP prepublication 2024-08-16, pp. 27–28 (PDF pp. 52–53)" }
  ]
  theorems := [
    Cslib.Probability.isSubmodular_restrictionDiffEntropy,
    Cslib.Probability.mul_expect_restrictionDiffEntropy_succ_le
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    86d14c821ddcd5d2c8a73989ea892450d4e4c074 \
    (https://github.com/cslib-community/cslib-frontier/pull/25960#independent-source-check)."
  scope := "Every finite restriction has a density with an integrable log."

register_result "differential-information-deficit" where
  title := "Mutual information as a defined difference of differential entropies"
  topic := "probability"
  original := true
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 3.4(d), corrected",
      locator := "CUP prepublication 2024-08-16, p. 44 (PDF p. 69)" }
  ]
  theorems := [
    Cslib.Probability.measureMutualInfo_eq_entropy_deficit,
    Cslib.Probability.measureMutualInfo_eq_sub_conditionalDiffEntropy,
    Cslib.Probability.exists_opposite_marginal_entropies,
    Cslib.Probability.exists_independent_bot_conditionalDiffEntropy
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    86d14c821ddcd5d2c8a73989ea892450d4e4c074 \
    (https://github.com/cslib-community/cslib-frontier/pull/25960#independent-source-check)."
  scope := "No joint or conditional density required. Entropies must be defined, with \
    marginals above negative infinity and joint or conditional entropy below positive \
    infinity. Two counterexamples show undefined arithmetic under the printed provisos."
