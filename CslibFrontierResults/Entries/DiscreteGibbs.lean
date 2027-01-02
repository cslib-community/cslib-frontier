/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.Gibbs

/-!
# Maximum entropy under a mean energy budget
-/

register_result "discrete-gibbs-entropy" where
  title := "Maximum entropy at a prescribed energy budget"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 5.2",
      locator := "CUP prepublication 2024-08-16, p. 100 (PDF p. 125)" }
  ]
  theorems := [
    Cslib.Probability.PMF.extendedEntropy_le_iInf_log_partition,
    Cslib.Probability.PMF.extendedEntropy_eq_iInf_log_partition_of_gibbs,
    Cslib.Probability.PMF.exists_gibbs_entropy_maximizer,
    Cslib.Probability.PMF.exists_extendedEntropy_eq_iInf_log_partition
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    e109c54eb8501b2728fef3a5a84d8f41851f48cc \
    (https://github.com/cslib-community/cslib-frontier/pull/26362#independent-source-check)."
  scope := "Upper bound for discrete laws with finite mean. Original attainment extension for \
    feasible budgets on infinite alphabets."
