/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.Minimax
import CslibFrontier.Probability.Entropy.Nonattainment

/-!
# Minimax logarithmic loss
-/

register_result "minimax-expected-log-loss" where
  title := "Unique minimax predictor for expected log loss"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Corollary 5.10, corrected",
      locator := "CUP prepublication 2024-08-16, pp. 99–100 (PDF pp. 124–125)" }
  ]
  theorems := [
    Cslib.Probability.PMF.existsUnique_minimax_crossEntropy,
    Cslib.Probability.PMF.eq_minimax_of_isMaxOn_extendedEntropy,
    Cslib.Probability.PMF.extendedEntropy_eq_iSup_of_minimax
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 rechecked commit \
    eb9ef6875a66d84b514b91094c648482c8a248cc \
    (https://github.com/cslib-community/cslib-frontier/pull/26498#independent-source-check)."
  scope := "Nonempty convex family with bounded entropy. Feasibility implies \
    attainment on finite alphabets."

register_result "minimax-predictor-without-entropy-maximizer" where
  title := "A feasible minimax predictor need not maximize entropy"
  topic := "probability"
  original := true
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Counterexample to Corollary 5.10",
      locator := "CUP prepublication 2024-08-16, pp. 99–100 (PDF pp. 124–125)" }
  ]
  theorems := [Cslib.Probability.PMF.exists_minimax_mem_without_entropy_maximizer]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 rechecked commit \
    eb9ef6875a66d84b514b91094c648482c8a248cc \
    (https://github.com/cslib-community/cslib-frontier/pull/26498#independent-source-check)."
  scope := "Convex family on a countable alphabet with finite supremal entropy."
