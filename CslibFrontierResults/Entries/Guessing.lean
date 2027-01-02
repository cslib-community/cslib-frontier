/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.BayesDecision
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.MinEntropy

/-!
# Independent guessing and posterior modes
-/

register_result "independent-guess-entropy" where
  title := "Fano’s bound for independent guesses and equality at a mode"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 3.11",
      locator := "CUP prepublication 2024-08-16, p. 56 (PDF p. 81)" }
  ]
  theorems := [
    Cslib.Probability.PMF.entropy_le_of_independent_guess,
    Cslib.Probability.PMF.entropy_eq_binEntropy_add_mul_logb_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    c718c16e2c075279d0edba18a75fc74ffff978b2 \
    (https://github.com/cslib-community/cslib-frontier/pull/25964#independent-source-check)."
  scope := "Finite alphabets in bits. Equality holds precisely when all remaining masses agree."

register_result "optimal-guess-probability" where
  title := "Optimal guessing with and without observations"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remark 3.6",
      locator := "CUP prepublication 2024-08-16, p. 57 (PDF p. 82), (3.16)–(3.17) and MAP" }
  ]
  theorems := [
    Cslib.Probability.PMF.isGreatest_independent_guess
  ]
  corollaries := [
    Cslib.Probability.exists_posterior_mode_isBayesEstimator
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    c718c16e2c075279d0edba18a75fc74ffff978b2 \
    (https://github.com/cslib-community/cslib-frontier/pull/25964#independent-source-check)."
  scope := "For any PMF, independent guessing attains two to the negative min-entropy. \
    For countable messages and arbitrary observations, a measurable posterior mode minimizes \
    error among stochastic decoders."
