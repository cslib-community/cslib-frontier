/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.KernelFano
import CslibFrontier.Probability.MutualInformation.Fano

/-!
# Fano bounds for stochastic decoding
-/

register_result "fano-decoding-error" where
  title := "Fano bounds for randomized decoding"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 3.12 and Corollary 3.13",
      locator := "CUP prepublication 2024-08-16, pp. 57–58 (PDF pp. 82–83)" }
  ]
  theorems := [
    Cslib.Probability.fano_of_condIndepFun,
    Cslib.Probability.fano_uniform_message
  ]
  corollaries := [
    Cslib.Probability.kernelConditionalEntropy_le_fano
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    4e66f75075d7f79c856fd7373b63b10aabef98d3 \
    (https://github.com/cslib-community/cslib-frontier/pull/26145#independent-source-check)."
  scope := "Arbitrary observations in (3.18). Standard Borel random variables in (3.19)–(3.21)."
