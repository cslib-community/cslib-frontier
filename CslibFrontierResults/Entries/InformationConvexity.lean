/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Divergence.Mixture
import CslibFrontier.Probability.Divergence.StrongConvexity
import CslibFrontier.Probability.MutualInformation.Convexity

/-!
# Convexity of divergence and mutual information
-/

register_result "divergence-information-convexity" where
  title := "Convexity of relative entropy and curvature of mutual information"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Thms. 5.1, 5.3, Rmks. 5.1–2, Ex. I.37",
      locator := "CUP prepublication 2024-08-16, pp. 91–92, 182 (PDF pp. 116–117, 207)" }
  ]
  theorems := [
    Cslib.Probability.klDiv_smul_add_smul_eq_of_decoder,
    Cslib.Probability.klDiv_smul_add_smul_add_tvDist_le
  ]
  corollaries := [
    Cslib.Probability.klDiv_smul_add_smul_le,
    Cslib.Probability.jointConvexity_iff_boolKernel,
    Cslib.Probability.measureMutualInfo_smul_add_smul_le,
    Cslib.Probability.le_measureMutualInfo_smul_add_smul_compProd
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    ac252ef84c2ce52b5f5d98cd99d9691faab92548 \
    (https://github.com/cslib-community/cslib-frontier/pull/26324#independent-source-check)."
  scope := "Binary mixtures on measurable spaces. For the strong convexity bound, \
    Mathlib total variation is twice the text convention."

register_result "binary-convexity-conditioning-counterexample" where
  title := "Binary joint convexity need not extend to arbitrary mixtures"
  topic := "probability"
  original := true
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Qualification to Remark 5.1",
      locator := "CUP prepublication 2024-08-16, p. 91 (PDF p. 116)" }
  ]
  theorems := [
    Cslib.Probability.exists_jointlyConvex_not_conditioning
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    ac252ef84c2ce52b5f5d98cd99d9691faab92548 \
    (https://github.com/cslib-community/cslib-frontier/pull/26324#independent-source-check)."
  scope := "An original counterexample for general functionals on a measurable space \
    with measurable singletons and a probability law giving every singleton mass zero."
