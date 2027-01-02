/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Divergence.Gibbs
import CslibFrontier.Probability.Divergence.Tilt

/-!
# Gibbs duality and attainment
-/

register_result "gibbs-extended-potentials" where
  title := "Gibbs duality for extended potentials"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Proposition 4.7, variational formula",
      locator := "CUP prepublication 2024-08-16, p. 74 (PDF p. 99)" }
  ]
  theorems := [
    Cslib.Probability.log_lintegral_exp_eq_iSup_ereal,
    Cslib.Probability.log_lintegral_exp_eq_iSup,
    Cslib.Probability.gibbs_eq_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    55db20f81e33f1de1207d440683836bc82f9c1f9 \
    (https://github.com/cslib-community/cslib-frontier/pull/26336#independent-source-check)."
  scope := "Defined expectations for measurable potentials excluding positive infinity. \
    The variational formula also holds for zero and infinite partition functions."

register_result "gibbs-attainment-criterion" where
  title := "Attainment of Gibbs duality requires integrability under the tilt"
  topic := "probability"
  original := true
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Correction to Proposition 4.7",
      locator := "CUP prepublication 2024-08-16, p. 74 (PDF p. 99)" }
  ]
  theorems := [
    Cslib.Probability.exists_gibbs_maximizer_iff,
    Cslib.Probability.exists_integrable_exp_klDiv_tilted_eq_top
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    55db20f81e33f1de1207d440683836bc82f9c1f9 \
    (https://github.com/cslib-community/cslib-frontier/pull/26336#independent-source-check)."
  scope := "Original criterion for real potentials with finite positive normalizer. \
    A reverse tilt on the unit interval disproves unconditional attainment."
