/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.InformationAtoms

/-!
# Signed weights for information diagrams
-/

register_result "signed-information-atoms" where
  title := "Unique signed region weights for information diagrams"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remark 3.1",
      locator := "CUP prepublication 2024-08-16, pp. 46–47 (PDF pp. 71–72)" }
  ]
  theorems := [
    Cslib.Probability.PMF.muToVec_iAtom,
    Cslib.Probability.PMF.iAtom_muToVec,
    Cslib.Probability.PMF.vecCondMutualInfo_eq_sum_iAtom,
    Cslib.Probability.PMF.interactionInfo_eq_sum_iAtom
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    591b02c2e6c1fb79e77b643bd059cae0de34daef \
    (https://github.com/cslib-community/cslib-frontier/pull/26159#independent-source-check)."
  scope := "Finite diagrams with real union values and zero exterior weight. Reconstruction and \
    triple interaction require zero empty-set value. Conditional information allows any offset."
