/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MutualInformation.Kemperman
import CslibFrontier.Probability.MutualInformation.SaddlePoint

/-!
# Capacity, divergence radius and optimal output laws
-/

register_result "capacity-saddle-point" where
  title := "Saddle inequalities and the output of a maximizing input"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 5.4 and Corollaries 5.5, 5.6, 5.8",
      locator := "CUP prepublication 2024-08-16, pp. 94–97 (PDF pp. 119–122)" }
  ]
  theorems := [
    Cslib.Probability.saddlePoint_lintegral_klDiv
  ]
  corollaries := [
    Cslib.Probability.klDiv_output_le_of_isMaxOn,
    Cslib.Probability.output_eq_of_isMaxOn,
    Cslib.Probability.iSup_lintegral_klDiv_output_eq_of_isMaxOn,
    Cslib.Probability.capacity_le_radius_le_diameter
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    0396ea213f20181a27da2d674cee256065e3ca23 \
    (https://github.com/cslib-community/cslib-frontier/pull/26339#independent-source-check)."
  scope := "Countable input or countably generated output. The output of an optimizer \
    attains the minimax value, even at infinite capacity. The radius bounds require \
    nonempty input but no optimizer."

register_result "capacity-output-radius" where
  title := "Kemperman’s capacity output law and information radius"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 5.9",
      locator := "CUP prepublication 2024-08-16, pp. 97–99 (PDF pp. 122–124)" }
  ]
  theorems := [
    Cslib.Probability.existsUnique_capacityOutput,
    Cslib.Probability.isLeast_iSup_lintegral_klDiv,
    Cslib.Probability.isLeast_iSup_klDiv
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    0396ea213f20181a27da2d674cee256065e3ca23 \
    (https://github.com/cslib-community/cslib-frontier/pull/26339#independent-source-check)."
  scope := "Countable input or countably generated output. A nonempty convex family \
    determines a unique capacity output at finite capacity. Minimax extends to infinite \
    capacity without uniqueness. The unrestricted radius formula assumes nonempty input."
