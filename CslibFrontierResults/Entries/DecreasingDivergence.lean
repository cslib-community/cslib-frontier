/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Divergence.Decreasing

/-!
# Divergence on decreasing sigma-algebras
-/

register_result "decreasing-divergence" where
  title := "Divergence on a decreasing sequence of sigma-algebras"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Proposition 4.12",
      locator := "CUP prepublication 2024-08-16, pp. 80–81 (PDF pp. 105–106), (4.24)" }
  ]
  theorems := [
    Cslib.Probability.antitone_and_tendsto_klDiv_trim_iInf
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    948890efb3ce6035125be739c1207736bd88882f \
    (https://github.com/cslib-community/cslib-frontier/pull/26325#independent-source-check)."
  scope := "Finite initial divergence. The ambient sigma-algebra can be the first one."
