/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDefCalculus

/-!
# Determinant inequalities
-/

register_result "minkowski-determinant-positive-definite" where
  title := "Minkowski determinant inequality for positive-definite matrices"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Corollary 3.17",
      locator := "CUP prepublication 2024-08-16, p. 65 (PDF p. 90)" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.PosDef.det_rpow_add_le
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    d3f1cd72386a55165c0ae84826d60c918e9a0c60 \
    (https://github.com/cslib-community/cslib-frontier/pull/26243#independent-source-check)."
  scope := "Real positive-definite matrices of positive finite dimension."
