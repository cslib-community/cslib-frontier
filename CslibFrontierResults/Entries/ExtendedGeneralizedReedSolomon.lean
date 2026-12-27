/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.ExtendedGeneralizedReedSolomon

/-!
# Doubly extended generalized Reed–Solomon codes
-/

register_result "doubly-extended-grs" where
  title := "Doubly extended GRS codes are MDS and closed under duality"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.2", locator := "Ch. 5, Problems, pp. 163–164" }
  ]
  theorems := [Cslib.Code.finrank_parityCheckCode_grsParityCheckAtInfinity,
    Cslib.Code.minDist_parityCheckCode_grsParityCheckAtInfinity,
    Cslib.Code.orthogonal_grsParityCheckAtInfinity]
  corollaries := [Cslib.Code.le_minDist_parityCheckCode_grsParityCheckAtInfinity,
    Cslib.Code.grsInfinityDualWeights_ne_zero]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex source check and whole review of Roth Problem 5.2: \
    https://github.com/cslib-community/cslib-frontier/pull/23013#issuecomment-8104181548"
  scope := "The parity-check matrix uses distinct finite locators and one infinity coordinate, \
    which has a nonzero weight only in the last check row. With r checks, the dimension is \
    length minus r for r at most the length. The distance is r + 1 for positive dimension. \
    The distance lower bound holds for any r, with the zero code at or above the length. \
    The dual uses the same locators and explicit nonzero weights."
