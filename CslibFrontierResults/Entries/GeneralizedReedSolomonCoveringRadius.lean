/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonCoveringRadius

/-!
# Covering radius of generalized Reed–Solomon codes
-/

register_result "generalized-reed-solomon-covering-radius" where
  title := "The covering radius of a generalized Reed–Solomon code is its redundancy"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.5", locator := "Ch. 5, Problems, pp. 165–166" }
  ]
  theorems := [Cslib.Code.generalizedReedSolomon_lt_succ,
    Cslib.Code.le_hammingDist_of_mem_generalizedReedSolomon,
    Cslib.Code.hammingCoveringRadius_generalizedReedSolomon]
  corollaries := [Cslib.Code.exists_mem_generalizedReedSolomon_hammingDist_le]
  review := .recorded
  scope := "For distinct locators and nonzero weights, increasing k below the length strictly \
    enlarges the code. The weighted evaluation of X^k has distance at least n − k from every \
    codeword, while interpolation makes every ambient word lie within distance n − k. This is \
    Roth's d − 1 on his parameter range."
