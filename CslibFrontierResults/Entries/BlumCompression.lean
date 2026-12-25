/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.BlumComplexity.Compression

/-! # Collected results: Blum's compression theorem -/

register_result "blum-compression-theorem" where
  title := "Blum's compression theorem"
  topic := "abstract complexity"
  sources := [
    { paper := Blum1967, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.BlumComplexity.BlumMeasure.compression_theorem_ae,
    Cslib.BlumComplexity.BlumMeasure.compression_theorem
  ]
  corollaries := [
    Cslib.BlumComplexity.BlumMeasure.compression_theorem_of_isHonest,
    Cslib.BlumComplexity.BlumMeasure.not_exists_compression_of_computable
  ]
  review := .recorded
  scope := "For every Blum complexity measure on Mathlib's numbering Nat.Partrec.Code there is one \
    computable h such that C_t is strictly contained in C_{n ↦ h n (t n)} whenever t is the \
    running time of a program that computes a total function. Classes bound the cost almost \
    everywhere. The stronger form gives a 0/1-valued function whose every program costs more than \
    t almost everywhere, with a program computable from the given one and of cost at most \
    h n (t n) almost everywhere. The corollaries extend the class form to all g-honest bounds, \
    for each computable g, and show by the gap theorem (Borodin1972) that no computable h works \
    for all computable bounds t; they are not attributed to the cited paper. The source theorem \
    number and locator await an independent primary-source check."
