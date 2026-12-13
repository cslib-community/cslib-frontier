/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.EditDistance.SubquadraticEditDistance

/-!
# Collected results: Masek–Paterson Four-Russians subquadratic edit distance on the word RAM
-/

register_result "masek-paterson-subquadratic-edit-distance-wordram" where
  title := "Masek–Paterson Four-Russians O((max m n)² / log²(max m n)) unit-cost edit distance \
    on the word RAM"
  topic := "string algorithms"
  sources := [
    { paper := MasekPaterson1980, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.EditDistance.blockTiledEditDist_eq_editDist,
    Cslib.Algorithms.WordRAM.EditDistance.uniformComputableInTime_fourRussiansEditDist_fixed,
    Cslib.Algorithms.WordRAM.EditDistance.subquadraticEditDistSteps_rect_le_div_log_sq,
    Cslib.Algorithms.WordRAM.EditDistance.uniformComputableInO_fourRussiansEditDist_div_log_sq,
    Cslib.Algorithms.WordRAM.EditDistance.exists_subquadratic_editDistance_wordRAM
  ]
  review := .recorded
  scope := "Fixed finite alphabet Fin σ unit-cost Levenshtein edit distance on a \
    width-blind deterministic Basis.standard Word-RAM (¬ReadsWidth, IsRandFree) under standard \
    O(log(m + n)) admissible word widths (FinAlphabetPair.fixedLogWidth σ m n ≤ w, implying \
    FinAlphabetInstance.FitsWidth for 1 ≤ σ; pure blockTiledEditDist_eq_editDist requires \
    1 ≤ σ for target padding). Certifies O((max m n)² / log²(max m n)) instructions for \
    arbitrary string lengths m, n with max m n ≥ 4 (specializing to O(n² / log² n) on \
    equal-length strings) and the strict square o(n²) corollary."
