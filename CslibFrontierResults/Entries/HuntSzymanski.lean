/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.EditDistance.HuntSzymanski

/-!
# Collected results: Hunt–Szymanski sparse longest common subsequence on the word RAM
-/

register_result "hunt-szymanski-lcs-wordram" where
  title := "Hunt–Szymanski O((r + m + n) log n) sparse longest common subsequence on the word RAM"
  topic := "string algorithms"
  sources := [
    { paper := HuntSzymanski1977, theorem := unverified, locator := unverified },
    { paper := Apostolico1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.EditDistance.computesListInTime_huntSzymanskiLCS,
    Cslib.Algorithms.WordRAM.EditDistance.computesInTime_huntSzymanskiLength,
    Cslib.Algorithms.WordRAM.EditDistance.uniformComputableInTime_huntSzymanskiLength,
    Cslib.Algorithms.WordRAM.EditDistance.huntSzymanskiFitsWidth_of_logWidth
  ]
  corollaries := [
    Cslib.Algorithms.Lean.EditDistance.huntSzymanskiThresh_spec,
    Cslib.Algorithms.Lean.EditDistance.huntSzymanskiLength_eq_lcsLength,
    Cslib.Algorithms.Lean.EditDistance.huntSzymanskiLCS_spec,
    Cslib.Algorithms.Lean.EditDistance.matchPairs_eq_card
  ]
  review := .recorded
  scope := "Sparse longest common subsequence over arbitrary word sequences I : WordSeqPair \
    (reusing WordSeqPair.encode and Cslib.Algorithms.Lean.EditDistance.lcsLength) with sparsity \
    parameter r = matchPairs I.src I.tgt = |{(i, j) | x[i] = y[j]}|. Fixed 24-register \
    width-blind deterministic Basis.standard Word-RAM programs (¬ReadsWidth, IsRandFree) \
    reconstruct an optimal LCS (huntSzymanskiLCS I.src I.tgt) and compute lcsLength I.src I.tgt \
    in at most 66 * (r + m + n + 1) * (⌊log₂ n⌋ + 1) instructions (specializing to \
    O((r + n) log n) when m = n) at any word width fitting m + 5n + 2r + 6 (implied by \
    logarithmic width 2 * (⌊log₂(m + n + 2)⌋ + 4) ≤ w). The pure specification theorems hold over \
    any alphabet with DecidableEq. Source texts were not inspected locally; citations are \
    recorded at paper level."
