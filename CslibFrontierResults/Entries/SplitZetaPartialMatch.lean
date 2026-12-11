/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch

/-!
# Collected results: Yates `#OV` and split-ternary-zeta `#PartialMatch` on the word RAM
-/

register_result "sharp-ov-yates-wordram" where
  title := "Subquadratic #OV via binary Yates zeta transform on the word RAM"
  topic := "fine-grained complexity"
  sources := [
    { paper := BjorklundHusfeldtKoivisto2009, theorem := unverified, locator := unverified },
    { paper := Williams2014, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpOV_zeta_program,
    Cslib.Algorithms.WordRAM.OrthogonalVectors.sharpOV_zeta_time_le_rpow
  ]
  review := .recorded
  scope := "Width-blind deterministic Basis.standard Word-RAM solver for counting orthogonal \
    vectors (#OV) reusing the binary Yates subset-zeta butterfly from \
    CslibFrontier.Algorithms.WordRAM.Yates (pow2Prog, natZetaAtProg). Runs in \
    O((|A| + |B| + 2 ^ d) * (d + 1)) instructions under OVFitsWidth, which is strictly \
    subquadratic O(d * N ^ max 1 c) whenever d ≤ c * log₂ N with c < 2."

register_result "split-ternary-zeta-partial-match-wordram" where
  title := "Split-ternary-zeta subquadratic #PartialMatch for d ≤ c log₂ N (c < log₃ 6) on the \
    word RAM"
  topic := "fine-grained complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Algorithms.WordRAM.OrthogonalVectors.sharpPartialMatch_eq_sharpOV_pmToOV,
    Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_computableInO_pmToOV,
    Cslib.Algorithms.WordRAM.OrthogonalVectors.splitZeta_optimal_time_le_rpow,
    Cslib.Algorithms.WordRAM.OrthogonalVectors.splitZeta_exponent_lt_two,
    Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpPartialMatch_splitZeta_program,
    Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpPartialMatch_subquad_program
  ]
  review := .recorded
  scope := "Elementary meet-in-the-middle / split-ternary-zeta extension of binary Yates \
    (not the Chan–Williams polynomial method): splits coordinates into d₁ = min d ⌊log₃(max 1 q)⌋ \
    ternary-zeta dimensions and d₂ = d - d₁ query-expansion dimensions on a width-blind \
    deterministic Basis.standard Word-RAM (¬ReadsWidth, IsRandFree), achieving strictly \
    subquadratic time O(d * N ^ max 1 (1 + c - log₃ 2)) whenever d ≤ c * log₂ N with \
    c < log₃ 6 ≈ 1.6309 (where N = |db| + |queries| + 2), together with the exact linear-time \
    2d-coordinate #PartialMatch-to-#OV reduction pmToOV."
