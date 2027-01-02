/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.MatrixMortality.Collatz
import CslibFrontier.Computability.PostCorrespondence.MatrixMortality

/-! # Collected results: undecidability of matrix mortality -/

register_result "matrix-mortality-undecidability" where
  title := "Mortality of 3 × 3 integer matrices is undecidable"
  topic := "computability"
  original := true
  sources := []
  theorems := [
    Cslib.MatrixMortality.not_computablePred_isMortal
  ]
  corollaries := [
    Cslib.MatrixMortality.isMortal_mortalityMatrices_iff,
    Cslib.MatrixMortality.halting_manyOneReducible_isMortal,
    Cslib.MatrixMortality.not_computablePred_isMortal_of_three_le,
    Cslib.MatrixMortality.computablePred_isMortal_one
  ]
  review := .recorded
  scope := "Independent formulation of the undecidability of 3 × 3 integer matrix mortality \
    (background: [Paterson1970]; exact correspondence with Paterson's construction is not \
    claimed): it is not a computable predicate (Mathlib ComputablePred) whether a finite list of \
    3 × 3 integer matrices has a nonempty product, repetitions allowed, equal to the zero \
    matrix. The same holds for n × n matrices for each n ≥ 3, by padding with zeros. The \
    proof is a many-one reduction from Post's correspondence problem over Bool yielding two \
    matrices per domino (or m + 1 matrices for an MPCP instance with m non-start dominoes). No \
    bound on the number of matrices is proved, and 2 × 2 matrices are not treated."

register_result "matrix-mortality-rank-one-conversion" where
  title := "A list with a matrix of rank one is mortal iff a product of the others takes its \
    image into its kernel"
  topic := "computability"
  sources := [
    { paper := QuartzShevchenkoDeSterckLiu2026,
      theorem := "Lemma 3.1 (rank-one conversion)",
      locator := "arXiv:2611.06562v1, §3, p. 4; proof in Appendix A, p. 13" },
    { paper := AnthropicCryptoNotes2026MatrixMortality,
      theorem := "Section 2.1 (the rank-one observation of Bournez and Branicky)",
      locator := "note 000191 at crypto-notes commit a9d52cd52, PDF p. 2; \
        mortal_iff_exists_product in its Lean" }
  ]
  theorems := [Cslib.MatrixMortality.isMortal_append_map_vecMulVec_iff]
  corollaries := [Cslib.MatrixMortality.isMortal_borderedMatrices_iff]
  scope := "SOURCE: for a finite G ⊆ GL₂(ℚ) and R = uλ of rank one with image s and kernel t, \
    G ∪ {R} is mortal iff some possibly empty product W of G has W(s) = t (Lemma 3.1); the \
    note states the same for one rank-one matrix v uᵀ and any set of n × n matrices over a \
    domain as the vanishing of uᵀ W v. LEAN: isMortal_append_map_vecMulVec_iff states the \
    bilinear form for square matrices over a commutative domain and any list S, not necessarily \
    invertible, with several rank-one matrices vecMulVec v u sharing the column v, under the \
    needed hypothesis that there is at least one. The 3 × 3 PCP reduction \
    (isMortal_borderedMatrices_iff) is derived from it. NOT COVERED: the undecidability of \
    2 × 2 mortality (Theorem 1.1 of both sources), tracked in #26479."

register_result "matrix-mortality-collatz" where
  title := "Three 2 × 2 integer matrices are mortal iff the Collatz iteration takes n to 1"
  topic := "computability"
  sources := [
    { paper := AnthropicCryptoNotes2026MatrixMortality,
      theorem := "Section 2.1 (the three Collatz matrices)",
      locator := "note 000191 at crypto-notes commit a9d52cd52, PDF pp. 2–3; \
        collatzMortality in its Lean" }
  ]
  theorems := [Cslib.MatrixMortality.isMortal_collatzMatrices_iff]
  scope := "SOURCE: diag(1, 2), [[3, 1], [0, 2]] and [[n, -n], [1, -1]] are mortal exactly when \
    the Collatz iteration takes the positive integer n to 1. LEAN: isMortal_collatzMatrices_iff \
    states this for every n : ℕ with the shortcut map n ↦ n / 2 (n even), (3n + 1) / 2 (n odd), \
    as the note's Lean does; for n = 0 both sides are false."
