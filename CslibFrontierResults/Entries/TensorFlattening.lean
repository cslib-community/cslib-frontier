/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.MatrixRank

register_result "flattening-rank-additive-on-genuine-cuts" where
  title := "Flattening rank across a nontrivial cut is additive on tensor direct sums"
  topic := "algebraic complexity"
  sources := [
    { paper := OpenAI2026EuclideanSpectrum,
      theorem := "Nontrivial-cut flattening example (unnumbered)",
      locator := "§2.1, p. 7, with the occupied-site grouping argument in §2.2, p. 8" }
  ]
  theorems := [Cslib.PartyTensor.SpectralPoint.matrixRank_pull_isAdditive_iff]
  scope := "Over any field, for a finite family of tensor legs in finite-dimensional based \
    spaces, the paper gives additivity of flattening rank under block direct sums when both \
    sides contain a leg. In Lean the cut is a map to Fin 2, and this condition is surjectivity. \
    The native proof also establishes the converse by applying additivity to two unit tensors \
    when a side is empty."
  review := .agentReviewed
  reviewNote := "codex-finite-party-review checked the statement and definitions against \
    §§2.1–2.2, pp. 7–8, and cutMatrix_rank_sumCoeff and group_add_equivalent in the Lean \
    release at openai/math 3344da5. \
    https://github.com/cslib-community/cslib-frontier/pull/10634#issuecomment-7367053723"
