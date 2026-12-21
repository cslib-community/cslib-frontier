/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.ListDecoding.CertificateBound

/-!
# Collected results: list-size bounds for low-dimensional affine subspaces
-/

register_result "tamo-affine-subspace-list-size-bound" where
  title := "List-size bound for low-dimensional affine subspaces of linear codes \
    (combinatorial ℓ = 1 case)"
  topic := "codes"
  sources := [
    { paper := Tamo2024,
      theorem := "Lemma 3.1 (combinatorial list-decoding ℓ = 1 case)",
      locator := "arXiv:2312.17097v1, Section 2.1 (p. 6), Lemma 3.1 and Observation 3.2 (p. 8)" }
  ]
  theorems := [
    Cslib.Code.encard_affineSubspace_inter_le_of_finrank_le,
    Cslib.Code.isListDecodable_of_forall_affineSubspace_finrank_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent reviewer-neon-6a8b-pr9366 checked \
    arXiv:2312.17097v1 \
    (SHA-256 298c9f1e760982cd7cb5e2fcf07a8a96a1cd11cb997823071b7e8381a738f599), Section 2.1 \
    (p. 6), Lemma 3.1 (p. 8), and Observation 3.2 (p. 8), against both theorem statements and \
    their opened definitions at dd1f3cd110 in PR #9366 (2026-12-01; published IEEE PDF not \
    inspected)."
  scope := "Combinatorial list-decoding (ℓ = 1) specialization of Tamo2024 Lemma 3.1 over an \
    arbitrary field F, finite-dimensional F-vector-space alphabet β, and finite nonempty \
    coordinate index ι: any affine subspace A of ι → β of dimension at most r whose nonzero \
    direction vectors have Hamming weight at least δ * |ι| (with δ ≤ 1) meets every closed \
    Hamming ball of relative radius δ - ε (0 < ε) in at most ⌊(1 / ε) ^ r⌋₊ points \
    (encard_affineSubspace_inter_le_of_finrank_le), and any linear code C whose closed-ball \
    lists at relative radius ρ ≤ δ - ε each lie in an affine subspace A with A.direction ≤ C \
    and dimension at most r is (ρ, ⌊(1 / ε) ^ r⌋₊)-list-decodable under \
    Cslib.Code.IsListDecodable (isListDecodable_of_forall_affineSubspace_finrank_le). \
    Strictly generalizes the source's finite-field linear-subspace setting (dropping 0 < δ; \
    δ ≤ 1 only excludes vacuous weight bounds on A.direction = ⊥). List recovery (ℓ > 1), \
    the randomized Prune algorithm of Lemma 3.1, and code-family affine-containment proofs \
    are not formalized."

register_result "srivastava-affine-line-list-size-bound" where
  title := "List-size bound for one-dimensional affine subspaces in open Hamming balls"
  topic := "codes"
  sources := [
    { paper := Srivastava2025,
      theorem := "Lemma 4.1",
      locator := "arXiv:2410.09031v1, Definition 3.3 (p. 5) and Lemma 4.1 (p. 6)" }
  ]
  theorems := [
    Cslib.Code.encard_affine_line_inter_lt_le,
    Cslib.Code.isListDecodable_affine_line
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent reviewer-neon-6a8b-pr9366 checked \
    arXiv:2410.09031v1 \
    (SHA-256 58b0f58b32b193a53d11ec8fff6d546965e99dc4994f41cb51fa7d9b006f7d74), Definition 3.3 \
    (p. 5) and Lemma 4.1 (p. 6), against both theorem statements and their opened definitions \
    at dd1f3cd110 in PR #9366 (2026-12-01; published SODA proceedings PDF not inspected)."
  scope := "Arbitrary-field generalization of Srivastava2025 Lemma 4.1 over any field F, \
    F-vector-space alphabet β, finite coordinate index ι, and t : ℕ (including t = 0): any \
    one-dimensional affine subspace A of ι → β whose nonzero direction vectors have Hamming \
    weight at least δ * |ι| meets every open Hamming ball of relative radius \
    (t / (t + 1)) * δ (matching Definition 3.3's strict inequality Δ(g, h) < η) in at most t \
    points (encard_affine_line_inter_lt_le), and is (ρ, t)-list-decodable under closed-ball \
    Cslib.Code.IsListDecodable for every ρ < (t / (t + 1)) * δ \
    (isListDecodable_affine_line). The strict inequality is sharp at the boundary (tested on \
    the ternary length-3 repetition code at t = 2, ρ = 2 / 3). Higher-dimensional affine \
    subspace bounds (Lemma 4.3) and folded Reed–Solomon list-size theorems are not \
    formalized."
