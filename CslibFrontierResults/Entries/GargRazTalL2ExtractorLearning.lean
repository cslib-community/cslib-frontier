/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound

/-! # Garg–Raz–Tal three-parameter L₂-extractor memory-sample lower bound -/

register_result "garg-raz-tal-l2-extractor-learning-lower-bound" where
  title := "Garg–Raz–Tal three-parameter L₂-extractor memory-sample lower bound for learning"
  topic := "statistical learning"
  sources := [
    { paper := GargRazTal2018,
      theorem := "Definition 2.1, Definition 2.3, and Theorem 1",
      locator := "§2 p. 6 and §4 pp. 8–19 (arXiv:1708.02639v1, SHA-256 \
        bbc1848f4da57c7dea15348b09b1a8ddd941f0aa181fc072c14e7c010edb604d; published STOC 2018 \
        pagination unverified)" }
  ]
  theorems := [
    Cslib.BranchingPrograms.Learning.learningSuccProb_le_of_isL2Extractor
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review against arXiv:1708.02639v1 (published \
    STOC 2018 pagination unverified); not human review."
  scope := "Proves the full three-parameter (k', ℓ', r')-L₂-extractor time-space lower bound of \
    Garg–Raz–Tal Theorem 1 on sample-level read-once branching programs \
    P : ReadOnceProgram m S (A × Bool) with final-state decoder guess : S → X over nonempty \
    finite spaces [Nonempty A] and [Nonempty X]. Given IsL2Extractor M k' ℓ' r', any 0 < γ < 1 \
    and c < γ² (strictly covering the 1 / 100 < c < 2 / 3, 3c / 2 < γ² < 1 range of Theorem 1 \
    and extending up to c < 1 via the L_∞ incoming-layer bound), explicit thresholds \
    k', ℓ' ≥ 4 / (γ² - c), and any r : ℝ with 2 * r ≤ r', 2 * r ≤ (1 - γ) * k', and \
    2 * r + 2 ≤ (1 - γ) * ℓ', width |S| ≤ 2 ^ (c * k' * ℓ') and length m ≤ 2 ^ r imply \
    learningSuccProb P guess M ≤ 4 * 2 ^ (-r) (recovering memory Ω(k' * ℓ') even when k' ≫ ℓ' \
    or k' ≫ r'; the size bound 2 ^ (2 * ℓ') < |X|, stronger than ℓ' ≤ log₂ |X|, is inferred \
    automatically from IsL2Extractor on point-mass distributions). Does not formalize weak \
    learning (Theorem 2), the L_∞-extractor equivalence (Lemmas 5.3–5.5 / Corollary 3), or \
    Section 5 applications."
