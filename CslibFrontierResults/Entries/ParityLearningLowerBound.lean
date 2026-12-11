/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound

/-! # Raz parity-learning and second-moment extractor memory-sample lower bounds -/

register_result "raz-parity-learning-memory-sample-lower-bound" where
  title := "Raz Ω(n²)-memory vs. 2^Ω(n)-sample lower bound for parity learning on read-once \
    branching programs"
  topic := "statistical learning"
  sources := [
    { paper := Raz2018,
      theorem := "Theorem 1 and Theorem 2",
      locator := "§1.4 p. 4 and §7 p. 19 (arXiv:1602.05161v1; published JACM pagination \
        unverified)" },
    { paper := GargRazTal2018,
      theorem := "Definition 2.1, Theorem 1, and Section 4",
      locator := "§2 p. 6 and §4 pp. 8–19 (arXiv:1708.02639v1; published STOC pagination \
        unverified)" }
  ]
  theorems := [
    Cslib.BranchingPrograms.Learning.IsSecondMomentExtractor.toL2Extractor,
    Cslib.BranchingPrograms.Learning.isSecondMomentExtractor_dotProduct,
    Cslib.BranchingPrograms.Learning.learningSuccProb_le_two_pow_div_card,
    Cslib.BranchingPrograms.Learning.learningSuccProb_le_of_isSecondMomentExtractor,
    Cslib.BranchingPrograms.Learning.parityLearning_memory_sample_lower_bound,
    Cslib.BranchingPrograms.Learning.readOnceProgram_parityLearning_lower_bound
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review against arXiv:1602.05161v1 and \
    arXiv:1708.02639v1 (published JACM and STOC pagination unverified); not human review."
  scope := "Proves a fixed-constant (c = 1 / 400, α = 1 / 40) specialization of Raz's Theorem 1 \
    for all n : ℕ: every sample-level read-once branching program \
    P : ReadOnceProgram m S (BitString n × Bool) (parityLearning_memory_sample_lower_bound) or \
    bit-by-bit read-once program P : ReadOnceProgram (m * (n + 1)) S Bool \
    (readOnceProgram_parityLearning_lower_bound) recovering a uniform parity secret \
    x : BitString n with success probability strictly exceeding 2 ^ (-n / 40) requires either \
    width |S| ≥ 2 ^ (n² / 400) or sample count m ≥ 2 ^ (n / 40). Does not formalize the full \
    c < 1 / 20 range or the affine-subspace strengthening of Raz Theorem 2. Derived via a \
    general memory-sample bound (learningSuccProb_le_of_isSecondMomentExtractor) for two-parameter \
    second-moment extractors (IsSecondMomentExtractor), which is strictly stronger than the \
    three-parameter (k, ℓ)-L₂-extractor condition IsL2Extractor of Garg–Raz–Tal Definition 2.1 \
    (the full three-parameter Garg–Raz–Tal Theorem 1 remains tracked under #11937; \
    learningSuccProb, IsL2Extractor, and IsSecondMomentExtractor require [Nonempty A] and \
    [Nonempty X] so division by Fintype.card never hits 0 / 0, and BitString n is nonempty for \
    all n : ℕ)."
