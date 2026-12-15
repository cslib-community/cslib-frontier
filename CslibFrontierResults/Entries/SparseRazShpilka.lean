/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka

/-!
# Collected results: deterministic Raz–Shpilka PIT for sparse-exponent ROABPs in `P`
-/

register_result "raz-shpilka-sparse-roabp-pit-p" where
  title := "Deterministic Raz–Shpilka identity testing for sparse-exponent ROABPs in P"
  topic := "algebraic complexity"
  sources := [
    { paper := RazShpilka2005,
      theorem := "Section 2.2, Theorem 4 (deterministic poly-time basis-reduction PIT for \
        non-commutative ABPs, adapted here to known-order sparse-exponent commutative ROABPs \
        over ℚ)",
      locator := "Author PDF (cs.tau.ac.il/~shpilka/publications/RazShpilka_PIT.pdf, 16 pp., \
        preprint of CC 14(1):1–19, 2005), §2.2 Theorem 4 p. 9" }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.ROABP.sparseRatROABPPIT_mem_P,
    Cslib.Algorithms.WordRAM.ROABP.sparseRazShpilkaDecide_eq_true_iff,
    Cslib.Algorithms.WordRAM.ROABP.toRatMvPolynomial_eq_zero_iff_forall_prime_le
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit 0d67ba64b3 by reviewer-t1-1c-shard4 (agent review, \
    not human review) against RazShpilka2005 author PDF \
    (https://www.cs.tau.ac.il/~shpilka/publications/RazShpilka_PIT.pdf, SHA-256 382f3445, \
    §2.2 Thm. 4 p. 9) and Lean declarations IntSparseROABP, encIntSparseROABP, \
    sparseRatROABPPIT_mem_P, sparseRazShpilkaDecide_eq_true_iff, and \
    toRatMvPolynomial_eq_zero_iff_forall_prime_le. Confirmed faithful end-to-end Complexity.P \
    membership on raw binary-exponent encoding (adapting Raz–Shpilka's non-commutative ABP basis \
    reduction to known-order sparse-exponent commutative ROABPs with multi-prime CRT). Published \
    CC 2005 journal pagination was not inspected directly."
  scope := "Adapts Raz–Shpilka (2005) Theorem 4's non-commutative ABP basis-reduction PIT \
    algorithm to white-box deterministic polynomial identity testing in Cslib.Complexity.P for \
    commutative known-variable-order integer-coefficient sparse-exponent ROABPs over ℚ on the \
    raw binary-exponent encoding encIntSparseROABP (sparseRatROABPPIT_mem_P), charging \
    active-state compression, arbitrary-exponent grouping, modular reduction, multi-prime CRT \
    (toRatMvPolynomial_eq_zero_iff_forall_prime_le), and Cook–Reckhow simulation on the \
    multi-tape Turing machine. The underlying width-blind deterministic Basis.standard Word-RAM \
    core (sparseRazShpilkaProgram, certified by intermediate step \
    answers_sparseRazShpilkaProgram_fromGroupedStream in modSparseROABPTime instructions under \
    FitsModROABPWidth) operates on the externally preprocessed, exponent-grouped, \
    active-state-compressed single-word stream encodeModSparseROABP (which the multi-tape TM \
    charges directly via encodeModSparseROABP_polyTime). Also includes Boolean-quotient reduction \
    and hypercube #SAT sum contraction."
