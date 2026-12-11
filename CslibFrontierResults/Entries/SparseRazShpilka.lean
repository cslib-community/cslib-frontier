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
    { paper := RazShpilka2005, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.ROABP.sparseRatROABPPIT_mem_P,
    Cslib.Algorithms.WordRAM.ROABP.sparseRazShpilkaDecide_eq_true_iff,
    Cslib.Algorithms.WordRAM.ROABP.toRatMvPolynomial_eq_zero_iff_forall_prime_le
  ]
  review := .recorded
  scope := "White-box deterministic polynomial identity testing in Cslib.Complexity.P for \
    known-variable-order integer-coefficient sparse-exponent ROABPs over ℚ on the raw \
    binary-exponent encoding encIntSparseROABP (sparseRatROABPPIT_mem_P), charging active-state \
    compression, arbitrary-exponent grouping, modular reduction, multi-prime CRT \
    (toRatMvPolynomial_eq_zero_iff_forall_prime_le), and Cook–Reckhow simulation on the \
    multi-tape Turing machine. The underlying width-blind deterministic Basis.standard Word-RAM \
    core (sparseRazShpilkaProgram, certified by intermediate step \
    answers_sparseRazShpilkaProgram_fromGroupedStream in modSparseROABPTime instructions under \
    FitsModROABPWidth) operates on the externally preprocessed, exponent-grouped, \
    active-state-compressed single-word stream encodeModSparseROABP (which the multi-tape TM \
    charges directly via encodeModSparseROABP_polyTime). Also includes Boolean-quotient reduction \
    and hypercube #SAT sum contraction."
