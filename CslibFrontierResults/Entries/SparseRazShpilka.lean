/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka

/-!
# Collected results: deterministic Raz–Shpilka PIT for sparse-exponent ROABPs
-/

register_result "raz-shpilka-sparse-roabp-pit-wordram" where
  title := "Deterministic Raz–Shpilka identity testing for sparse-exponent ROABPs on the word \
    RAM and in P"
  topic := "algebraic complexity"
  sources := [
    { paper := RazShpilka2005, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.ROABP.sparseRazShpilkaDecide_eq_true_iff,
    Cslib.Algorithms.WordRAM.ROABP.toRatMvPolynomial_eq_zero_iff_forall_prime_le,
    Cslib.Algorithms.WordRAM.ROABP.not_readsWidth_sparseRazShpilkaProgram,
    Cslib.Algorithms.WordRAM.ROABP.isRandFree_sparseRazShpilkaProgram,
    Cslib.Algorithms.WordRAM.ROABP.answers_sparseRazShpilkaProgram,
    Cslib.Algorithms.WordRAM.ROABP.sparseRatROABPPIT_mem_P
  ]
  review := .recorded
  scope := "White-box deterministic polynomial identity testing for known-variable-order \
    sparse-exponent ROABPs over prime fields ZMod p (width-blind deterministic Basis.standard \
    Word-RAM program sparseRazShpilkaProgram running in modSparseROABPTime = \
    O(L * (w ^ 3 * s + w * log p) + m * w) instructions, where L = layers.length, w = effWidth, \
    s = maxActiveExps, m = totalTerms, p = modulus, on the active-state-compressed, \
    exponent-grouped single-word stream encodeModSparseROABP under FitsModROABPWidth) and over ℚ \
    via multi-prime CRT (sparseRatROABPPIT_mem_P in Cslib.Complexity.P on the raw binary \
    encoding encIntSparseROABP). Also includes Boolean-quotient reduction and hypercube #SAT \
    sum contraction."
