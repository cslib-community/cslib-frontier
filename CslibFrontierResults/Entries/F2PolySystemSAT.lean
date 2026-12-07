/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.SAT.F2PolySystemSAT

/-!
# Collected results: `GF(2)` polynomial-system SAT and `𝔽₂` Fast Möbius Transform
-/

open Cslib.Algorithms.SAT

register_result "f2-fast-mobius-transform-wordram" where
  title := "Exact 𝔽₂ Fast Möbius Transform involution and O(k 2^k) word-RAM evaluation"
  topic := "SAT and exponential algorithms"
  sources := [
    { paper := BjorklundHusfeldtKoivisto2009, theorem := unverified, locator := unverified },
    { paper := Williams2014, theorem := unverified, locator := unverified }
  ]
  theorems := [
    yates_mobius_eq_zeta_zmod2,
    yates_zeta_zeta_zmod2,
    evalLowDegByFMT_eq_truthTable,
    computesListInTime_f2FmtProgram
  ]
  corollaries := [
    not_readsWidth_f2FmtProgram,
    isRandFree_f2FmtProgram
  ]
  review := .recorded
  scope := "Over ZMod 2, Yates.mobius coincides with Yates.zeta and is an exact involution \
    converting between ANF coefficients and 2^k-entry truth tables, so two FMT passes around \
    Hamming-weight truncation reconstruct any degree-≤ K Boolean function from its weight-≤ K \
    values (evalLowDegByFMT_eq_truthTable). f2FmtProgram lowers the in-place XOR butterfly to \
    deterministic width-blind Cslib.WordRAM (Basis.standard), evaluating Yates.zeta on any \
    k-variable table I : F2FmtInstance in at most 15 * k * 2^k + 10 instructions whenever \
    I.FitsWidth w. Primary-source theorem and section locators are marked unverified pending \
    direct inspection of the published PDFs."

register_result "chevalley-warning-f2" where
  title := "Chevalley–Warning parity and nonzero-root theorem over 𝔽₂"
  topic := "SAT and exponential algorithms"
  sources := [
    { paper := Chevalley1935, theorem := unverified, locator := unverified },
    { paper := Warning1935, theorem := unverified, locator := unverified }
  ]
  theorems := [
    chevalley_warning_f2,
    chevalley_warning_f2_exists_nonzero
  ]
  corollaries := [
    sum_cube_eq_zero_of_mem_lowDegree,
    partialSum_mem_lowDegree
  ]
  review := .recorded
  scope := "Specialized to GF(2) multilinear polynomial systems sys : F2PolySystem n m with \
    per-polynomial degree bounds d : Fin m → ℕ satisfying ∑ i, d i < n: chevalley_warning_f2 \
    proves the number of common zeros in BitString n is even (0 in ZMod 2), and \
    chevalley_warning_f2_exists_nonzero deduces a nonzero root whenever the all-zero vector is \
    a root. The general finite-field GF(q) statement is not formalized here. Exact historical \
    theorem and page locators are marked unverified pending direct inspection."

register_result "lptwy-f2-polysystem-sat" where
  title := "Sub-2^n randomized word-RAM satisfiability for degree-d GF(2) polynomial systems"
  topic := "SAT and exponential algorithms"
  sources := [
    { paper := LokshtanovPaturiTamakiWilliamsYu2017, theorem := unverified, locator := unverified }
  ]
  theorems := [
    lptwyPMF_false_of_not_satisfiable,
    lptwyPMF_true_ge_of_satisfiable,
    lptwyProgram_spec,
    lptwyProgram_reject_of_not_satisfiable,
    lptwyProgram_accept_ge_of_satisfiable,
    exists_lptwyWordRAMTime_lt_two_pow
  ]
  corollaries := [
    lptwyAmplifiedPMF_true_ge_of_satisfiable,
    lptwyProgram_accept_two_mul_ge_of_satisfiable,
    lptwyWordRAMTime_lt_two_pow,
    not_readsWidth_lptwyProgram
  ]
  review := .recorded
  scope := "Certified width-blind randomized Cslib.WordRAM (Basis.standard) realization of the \
    LPTWY algorithm over GF(2) for syntactic multilinear systems sys : F2PolySystem n m of \
    degree ≤ d. For any word width w with Fits w (lptwyWordBound d reps sys) and fuel \
    T ≥ lptwyWordRAMTime d reps sys, lptwyProgram halts within T instructions making at most \
    lptwyRandCalls d reps coin flips, has zero false positives \
    (lptwyProgram_reject_of_not_satisfiable), accepts every satisfiable degree-≤ d system with \
    probability ≥ 1 - (5/8)^reps (≥ 1 - 2^(-k) for reps = 2 * k), and achieves worst-case time \
    strictly below 2^n whenever m + sys.syntaxSize ≤ A * (n + 1)^c for large enough n \
    (exists_lptwyWordRAMTime_lt_two_pow, with block size n₂ = lptwyBlock n d ≥ n / (6 * d) for \
    d ≥ 1 and large n). Formalizes the GF(2) case (not general GF(q)); SODA 2017 internal \
    theorem and section locators are marked unverified pending direct PDF inspection."
