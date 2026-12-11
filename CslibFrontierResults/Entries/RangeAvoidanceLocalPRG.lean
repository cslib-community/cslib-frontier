/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.TwoLocal
import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.LocalPRGCellProbe

/-!
# Collected results: `NC⁰₂-Avoid ∈ FP` and local PRG linear-distinguisher barrier
-/

register_result "guruswami-lyu-wang-two-local-range-avoidance" where
  title := "Guruswami–Lyu–Wang: deterministic polynomial-time range avoidance for 2-local \
    circuits (NC⁰₂-Avoid ∈ FP)"
  topic := "search problems"
  sources := [
    { paper := GuruswamiLyuWang2022,
      theorem := "Theorem 3",
      locator := "LIPIcs APPROX/RANDOM 2022 Vol. 245, §1.1.2 p. 20:5" }
  ]
  theorems := [
    Cslib.Complexity.exists_twoLocal_avoid_computableInPolyTime,
    Cslib.Complexity.solveTwoLocal_rangeAvoidance,
    Cslib.Complexity.computableInPolyTime_solveTwoLocal
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source verification by up-rev-12185-r3 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7497266377) \
    against LIPIcs APPROX/RANDOM 2022 Vol. 245 DROPS PDF (SHA-256 fcc6df26c73c8256, §1.1.2 \
    Thm. 3 p. 20:5), extending the Lean statement audit by up-rev-12185-r2 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7494780260); \
    not human review."
  scope := "Deterministic, oracle-free native multi-tape Turing machine (ComputableInPolyTime) \
    solving RangeAvoidance for every admitted De Morgan RangeAvoidanceInstance (inputLen < \
    outputLen) satisfying syntactic 2-locality (IsKLocal 2, whose backward-cone soundness \
    dependsOn_of_isKLocal implies semantic 2-locality), proved via 2-variable F₂ ANF extraction, \
    iterative quadratic variable locking, and augmented F₂ Gaussian elimination."

register_result "mossel-shpilka-trevisan-local-prg-linear-barrier" where
  title := "Mossel–Shpilka–Trevisan: unconditional linear-distinguisher barrier for t-local PRGs \
    at stretch O_t(n^⌊t/2⌋)"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := MosselShpilkaTrevisan2006,
      theorem := "Theorem 7",
      locator := "ECCC TR03-043, §4 printed pp. 6–7 (PDF pp. 7–8)" }
  ]
  theorems := [
    Cslib.Complexity.localPRG_linear_distinguisher_barrier
  ]
  corollaries := [
    Cslib.Complexity.exists_evenLocal_resilient_avoid,
    Cslib.Complexity.exists_kLocal_degree_avoid,
    Cslib.Complexity.static_cellProbe_resilient_quadratic_break_lb
  ]
  review := .recorded
  reviewNote := "Primary ECCC TR03-043 PDF (SHA-256 e781432e93cb9867; RSA 29(1) pagination \
    unverified) read by authoring agent on 2026-12-07 UTC; independent 6-point Lean statement \
    audit by up-rev-12185-r2 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7494780260); \
    not yet independently checked against the primary ECCC PDF (eccc.weizmann.ac.il unreachable \
    from up-rev-12185-r3 in \
    https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7497266377) or \
    human-reviewed."
  scope := "Unconditional linear-distinguisher barrier for every t ≥ 2 and every semantic t-local \
    Boolean map G : SemanticLocalMap n m t with m > monomialCount n (t / 2) + 2 ^ (2 * t + 1) * \
    nonemptySubsetCount n ((t - 1) / 2), producing a nonempty XOR test J with linearTestBias ≥ \
    1 / 2 ^ (2 * t + 1) (matching and sharpening ECCC TR03-043 Theorem 7's n ^ ⌈t / 2⌉ stretch \
    exponent to n ^ ⌊t / 2⌋ via CorrelationImmunity / Siegenthaler). Note: the corollary \
    static_cellProbe_resilient_quadratic_break_lb is a restricted (k - 1)-Fourier-resilient w = 1 \
    non-adaptive bound, not unrestricted Theorem 1 of KortenPitassiImpagliazzo2025 (ECCC TR25-030, \
    p. 4), which remains open."
