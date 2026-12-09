/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.BreakingMinskyPapert
import CslibFrontier.Foundations.BooleanAnalysis.RobustPolynomials
import CslibFrontier.Foundations.BooleanAnalysis.TwoHalfspacesThresholdDegree

/-!
# Collected results: Sherstov Boolean-polynomial threshold and approximate-degree bounds
-/

register_result "sherstov-breaking-minsky-papert-ac0-threshold-degree" where
  title := "Depth-3 AC⁰ threshold-degree lower bound Ω((n / log n)^(2/5)) breaking Minsky–Papert"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := Sherstov2018Breaking, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.BitString.not_isPTF_orComp_of_not_hasOneSidedApprox,
    Cslib.BitString.not_hasOneSidedApprox_elementDistinctness,
    Cslib.BitString.not_isPTF_bmpFunc,
    Cslib.BitString.not_forall_isPTF_bmpLang_of_lt_two_fifths,
    Cslib.BitString.not_forall_isPTF_bmpLang_one_third
  ]
  corollaries := [
    Cslib.BitString.bmpLang_mem_AC0Depth_three,
    Cslib.BitString.bmpLang_mem_AC0,
    Cslib.BitString.exists_discrepancy_le_bmpPattern,
    Cslib.BitString.publicCoin_ecomplexity_bmpPattern_ge,
    Cslib.BitString.privateCoin_ecomplexity_bmpPattern_ge
  ]
  review := .recorded
  scope := "Finite Boolean cubes BitString n → Bool and canonical AC0Depth 3 circuits. Proves \
    log-free one-sided-approximate-degree to threshold-degree amplification, the \
    Ω((n / log n) ^ (2 / 3)) one-sided approximate-degree lower bound for elementDistinctness, \
    the resulting depth-3 AC⁰ threshold-degree lower bound Ω((n / log n) ^ (2 / 5)) strictly \
    exceeding Minsky–Papert's n ^ (1 / 3), and 2 ^ (-Ω((N / log N) ^ (2 / 5))) pattern-matrix \
    discrepancy and randomized communication lower bounds. The iterative depth-k read-once NOR \
    hierarchy approaching n ^ (1 / 2) and smooth-dual sign-rank extensions remain open. \
    Paper-level citation only; awaits independent statement-to-source check."

register_result "sherstov-robust-polynomials-tribes-approx-degree" where
  title := "Noise-robust polynomials, log-free approximate-degree composition, and O(√(m·n)) Tribes"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := Sherstov2013, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.BitString.exists_robust_mvPolynomial_sign,
    Cslib.BitString.exists_robust_mvPolynomial,
    Cslib.BitString.exists_robust_mvPolynomial_eps,
    Cslib.QueryComplexity.approxDegree_comp_le,
    Cslib.QueryComplexity.approxDegree_comp_pow_half_le,
    Cslib.QueryComplexity.approxDegree_andOfOr_le_sqrt,
    Cslib.QueryComplexity.approxDegree_tribes_le_sqrt
  ]
  corollaries := [
    Cslib.QueryComplexity.approxDegree_pow_half_le
  ]
  review := .recorded
  scope := "Multivariate real polynomials MvPolynomial (Fin n) ℝ and canonical \
    Cslib.QueryComplexity.approxDegree. Converts any degree-d bounded Boolean polynomial into an \
    O(d + log(1 / ε))-degree polynomial tolerating ±1/3 coordinate noise to error ε, yielding \
    log-free approximate-degree composition and tight O(√(m * n)) upper bounds for AND_m ∘ OR_n \
    and BitString.tribes. Paper-level citation only; awaits independent statement-to-source check."

register_result "sherstov-two-halfspaces-threshold-degree" where
  title := "Two-halfspace threshold degree: BRS upper bound, MAJ ∧ MAJ Θ(log n), and \
    explicit Ω(min(√n, log W)) lower bound"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := Sherstov2013Halfspaces, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.BitString.hasRationalApprox_or_of_isPTF_and,
    Cslib.BitString.le_two_mul_natDegree_of_univariate_rational_approx,
    Cslib.BitString.isPTF_and_majority,
    Cslib.BitString.not_isPTF_and_majority_of_pow_le,
    Cslib.BitString.isPTF_twoHalfspacesFin,
    Cslib.BitString.not_isPTF_twoHalfspacesFin,
    Cslib.BitString.exists_two_ltfEval_threshold_degree_bounds
  ]
  corollaries := [
    Cslib.BitString.exists_discrepancy_patternFun_twoHalfspacesFin_le,
    Cslib.BitString.publicCoin_ecomplexityFun_patternFun_twoHalfspacesFin_ge,
    Cslib.BitString.privateCoin_ecomplexityFun_patternFun_twoHalfspacesFin_ge
  ]
  review := .recorded
  scope := "Integer-weight linear threshold functions ltfEval on Fin N → Bool. Formalizes the \
    universal Beigel–Reingold–Spielman / Newman O(min(N, log W_margin)) upper bound, Sherstov's \
    one-way disjunctive rational-approximation necessity lemma for disjoint conjunctions, tight \
    Θ(log n) threshold degree for MAJ_n ∧ MAJ_n, an existential Ω(min(√N, log W)) lower bound \
    witnessed by the explicit twoHalfspacesFin family (whose own threshold degree is tight \
    Θ(√N) / Θ(min(√N, log W)), while general two-halfspace intersections can reach Θ(N)), and \
    pattern-matrix discrepancy and randomized communication lower bounds. Non-constructive Ω(n) \
    upgrades remain open. Paper-level citation only; awaits independent statement-to-source \
    check."
