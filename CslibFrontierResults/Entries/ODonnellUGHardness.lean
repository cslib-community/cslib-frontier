/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.CSP.CloneDedup
import CslibFrontier.Computability.PCP.Approximation.UniqueGames.DictatorTest

/-!
# Collected results: UG-hardness from Dictator-vs.-No-Notables tests and CSP scope deduplication
-/

register_result "odonnell-csp-clone-dedup" where
  title := "Variable-cloning and duplicate-scope deletion for Max-CSP(Ψ)"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 7.31",
      locator := "arXiv:2105.10386v1, §7.5, printed pp. 202–203" }
  ]
  theorems := [
    Cslib.Logic.PL.CSP.satFraction_cloneCSP_eq_expectedSatFraction,
    Cslib.Logic.PL.CSP.optVal_le_optVal_cloneCSP,
    Cslib.Logic.PL.CSP.optVal_cloneCSP_eq_of_nodup,
    Cslib.Logic.PL.CSP.exists_optVal_lt_optVal_cloneCSP,
    Cslib.Logic.PL.CSP.two_mul_countP_not_nodup_cloneConstraint_le,
    Cslib.Logic.PL.CSP.abs_optVal_dedupScopes_cloneCSP_sub_le_half,
    Cslib.Logic.PL.CSP.abs_optVal_dedupScopes_cloneCSP_sub_le,
    Cslib.Logic.PL.CSP.wellFormed_cloneCSP,
    Cslib.Logic.PL.CSP.wellFormed_dedupScopes,
    Cslib.Logic.PL.CSP.nodup_of_mem_dedupScopes
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 66be9f7b085e0fb49bf03eb36f171b57fb2c238c \
    on https://github.com/cslib-community/cslib-frontier/pull/25988."
  scope := "Covers all three parts of Exercise 7.31 for arbitrary Boolean Max-CSP instances of \
    bounded arity r under M-fold variable cloning (cloneCSP r M) and duplicate-scope deletion \
    (dedupScopes): (a) exact equality satFraction_cloneCSP_eq_expectedSatFraction relating \
    ordinary assignments on cloneCSP to randomized assignments (cloneAvgSign) on F, the valid \
    direction optVal F ≤ optVal (cloneCSP r M F), exact equality on distinct-variable instances \
    (optVal_cloneCSP_eq_of_nodup), and a concrete counterexample \
    exists_optVal_lt_optVal_cloneCSP refuting the printed equality Opt(P') = Opt(P) in part (a) \
    on duplicate-variable constraints (witnessed by [⟨(), [0, 0]⟩] under neqSem with M = 2, \
    where optVal = 0 < 1/2 = optVal (cloneCSP 2 2 F)); (b) at most an r * (r - 1) / (2 * M) \
    fraction of cloned constraints have duplicate variables \
    (two_mul_countP_not_nodup_cloneConstraint_le), so for all 0 < M deleting duplicate-scope \
    constraints changes optVal by at most r * (r - 1) / (2 * M) \
    (abs_optVal_dedupScopes_cloneCSP_sub_le_half) and hence at most r^2 / M \
    (abs_optVal_dedupScopes_cloneCSP_sub_le); (c) the deduplicated cloned CSP is a genuine \
    distinct-variable Max-CSP(Ψ) instance (wellFormed_cloneCSP, wellFormed_dedupScopes, \
    nodup_of_mem_dedupScopes). In the Unique Games reduction (Theorem 7.40), soundness bounds \
    randomized assignments on the uncloned reduction directly, so optVal_le_optVal_cloneCSP \
    suffices."

register_result "odonnell-ug-hardness-dvnn" where
  title := "UG-hardness of Max-CSP(Ψ), Max-E3-Sat, and Max-E3-Lin from Dictator-vs.-No-Notables \
    tests"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Theorem 7.40, Corollary 7.43, and Corollary 7.44",
      locator := "arXiv:2105.10386v1, §7.4, printed pp. 192–193 \
        (proof outline Exercise 7.30, pp. 201–202)" }
  ]
  theorems := [
    Cslib.Complexity.UniqueGames.computableInPolyTime_ugReduce,
    Cslib.Complexity.UniqueGames.computableInPolyTime_ugReduceWithLoops,
    Cslib.Complexity.UniqueGames.GapCSP_npHard_of_isDictatorVsNoNotables,
    Cslib.Complexity.UniqueGames.P_eq_NP_of_isApproxAlg_of_isDictatorVsNoNotables,
    Cslib.Complexity.UniqueGames.GapMaxExactThreeSAT_npHard_of_uniqueGamesConjecture,
    Cslib.Complexity.UniqueGames.P_eq_NP_of_isApproxAlg_e3Sat,
    Cslib.Complexity.UniqueGames.GapExactThreeLin_npHard_of_uniqueGamesConjecture,
    Cslib.Complexity.UniqueGames.P_eq_NP_of_isApproxAlg_e3Lin
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 66be9f7b085e0fb49bf03eb36f171b57fb2c238c \
    on https://github.com/cslib-community/cslib-frontier/pull/25988."
  scope := "Formalizes Theorem 7.40, Corollary 7.43, and Corollary 7.44 under the library's \
    UniqueGamesConjecture (arbitrary possibly non-regular, possibly looped Unique Games on Fin L, \
    without assuming the Khot–Regev regularity reduction): degree-balanced multiplicity weighting \
    (weightMult) matches the degree-weighted vertex average within 1 / K, exact self-loop \
    preprocessing (optLoopCount, looplessPart) with an explicit low-value loopless Unique Game \
    (bipartiteCyclicUG) handles graphs with self-loops or L = 0, and Exercise 7.31 cloning + \
    deduplication (CloneDedup) guarantees distinct-variable scopes (Nodup) in all output CSPs. \
    Certified in deterministic multi-tape Turing polynomial time (ComputableInPolyTime) for both \
    GapCSP / GapMaxExactThreeSAT / GapExactThreeLin NP-hardness and deterministic \
    approximation-algorithm refutation (P enc = NP enc for every δ > 0)."
