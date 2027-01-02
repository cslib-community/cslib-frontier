/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.CSP.E3SatTest
import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness

/-!
# Collected results: Deducing Max-E3-Sat hardness from Max-E3-Lin hardness (Exercise 7.28)
-/

register_result "odonnell-e3lin-to-e3sat-dvnn" where
  title := "Four-clause transformation from Max-E3-Lin to Max-E3-Sat Dictator-vs.-No-Notables tests"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 7.28(a, c)",
      locator := "arXiv:2105.10386v1, §7.5, printed pp. 200–201" }
  ]
  theorems := [
    Cslib.Logic.PL.CSP.countSat_e3LinConstraintToE3Sat,
    Cslib.Logic.PL.CSP.expectedSatFraction_e3LinToE3Sat,
    Cslib.Logic.PL.CSP.satFraction_e3LinToE3Sat,
    Cslib.Logic.PL.CSP.isDictatorVsNoNotables_e3LinToE3Sat,
    Cslib.Logic.PL.CSP.isDictatorVsNoNotables_e3LinToE3Sat_of_lt
  ]
  scope := "Formalizes parts (a) and (c) of O'Donnell Exercise 7.28 (pp. 200–201): \
    e3LinConstraintToE3Sat expands each 3-variable F₂-linear equation into 4 logical 3-OR clauses \
    with 4 satisfied when the equation holds and 3 when it fails \
    (countSat_e3LinConstraintToE3Sat); e3LinToE3Sat shifts expectedSatFraction by v ↦ 3/4 + v/4 \
    for every well-formed Max-E3-Lin instance and every randomized assignment g \
    (expectedSatFraction_e3LinToE3Sat, satFraction_e3LinToE3Sat), transforming any \
    (α, β)-Dictator-vs.-No-Notables test over Max-E3-Lin predicates into a (3/4 + α/4, 3/4 + β/4) \
    test over Max-E3-Sat predicates (isDictatorVsNoNotables_e3LinToE3Sat), hence a \
    (3/4 + α/4, β) test whenever 3/4 + α/4 < β (isDictatorVsNoNotables_e3LinToE3Sat_of_lt)."

register_result "odonnell-e3lin-to-e3sat-hardness" where
  title := "Deducing (7/8 + δ, 1 - δ) Max-E3-Sat hardness from (1/2 + δ, 1 - δ) Max-E3-Lin \
    hardness"
  topic := "hardness of approximation"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 7.28(b)",
      locator := "arXiv:2105.10386v1, §7.5, printed pp. 200–201" }
  ]
  theorems := [
    Cslib.Complexity.maxExactThreeLin_approx_of_maxExactThreeSAT_approx,
    Cslib.Complexity.exists_polyTime_maxExactThreeLin_approx_of_maxExactThreeSAT_approx,
    Cslib.Complexity.gapExactThreeLin_mem_PromiseP_of_gapMaxExactThreeSAT,
    Cslib.Complexity.gapMaxExactThreeSAT_polyTimeReducible_of_gapExactThreeLin,
    Cslib.Complexity.gapMaxExactThreeSAT_npHard_of_gapExactThreeLin_npHard
  ]
  scope := "Formalizes part (b) of O'Donnell Exercise 7.28 (pp. 200–201), building on the \
    four-clause polynomial-time compiler CSP.toCNFBounded 3 CSP.paritySem (ThreeXOR.lean): turns \
    any polynomial-time (7/8 + δ, 1 - δ)-approximation (for nontrivial 0 < δ < 1/16) or PromiseP \
    distinguishing algorithm for Max-E3-Sat on CNF.IsExactThreeDistinct formulas into a \
    polynomial-time (1/2 + δ, 1 - δ) algorithm for Max-E3-Lin (for 0 < δ < 1/4, or all δ > 0 in \
    PromiseP) on 3-variable distinct-scope parity systems \
    (maxExactThreeLin_approx_of_maxExactThreeSAT_approx, \
    exists_polyTime_maxExactThreeLin_approx_of_maxExactThreeSAT_approx, \
    gapExactThreeLin_mem_PromiseP_of_gapMaxExactThreeSAT), and transfers black-box promise-problem \
    or UG/NP-hardness from GapExactThreeLin (Corollary 7.44) to GapMaxExactThreeSAT (Corollary \
    7.43) (gapMaxExactThreeSAT_polyTimeReducible_of_gapExactThreeLin, \
    gapMaxExactThreeSAT_npHard_of_gapExactThreeLin_npHard)."
