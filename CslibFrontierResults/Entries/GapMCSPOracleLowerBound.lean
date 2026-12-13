/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.DecisionTree.IndependentRestriction
import CslibFrontier.Computability.MCSP.OracleACLowerBound

/-!
# Collected results: Gap-MCSP against constant-depth circuits with oracle gates
-/

register_result "chen-et-al-gap-mcsp-ac0-oracle-lower-bound" where
  title := "Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam: constant-depth circuits with oracle \
    gates of level-wise bounded fan-in need more than N^(log N)/8 gates for Gap-MCSP[n^c, n^(2c)]"
  topic := "meta-complexity"
  sources := [
    { paper := ChenHiraharaOliveiraPichRajgopalSanthanam2020,
      theorem := "Theorem 52",
      locator := "ITCS 2020 (LIPIcs 151, art. 70), Section 2.1 p. 70:11, Definition 11 p. 70:12, \
        and Section 5.2.1 pp. 70:34–70:37" }
  ]
  theorems := [Cslib.GapMCSP.exists_eventually_two_pow_sq_lt_eight_mul_size,
    Cslib.GapMCSP.exists_eventually_two_pow_sq_lt_eight_mul_size_modOracle]
  scope := "Unconditional. There is a constant c (the proof gives 1720) such that for every depth \
    bound d, all bounds O n i ≥ 1 for 1 ≤ i ≤ d with (∏ i ∈ [1, d], O n i)·n^k ≤ 2^n eventually \
    for every k, and every level cost (ModOracleOp.IsLevelCost), for all large n: every circuit \
    on N = 2^n inputs over NOT, AND and OR gates of unbounded fan-in, MOD_1 gates (constantly \
    false) and oracle gates of every arity, each computing its own arbitrary function of its \
    arguments (modGatewiseOracleSignature), of depth at most d in these levels and with at most \
    O n i arguments at every oracle gate on level i, both measured on the circuit with the \
    functions forgotten (ModGatewiseOracleOp.forget), which accepts the truth tables in \
    GapMCSP.yesSet (· ^ c), of the functions with a De Morgan circuit of at most n^c gates, and \
    rejects the truth tables of the functions with no circuit of at most n^(2c) gates over all \
    gates of fan-in two (Cslib.Circuits.fullInterpretation at arity two), has more than \
    2^(n^2)/8 gates, counting all gates. A circuit solving GapMCSP[n^c, n^(2c)] with both sizes \
    counted in gates of fan-in two, as in Section 2.1 of the source, or both over the De Morgan \
    basis (GapMCSP.yesSet and GapMCSP.noSet) meets both requirements. The circuit is arbitrary \
    at every n. The second theorem is the same bound over modOracleSignature, where all oracle \
    gates of a circuit answer one language, chosen with the circuit, as in Definition 11 of the \
    source. Deviations: the source \
    states the bound as non-membership in the class of polynomial size, and the proof gives the \
    larger size bound registered here; its condition ∏ O i ≤ N/(log N)^ω(1) is written as above; \
    the hypothesis O n i ≥ 1 is explicit. The switching step for AND and OR gates uses \
    Braverman's theorem on the event that the canonical decision tree is deep, in place of \
    Lemmas 54 and 55, which only enlarges c. Not claimed by this entry: Lemmas 54 and 55, \
    Theorem 18 and Corollary 19."
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit by reviewer-t1-1c-shard5 on 2026-12-11 at \
    commit 6234d7e3c2 (not human review). Re-audited both theorems after the rejecting-hypothesis \
    change to computableFunctions (fullInterpretation (k := 2)) n (n ^ (2 * c)), confirming \
    disjointness from yesSet (· ^ c) and strict strengthening over both fan-in-2 Circuit[s] and \
    De Morgan GapMCSP, against ChenHiraharaOliveiraPichRajgopalSanthanam2020 ITCS 2020 LIPIcs \
    151 art. 70 (\
    https://drops.dagstuhl.de/storage/00lipics/lipics-vol151-itcs2020/LIPIcs.ITCS.2020.70/LIPIcs.ITCS.2020.70.pdf, \
    SHA-256 84b1d6b3): §2.1 p. 70:11, §2.5 Def. 11 p. 70:12, and §5.2.1 Thm 52 pp. 70:34–70:37. \
    Builds on prior outside-fleet check at commit dcb277c5c in \
    https://github.com/cslib-community/cslib-frontier/pull/10907#pullrequestreview-6183326573."

register_result "chen-et-al-shrinkage-of-compositions-with-decision-trees" where
  title := "Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam: any function of shallow decision \
    trees is shallow under a random restriction of bounded independence"
  topic := "meta-complexity"
  sources := [
    { paper := ChenHiraharaOliveiraPichRajgopalSanthanam2020,
      theorem := "Lemma 56",
      locator := "ITCS 2020, Section 5.2.1, pp. 70:35–70:36; Remark 57, p. 70:36" }
  ]
  theorems := [Cslib.DecisionTree.toReal_toOuterMeasure_lt_complexity_comp_fill_le]
  scope := "Unconditional. Let D be T decision trees of depth at most k > 0 over finitely many \
    Boolean variables and O any function of their T outputs. If the coordinates of a random \
    partial assignment are k(s+1)-wise independent (PMF.IsKWiseIndependentCoords) and each is \
    free with probability p satisfying p·T·k^2 ≤ 1 (no condition when T = 0), then the \
    probability that O ∘ D restricted has decision tree complexity above s is at most \
    (2e^2/(k(s+1)))^(s+1). As in Remark 57 of the source, the free probability need only be at \
    most 1/(T k^2); the two values of a fixed variable need not be equally likely, and the \
    outputs of the trees and of O may lie in any types."
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by coordinator-codex-21e9f5b9 against \
    the ITCS 2020 version (LIPIcs 151, article 70), Lemma 56 and Remark 57, pp. 70:35–70:36, at \
    dcb277c5c, in \
    https://github.com/cslib-community/cslib-frontier/pull/10907#pullrequestreview-6183226033."
