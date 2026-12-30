/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.MultipartyCDP

/-!
# Collected results: multiparty computational differential privacy via MPC
-/

register_result "vadhan2016-multiparty-cdp" where
  title := "Multiparty computational differential privacy via semi-honest MPC and OT, and \
    O(1 / (ε n)) counting-query and inner-product accuracy"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 10.2 Theorem 10.2 and counting-query / inner-product accuracy corollary",
      locator := "August 9, 2016 tutorial manuscript, §10.2, printed pp. 78–79 (PDF pp. 79–80)" }
  ]
  theorems := [
    Cslib.Privacy.multipartyCompDP_of_semiHonestMPC,
    Cslib.Privacy.exists_multipartyCompDP_ot14_of_polyTime,
    Cslib.Privacy.multipartyCompDP_countingQuery_accuracy,
    Cslib.Privacy.clampedDiscreteLaplaceInnerProduct_cdp_and_error
  ]
  corollaries := [
    Cslib.Privacy.TestDifferentiallyPrivate.of_indistinguishable,
    Cslib.Privacy.TestDifferentiallyPrivate.bind_map,
    Cslib.Privacy.TestDifferentiallyPrivate.bind_map_circuit,
    Cslib.Privacy.testDifferentiallyPrivate_mpc_realView,
    Cslib.Privacy.exists_polySize_circuit_of_coalitionSimulator_isPPT,
    Cslib.Privacy.exists_perfectSemiHonestPrivate_ot12_broadcast,
    Cslib.Privacy.clampedDiscreteLaplaceCount_error_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source audit by \
    tholop-source-vadhan-mpc-cdp at commit d1cd43e2c3e1b4c5a1f3dfc77aef39241f13a03e (meaning hash \
    7c146ed3b64c2618; not human review): 6/6 SOURCE PASS against Salil Vadhan, The Complexity of \
    Differential Privacy (August 9, 2016 tutorial manuscript PDF, SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692), §9.1 Definition 9.1 \
    (printed p. 73 / PDF p. 74), §10.1 Definition 10.1 (printed p. 78 / PDF p. 79), and §10.2 \
    Theorem 10.2 and counting-query / inner-product accuracy corollary (printed pp. 78–79 / PDF \
    pp. 79–80); verified all 11 registered theorems/corollaries, opened \
    ComputationallyDifferentiallyPrivate / PartyAdjacent / PerfectSemiHonestPrivateProper / \
    IsOraclePPT / CoalitionSimulator.Family.IsPPT / discreteLaplace / delimit_append_inj \
    definitions, model disclosures, standard-3 axioms [propext, Classical.choice, Quot.sound], \
    and all 3 inline non-vacuous positive and falsification witnesses; full audit report embedded \
    in PR body."
  scope := "Formalizes multiparty computational ε-differential privacy (MultipartyCompDP) and the \
    semi-honest MPC reduction of Vadhan2016 §10.2 Theorem 10.2 (printed pp. 78–79 / PDF \
    pp. 79–80) together with its O(1 / (ε n)) counting-query and normalized inner-product \
    accuracy corollary. Abstractly, testDifferentiallyPrivate_mpc_realView and \
    multipartyCompDP_of_semiHonestMPC prove the exact 3-step simulator-hybrid bound \
    δ_dp + (1 + exp ε) · δ_sim for arbitrary party-count schedules m : ℕ → ℕ (including m n = n) \
    and arbitrary ε : ℝ (omitting the manuscript's unnecessary ε ≤ 1 restriction) given \
    polynomial-size randomized De Morgan circuit simulators and superpolynomial-size negligible \
    semi-honest distinguishing advantage. Concretely, exists_multipartyCompDP_ot14_of_polyTime \
    compiles uniform strict-PPT coalition simulators (MPC.CoalitionSimulator.Family.IsPPT) into \
    polynomial-size De Morgan circuits via saved-coin evaluators and Boolean.prefixCircuit, and \
    instantiates MPC.exists_perfectSemiHonestPrivate_ot14_of_polyTime (PolyTime.lean) for any \
    fixed m ≥ 1 ([NeZero m]) and any polynomial-time computable computationally ε-DP randomized \
    word mechanism in the ideal OT_1^4-hybrid model (ot14World), establishing all three items \
    of Theorem 10.2: (1) MultipartyCompDP on fixed-width delimited coalition views (padDelimited, \
    injective on the bounded-length support), (2) exact output-distribution agreement with the \
    centralized mechanism, and (3) uniform oracle-PPT execution (MPC.Protocol.Family.IsOraclePPT, \
    which certifies the centralized joint word-level runner rather than separate per-party local \
    PPT machines) plus uniform poly-time circuit compilation; \
    exists_perfectSemiHonestPrivate_ot12_broadcast further reduces ot14World to ideal 1-out-of-2 \
    bit OT (otWorld Bool) via bcrOT1NProtocol 2 Bool. Replacing ideal OT with a plain-model \
    computationally secure OT protocol across polynomially many sequential rounds requires \
    asymptotic computational MPC composition over growing schedules, which is not yet formalized \
    in Crypto/Protocols/MPC. For the §10.2 accuracy corollary, clampedDiscreteLaplaceCount and \
    clampedDiscreteLaplaceInnerProduct clamp exact discreteLaplace (1 / ε) PMF noise to \
    {0, …, n} (rather than modeling finite-coin sampling cost) into Nat.clog 2 (n + 1) bits, \
    yielding exact (ε, 0)-DP and error at most Real.log (2 / β) / (ε * n) with probability at \
    least 1 - β for all n ≠ 0, ε > 0, and β > 0; multipartyCompDP_countingQuery_accuracy is \
    conditional on a caller-supplied n-party semi-honest MPC protocol realizing \
    clampedDiscreteLaplaceCount, and clampedDiscreteLaplaceInnerProduct_cdp_and_error is \
    centralized-only (no existential n-party or 2-party OT protocol is constructed for \
    discreteLaplace because discreteLaplace is an ideal infinite-support PMF and \
    exists_multipartyCompDP_ot14_of_polyTime fixes m). Discloses Vadhan p. 79's printed slips \
    ('party j' for 'party k', and '=' for '≤' on line 2 of the proof display); only Vadhan2016 \
    was inspected directly here."
