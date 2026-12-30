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
  title := "Multiparty computational differential privacy via semi-honest MPC and OT"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 10.2 Theorem 10.2",
      locator := "August 9, 2016 tutorial manuscript, §10.2, printed pp. 78–79 (PDF pp. 79–80)" }
  ]
  theorems := [
    Cslib.Privacy.multipartyCompDP_of_semiHonestMPC,
    Cslib.Privacy.exists_multipartyCompDP_ot14_of_polyTime
  ]
  corollaries := [
    Cslib.Privacy.TestDifferentiallyPrivate.of_indistinguishable,
    Cslib.Privacy.TestDifferentiallyPrivate.bind_map,
    Cslib.Privacy.TestDifferentiallyPrivate.bind_map_circuit,
    Cslib.Privacy.testDifferentiallyPrivate_mpc_realView,
    Cslib.Privacy.exists_polySize_circuit_of_coalitionSimulator_isPPT
  ]
  review := .agentReviewed
  reviewNote := "Checked by tholop-source-vadhan-mpc-cdp (independent non-author separate-context \
    6-point primary-source audit, commit 68e35b2b4880cc437fc04da7b6ceb7982489a08c, meaning hash \
    07c6cff20a33add5, sig f66861b7e9a2d954): PASS. Primary source inspected firsthand: Salil \
    Vadhan, The Complexity of Differential Privacy (August 9, 2016 tutorial manuscript PDF, \
    SHA-256 f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692), §10.1 Def. 10.1 \
    (printed p. 78 / PDF p. 79) and §10.2 Thm. 10.2 (printed pp. 78–79 / PDF pp. 79–80). Verified \
    all 7 registered declarations (2 theorems, 5 corollaries) and all 4 relocated helpers depend \
    only on standard axioms [propext, Classical.choice, Quot.sound] with zero sorry; verified \
    non-vacuity and soundness via the inline 2-party XOR-with-randomized-response instantiation \
    and raw-input-leakage falsification witness; verified all accepted modeling choices and \
    open gaps (ideal ot14World hybrid model vs plain-model sequential OT composition, centralized \
    joint IsOraclePPT runner, fixed m ≥ 1 in exists_multipartyCompDP_ot14_of_polyTime, \
    padDelimited fixed-width injective view encoding, and open §10.2 O(1 / (ε n)) accuracy \
    corollaries) are accurately disclosed."
  scope := "Formalizes multiparty computational ε-differential privacy (MultipartyCompDP) and the \
    semi-honest MPC reduction of Vadhan2016 §10.2 Theorem 10.2 (printed pp. 78–79 / PDF \
    pp. 79–80). Abstractly, testDifferentiallyPrivate_mpc_realView and \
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
    PPT machines) plus uniform poly-time circuit compilation. Replacing ideal OT with a \
    plain-model computationally secure OT protocol across polynomially many sequential rounds \
    requires asymptotic computational MPC composition over growing schedules, which is not yet \
    formalized in Crypto/Protocols/MPC; the §10.2 O(1 / (ε n)) multiparty counting-query and \
    normalized inner-product accuracy corollaries are also left open. Discloses Vadhan p. 79's \
    printed slips ('party j' for 'party k', and '=' for '≤' on line 2 of the proof display); \
    only Vadhan2016 was inspected directly here."
