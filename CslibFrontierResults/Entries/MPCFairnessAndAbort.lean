/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort

/-!
# Collected results: Malicious-MPC Fairness, Identifiable Abort, SPDZ, Cleve & OT Bridge
-/

register_result "mpc-fairness-identifiable-abort-hierarchy" where
  title := "Strict output-delivery security hierarchy for malicious MPC (GOD → Fairness → \
    Identifiable Abort → Unanimous Abort → Selective Abort)"
  topic := "cryptography"
  sources := [
    { paper := DodisRabin2007,
      theorem := "Definition 8.1 and detectable-abort hierarchy",
      locator := "Section 8.1.1 (pp. 183–185) and Section 8.4.2 (p. 194)" },
    { paper := Goldreich2004,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.GuaranteedOutputDelivery.toFairSecurity,
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.FairSecurity.toIdentifiableAbort,
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.IdentifiableAbort.toUnanimousAbort,
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.SecureWithAbort.toSelective,
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.exists_fair_not_god,
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.exists_identifiableAbort_not_fair,
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.exists_unanimousAbort_not_identifiableAbort,
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.exists_selectiveAbort_not_unanimousAbort
  ]
  corollaries := [
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.IdentifiableAbort.prob_falseAccusation_le,
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.GuaranteedOutputDelivery.toSecureWithAbort
  ]
  scope := "Information-theoretic simulation-based output-delivery hierarchy over BlamedRealModel \
    and RealModel with statistical distance StatDistLe in ℝ / ℝ≥0 (zero ENNReal in public API). \
    Proves the full implication chain GOD → FairSecurity → IdentifiableAbort → \
    SecureWithAbort .unanimous → SecureWithAbort .selective, the NoFalseAccusation guarantee of \
    IdentifiableAbort, and concrete finite counterexamples strictly separating every adjacent \
    reverse implication."

open Cslib.Crypto.Protocols.MPC.FairnessAndAbort in
register_result "mpc-cleve-fairness-impossibility-bridge" where
  title := "Cleve impossibility of fair and guaranteed-output-delivery coin flipping against \
    dishonest majorities, contrasted with identifiable abort"
  topic := "cryptography"
  sources := [
    { paper := Cleve1986,
      theorem := "Sections 2.2 and 3.2 two-party and multiparty ⌈s/2⌉-corruption fail-stop \
        coin-flipping bias lower bounds",
      locator := "STOC '86 PDF (cleve1986.pdf, SHA-256 \
        a315426d7886853d204595a97028aa86b5e8d07c253401fcc083bbb8631ba3a4), Sections 2.1–2.2 \
        (pp. 364–367) and Sections 3.1–3.2 (pp. 367–368)" }
  ]
  theorems := [
    not_god_twoPartyCoinFlip,
    not_fair_twoPartyCoinFlip,
    cleve_multiparty_dishonestMajority_god_impossibility,
    cleve_multiparty_dishonestMajority_fair_impossibility,
    cleve_two_t_dishonestMajority_god_impossibility,
    coinFlipWithIdAbort_identifiableAbort
  ]
  scope := "Bridges CleveLowerBound.TwoPartyCoinFlip and CleveMultiparty (plain point-to-point \
    noOracleSpec schedules with QuitMsgs) directly into the canonical BlamedRealModel hierarchy: \
    any r-message two-party coin flip with disagreement δ fails GuaranteedOutputDelivery 1 ε when \
    ε < (1/2 - δ) / (2r + 1) and fails FairSecurity 1 ε when (3/2) * ε < (1/2 - δ) / (2r + 1); \
    the multiparty coalition reduction extends both impossibilities to every dishonest-majority \
    threshold k ≥ ⌈m/2⌉ and n = 2t, while coinFlipWithIdAbortModel m realizes exact \
    IdentifiableAbort k 0 for every threshold k."

register_result "mpc-spdz-maccheck-identifiable-abort" where
  title := "Dishonest-majority identifiable abort for malicious SPDZ circuit evaluation via \
    MACCheck over ZMod q"
  topic := "cryptography"
  sources := [
    { paper := DamgardPastroSmartZakarias2012,
      theorem := unverified,
      locator := unverified },
    { paper := DamgardKellerLarraiaPastroSchollSmart2013,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.spdzIdAbort_honest_complete_prob,
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.spdzIdAbort_noFalseAccusation_prob,
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.spdzIdAbort_forged_output_prob_le,
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.spdzIdAbort_identifiableAbort,
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.spdzIdAbort_secureWithAbort
  ]
  corollaries := [
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.spdz_macCheck_honest_complete_prob,
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.spdz_macCheck_forged_output_prob_le,
    Cslib.Crypto.Protocols.MPC.FairnessAndAbort.spdz_macCheck_forged_output_succProbability_le
  ]
  scope := "Information-theoretic active static-shift single-batch SPDZ circuit evaluation over \
    ZMod q (prime q) in the authenticated-preprocessing withheld-output model of \
    SPDZCircuit.Active and SPDZCircuit.MacCheck, paired with public broadcast blame verification \
    over declared corrupt shifts (spdzIdentifyCheater). Proves honest completeness Pr = 1, \
    deterministic zero false accusation Pr = 0, forged-output soundness ≤ 2 / q, and \
    dishonest-majority IdentifiableAbort (m - 1) ((2 : ℝ≥0) / q) (hence SecureWithAbort \
    .unanimous (m - 1) (2 / q)). Scope is static additive shifts in the single-batch \
    authenticated-share model rather than full adaptive preprocessing."

open Cslib.Crypto.Protocols.MPC.FairnessAndAbort in
register_result "mpc-ot-completeness-hybrid-identifiable-abort-bridge" where
  title := "OT-completeness hybrid malicious-MPC bridge and blame-audit upgrade to identifiable \
    abort"
  topic := "cryptography"
  sources := [
    { paper := Canetti2020,
      theorem := unverified,
      locator := unverified },
    { paper := Goldreich2004,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    otCompleteness_gmw_compose_sfe_withAbort,
    otCompleteness_gmw_honest_complete_prob,
    otCompleteness_authGMW2_bothHonest_advantage_zero,
    mpcMaliciousGMW_to_secureWithAbort,
    BlameAuditLayer.hybridMaliciousUpgrade_identifiableAbort,
    dishonestMajority_mpc_landscape
  ]
  corollaries := [
    mpcMaliciousGMW_perfect_to_secureWithAbort,
    BlameAuditLayer.hybridMaliciousUpgrade_noFalseAccusation_and_abort
  ]
  scope := "Bridges the existing UC OT-completeness GMW spine (UC.maliciousGMWAuthProtocol, \
    UC.authGMW2Protocol, and MPC.MaliciousGMW) into concrete ℝ≥0 Game.IndistinguishableWithin and \
    SecureWithAbort bounds; proves the modular BlameAuditLayer upgrade theorem taking any \
    SecureWithAbort .unanimous k ε_base protocol and ε_audit-sound blame-audit layer to \
    IdentifiableAbort k (ε_base + ε_audit); and synthesizes the dishonest-majority MPC landscape \
    contrasting Cleve's fairness barrier against SPDZ identifiable abort."
