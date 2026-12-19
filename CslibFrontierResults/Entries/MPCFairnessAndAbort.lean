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
# Collected results: Malicious-MPC Fairness, Identifiable Abort, SPDZ, Cleve & Hybrid GMW Bridge
-/

open Cslib.Crypto.Protocols.MPC.FairnessAndAbort in
register_result "mpc-fairness-identifiable-abort-hierarchy" where
  title := "Strict output-delivery security hierarchy for malicious MPC (GOD, detectable/plain \
    fairness, identifiable abort, unanimous abort, selective abort)"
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
    GuaranteedOutputDelivery.toDetectableFairSecurity,
    GuaranteedOutputDelivery.toPlainFairSecurity,
    DetectableFairSecurity.toIdentifiableAbort,
    PlainFairSecurity.toUnanimousAbort,
    IdentifiableAbort.toUnanimousAbort,
    SecureWithAbort.toSelective,
    exists_fair_not_god,
    exists_identifiableAbort_not_fair,
    exists_unanimousAbort_not_identifiableAbort,
    exists_selectiveAbort_not_unanimousAbort
  ]
  corollaries := [
    IdentifiableAbort.prob_falseAccusation_le,
    GuaranteedOutputDelivery.toSecureWithAbort,
    SecureWithAbort.toUnanimous_of_all_isFair
  ]
  scope := "Information-theoretic simulation-based output-delivery hierarchy over BlamedRealModel \
    and RealModel with statistical distance StatDistLe in ℝ / ℝ≥0 (zero ENNReal in public API). \
    Proves both the linear identifiable chain (GOD → DetectableFairSecurity → IdentifiableAbort → \
    SecureWithAbort .unanimous → SecureWithAbort .selective) and the plain fairness branch \
    (GOD → PlainFairSecurity → SecureWithAbort .unanimous, where PlainFairSecurity and \
    IdentifiableAbort are incomparable), the NoFalseAccusation guarantee of IdentifiableAbort, \
    zero-loss unanimous promotion for fair-support protocols, and concrete finite counterexamples \
    strictly separating every adjacent reverse implication."

open Cslib.Crypto.Protocols.MPC.FairnessAndAbort in
register_result "mpc-cleve-fairness-impossibility-bridge" where
  title := "Cleve impossibility of non-aborting fair and guaranteed-output-delivery coin flipping \
    against dishonest majorities, contrasted with F_Com-hybrid identifiable abort"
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
    not_nonAbortingFair_twoPartyCoinFlip,
    cleve_multiparty_dishonestMajority_god_impossibility,
    cleve_multiparty_dishonestMajority_nonAbortingFair_impossibility,
    cleve_two_t_dishonestMajority_god_impossibility,
    fComCoinFlip_identifiableAbort
  ]
  corollaries := [
    fComCoinFlip_honest_complete_prob,
    fComCoinFlip_noFalseAccusation_prob
  ]
  scope := "Bridges CleveLowerBound.TwoPartyCoinFlip and CleveMultiparty (plain point-to-point \
    noOracleSpec schedules with QuitMsgs) into the canonical BlamedRealModel/RealModel hierarchy: \
    any r-message non-aborting fail-stop two-party coin flip with disagreement δ fails \
    GuaranteedOutputDelivery 1 ε when ε < (1/2 - δ) / (2r + 1) and fails both PlainFairSecurity \
    and DetectableFairSecurity when (3/2) * ε < (1/2 - δ) / (2r + 1); the multiparty coalition \
    reduction extends both impossibilities on the representative-party fail-stop projection model \
    (multipartyRepFailStopRealModel) to every dishonest-majority threshold k ≥ ⌈m/2⌉ and n = 2t. \
    Contrasted directly with fComCoinFlipRealModel m, a two-phase F_Com-hybrid commit-and-reveal \
    coin flip whose purely public blame check (fComCoinFlipDecision, zero coalition/adversary \
    oracle) achieves exact IdentifiableAbort (m - 1) 0."

open Cslib.Crypto.Protocols.MPC.FairnessAndAbort in
register_result "mpc-spdz-maccheck-unanimous-and-id-abort" where
  title := "Standard SPDZ MACCheck unanimous abort (2 / q) and public-transcript per-party MAC \
    identifiable abort (1 / q) over ZMod q"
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
    spdzActive_honest_complete_prob,
    spdzActive_forged_output_prob_le,
    spdzActive_secureWithAbort_unanimous,
    perPartyMacIdAbort_honest_complete_prob,
    perPartyMacIdAbort_noFalseAccusation_prob,
    perPartyMacIdAbort_forged_output_prob_le,
    perPartyMacIdAbort_identifiableAbort
  ]
  corollaries := [
    spdz_macCheck_honest_complete_prob,
    spdz_macCheck_forged_output_prob_le,
    spdz_macCheck_forged_output_succProbability_le
  ]
  scope := "Cleanly separates two prime-field ZMod q protocols with zero coalition or adversary \
    oracles: (1) Standard SPDZCircuit.Active static-shift single-batch withheld-output circuit \
    evaluation (spdzActiveRealModel) achieves honest completeness Pr = 1, forged-output soundness \
    ≤ 2 / q, and dishonest-majority SecureWithAbort .unanimous (m - 1) ((2 : ℝ≥0) / q) (standard \
    SPDZ MACCheck achieves unanimous abort rather than identifiable abort); (2) A \
    public-transcript per-party MAC-authenticated broadcast output-opening layer \
    (perPartyMacIdAbortRealModel) where each party j broadcasts (v̂_j, t̂_j) before global key α \
    is revealed and publicPerPartyMacBlame inspects only the public transcript achieves honest \
    completeness Pr = 1, deterministic zero false accusation Pr = 0, forged-output soundness \
    ≤ 1 / q, and dishonest-majority IdentifiableAbort (m - 1) ((1 : ℝ≥0) / q)."

open Cslib.Crypto.Protocols.MPC.FairnessAndAbort in
register_result "mpc-public-transcript-blame-upgrade-and-gmw-bridge" where
  title := "Public-transcript blame upgrade to identifiable abort and hybrid Malicious GMW \
    unanimous-abort bridge"
  topic := "cryptography"
  sources := [
    { paper := Goldreich2004,
      theorem := unverified,
      locator := unverified },
    { paper := DodisRabin2007,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    realHybridExec_isFair,
    mpcMaliciousGMW_to_secureWithAbort,
    gmwRabinOT_secureWithAbort_unanimous,
    PublicBlameAuditLayer.upgrade_identifiableAbort,
    dishonestMajority_mpc_landscape
  ]
  corollaries := [
    mpcMaliciousGMW_perfect_to_secureWithAbort,
    PublicBlameAuditLayer.upgrade_noFalseAccusation_and_abort,
    fComPublicBlameLayer_sound,
    fComCoinFlipTranscriptModel_unanimous
  ]
  scope := "Proves every outcome of (F_CT, F_Com, F_ZK^Ω)-hybrid MaliciousGMW.realHybridExec is \
    unanimously delivered or aborted (realHybridExec_isFair) and promotes both generic \
    MaliciousGMW and Crépeau's 3*k-Rabin-OT Boolean-circuit GMW protocol (gmwRabinOTProtocol in \
    rabinOTWorld) to SecureWithAbort .unanimous with exact ℝ≥0 error (note that #1212's full UC \
    F_OT → fAuthGMW compilation step remains tracked separately). Defines TranscriptRealModel and \
    PublicBlameAuditLayer (whose audit function reads only the public broadcast transcript with \
    zero coalition/adversary parameters), proves exact additive ε_base + ε_audit upgrade to \
    IdentifiableAbort, instantiates it non-trivially on fComCoinFlipTranscriptModel, and \
    synthesizes the dishonest-majority MPC landscape."
