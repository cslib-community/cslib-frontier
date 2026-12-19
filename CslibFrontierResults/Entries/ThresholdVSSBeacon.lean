/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.Threshold.Beacon
import CslibFrontier.Crypto.Protocols.Threshold.VSS

/-!
# Collected results: Unified Verifiable Secret Sharing and Threshold Randomness Beacons
-/

open Cslib.Crypto.Protocols.Threshold.VSS in
register_result "threshold-vss-unified-feldman-pedersen-dkg" where
  title := "Unified VSS game-based interface with Feldman/Pedersen instantiations, DKG Phase-1 \
    bias elimination, and malicious-dealer equivocation separations"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    feldmanVSS_correct,
    feldmanVSS_verifiable,
    feldmanVSS_equivocation_eq_zero,
    feldmanVSS_secretRecovery_of_discreteLog,
    pedersenVSS_correct,
    pedersenVSS_unconditionalHiding,
    pedersenVSS_binding_of_discreteLog,
    pedersenVSS_eliminates_dkgPhase1_bias
  ]
  corollaries := [
    VSSScheme.unconditionalHiding_iff_coalitionView_eq,
    VSSScheme.Verifiable.equivocationGame_succProbability_eq_zero,
    feldmanVSS_hidingAdvantage_eq_one,
    feldmanVSS_secretRecovery_eq_one_of_dlogOracle,
    feldmanVSS_coalitionView_map_encode_eq_realWordViewDist,
    feldmanVSSWordSecretRecoveryGame_eq_secretRecoveryGame,
    pedersenVSS_secretRecovery_eq_inv_card,
    pedersenVSS_equivocation_extractDLog,
    encodePedersenEquivocation_valid,
    succProbability_pedersenVSSFamilyEquivocationGame_le_bindingGame,
    naiveUnverifiedVSS_equivocation_succProbability_eq_one,
    pedersenTrapdoorEquivocator_succProbability_eq_one,
    dkgPhase1BiasGame_h_zero_attack,
    dkg_jointFeldman_rushingBias_advantage_balanced
  ]
  scope := "Library-original unified game-based Verifiable Secret Sharing interface (VSSScheme \
    with Correct, Verifiable, UnconditionalHiding, equivocationGame, and secretRecoveryGame in \
    Pr[e] : ℝ and ℝ≥0 advantages) instantiated directly on Shamir.Feldman(.Asymptotic), \
    Shamir.Pedersen(.Asymptotic), and Threshold.DKG / Threshold.DKG.GJKR with zero new hardness \
    assumptions (reusing PrimeOrderGroupFamily.DiscreteLog). Proves Feldman correctness, \
    unconditional verifiability, zero equivocation, asymptotic DL secret-recovery security \
    grounded directly on feldmanVSSWordSecretRecoveryGame (bridged via \
    feldmanVSS_coalitionView_map_encode_eq_realWordViewDist and \
    feldmanVSSWordSecretRecoveryGame_eq_secretRecoveryGame), a checked non-semantic-hiding \
    attack (hidingAdvantage = 1), and a checked trivial-group secret-recovery attack (= 1); \
    Pedersen correctness, perfect unconditional hiding (hidingAdvantage = 0 for every unbounded \
    distinguisher), exact 1/|F| secret recovery, asymptotic DL computational binding grounded \
    directly on pedersenVSSFamilyEquivocationGame (bridged via encodePedersenEquivocation_valid \
    and succProbability_pedersenVSSFamilyEquivocationGame_le_bindingGame), discrete-log witness \
    extraction, and a checked trapdoor malicious-dealer equivocation witness \
    (succProbability = 1, adv = 1); a checked naive unverified Shamir equivocation witness \
    (succProbability = 1, adv = 1); and the DKG Phase-1 bridge showing Pedersen hiding \
    eliminates rushing Phase-1 public-key bias (adv = 0 under KeepsHonest, contrasting with \
    the h = 0 attack dkgPhase1BiasGame_h_zero_attack achieving Pr = 1 and adv = 1 - 1/|G| on \
    dkgPhase1BiasGame itself, and Joint-Feldman balanced rushing abort bias adv = 1/4)."

open Cslib.Crypto.Protocols.Threshold.Beacon in
register_result "threshold-bls-randomness-beacon" where
  title := "Unified threshold randomness beacon and threshold VRF interface with drand-style \
    threshold BLS instantiation, zero-bias uniqueness, Co-CDH unpredictability, and last-revealer \
    bias attacks"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    ThresholdBeacon.Unique.beaconBiasAdvantage_eq_zero,
    blsBeacon_complete,
    blsBeacon_stronglyUnique,
    blsBeacon_biasAdvantage_eq_zero,
    blsBeaconToVRF_completeOn,
    blsBeaconToVRF_stronglyUniqueOn,
    isOraclePPT_beaconPredictorToThreshBLSForger,
    blsBeaconUnpredictabilityGame_eq_threshBLSEufCmaGame,
    CoCDH.blsBeaconUnpredictable
  ]
  corollaries := [
    ThresholdBeacon.Unique.beaconSteeringAdvantage_eq_zero,
    blsBeacon_crossCoalition_combine_eq,
    blsBeacon_combine_eq_vrf_eval,
    pairingBLSBeacon_complete_unique_unbiasable,
    blsBeacon_blindZeroPredictor_succProbability_eq,
    blsBeacon_dlogPredictor_succProbability_eq_one,
    blsBeacon_queriedRoundPredictor_succProbability_eq_zero,
    blsBeaconUnpredictabilityGame_queriedRound_eq_zero,
    xorBeacon_grinding_succProbability_eq_one,
    xorBeacon_grinding_steeringAdvantage_eq_one,
    xorBeacon_grinding_biasAdvantage_balanced,
    abortableXorBeacon_complete,
    abortableXorBeacon_not_unique,
    abortableXorBeacon_rushingAbort_balanced,
    nonUniqueBeacon_biasAdvantage_eq_one
  ]
  scope := "Library-original unified ThresholdBeacon and ThresholdVRF game-based interface \
    (Complete, Unique, StronglyUnique, beaconBiasGame, beaconBiasAdvantage, \
    beaconSteeringAdvantage, typed unpredictabilityGame, and word-level ROM \
    blsBeaconUnpredictabilityGame) instantiated directly on Threshold.BLS, \
    Threshold.BLSSecurity, Threshold.DKG.GJKR, and Cslib.Crypto.VRF with zero new hardness \
    assumptions (reusing PrimeOrderGroupFamily.CoCDH). Proves the general theorem Unique -> \
    beaconBiasAdvantage = 0 and beaconSteeringAdvantage = 0; drand-style threshold BLS beacon \
    completeness, strong uniqueness, cross-coalition aggregation invariance, zero bias, VRF \
    bridge (CompleteOn and StronglyUniqueOn), typed unpredictability witnesses (blind guessing \
    1/|F| < 1, broken-group DL attack = 1, and freshness-boundary rejection = 0 < 1), uniform \
    strict oracle-PPT reduction beaconPredictorToThreshBLSForger, freshness-boundary rejection \
    (= 0 < 1) on blsBeaconUnpredictabilityGame, and asymptotic unpredictability under CoCDH \
    (inheriting BLSSecurity's trusted-dealer deterministic ThreshBLSSchedule, static \
    corruptions, and per-round freshness in the ROM); plus checked last-revealer bias attacks on \
    xorBeacon (public-prefix grinding succProbability = 1, steeringAdvantage = 1, balanced \
    biasAdvantage = 1/2), abortableXorBeacon (complete, non-unique, rushing abort 3/4 vs 1/2, \
    biasAdvantage = 1/4), and nonUniqueBeacon (succProbability = 1, biasAdvantage = 1)."
