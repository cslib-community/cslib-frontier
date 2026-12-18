/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.Threshold.ThresholdECDSA.MtA
import CslibFrontier.Crypto.Protocols.Threshold.ThresholdECDSA

/-!
# Collected results: Threshold ECDSA (`MtA`, GG20 / CGGMP21 signing, non-malleability, refresh)
-/

register_result "gg20-cggmp-mta-committee-multiplication" where
  title := "Multiplicative-to-Additive (MtA) share conversion, committee multiplication, and \
    canonical Game.advantage privacy bounds"
  topic := "cryptography"
  sources := [
    { paper := GennaroGoldfeder2020,
      theorem := unverified,
      locator := unverified },
    { paper := CanettiGennaroGoldfederMakriyannisPeled2021,
      theorem := unverified,
      locator := unverified },
    { paper := Paillier1999,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.sum_shamirToAdditive,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillier_correct,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.sum_committeeMulShare,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_mtaIdealPrivacy_eq_zero,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_mtaPaillierPrivacy_le
  ]
  corollaries := [
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillier_modulus_sizing_bound,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_mtaUnmaskedRecovery_eq_one,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_mtaPaillierUnmaskedRecovery_eq_one
  ]
  scope := "Fixed-instance algebraic and exact-PMF formalization of Shamir-to-additive conversion, \
    ideal and Paillier-instantiated pairwise MtA under explicit no-wraparound (a.val * b.val + \
    maskNat < N, ensured by q ^ 2 + B_β ≤ N), committee multiplication assembly, ideal MtA \
    zero-advantage privacy, Paillier MtA statistical privacy ≤ (q ^ 2 : ℝ≥0) / B_β in canonical \
    Game.advantage, and unmasked-MtA secret-recovery witnesses achieving Game.advantage = 1. \
    Interactive ZK range proofs (Π^aff-g, Π^enc), UC composition, and PPT word encodings are \
    outside scope."

register_result "gg20-cggmp-threshold-ecdsa-signing-and-refresh" where
  title := "GG20 / CGGMP21 threshold ECDSA signing correctness, presignature rerandomization and \
    non-malleability, proactive share-refresh mobile-adversary security, and reuse attack"
  topic := "cryptography"
  sources := [
    { paper := GennaroGoldfeder2020,
      theorem := unverified,
      locator := unverified },
    { paper := CanettiGennaroGoldfederMakriyannisPeled2021,
      theorem := unverified,
      locator := unverified },
    { paper := GrothShoup2022,
      theorem := unverified,
      locator := unverified },
    { paper := HerzbergJareckiKrawczykYung1995,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.thresholdECDSASign_eq_ecdsaSign,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.thresholdECDSASign_correct,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.rerandPresignSign_correct,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_committedPresigMalleability_eq_zero,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_rerandTargetGame_le,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_proactiveRefreshGame_eq_zero,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuseRecoverSk_eq_secretKey,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_presigReuseKeyRecoveryGame_eq_one
  ]
  corollaries := [
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.thresholdECDSASign_shamir_correct,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.rerandGG20Sign_correct,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_rerandRxTargetGame_le,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_naiveGammaShiftMalleability_eq_one,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_naiveDeltaShiftMalleability_eq_one,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_staleRefreshDistinguish_eq_one,
    Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_staleRefreshKeyRecovery_eq_one
  ]
  scope := "Fixed-instance algebraic and exact-PMF formalization over prime-order groups (ZMod q \
    with [Fact q.Prime] and [Module (ZMod q) G]) using canonical Game.advantage (ℝ≥0). Covers \
    GG20 / CGGMP21 presigning and online signing equivalence with ecdsaSign and verification under \
    ecdsaVerify, Groth–Shoup additive (R' = R + τ • g) and GG20 multiplicative rerandomization, \
    round-1 group-commitment binding non-malleability (Game.advantage = 0), ideal uniform shift \
    target unpredictability (≤ T.card / q and ≤ 2 / q under 2-to-1 EC symmetry), \
    naive-presignature malleability attacks (Game.advantage = 1), two-epoch zero-sharing proactive \
    refresh security against covering mobile adversaries C₁ ∪ C₂ = S (Game.advantage = 0 vs \
    stale-refresh Game.advantage = 1), and presignature-reuse secret-key recovery \
    (Game.advantage = 1). Full computational EUF-CMA unforgeability, interactive ZK consistency \
    proofs, UC composition, and word-level PPT realizations are outside scope."
