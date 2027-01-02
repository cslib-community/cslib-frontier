/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig

/-!
# Collected results: Salted random-oracle verifiably encrypted signatures in BF-ROM and AI-ROM
-/

register_result "airom-salted-verifiable-enc-sig-defs" where
  title := "Salted BGLS verifiably encrypted signature correctness and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.adjKeyValid_of_sk,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.vesVerify_vesSign,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.vesVerify_vesReRand,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.vesAdjudicate_vesSign,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.vesAdjudicate_vesReRand,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.vesVerifySig_vesAdjudicate_of_vesVerify,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.vesAdjudicate_eq_sign_of_vesVerify,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.vesVerify_iff_adjudicate_eq
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.isQueryBounded_vesUnforgeExp,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.isQueryBounded_vesOpacityExp
  ]
  review := .recorded
  scope := "Library-original formalization of pairing-based BGLS verifiably encrypted signatures \
    with salted random-oracle message hashing H(a, (pk, m)) and matched adjudicator key pair \
    apk = (skA * g0, skA * g1) over a finite field F and additive F-modules G0, G1, Gt. Covers \
    exact verification completeness, rerandomization soundness and invariance, universal \
    adjudication soundness, uniqueness under left non-degeneracy, key-only unforgeability and \
    opacity games in BF-ROM and AI-ROM, trapdoor-free @[expose] target games vesUnforgeCDHGame \
    and vesOpacityExtractGame, and T + 1 experiment query bounds."

register_result "airom-salted-verifiable-enc-sig-unforge" where
  title := "BF-ROM unforgeability bounds for salted BGLS VES"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.bfrom_vesUnforge_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.bfrom_vesUnforge_zero_le
  ]
  review := .recorded
  scope := "Conditional #25914 (P, T)-BF-ROM unforgeability reduction P / |Salt| + 1 / |G0| + \
    T * Pr[vesUnforgeCDHGame] and its unconditional T = 0 corollary P / |Salt| + 1 / |G0| for \
    key-only salted BGLS VES. Intermediate reduction step without an adversary efficiency class \
    or reduction efficiency certificate; standalone computational co-CDH security remains open."

register_result "airom-salted-verifiable-enc-sig-opacity" where
  title := "BF-ROM opacity reduction for salted BGLS VES"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.bfrom_vesOpacity_le
  ]
  review := .recorded
  scope := "Conditional #25914 (P, T)-BF-ROM opacity reduction \
    P / |Salt| + Pr[vesOpacityExtractGame] for key-only, single-challenge salted BGLS VES, valid \
    for all P and T including P = 0 and T = 0. Intermediate reduction step reducing to the \
    challenge-reprogrammed VES-extraction (BGLS Aggregate Extraction) target game (no pairing or \
    target group; not BDH) without an adversary efficiency class or reduction efficiency \
    certificate; standalone computational VES-extraction/BDH security remains open."

register_result "airom-salted-verifiable-enc-sig-bounds" where
  title := "AI-ROM presampling lifts, pure-ROM corollaries, and Negligible lifts for salted VES"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.airom_vesUnforge_zero_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.airom_vesUnforge_zero_two_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.airom_vesUnforge_zero_pure_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.airom_vesUnforge_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.airom_vesUnforge_le_two_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.airom_vesUnforge_pure_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.airom_vesOpacity_le_of_extract_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.airom_vesOpacity_le_two_of_extract_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.airom_vesOpacity_pure_le_of_extract_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.negligible_airom_vesUnforge_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.negligible_airom_vesOpacity_of_extract_le
  ]
  review := .recorded
  scope := "Unconditional T = 0 AI-ROM and junk-free S = 0 pure-ROM unforgeability bounds, \
    conditional #25914 (S, T)-AI-ROM (exponential and 2x) and junk-free S = 0 pure-ROM \
    unforgeability and opacity bounds, and sharp Filter.Eventually Negligible lifts via \
    AIROM.negligible_of_airom_poly without super-polynomial sqrt budgets or redundant \
    2 ^ n <= |Salt n| hypotheses. All T >= 1 unforgeability and opacity bounds assume bounds \
    directly on proof-built vesUnforgeCDHGame / vesOpacityExtractGame (no pairing or target group; \
    not BDH) without efficiency certificates."

register_result "airom-salted-verifiable-enc-sig-separation" where
  title := "Unsalted vs. salted separation and closed witnesses for salted BGLS VES"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.succProbability_unsaltedVesForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.salted_vs_unsalted_ves_separation,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.vesOpacityGame_negative_witness,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.vesUnforgeCDHGame_negative_witness,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.vesOpacityExtractGame_negative_witness,
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.ves_t1_concrete_witness
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedVerifiableEncSig.isQueryBounded_unsaltedVesForgeAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing forger breaking unsalted (Salt = Unit) BGLS VES with \
    probability 1 when |G1 -> G0| <= 2 ^ S, concrete ZMod 11 separation (= 1 unsalted vs < 1 / 4 \
    salted at S = 39, T = 0, Salt = BitString 48), negative witnesses for vesOpacityGame, \
    vesUnforgeCDHGame, and vesOpacityExtractGame on ZMod 3, and closed T = 1 concrete witnesses \
    on ZMod 17 (<= 2 / 17 unforgeability, <= 1 / 17 opacity)."
