/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA

/-!
# Collected results: Salted random-oracle deterministic-nonce EdDSA in BF-ROM and AI-ROM
-/

register_result "airom-salted-eddsa-defs" where
  title := "Salted deterministic-nonce EdDSA correctness, nonce-reuse key recovery, and HVZK"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedEdDSA.eddsaVerify_signWithNonce,
    Cslib.Crypto.AIROM.SaltedEdDSA.eddsaVerify_sign,
    Cslib.Crypto.AIROM.SaltedEdDSA.eddsaResponse_unique,
    Cslib.Crypto.AIROM.SaltedEdDSA.recoverSecretKey_smul_eq_pk,
    Cslib.Crypto.AIROM.SaltedEdDSA.recoverSecretKey_eq_sk,
    Cslib.Crypto.AIROM.SaltedEdDSA.recoverSecretKey_of_signWithNonce_reuse,
    Cslib.Crypto.AIROM.SaltedEdDSA.recoverSecretKey_of_nonce_reuse,
    Cslib.Crypto.AIROM.SaltedEdDSA.eval_eddsaSimTranscript_eq_honest,
    Cslib.Crypto.AIROM.SaltedEdDSA.eddsa_commit_prob_le
  ]
  review := .recorded
  scope := "Library-original formalization of salted RFC 8032-style deterministic-nonce EdDSA \
    over an arbitrary finite field F and additive F-module (G, g) with domain-separated salted \
    random oracle H : (Salt x Seed x M) + (Salt x G x G x M) -> F (no cofactor-8 curve equation \
    or byte clamping). Covers key generation over F^x x Seed, PRF-derived nonce r = H_nonce(a, \
    (skSeed, m)), R = r * g, challenge c = H_chal(a, (R, pk, m)), response s = r + c * sk, \
    completeness, response uniqueness, explicit nonce-reuse key recovery, perfect HVZK, and \
    commitment unpredictability over F."

register_result "airom-salted-eddsa-games" where
  title := "Adaptive q-signing-query experiments, games, and query bounds for salted EdDSA"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedEdDSA.isQueryBounded_eddsaEufCmaExp,
    Cslib.Crypto.AIROM.SaltedEdDSA.isQueryBounded_eddsaSufCmaExp,
    Cslib.Crypto.AIROM.SaltedEdDSA.isQueryBounded_eddsaRandEufCmaExp,
    Cslib.Crypto.AIROM.SaltedEdDSA.isQueryBounded_eddsaRandSufCmaExp,
    Cslib.Crypto.AIROM.SaltedEdDSA.isQueryBounded_eddsaDetDistExp,
    Cslib.Crypto.AIROM.SaltedEdDSA.isQueryBounded_eddsaRandDistExp
  ]
  review := .recorded
  scope := "Adaptive q-signing-query EUF-CMA, SUF-CMA, memoized randomized-nonce, and \
    nonce-distinguishing experiments and AI-ROM games for salted EdDSA, together with exact \
    oracle query bounds for all six experiments."

register_result "airom-salted-eddsa-nonce-hiding" where
  title := "Unconditional BF-ROM deterministic-vs-randomized nonce indistinguishability"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaDet_vs_rand_le,
    Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaDet_vs_rand_le_simple,
    Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaEufCma_le_rand,
    Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaSufCma_le_rand
  ]
  review := .recorded
  scope := "Unconditional coupling between deterministic PRF-derived nonces \
    H_nonce(a, (skSeed, m)) and lazy memoized uniform randomized nonces in (P, T)-BF-ROM \
    (advantage at most P_nonce / (|Salt| * |Seed|) + ((q + 1) * T) / |Seed|), with no \
    computational assumption."

register_result "airom-salted-eddsa-zero-query" where
  title := "Unconditional T = 0 BF-ROM EUF-CMA and SUF-CMA bounds for salted EdDSA"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaSufCma_zero_le,
    Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaSufCma_zero_le_simple,
    Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaEufCma_zero_le,
    Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaEufCma_zero_le_simple,
    Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaEufCma_le_eddsaSufCma
  ]
  review := .recorded
  scope := "Unconditional T = 0 (P, 0)-BF-ROM EUF-CMA and SUF-CMA bounds \
    P_chal / (|Salt| * |F^x|) + 1 / |F| <= P / |Salt| + 1 / |F| for salted EdDSA, plus \
    pointwise EUF-CMA <= SUF-CMA monotonicity."

register_result "airom-salted-eddsa-reduction" where
  title := "Conditional BF-ROM reduction steps and forking bridges for salted EdDSA"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaEufCma_le_of_rand_le,
    Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaSufCma_le_of_rand_le,
    Cslib.Crypto.AIROM.SaltedEdDSA.eddsa_fork_pair_recovers_sk,
    Cslib.Crypto.AIROM.SaltedEdDSA.sufCma_challenge_point_fresh
  ]
  review := .recorded
  scope := "Forking extraction soundness, SUF-CMA challenge freshness, and intermediate \
    conditional #25914 (P, T)-BF-ROM reduction steps to randomized-nonce salted EdDSA \
    (per-adversary premise hRand; no adversary efficiency class or reduction efficiency \
    certificate)."

register_result "airom-salted-eddsa-bounds" where
  title := "Concrete, pure-ROM, and asymptotic AI-ROM bounds for salted EdDSA"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaDet_vs_rand_le,
    Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaDet_vs_rand_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedEdDSA.negligible_airom_eddsaDet_vs_rand,
    Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaEufCma_zero_le,
    Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaSufCma_zero_le,
    Cslib.Crypto.AIROM.SaltedEdDSA.negligible_airom_eddsaEufCma_zero,
    Cslib.Crypto.AIROM.SaltedEdDSA.negligible_airom_eddsaSufCma_zero,
    Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaEufCma_le_of_rand_le,
    Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaSufCma_le_of_rand_le,
    Cslib.Crypto.AIROM.SaltedEdDSA.negligible_airom_eddsaEufCma_of_rand_le,
    Cslib.Crypto.AIROM.SaltedEdDSA.negligible_airom_eddsaSufCma_of_rand_le
  ]
  review := .recorded
  scope := "Concrete (S, T)-AI-ROM bounds, junk-free S = 0 pure-ROM corollaries, and sharp \
    Filter.Eventually Negligible lifts with no 2^n <= |Salt n| hypothesis for nonce \
    indistinguishability, unconditional T = 0 unforgeability, and intermediate conditional \
    #25914 reduction steps to randomized-nonce salted EdDSA (per-adversary premise hRand; \
    no adversary efficiency class or reduction efficiency certificate)."

register_result "airom-salted-eddsa-unsalted-separation" where
  title := "Unsalted preprocessing attacks, negative witnesses, and salted separation for EdDSA"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedEdDSA.succProbability_unsaltedEddsaEufCma_eq_one,
    Cslib.Crypto.AIROM.SaltedEdDSA.succProbability_unsaltedEddsaSufCma_eq_one,
    Cslib.Crypto.AIROM.SaltedEdDSA.succProbability_unsaltedEddsaRandEufCma_eq_one,
    Cslib.Crypto.AIROM.SaltedEdDSA.succProbability_unsaltedEddsaRandSufCma_eq_one,
    Cslib.Crypto.AIROM.SaltedEdDSA.succProbability_constHaltTrue_det_eq_one,
    Cslib.Crypto.AIROM.SaltedEdDSA.succProbability_constHaltTrue_rand_eq_one,
    Cslib.Crypto.AIROM.SaltedEdDSA.salted_vs_unsalted_eddsa_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedEdDSA.isQueryBounded_unsaltedEddsaForgeAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing forger breaking unsalted (Salt = Unit) deterministic \
    and randomized-nonce EUF-CMA and SUF-CMA EdDSA with exact probability 1 whenever \
    |F^x -> F| <= 2^S, constant-true negative witnesses for the nonce-distinguishing games, \
    and the concrete ZMod 17 separation witness (= 1 unsalted vs < 1 / 4 with Salt = \
    BitString 13, Seed = BitString 8, M = Bool, S = 80, q = 1, T = 0)."
