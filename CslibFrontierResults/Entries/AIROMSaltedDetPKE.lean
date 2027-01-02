/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE

/-!
# Collected results: Salted random-oracle deterministic PKE (Encrypt-with-Hash) in AI-ROM
-/

register_result "airom-salted-det-pke-defs" where
  title := "Salted Encrypt-with-Hash correctness, determinism, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDetPKE.saltedEwHDec_enc,
    Cslib.Crypto.AIROM.SaltedDetPKE.saltedEwHEnc_eq_of_oracle_eq,
    Cslib.Crypto.AIROM.SaltedDetPKE.saltedEwHEnc_injective_msg,
    Cslib.Crypto.AIROM.SaltedDetPKE.saltedEwHEnc_eq_iff,
    Cslib.Crypto.AIROM.SaltedDetPKE.hasMaxMarginalProb_of_minEntropy
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDetPKE.isQueryBounded_saltedEwHPrivExp,
    Cslib.Crypto.AIROM.SaltedDetPKE.isQueryBounded_saltedEwHRandExp,
    Cslib.Crypto.AIROM.SaltedDetPKE.isQueryBounded_saltedEwHPriv1Exp,
    Cslib.Crypto.AIROM.SaltedDetPKE.isQueryBounded_saltedEwHRand1Exp
  ]
  review := .recorded
  scope := "Library-original formalization of salted Bellare-Boldyreva-O'Neill Encrypt-with-Hash \
    (EwH) over an abstract derandomized PKE (gen, enc pk m r, dec sk ct) with public salt a in \
    Salt and random oracle H(a, pk, m) in R. Proves exact decryption correctness, local oracle \
    determinism, ciphertext injectivity / equality iff plaintext equality under correctness, \
    marginal min-entropy link via Cslib.Probability.PMF.minEntropy, multi-message distinct-tuple \
    PRIV-CDA and single-message PRIV1-CDA games, underlying randomized PKE left-vs-right IND-CPA \
    games, and experiment query bounds (T + q, T, T + 1, T)."

register_result "airom-salted-det-pke-bfrom" where
  title := "Concrete BF-ROM bounds for salted Encrypt-with-Hash"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDetPKE.bfrom_saltedEwH_real_rand_zero_le,
    Cslib.Crypto.AIROM.SaltedDetPKE.bfrom_saltedEwH_priv1_real_rand_zero_le,
    Cslib.Crypto.AIROM.SaltedDetPKE.bfrom_saltedEwH_real_rand_le,
    Cslib.Crypto.AIROM.SaltedDetPKE.bfrom_saltedEwH_real_rand_le_of_pke_le,
    Cslib.Crypto.AIROM.SaltedDetPKE.bfrom_saltedEwH_priv_le,
    Cslib.Crypto.AIROM.SaltedDetPKE.bfrom_saltedEwH_priv_le_of_pke_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDetPKE.bfrom_saltedEwH_priv1_real_rand_le_of_pke_le,
    Cslib.Crypto.AIROM.SaltedDetPKE.bfrom_saltedEwH_priv1_le_of_pke_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM bounds for salted EwH using multi-point bit-fixing \
    reprogramming and ProbOracleComp.abs_run_agree_sub_le / sum_predHitProb_le. Proves \
    unconditional T = 0 real-vs-rand bounds q * P * mu / |Salt| (and P * mu / |Salt| for q = 1), \
    general real-vs-rand reduction steps q * P * mu / |Salt| + q * T * mu + Adv(ewhHitAdv), and \
    multi-message distinct-tuple PRIV-CDA / PRIV1-CDA bounds 2 * (q * P * mu / |Salt| + q * T * \
    mu) + 3 * epsPke. Scope note (tracking issue #25914): conditional *_of_pke_le theorems assume \
    epsPke directly on basePkeMultiIndCpaGame instantiated with the proof-built reductions \
    ewhHitAdv and ewhFwdAdv (no adversary efficiency class or reduction efficiency certificate); \
    standalone computational IND-CPA -> PRIV-CDA security remains open."

register_result "airom-salted-det-pke-airom" where
  title := "AI-ROM and pure-ROM bounds for salted Encrypt-with-Hash"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDetPKE.airom_saltedEwH_real_rand_zero_le,
    Cslib.Crypto.AIROM.SaltedDetPKE.airom_saltedEwH_priv1_real_rand_zero_le,
    Cslib.Crypto.AIROM.SaltedDetPKE.airom_saltedEwH_real_rand_le_of_pke_le,
    Cslib.Crypto.AIROM.SaltedDetPKE.airom_saltedEwH_priv_le_of_pke_le,
    Cslib.Crypto.AIROM.SaltedDetPKE.airom_saltedEwH_real_rand_pure_le_of_pke_le,
    Cslib.Crypto.AIROM.SaltedDetPKE.airom_saltedEwH_priv_pure_le_of_pke_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDetPKE.airom_saltedEwH_priv1_real_rand_le_of_pke_le,
    Cslib.Crypto.AIROM.SaltedDetPKE.airom_saltedEwH_priv1_le_of_pke_le,
    Cslib.Crypto.AIROM.SaltedDetPKE.airom_saltedEwH_priv1_pure_le_of_pke_le
  ]
  review := .recorded
  scope := "Lifts the BF-ROM bounds via airom_to_bfrom_distinguish_of_le (1 <= P, 0 < slack) to \
    unconditional T = 0 AI-ROM real-vs-rand bounds, conditional (S, T)-AI-ROM PRIV-CDA/PRIV1-CDA \
    reduction steps, and junk-free S = 0 pure-ROM corollaries (no P or slack). Scope note \
    (tracking issue #25914): conditional *_of_pke_le theorems assume bounds directly on \
    basePkeMultiIndCpaGame with the proof-built reductions ewhHitAdv and ewhFwdAdv without an \
    adversary efficiency class or reduction efficiency certificate."

register_result "airom-salted-det-pke-asymptotic" where
  title := "Balanced-budget asymptotic AI-ROM bounds for salted Encrypt-with-Hash"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDetPKE.negligible_airom_saltedEwH_real_rand_of_pke_le,
    Cslib.Crypto.AIROM.SaltedDetPKE.negligible_airom_saltedEwH_priv_of_pke_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDetPKE.negligible_airom_saltedEwH_priv1_of_pke_le
  ]
  review := .recorded
  scope := "Sharp Filter.Eventually Negligible lifts of the concrete (S, T)-AI-ROM bounds at the \
    single balanced budget balancedBudget n S T q |Salt| := Nat.sqrt ((S + n + 1) * (T + q) * \
    |Salt|) + 1. Scope note (tracking issue #25914): conditional *_of_pke_le theorems assume \
    bounds directly on basePkeMultiIndCpaGame with the proof-built reductions ewhHitAdv and \
    ewhFwdAdv without an adversary efficiency class or reduction efficiency certificate."

register_result "airom-salted-det-pke-separation" where
  title := "Unconditional T = 0 unsalted-vs-salted separation for Encrypt-with-Hash"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDetPKE.sepBasePKE_correct,
    Cslib.Crypto.AIROM.SaltedDetPKE.advantage_unsaltedEwHTableAdversary_real_rand_eq,
    Cslib.Crypto.AIROM.SaltedDetPKE.salted_vs_unsalted_det_pke_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDetPKE.isQueryBounded_unsaltedEwHTableAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing distinguisher (unsaltedEwHTableAdversary) storing \
    m |-> H((), (), m) 0 in S >= |M| advice bits breaks unsalted (Salt = Unit) EwH on the \
    correct base PKE sepBasePKE M (enc () m r = (m, r), dec () (m, r) = some m) with exact \
    real-vs-rand advantage 1 / 2. With identical parameters except Salt = BitString 12 \
    (M = BitString 4, R = BitString 1, msgSamp = uniform, S = 16, T = 0), every (16, 0)-AI-ROM \
    adversary has real-vs-rand advantage strictly below 1 / 4 unconditionally."
