/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.QueryBounds
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.HitOWF
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.AIROM
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Separation

/-!
# Collected results: Salted random-oracle key-insulated PKE in AI-ROM and BF-ROM
-/

register_result "airom-salted-key-insulated-pke-defs" where
  title := "Salted period-indexed key-insulated PKE correctness and epoch independence"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.kiApplyUpdate_keyUpdate,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.kiKeyUpdate_epoch_indep,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.kiDecrypt_encrypt_eq,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.kiDecrypt_encrypt_self,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.kiDecrypt_encrypt_ne,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.kiDecrypt_encrypt_of_bijective
  ]
  corollaries := []
  review := .recorded
  scope := "Library-original formalization of Dodis-Katz-Xu-Yung-style period-indexed \
    key-insulated PKE (non-compact public key pk : Period -> PKt) over a domain-separated salted \
    random oracle H : ((Salt x K x Period) + (Salt x Period x PKt x R)) -> BitString kLen with \
    message length mLen <= kLen. Covers epoch-key derivation, XOR key-update correctness, epoch \
    independence, same-period decryption correctness, cross-period rejection, and adaptive pre- \
    and post-challenge period-compromise experiments and AI-ROM games (total corruption budget q, \
    no key-update interception, decryption, or master-key-compromise oracle)."

register_result "airom-salted-key-insulated-pke-query-bounds" where
  title := "Query-count bounds for salted random-oracle key-insulated PKE experiments"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.isQueryBounded_kiRealExp,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.isQueryBounded_kiLRExp,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.isQueryBounded_kiIdealExp,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.isQueryBounded_kiUniformExp,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.isQueryBounded_kiSeedHitExp,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.isQueryBounded_kiPostHitExp,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.isQueryBounded_kiInvertExp,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.isQueryBounded_kiPostInvertExp,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.isQueryBounded_kiSinglePeriodOWFExp
  ]
  corollaries := []
  review := .recorded
  scope := "Oracle query-count upper bounds for the adaptive loops and all period-compromise \
    and extraction experiments in SaltedKeyInsulatedPKE.Defs."

register_result "airom-salted-key-insulated-pke-bfrom" where
  title := "BF-ROM adaptive period-compromise IND-CPA and IND$-CPA bounds for key-insulated PKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.bfrom_kiIdeal_eq_uniform_of_bijective,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.bfrom_kiRealSel_le,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.bfrom_kiRealIdeal_le,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.bfrom_kiRealUniform_le,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.bfrom_kiLR_le
  ]
  corollaries := []
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM IND-CPA and IND$-CPA bounds (prior to presampling to AI-ROM; \
    no decryption oracle or master-key compromise) under adaptive pre- and post-challenge \
    corruptions of non-challenge periods t != t* with corruption budget q and per-invocation RO \
    query bound T ((q + 2) * T total RO queries), via two slice-resampling hybrids using \
    BitFixingOracle.toPMF_bind_bind_extend, Oracle.Latch.abs_run_agree_sub_le, and \
    Oracle.Latch.sum_predHitProb_le. Both bad-event sets (badKeysOfO and badSeedsOfO) are charged \
    once in the left-vs-right bound. Pr[kiSeedHitExp] is left unreduced; for T >= 1, bounds are \
    purely query-bounded without an adversary efficiency class or reduction efficiency \
    certificate (see #25914)."

register_result "airom-salted-key-insulated-pke-hit-owf" where
  title := "Zero-query bounds, seed-hitting split, and OWF reduction for key-insulated PKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.succProbability_kiSeedHit_eq_zero_of_zero_queries,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.bfrom_kiRealIdeal_zero_le,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.bfrom_kiLR_zero_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.succProbability_kiSeedHit_le_post,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.succProbability_kiPostHit_le_invert,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.succProbability_kiPostInvert_le_invert,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.succProbability_kiSeedHit_le_full_invert,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.succProbability_kiPostInvert_eq_card_mul_owf,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.bfrom_kiRealIdeal_le_owf,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.bfrom_kiLR_le_owf
  ]
  review := .recorded
  scope := "Unconditional T = 0 BF-ROM bounds, pre- and post-challenge split with \
    ((q + 1) * T) / |R| loss, trapdoor-free preimage extraction, exact |Period| reduction to \
    kiSinglePeriodOWFExp (same online adversary against the same bit-fixing oracle O), and \
    combined OWF BF-ROM corollaries. Bounds are in BF-ROM (prior to AI-ROM presampling) with \
    per-step query bound T; for T >= 1, the single-period OWF reduction and BF-ROM bounds are \
    purely query-bounded without an adversary efficiency class or reduction efficiency \
    certificate (see #25914)."

register_result "airom-salted-key-insulated-pke-airom" where
  title := "AI-ROM, balanced square-root, pure-ROM, and asymptotic key-insulated PKE bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.airom_kiRealIdeal_le,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.airom_kiRealUniform_le,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.airom_kiLR_le,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.airom_kiRealIdeal_le_owf,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.airom_kiLR_le_owf,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.airom_kiRealIdeal_zero_le,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.airom_kiLR_zero_le,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.airom_kiRealIdeal_zero_sqrt_le,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.airom_kiRealIdeal_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.airom_kiRealUniform_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.airom_kiLR_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.negligible_airom_kiRealIdeal,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.negligible_airom_kiLR,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.negligible_airom_kiRealIdeal_of_owf,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.negligible_airom_kiLR_of_owf
  ]
  review := .recorded
  scope := "Lifts the BF-ROM bounds to (S, T)-AI-ROM adversaries with total query count \
    T_exp = |Period| + q + 1 + (q + 2) * T, adds a balanced square-root T = 0 bound via \
    airom_sqrt_of_exp_le, junk-free S = 0 pure-ROM corollaries, and sharp Filter.Eventually \
    Negligible lifts over PolyLift.negligible_of_airom_poly. For T = 0 the bounds are \
    unconditional; for T >= 1, hHit/hOWF quantify directly over BitFixingOracle without an \
    adversary efficiency class or reduction efficiency certificate (see #25914)."

register_result "airom-salted-key-insulated-pke-separation" where
  title := "Unsalted preprocessing break and salted separation for key-insulated PKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.advantage_unsaltedKITableAdversary_realIdeal_eq,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.advantage_unsaltedKITableAdversary_realUniform_eq,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.advantage_unsaltedKITableAdversary_lr_eq,
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.salted_vs_unsalted_key_insulated_pke_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE.isQueryBounded_unsaltedKITableAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing table attack (unsaltedKITableAdversary, encoded via \
    BitString.fintypeEncodingOfCardLe) breaks Salt = Unit with exact advantage 1 / 2 \
    (real-vs-ideal and IND$-CPA) and 1 (left-vs-right IND-CPA) whenever |PKt| * |C| <= S and \
    f (derivePK s) is injective (resp. bijective for IND$-CPA). Concrete separation on \
    Period = Fin 2, PKt = Bool, R = C = BitString 2, \
    K = BitString 8, kLen = 2, mLen = 1, S = 8, q = 1, T = 0 contrasts Salt = Unit with \
    Salt = BitString 20 (< 1 / 4 for both kiRealGame vs. kiIdealGame and kiLRGame), accompanied \
    by closed non-vacuity witnesses for scheme correctness, the five bfromGame hit/OWF \
    experiments at T = 1 (without corruption queries), and pre-/post-challenge .corrupt branches."
