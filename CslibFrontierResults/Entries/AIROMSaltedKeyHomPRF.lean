/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF

/-!
# Collected results: Salted random-oracle key-homomorphic PRFs in AI-ROM and BF-ROM
-/

register_result "airom-salted-key-hom-prf-defs" where
  title := "Salted key-homomorphic PRF algebra, proxy re-encryption, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_add,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_zero,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_mul,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_offset,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_sum,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_linearCombo,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_neg,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_sub,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_rekey,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_reencrypt
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfRealExperiment,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfIdealExperiment,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfRkRealExperiment,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfRkIdealExperiment,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfMkRealExperiment,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfMkIdealExperiment
  ]
  review := .recorded
  scope := "Library-original formalization of the salted random-oracle key-homomorphic PRF \
    saltedKhPrf H a k x = k * H (a, x) over an additive ZMod q-module G (weakening algebraic \
    typeclasses to AddCommMonoid / Module where negation is unused). Proves exact additive, \
    multiplicative, offset, sum, threshold linear-combination, negation, subtraction, \
    key-rotation, and BLMR13 proxy re-encryption homomorphisms, plus adaptive single-key, \
    related-key, and shared-salt multi-key experiments and query bounds."

register_result "airom-salted-key-hom-prf-ddh-bfrom" where
  title := "BF-ROM DDH reduction and T = 0 bound for single-key salted KH-PRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.advantage_saltedKhPrfDDH_eq_mul_nonTuple,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrf_le_of_nonTuple,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrf_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrf_zero_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM reduction for single-key saltedKhPrf over a prime-order \
    additive ZMod q-module G to an explicit trapdoor-free DDH game (with exact (q - 1) / q \
    non-tuple scaling), plus unconditional T = 0 bound P / |Salt| + 1 / q. Intermediate \
    reduction step without an adversary efficiency class (issue #25914); for T >= 1, bounding \
    the DDH target game directly requires P < |G|."

register_result "airom-salted-key-hom-prf-rk-bfrom" where
  title := "BF-ROM related-key reduction for salted KH-PRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfRk_eq_single,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfRk_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_rkToSingle
  ]
  review := .recorded
  scope := "Exact zero-loss related-key adapter rkToSingle lifting bfrom_saltedKhPrf_le to \
    adaptive additive key offsets k + delta in the (P, T)-BF-ROM. Intermediate reduction step \
    without an adversary efficiency class (issue #25914)."

register_result "airom-salted-key-hom-prf-mk-bfrom" where
  title := "BF-ROM shared-salt multi-key hybrid reduction for salted KH-PRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfMk_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_mkToSingle
  ]
  review := .recorded
  scope := "Concrete factor-nKeys shared-salt multi-key hybrid reduction via mkToSingle reducing \
    directly to standard DDH in the (P, T)-BF-ROM. Intermediate reduction step without an \
    adversary efficiency class (issue #25914)."

register_result "airom-salted-key-hom-prf-hashed-defs" where
  title := "Hashed-output salted KH-PRF model, query bounds, and T = 0 bound"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfHashed_zero_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfHashedRealExperiment,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfHashedIdealExperiment
  ]
  review := .recorded
  scope := "Hashed-output salted key-homomorphic PRF H2(a, x, k * H1(a, x)), query bounds, \
    trapdoor-free single-target CDH game saltedKhPrfCDHGame, and unconditional T = 0 BF-ROM \
    bound P / |Salt|."

register_result "airom-salted-key-hom-prf-hashed-bfrom" where
  title := "BF-ROM CDH-to-PRF reduction for hashed-output salted KH-PRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfHashed_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM CDH-to-PRF reduction for H2(a, x, k * H1(a, x)) to \
    saltedKhPrfCDHGame via ProbOracleComp.abs_run_agree_sub_le and latchHandler with bound \
    P / |Salt| + ((m + 1) * T + 1) / |G| + ((m + 1) * T) * Pr[CDH]. Intermediate reduction \
    step without an adversary efficiency class (issue #25914); for T >= 1, bounding \
    saltedKhPrfCDHGame directly requires P < |G|."

register_result "airom-salted-key-hom-prf-airom-bounds" where
  title := "Concrete AI-ROM presampling and pure-ROM bounds for salted KH-PRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrf_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrf_zero_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrf_zero_ro_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrf_zero_ro_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfRk_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfRk_zero_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfMk_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfMk_zero_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfHashed_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfHashed_zero_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfHashed_zero_ro_zero_advice_le
  ]
  review := .recorded
  scope := "Intermediate reduction steps (issue #25914) lifting the BF-ROM reductions via \
    airom_to_bfrom_distinguish_of_le for 1 <= P and 0 < slack, plus junk-free S = 0 pure-ROM \
    corollaries (no P or slack) and unconditional T = 0 bounds (including exact 0 for \
    hashed-output at S = 0, T = 0). Each conditional theorem bounds the DDH or proof-built CDH \
    target game directly without an adversary efficiency class; computational DDH/CDH security \
    remains open (issue #25914), and for T >= 1 target-game hypotheses require P < |G|."

register_result "airom-salted-key-hom-prf-asymptotic" where
  title := "Asymptotic AI-ROM Negligible lifts for salted KH-PRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.negligible_airom_saltedKhPrf_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.negligible_airom_saltedKhPrfRk_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.negligible_airom_saltedKhPrfMk_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.negligible_airom_saltedKhPrfHashed_of_cdh_le
  ]
  review := .recorded
  scope := "Sharp Filter.Eventually Negligible lifts at a single balanced budget family P_d(n) \
    for single-key, related-key, shared-salt multi-key, and hashed-output salted KH-PRFs. \
    Intermediate reduction steps without an adversary efficiency class (issue #25914); for \
    T n >= 1, target-game hypotheses require P_d n < |G n|. Closed T = 1 concrete (ZMod 17) \
    and asymptotic (prime-order ZMod (p n)) non-vacuity witnesses appear in Asymptotic.lean."

register_result "airom-salted-key-hom-prf-unsalted-separation" where
  title := "Unsalted preprocessing distinguishing attack and salted separation for KH-PRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.advantage_unsaltedKhPrfTableAdversary_ge,
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.salted_vs_unsalted_khprf_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_unsaltedKhPrfTableAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing distinguisher unsaltedKhPrfTableAdversary breaks unsalted \
    (Salt = Unit) saltedKhPrf with real acceptance 1 and ideal acceptance <= 1 / q (advantage >= \
    1 - 1 / q) whenever |G|^2 <= 2 ^ S, storing only (H((), x0), H((), x1)) in S advice bits. \
    Yields the concrete ZMod 17 separation witness salted_vs_unsalted_khprf_separation \
    (advantage >= 16 / 17 unsalted vs < 1 / 4 with Salt = BitString 16, X = BitString 8, \
    S = 9, m = 2, T = 0)."
