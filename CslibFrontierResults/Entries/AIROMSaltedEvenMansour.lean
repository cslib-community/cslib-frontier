/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour

/-!
# Collected results: salted 1-round Even-Mansour PRF bounds in AI-ROM and BF-ROM
-/

register_result "airom-salted-even-mansour-defs" where
  title := "Salted 1-round Even-Mansour PRF definitions and query bounds in AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedEvenMansour.isQueryBounded_evalM,
    Cslib.Crypto.AIROM.SaltedEvenMansour.run_evalM,
    Cslib.Crypto.AIROM.SaltedEvenMansour.isQueryBounded_evalTwoKeyM,
    Cslib.Crypto.AIROM.SaltedEvenMansour.run_evalTwoKeyM,
    Cslib.Crypto.AIROM.SaltedEvenMansour.isQueryBounded_saltedEMRealExp,
    Cslib.Crypto.AIROM.SaltedEvenMansour.isQueryBounded_saltedTwoKeyEMRealExp,
    Cslib.Crypto.AIROM.SaltedEvenMansour.isQueryBounded_saltedEMIdealExp
  ]
  review := .recorded
  scope := "Library-original formalization of single-key (H(a, x + k) + k) and two-key \
    (H(a, x + k1) + k2) salted 1-round Even-Mansour over BitString m (addition is XOR) with a \
    random function oracle H : Salt x BitString m -> BitString m. Defines pure and 1-query oracle \
    evaluation, agreement theorems, the adaptive q-encryption-query PRF loop reusing \
    Cslib.Crypto.AIROM.AdaptivePRF.saltedPrfLoop (forward \
    queries only, no decryption oracle, comparing against a uniform random function rather than a \
    permutation), real and ideal experiments, AI-ROM games, and query-budget bounds \
    q * (T + 1) + T."

register_result "airom-salted-even-mansour-bfrom" where
  title := "BF-ROM PRF bound for single-key salted 1-round Even-Mansour"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedEvenMansour.bfrom_saltedEM_le
  ]
  review := .recorded
  scope := "Library-original adaptive chosen-plaintext PRF distinguishing bound against a uniform \
    random function for single-key salted 1-round Even-Mansour H(a, x + k) + k in the \
    (P, T)-BF-ROM (random function oracle H, no decryption oracle, not claimed as a strong PRP). \
    By bad-key cylinder coupling built on Cslib.Crypto.AIROM.cylinderAcc and an \
    oracle-independent trace \
    (SaltedEvenMansour.Coupling), bfrom_saltedEM_le proves advantage at most \
    q * P / (|Salt| * 2^m) + q * (q + 1) * T / 2^m for all P, q, T, m : Nat."

register_result "airom-salted-even-mansour-bounds" where
  title := "AI-ROM, two-key, and asymptotic PRF bounds for salted Even-Mansour"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedEvenMansour.airom_saltedEM_le,
    Cslib.Crypto.AIROM.SaltedEvenMansour.airom_saltedEM_sqrt_le,
    Cslib.Crypto.AIROM.SaltedEvenMansour.bfrom_saltedTwoKeyEM_le,
    Cslib.Crypto.AIROM.SaltedEvenMansour.airom_saltedTwoKeyEM_le,
    Cslib.Crypto.AIROM.SaltedEvenMansour.negligible_airom_saltedEM,
    Cslib.Crypto.AIROM.SaltedEvenMansour.negligible_airom_saltedTwoKeyEM
  ]
  review := .recorded
  scope := "Library-original lift of bfrom_saltedEM_le through \
    Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le \
    to general (P >= 1, slack > 0) and balanced square-root AI-ROM PRF bounds (valid for all \
    S, q, T, m including q = 0 and T = 0). Reparameterizing k2 = k1 + c via shiftAdv reduces \
    two-key salted Even-Mansour H(a, x + k1) + k2 to the single-key bounds. Asymptotic \
    Negligible corollaries hold for polynomially bounded (q, T) whenever \
    S n / (|Salt n| * 2^(m n)) is negligible and eventually n <= m n."

register_result "airom-salted-even-mansour-separation" where
  title := "Unsalted preprocessing attack and salted separation for Even-Mansour in AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedEvenMansour.unsaltedEMDiffAdversary_isQueryBounded,
    Cslib.Crypto.AIROM.SaltedEvenMansour.succProbability_unsaltedEMReal_eq_one,
    Cslib.Crypto.AIROM.SaltedEvenMansour.succProbability_unsaltedEMIdeal_le_half,
    Cslib.Crypto.AIROM.SaltedEvenMansour.advantage_unsaltedEMDiffAdversary_ge_half,
    Cslib.Crypto.AIROM.SaltedEvenMansour.salted_vs_unsalted_evenMansour_separation
  ]
  review := .recorded
  scope := "Library-original zero-online-RO-query, two-encryption-query preprocessing attack \
    unsaltedEMDiffAdversary against unsalted (Salt = Unit) 1-round Even-Mansour over BitString m \
    (1 <= m, 2^m <= S). Offline preprocessing records the membership bitmap of \
    { H((), k) + H((), k + diffStep) | k : BitString m }, which has cardinality at most \
    2^(m - 1) deterministically by pairing k with k + diffStep. Online queries at 0 and diffStep \
    yield advantage at least 1/2 (real = 1, ideal <= 1/2). \
    salted_vs_unsalted_evenMansour_separation witnesses advantage >= 1/2 unsalted versus < 1/8 for \
    every (8, 0)-AI-ROM adversary with Salt = BitString 24 at m = 3, S = 8, q = 2, T = 0."
