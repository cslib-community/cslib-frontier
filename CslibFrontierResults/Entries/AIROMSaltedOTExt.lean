/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Asymptotic
import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Separation

/-!
# Collected results: Salted random-oracle IKNP OT extension in `BF-ROM` and `AI-ROM`
-/

register_result "airom-salted-ot-ext-defs" where
  title := "Salted random-oracle IKNP OT extension: correctness and exact malicious-sender \
    receiver privacy"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedOTExt.saltedIKNP_mask_input,
    Cslib.Crypto.AIROM.SaltedOTExt.saltedIKNP_correct,
    Cslib.Crypto.AIROM.SaltedOTExt.saltedIKNP_senderColumns_eq_uniform,
    Cslib.Crypto.AIROM.SaltedOTExt.saltedIKNP_receiver_privacy,
    Cslib.Crypto.AIROM.SaltedOTExt.saltedIKNP_receiver_privacy_adv,
    Cslib.Crypto.AIROM.SaltedOTExt.saltedOTExt_malicious_receiver_privacy_adv
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedOTExt.isQueryBounded_saltedCRRealExp,
    Cslib.Crypto.AIROM.SaltedOTExt.isQueryBounded_saltedCRIdealExp,
    Cslib.Crypto.AIROM.SaltedOTExt.isQueryBounded_saltedOTExtRealExp,
    Cslib.Crypto.AIROM.SaltedOTExt.isQueryBounded_saltedOTExtIdealExp,
    Cslib.Crypto.AIROM.SaltedOTExt.isQueryBounded_saltedOTExtMsgExp
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle IKNP OT extension from k base \
    OTs of m-bit strings to m extended 1-out-of-2 OTs of msgLen-bit strings over oracle domain \
    Salt x BitString k x Fin m (encoding H(a, (j, q_j xor b * s))) in the base-OT hybrid model. \
    Proves exact decryption correctness (saltedIKNP_correct), exact information-theoretic \
    receiver privacy against arbitrary malicious senders choosing s and (r0, r1) adaptively in \
    AI-ROM (advantage = 0: saltedIKNP_receiver_privacy, saltedIKNP_receiver_privacy_adv, \
    saltedOTExt_malicious_receiver_privacy_adv), and experiment query bounds (2 * T + m for CR \
    and 2 * T + 2 * m for extended-sender hiding executing saltedIKNPSend)."

register_result "airom-salted-ot-ext-bounds" where
  title := "Unconditional BF-ROM, AI-ROM, and pure-ROM bounds for salted IKNP OT extension"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedOTExt.bfrom_saltedCR_le,
    Cslib.Crypto.AIROM.SaltedOTExt.bfrom_saltedOTExt_le,
    Cslib.Crypto.AIROM.SaltedOTExt.bfrom_saltedOTExtMsg_le,
    Cslib.Crypto.AIROM.SaltedOTExt.airom_saltedCR_le,
    Cslib.Crypto.AIROM.SaltedOTExt.airom_saltedCR_le_linear,
    Cslib.Crypto.AIROM.SaltedOTExt.airom_saltedCR_le_sqrt,
    Cslib.Crypto.AIROM.SaltedOTExt.airom_saltedCR_zero_le,
    Cslib.Crypto.AIROM.SaltedOTExt.airom_saltedOTExt_le,
    Cslib.Crypto.AIROM.SaltedOTExt.airom_saltedOTExt_le_linear,
    Cslib.Crypto.AIROM.SaltedOTExt.airom_saltedOTExt_le_sqrt,
    Cslib.Crypto.AIROM.SaltedOTExt.airom_saltedOTExt_zero_le,
    Cslib.Crypto.AIROM.SaltedOTExt.airom_saltedOTExtMsg_le,
    Cslib.Crypto.AIROM.SaltedOTExt.airom_saltedOTExtMsg_le_linear,
    Cslib.Crypto.AIROM.SaltedOTExt.airom_saltedOTExtMsg_le_sqrt,
    Cslib.Crypto.AIROM.SaltedOTExt.airom_saltedOTExtMsg_zero_le
  ]
  review := .recorded
  scope := "Unconditional information-theoretic (P, T)-BF-ROM and (S, T)-AI-ROM security bounds \
    for adaptive salted correlation robustness (real-vs-random: P / (|Salt| * 2^k) + 2 * T / 2^k), \
    extended-sender real-vs-random hiding (P / (|Salt| * 2^k) + (2 * T + min 1 m) / 2^k), and \
    extended-sender left-vs-right message hiding (P / (|Salt| * 2^k) + (3 * T + min 1 m) / 2^k), \
    executing saltedIKNPSend against adaptively chosen receiver row matrices T. Includes \
    exponential, linear, and balanced square-root AI-ROM forms and junk-free S = 0 pure-ROM \
    corollaries (no P or slack). All bounds are unconditional in BF-ROM / AI-ROM with zero \
    external computational premises."

register_result "airom-salted-ot-ext-asymptotic" where
  title := "Sharp asymptotic AI-ROM bounds for salted IKNP OT extension"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedOTExt.negligible_airom_saltedCR,
    Cslib.Crypto.AIROM.SaltedOTExt.negligible_airom_saltedOTExt,
    Cslib.Crypto.AIROM.SaltedOTExt.negligible_airom_saltedOTExtMsg
  ]
  review := .recorded
  scope := "Sharp Filter.Eventually Negligible lifts of the unconditional balanced square-root \
    AI-ROM bounds for salted correlation robustness, extended-sender real-vs-random hiding, and \
    extended-sender left-vs-right message hiding, requiring only PolynomiallyBounded m, \
    PolynomiallyBounded T, Negligible (S n / (|Salt n| * 2^(k n))), eventually n <= k n, and \
    eventually (A n).IsQueryBounded (T n) (no separate 2^n <= |Salt n| or msgLen hypothesis)."

register_result "airom-salted-ot-ext-separation" where
  title := "Salted vs. unsalted AI-ROM separation for IKNP correlation robustness and OT extension"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedOTExt.advantage_unsaltedCRMajAdversary_eq,
    Cslib.Crypto.AIROM.SaltedOTExt.salted_vs_unsalted_cr_separation,
    Cslib.Crypto.AIROM.SaltedOTExt.advantage_unsaltedOTExtMsgMajAdversary_eq,
    Cslib.Crypto.AIROM.SaltedOTExt.salted_vs_unsalted_ot_ext_msg_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedOTExt.isQueryBounded_unsaltedCRMajAdversary,
    Cslib.Crypto.AIROM.SaltedOTExt.isQueryBounded_unsaltedOTExtMsgMajAdversary
  ]
  review := .recorded
  scope := "Library-original preprocessing separations for unsalted (Salt = Unit) IKNP correlation \
    robustness and extended-sender message hiding. At k = 2, m = 1, S >= 1, and every positive \
    msgLen + 1, zero-RO-query 1-bit majority adversaries achieve exact advantage 3 / 16 (CR) and \
    3 / 8 (extended-sender left-vs-right), yielding concrete separations against Salt = BitString \
    12 (< 1 / 8 for CR) and Salt = BitString 14 (< 1 / 3 for extended-sender message hiding) at \
    S = 1, T = 0, msgLen = 1."
