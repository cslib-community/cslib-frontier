/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr

/-!
# Collected results: Salted random-oracle dual-key stealth addresses in AI-ROM and BF-ROM
-/

register_result "airom-salted-stealth-addr-defs" where
  title := "Salted dual-key stealth address correctness and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthScan_send,
    Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthCheck_send,
    Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthDeriveSpendKey_smul,
    Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthScan_eq_deriveSpendKey_smul,
    Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthCheck_eq_true_iff,
    Cslib.Crypto.AIROM.SaltedStealthAddr.saltedStealthSend_addr_injective
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_saltedStealthRealExp,
    Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_saltedStealthRandExp,
    Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_saltedStealthDDHRandExp,
    Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_saltedStealthSpendExp,
    Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_spendToDLogOnline,
    Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_spendToDLogAdversary,
    Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_saltedStealthDLogExp
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle dual-key stealth addresses \
    P = B + H(a, r * V) * g with view key (v, V = v * g) and spend key (b, B = b * g) over a \
    module (G, g). Covers sender announcement generation, view-key-only scanning, spend-key \
    derivation, exact correctness B + H(a, r * V) * g = (b + H(a, v * R)) * g, hash-to-address \
    injectivity, unlinkability and faithful spend-key unforgeability experiments and AI-ROM games \
    (passing the full published announcement (R, P) including stealthAddr), target games \
    saltedStealthCDHGame, saltedStealthDDHRandGame, and saltedStealthDLogGame (challenge B = b * g \
    only, no experiment oracle query), the +1-query reduction spendToDLogOnline / \
    spendToDLogAdversary, and per-experiment query bounds."

register_result "airom-salted-stealth-addr-unlink-bfrom" where
  title := "BF-ROM recipient unlinkability bounds for salted dual-key stealth addresses"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedStealthAddr.bfrom_saltedStealthUnlink_le,
    Cslib.Crypto.AIROM.SaltedStealthAddr.bfrom_saltedStealthDDHRand_rand_le,
    Cslib.Crypto.AIROM.SaltedStealthAddr.bfrom_saltedStealthUnlink_of_ddh_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM recipient unlinkability reduction to query-extraction CDH \
    (P / (|Salt| * (|F| - 1)) + T * Pr[saltedStealthCDHGame]), unconditional BF-ROM \
    indistinguishability of saltedStealthDDHRandExp vs. saltedStealthRandExp (P / (|Salt| * |G|) \
    + T / |G|), and triangle-inequality DDH corollary. Intermediate reduction steps (#25914): \
    hypotheses bound the proof-built target games directly without an adversary efficiency class \
    or reduction efficiency certificate."

register_result "airom-salted-stealth-addr-unlink-airom" where
  title := "AI-ROM, pure-ROM, and Negligible unlinkability bounds for stealth addresses"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedStealthAddr.airom_saltedStealthUnlink_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedStealthAddr.airom_saltedStealthUnlink_lin_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedStealthAddr.airom_saltedStealthUnlink_zero_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedStealthAddr.airom_saltedStealthDDHRand_rand_le,
    Cslib.Crypto.AIROM.SaltedStealthAddr.airom_saltedStealthUnlink_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedStealthAddr.airom_saltedStealthUnlink_zero_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedStealthAddr.negligible_airom_saltedStealthUnlink_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedStealthAddr.negligible_airom_saltedStealthUnlink_of_ddh_le
  ]
  review := .recorded
  scope := "Conditional (S, T)-AI-ROM unlinkability bounds, junk-free S = 0 pure-ROM corollaries, \
    and sharp Filter.Eventually Negligible lifts via PolyLift.negligible_of_airom_poly with no \
    2 ^ n <= |Salt n| assumption. Intermediate reduction steps (#25914): hypotheses bound the \
    proof-built target games directly for computationally unbounded AIROMAdversary without an \
    adversary efficiency class or reduction efficiency certificate; standalone computational \
    CDH/DDH unlinkability remains open. Includes winning witnesses for all unlinkability games \
    and closed T = 1 non-vacuity witnesses (< 1) on ZMod 17."

register_result "airom-salted-stealth-addr-spend" where
  title := "Spend-key unforgeability against view-key holders for salted stealth addresses"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedStealthAddr.bfrom_saltedStealthSpend_eq_dlog,
    Cslib.Crypto.AIROM.SaltedStealthAddr.bfrom_saltedStealthSpend_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedStealthAddr.airom_saltedStealthSpend_eq_dlog,
    Cslib.Crypto.AIROM.SaltedStealthAddr.airom_saltedStealthSpend_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedStealthAddr.negligible_airom_saltedStealthSpend_of_dlog,
    Cslib.Crypto.AIROM.SaltedStealthAddr.succProbability_unboundedStealthSpendAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedStealthAddr.succProbability_unboundedStealthDLogAdversary_eq_one
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_unboundedStealthSpendAdversary,
    Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_unboundedStealthDLogAdversary
  ]
  review := .recorded
  scope := "Tight +1-query reduction from faithful spend-key unforgeability against view-key \
    holders (receiving the full announcement (R, P) including stealthAddr) to the discrete-log \
    experiment saltedStealthDLogExp / saltedStealthDLogGame (challenge B = b * g only, no \
    experiment oracle query) via spendToDLogOnline / spendToDLogAdversary (sampling (a, v, r), \
    querying h <- H(a, (v * r) * g), forming P = B + h * g, and shifting the output by -h). \
    Covers BF-ROM, AI-ROM, and asymptotic Negligible lifts. Intermediate reduction steps (#25914): \
    hypotheses bound the proof-built target game saltedStealthDLogGame directly for \
    computationally unbounded AIROMAdversary without an adversary efficiency class or reduction \
    efficiency certificate; standalone computational DLog security in AI-ROM remains open. Also \
    includes zero-advice, zero-query unbounded winning witnesses (probability 1 for every Salt) \
    confirming spend-key unforgeability is purely computational in the faithful model."

register_result "airom-salted-stealth-addr-separation" where
  title := "Unsalted stealth address unlinkability break and concrete salted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedStealthAddr.advantage_unsaltedStealthUnlinkAdversary_eq,
    Cslib.Crypto.AIROM.SaltedStealthAddr.salted_vs_unsalted_stealth_unlink_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedStealthAddr.isQueryBounded_unsaltedStealthUnlinkAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing attack against unsalted (Salt = Unit) dual-key stealth \
    address unlinkability with S >= |G| advice bits (reusing halfPred from \
    CslibFrontier.Probability.PMF.BalancedPred), achieving exact advantage \
    2 * (|F| / 2) * (|F| - |F| / 2) / |F| ^ 2 (4 / 9 at ZMod 3 vs. < 1 / 4 for Salt = \
    BitString 16 at S = 3, T = 0)."
