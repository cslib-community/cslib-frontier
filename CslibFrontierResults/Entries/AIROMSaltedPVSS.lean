/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedPVSS

/-!
# Collected results: Salted random-oracle Publicly Verifiable Secret Sharing in AI-ROM and BF-ROM
-/

register_result "airom-salted-pvss-defs" where
  title := "Salted Schoenmakers PVSS completeness and fork extraction"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssVerifyOn_deal,
    Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssVerify_deal,
    Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssVerifyDec_decrypt,
    Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssReconstruct_deal,
    Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssVerifyOn_fork_extract,
    Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssVerifyDec_fork_extract,
    Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssReconstruct_of_forks
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle Schoenmakers (t + 1)-out-of-n \
    Publicly Verifiable Secret Sharing (PVSS) over a prime-order ZMod q-module (G, g, h), reusing \
    Cslib.Crypto.Protocols.SecretSharing.PVSS and Shamir.Feldman directly. Covers salted parallel \
    Chaum-Pedersen dealing proofs, per-party decryption proofs, Lagrange reconstruction \
    (saltedPvssReconstruct_deal), and algebraic special-soundness polynomial and share extraction \
    from accepting forks (saltedPvssVerifyOn_fork_extract, saltedPvssVerifyDec_fork_extract, \
    saltedPvssReconstruct_of_forks)."

register_result "airom-salted-pvss-games" where
  title := "Salted PVSS security games and experiment query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPVSS.isQueryBounded_saltedPvssDealSoundExp,
    Cslib.Crypto.AIROM.SaltedPVSS.isQueryBounded_saltedPvssDecSoundExp,
    Cslib.Crypto.AIROM.SaltedPVSS.isQueryBounded_saltedPvssInd1RealExp,
    Cslib.Crypto.AIROM.SaltedPVSS.isQueryBounded_saltedPvssInd1RandExp
  ]
  review := .recorded
  scope := "Defines the BF-ROM / AI-ROM malicious-dealer soundness, malicious-decryptor soundness, \
    IND1-secrecy, and trapdoor-free DDH target games for salted Schoenmakers PVSS and proves that \
    each experiment makes at most T + 1 oracle queries whenever the online adversary makes at most \
    T queries."

register_result "airom-salted-pvss-soundness" where
  title := "Unconditional BF-ROM and AI-ROM soundness bounds for salted PVSS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPVSS.bfrom_saltedPvssDealSound_le,
    Cslib.Crypto.AIROM.SaltedPVSS.bfrom_saltedPvssDecSound_le,
    Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssDealSound_le,
    Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssDealSound_le_two,
    Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssDealSound_zero_le,
    Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssDecSound_le,
    Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssDecSound_le_two,
    Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssDecSound_zero_le,
    Cslib.Crypto.AIROM.SaltedPVSS.negligible_airom_saltedPvssDealSound,
    Cslib.Crypto.AIROM.SaltedPVSS.negligible_airom_saltedPvssDecSound
  ]
  review := .recorded
  scope := "Unconditional information-theoretic soundness bounds against malicious dealers (for \
    setup.g != 0 and any authorized set s) and malicious decryptors (for pk != 0 and target \
    encrypted share beta * pk). Proves P / |Salt| + (T + 1) / q in (P, T)-BF-ROM at all \
    boundaries (P = 0, T = 0, |Salt| = 1), lifts via airom_to_bfrom_search_of_le to concrete \
    (S, T)-AI-ROM bounds and junk-free S = 0 pure-ROM corollaries (T + 1) / q, and gives sharp \
    Filter.Eventually Negligible soundness theorems requiring only PolynomiallyBounded T, \
    Negligible (S n / |Salt n|), and Negligible (1 / q n)."

register_result "airom-salted-pvss-ind1-bfrom" where
  title := "BF-ROM IND1-secrecy reduction for salted PVSS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPVSS.bfrom_saltedPvssInd1_le
  ]
  review := .recorded
  scope := "Concrete P-BF-ROM IND1-secrecy reduction step (not a standalone computational \
    DDH security theorem; see #25914 for the open computational-efficiency gap). For any static \
    corrupt coalition I subseteq J with J.card = shamir.threshold (= t < t + 1) and any generator \
    g : G (including g = 0), proves advantage <= 2 * P / (|Salt| * q ^ |Party|) + \
    Adv(saltedPvssDDHRealGame, saltedPvssDDHRandGame) for an arbitrary online distinguisher B \
    (no query bound T) via single-point oracle programming and exact zero-loss Shamir/Feldman \
    DDH embedding."

register_result "airom-salted-pvss-ind1" where
  title := "AI-ROM and asymptotic IND1-secrecy reductions for salted PVSS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssInd1_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssInd1_zero_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedPVSS.negligible_airom_saltedPvssInd1_of_ddh_le
  ]
  review := .recorded
  scope := "Intermediate IND1-secrecy reduction steps (not standalone computational DDH security \
    theorems; see #25914 for the open computational-efficiency gap). Lifts bfrom_saltedPvssInd1_le \
    to (S, T)-AI-ROM (including junk-free S = 0 pure-ROM zero-loss corollary) and gives a sharp \
    Filter.Eventually Negligible lift via PolyLift.negligible_of_airom_poly along the \
    polynomial-factor budget family P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1) under \
    PolynomiallyBounded T, Negligible (S n / (|Salt n| * (q n) ^ |Party n|)), and \
    forall d, Negligible (eps_ddh d) (all valid for any g : G, including g = 0). Each AI-ROM \
    theorem assumes hDdh / hDdhBound directly on the proof-built DDH target games against a \
    computationally unbounded AIROMAdversary without an adversary efficiency class or reduction \
    efficiency certificate; for T >= 1, non-trivial hDdh / hDdhBound requires P < q."

register_result "airom-salted-pvss-separation" where
  title := "Unsalted-vs-salted soundness separation and Dlog IND1 witnesses for salted PVSS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPVSS.succProbability_unsaltedDealSoundAdversary_ge,
    Cslib.Crypto.AIROM.SaltedPVSS.succProbability_unsaltedDecSoundAdversary_ge,
    Cslib.Crypto.AIROM.SaltedPVSS.salted_vs_unsalted_pvss_deal_soundness_separation,
    Cslib.Crypto.AIROM.SaltedPVSS.salted_vs_unsalted_pvss_dec_soundness_separation,
    Cslib.Crypto.AIROM.SaltedPVSS.advantage_pvssInd1_dlog_eq,
    Cslib.Crypto.AIROM.SaltedPVSS.advantage_pvssDDH_dlog_eq
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedPVSS.isQueryBounded_unsaltedDealSoundAdversary,
    Cslib.Crypto.AIROM.SaltedPVSS.isQueryBounded_unsaltedDecSoundAdversary,
    Cslib.Crypto.AIROM.SaltedPVSS.isQueryBounded_pvssInd1DlogAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query unsalted (Salt = Unit) preprocessing forgers (unsaltedDealSoundAdversary \
    and unsaltedDecSoundAdversary) break dealer and decryptor soundness with probability at least \
    1 - (1 - 1 / q) ^ q whenever q <= 2 ^ S, yielding concrete 2-out-of-3 ZMod 17 separation \
    witnesses (> 1 / 2 unsalted vs < 1 / 4 salted at Salt = BitString 12, S = 5, T = 0). Also \
    provides zero-query discrete-log distinguishers witnessing exact advantage 1 - 1 / q on \
    saltedPvssInd1{Real,Rand}Game and saltedPvssDDH{Real,Rand}Game."
