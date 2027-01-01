/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedOT

/-!
# Collected results: Salted random-oracle 1-out-of-2 OT in AI-ROM and BF-ROM
-/

register_result "airom-salted-ot-defs" where
  title := "Salted random-oracle 1-out-of-2 OT: correctness and exact receiver privacy"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.saltedOTDecrypt_encrypt,
    Cslib.Crypto.AIROM.saltedOTSenderRespond_receiverMsg,
    Cslib.Crypto.AIROM.saltedOT_correct,
    Cslib.Crypto.AIROM.saltedOT_receiver_privacy,
    Cslib.Crypto.AIROM.saltedOT_receiver_privacy_adv
  ]
  corollaries := [
    Cslib.Crypto.AIROM.saltedOTEncryptPair_eq_saltedOTEncrypt,
    Cslib.Crypto.AIROM.saltedOTReceiverMsg_add,
    Cslib.Crypto.AIROM.isQueryBounded_saltedOTSenderExp
  ]
  review := .recorded
  scope := "Library-original formalization of a Bellare-Micali / Chou-Orlandi-style salted \
    hashed-RO 1-out-of-2 oblivious transfer scheme in \
    CslibFrontier.Crypto.Models.AIROM.SaltedOT.Defs over an abstract finite additive group G, \
    bijection pk : K equiv G, and salted random oracle H : Salt x K x Bool -> BitString mLen. \
    Proves decryption correctness (saltedOTDecrypt_encrypt), sender-check acceptance \
    (saltedOTSenderRespond_receiverMsg), end-to-end correctness (saltedOT_correct), and exact \
    information-theoretic receiver privacy for every challenge u : G (saltedOT_receiver_privacy, \
    saltedOT_receiver_privacy_adv), alongside the idealized hidden-preimage sender-hiding \
    experiment saltedOTSenderExp (with query bound 2 * T + 2) and multi-instance hybrid \
    experiment saltedOTMultiSenderHybridExp."

register_result "airom-salted-ot-sender-security" where
  title := "BF-ROM and AI-ROM sender-hiding bounds for salted random-oracle 1-out-of-2 OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedOTSender_le,
    Cslib.Crypto.AIROM.bfrom_saltedOTSender_le_linear,
    Cslib.Crypto.AIROM.airom_saltedOTSender_le,
    Cslib.Crypto.AIROM.airom_saltedOTSender_le_linear,
    Cslib.Crypto.AIROM.airom_saltedOTSender_le_sqrt,
    Cslib.Crypto.AIROM.negligible_airom_saltedOTSender
  ]
  review := .recorded
  scope := "Library-original sender-hiding proofs in \
    CslibFrontier.Crypto.Models.AIROM.SaltedOT.SenderSecurity for the idealized hidden-preimage \
    salted random-oracle 1-out-of-2 OT game (without extra DL/CDH hardness assumptions). Reusing \
    the slice-planting and key-hit engine from CslibFrontier.Crypto.Models.AIROM.SaltedSlice, \
    bfrom_saltedOTSender_le proves the concrete (P, T)-BF-ROM bound \
    P / (|Salt| * |K|) + 2 * (2 * T + min 1 T) / |K| valid for all P, T, mLen : Nat (evaluating \
    to 0 at P = 0, T = 0), with linear corollary bfrom_saltedOTSender_le_linear. Lifting via \
    airom_to_bfrom_distinguish_exp_of_le and airom_to_bfrom_distinguish_of_le gives \
    airom_saltedOTSender_le, airom_saltedOTSender_le_linear, the balanced square-root bound \
    airom_saltedOTSender_le_sqrt, and the asymptotic lift negligible_airom_saltedOTSender via \
    Filter.Eventually and Cslib.Crypto.Negligible.sqrt."

register_result "airom-salted-ot-multi" where
  title := "Multi-instance parallel BF-ROM sender-hiding bound for salted 1-out-of-2 OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedOTMultiSender_le
  ]
  review := .recorded
  scope := "Library-original q-instance parallel hybrid bound in \
    CslibFrontier.Crypto.Models.AIROM.SaltedOT.Multi. Reduces each slot flip of \
    saltedOTMultiSenderHybridExp to bfrom_saltedOTSender_le_linear and combines the q hops via \
    Game.advantage_hybrid_le."

register_result "airom-salted-ot-separation" where
  title := "Salted vs. unsalted AI-ROM separation for random-oracle 1-out-of-2 OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.advantage_unsaltedOTMajAdversary_eq,
    Cslib.Crypto.AIROM.salted_vs_unsalted_ot_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedOTMajAdversary
  ]
  review := .recorded
  scope := "Library-original separation in CslibFrontier.Crypto.Models.AIROM.SaltedOT. With \
    Salt = Unit, K = Fin 3, and S >= 1 advice bit storing the majority first bit of \
    H ((), s, true), the zero-RO-query adversary unsaltedOTMajAdversary achieves exact \
    sender-hiding advantage 1 / 2 for every message length mLen + 1 \
    (advantage_unsaltedOTMajAdversary_eq), yielding salted_vs_unsalted_ot_separation at K = Fin 3, \
    mLen = 1, S = 1, T = 0 (1 / 2 unsalted vs < 1 / 4 against Salt = BitString 10)."
