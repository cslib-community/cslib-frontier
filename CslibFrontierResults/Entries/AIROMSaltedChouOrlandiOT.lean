/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT

/-!
# Collected results: Salted random-oracle Chou-Orlandi 1-out-of-2 OT in AI-ROM and BF-ROM
-/

register_result "airom-salted-chou-orlandi-ot-correctness" where
  title := "Salted Chou-Orlandi 1-out-of-2 OT algebraic identities and exact correctness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.saltedCoOtDecrypt_encrypt,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.saltedCoOt_dhElem_sub
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.saltedCoOtKey0Input_ne_key1Input,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.sqZeroCount_eq_one_of_prime
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle Chou-Orlandi / Simplest-OT \
    1-out-of-2 Oblivious Transfer over a ZMod q-module G with base g : G and salt s : Salt. \
    Establishes exact decryption correctness for both choice bits (saltedCoOtDecrypt_encrypt), \
    the key-difference identity a * B - a * (B - a * g) = (a * a) * g independently of B, \
    branch-key distinctness iff (a * a) * g != 0, and sqZeroCount q g = 1 for prime q."

register_result "airom-salted-chou-orlandi-ot-receiver-privacy" where
  title := "Exact information-theoretic receiver privacy for salted Chou-Orlandi 1-out-of-2 OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.saltedCoOt_receiver_privacy,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.saltedCoOt_receiver_privacy_adv,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.saltedCoOt_receiver_privacy_airom
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.map_saltedCoOtReceiverMsg_eq_uniform
  ]
  review := .recorded
  scope := "Exact information-theoretic receiver privacy against unbounded malicious senders: \
    under surjective (respectively bijective) k |-> k * g, B = b * g + (if c then A else 0) is \
    identically distributed for c = false and c = true (and uniform in G) for every malicious \
    sender message A : G, yielding exact advantage 0 in both standalone and full (S, T)-AI-ROM \
    malicious-sender games."

register_result "airom-salted-chou-orlandi-ot-ideal-ot" where
  title := "Single-query Ideal-OT simulator factorization for salted Chou-Orlandi 1-out-of-2 OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.saltedCoOtIdealOTSim_otQueries_le_one,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.run_saltedCoOtIdealOTSim_eq_simLoop
  ]
  review := .recorded
  scope := "Factors saltedCoOtSimLoop through a message-independent ideal-world simulator \
    saltedCoOtIdealOTSim that makes at most 1 query to the external Ideal 1-out-of-2 OT oracle \
    on every execution path, proving the unchosen sender message is never accessed."

register_result "airom-salted-chou-orlandi-ot-bfrom-both-keys" where
  title := "BF-ROM and pure-ROM Square-DH reductions for salted Chou-Orlandi OT both-key recovery"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.bfrom_saltedCoOtBothKeys_le,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.rom_saltedCoOtBothKeys_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.isQueryBounded_coOtBothKeysToSqDH
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM and junk-free S = 0 pure-ROM reductions against corrupt \
    receivers for simultaneous both-key recovery of salted Chou-Orlandi OT via cylinderAcc \
    induction and the T-query Square-DH extractor coOtBothKeysToSqDH, yielding P / (|Salt| * q) + \
    1 / 2 ^ mLen + T ^ 2 * Pr[saltedCoOtBothKeysSqDHGame]. The S = 0 pure-ROM bound requires no \
    P, slack, or injectivity assumption on k |-> k * g."

register_result "airom-salted-chou-orlandi-ot-bfrom-real-sim" where
  title := "BF-ROM and pure-ROM real-vs-simulator reductions for salted Chou-Orlandi OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.bfrom_saltedCoOtRealSim_le,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.bfrom_saltedCoOtRealSim_le_of_prime,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.rom_saltedCoOtRealSim_le,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.rom_saltedCoOtRealSim_le_of_prime
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM and junk-free S = 0 pure-ROM real-vs-simulator sender-security \
    reductions coupling saltedCoOtRealLoop and the single-query Ideal-OT simulator \
    saltedCoOtSimLoop via single- and two-branch bit-fixing resampling (Oracle.Latch) and the \
    5-mode 2 * T-query Square-DH extractor coOtSimToSqDH, yielding P / (|Salt| * q) + \
    sqZeroCount q g / q + 5 * T ^ 2 * Pr[saltedCoOtSimSqDHGame] (with sqZeroCount q g = 1 for \
    prime q)."

register_result "airom-salted-chou-orlandi-ot-airom-bounds" where
  title := "AI-ROM presampling reduction steps and asymptotic lifts for salted Chou-Orlandi OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.airom_saltedCoOtBothKeys_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.airom_saltedCoOtBothKeys_le_two_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.airom_saltedCoOtBothKeys_le_sqrt_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.airom_saltedCoOtRealSim_le_exp_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.airom_saltedCoOtRealSim_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.airom_saltedCoOtRealSim_le_sqrt_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.negligible_airom_saltedCoOtBothKeys_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.negligible_rom_saltedCoOtBothKeys_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.negligible_airom_saltedCoOtRealSim_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.negligible_rom_saltedCoOtRealSim_of_cdh_le
  ]
  review := .recorded
  scope := "Intermediate reduction steps (not standalone computational CDH/Square-DH security \
    theorems) lifting the BF-ROM and pure-ROM sender-security reductions through bit-fixing \
    presampling (general 1 <= P and 0 < slack, factor-2 multiplicative regime, balanced \
    square-root regimes with hCdh scoped strictly to the balanced budget P_bal, and sharp \
    Filter.Eventually Negligible lifts via AIROM.PolyLift.negligible_of_airom_poly). Each theorem \
    assumes hCdh / hCdhBound directly on the proof-built Square-DH target game \
    (saltedCoOtBothKeysSqDHGame or saltedCoOtSimSqDHGame) applied to an unbounded AIROMAdversary \
    without an adversary efficiency class or reduction efficiency certificate; standalone \
    computational CDH/Square-DH security remains open (tracked in #25914), and for T >= 1 \
    hCdhBound requires P < q. The asymptotic lifts drop unnecessary exponential lower bounds \
    on |Salt n| * q n (both-key recovery) and use sharp Negligible parameter hypotheses on \
    1 / 2 ^ mLen n and 1 / q n. Closed T = 1 concrete (ZMod 257) and asymptotic prime-order \
    genuine 1-query non-vacuity witnesses appear in Separation.lean."

register_result "airom-salted-chou-orlandi-ot-unsalted-separation" where
  title := "Unconditional unsalted-vs-salted AI-ROM separations for Chou-Orlandi OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.succProbability_unsaltedCoOtBothKeysAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.advantage_unsaltedCoOtDistinguisher_eq_half,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.salted_vs_unsalted_coOt_bothKeys_separation,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.salted_vs_unsalted_coOt_realSim_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.isQueryBounded_unsaltedCoOtBothKeysAdversary,
    Cslib.Crypto.AIROM.SaltedChouOrlandiOT.isQueryBounded_unsaltedCoOtDistinguisher
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing attacks against unsalted (Salt = Unit) Chou-Orlandi OT \
    under injective k |-> k * g: unsaltedCoOtBothKeysAdversary recovers both sender keys with \
    exact probability 1 whenever |(ZMod q -> BitString mLen x BitString mLen)| <= 2 ^ S, and \
    unsaltedCoOtDistinguisher distinguishes real from the single-query Ideal-OT simulator with \
    exact advantage 1 / 2 using only q bits of advice (q <= S). Yields unconditional concrete \
    separations salted_vs_unsalted_coOt_bothKeys_separation (= 1 unsalted vs < 1 / 4 salted on \
    ZMod 3, mLen = 4, S = 24, T = 0, Salt = BitString 12) and \
    salted_vs_unsalted_coOt_realSim_separation (= 1 / 2 unsalted vs < 1 / 4 salted on ZMod 17, \
    1-bit messages, S = 17, T = 0, Salt = BitString 12)."
