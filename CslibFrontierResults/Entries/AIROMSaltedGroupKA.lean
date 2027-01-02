/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA

/-!
# Collected results: Salted random-oracle Burmester-Desmedt group key agreement in AI-ROM and BF-ROM
-/

register_result "airom-salted-group-ka-scheme" where
  title := "Salted Burmester-Desmedt multi-party group key agreement correctness and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedGroupKA.bdDeriveShared_transcript,
    Cslib.Crypto.AIROM.SaltedGroupKA.bdDeriveKey_transcript,
    Cslib.Crypto.AIROM.SaltedGroupKA.bdDeriveKey_eq_all,
    Cslib.Crypto.AIROM.SaltedGroupKA.sum_bdRound2_eq_zero,
    Cslib.Crypto.AIROM.SaltedGroupKA.bdTranscript_eq_of_round1_eq,
    Cslib.Crypto.AIROM.SaltedGroupKA.bdSharedSecret_eq_of_round1_eq
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedGroupKA.isQueryBounded_saltedGroupKARealExperiment,
    Cslib.Crypto.AIROM.SaltedGroupKA.isQueryBounded_saltedGroupKARandExperiment,
    Cslib.Crypto.AIROM.SaltedGroupKA.isQueryBounded_saltedGroupKALRExperiment,
    Cslib.Crypto.AIROM.SaltedGroupKA.isQueryBounded_saltedBDCDHExperiment,
    Cslib.Crypto.AIROM.SaltedGroupKA.isQueryBounded_saltedGroupKAHitExperiment,
    Cslib.Crypto.AIROM.SaltedGroupKA.isQueryBounded_saltedGroupKAExtractCDHExperiment,
    Cslib.Crypto.AIROM.SaltedGroupKA.isQueryBounded_saltedGroupKALRExtractCDHExperiment
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle m-party Burmester-Desmedt \
    cyclic-ring Diffie-Hellman unauthenticated group key agreement over an additive F-module \
    (G, g) indexed by ZMod m ([NeZero m]) with salted key derivation \
    K = H(a, (transcript, sharedKey)). Proves exact multi-party raw secret agreement \
    (bdDeriveShared_transcript) and identical session-key derivation across all m participants \
    (bdDeriveKey_transcript, bdDeriveKey_eq_all), round-2 cyclic telescoping consistency \
    (sum_bdRound2_eq_zero), generator-injectivity-free round-1 determination of transcripts and \
    shared secrets, adaptive multi-session real-vs-random and left-vs-right session-key \
    indistinguishability experiments/games (with up to q adaptive passive honest execute queries \
    on sid != testSid before and after test), standalone trapdoor-free BD-CDH and blind \
    hitting/extraction experiments, and exact experiment query bounds."

register_result "airom-salted-group-ka-bfrom" where
  title := "BF-ROM bounds and conditional BD-CDH reduction steps for salted group key agreement"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedGroupKA.bfrom_saltedGroupKARealRand_zero_le,
    Cslib.Crypto.AIROM.SaltedGroupKA.bfrom_saltedGroupKALR_zero_le,
    Cslib.Crypto.AIROM.SaltedGroupKA.bfrom_saltedGroupKARealRand_le_of_hit_le,
    Cslib.Crypto.AIROM.SaltedGroupKA.bfrom_saltedGroupKARealRand_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedGroupKA.bfrom_saltedGroupKALR_le_of_cdh_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM session-key indistinguishability bounds for adaptive \
    multi-session salted Burmester-Desmedt group key agreement. Proves unconditional T = 0 bounds \
    <= P / |Salt| for both real-vs-random and left-vs-right (charging fixed salts once, valid for \
    all q and without injectivity on k |-> k * g), and conditional (P, T)-BF-ROM hitting and \
    trapdoor-free BD-CDH extraction reduction steps P / |Salt| + epsHit, P / |Salt| + ((q + 2) * \
    T) * epsCdh, and P / |Salt| + 2 * ((q + 2) * T) * epsCdh. Scope note (tracking issue #25914): \
    conditional *_of_hit_le and *_of_cdh_le theorems are intermediate reduction steps assuming \
    per-adversary bounds directly on saltedGroupKAHitExperiment / \
    saltedGroupKAExtractCDHExperiment / saltedGroupKALRExtractCDHExperiment for computationally \
    unbounded query-bounded adversaries without an adversary efficiency class or reduction \
    efficiency certificate; standalone computational BD-CDH security remains open."

register_result "airom-salted-group-ka-airom" where
  title := "AI-ROM and pure-ROM bounds for salted group key agreement"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedGroupKA.airom_saltedGroupKARealRand_zero_le,
    Cslib.Crypto.AIROM.SaltedGroupKA.airom_saltedGroupKALR_zero_le,
    Cslib.Crypto.AIROM.SaltedGroupKA.airom_saltedGroupKARealRand_le_of_hit_le,
    Cslib.Crypto.AIROM.SaltedGroupKA.airom_saltedGroupKARealRand_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedGroupKA.airom_saltedGroupKALR_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedGroupKA.airom_saltedGroupKARealRand_pure_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedGroupKA.airom_saltedGroupKALR_pure_le_of_cdh_le
  ]
  review := .recorded
  scope := "Lifts the BF-ROM bounds through airom_to_bfrom_distinguish_of_le (1 <= P, 0 < slack) \
    to unconditional T = 0 AI-ROM bounds, conditional (S, T)-AI-ROM reduction steps, and \
    junk-free S = 0 pure-ROM corollaries (no P or slack). Scope note (tracking issue #25914): \
    conditional *_of_hit_le and *_of_cdh_le theorems are intermediate reduction steps for \
    computationally unbounded query-bounded adversaries without an efficiency class or reduction \
    efficiency certificate; standalone computational BD-CDH security remains open."

register_result "airom-salted-group-ka-asymptotics" where
  title := "Asymptotic Negligible AI-ROM lifts for salted group key agreement"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedGroupKA.negligible_airom_saltedGroupKARealRand_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedGroupKA.negligible_airom_saltedGroupKALR_of_cdh_le
  ]
  review := .recorded
  scope := "Sharp Filter.Eventually Negligible AI-ROM lifts via negligible_of_airom_poly \
    requiring only PolynomiallyBounded q, PolynomiallyBounded T, Negligible (S n / |Salt n|) \
    (no redundant 2 ^ n <= |Salt n| hypothesis), and negligible per-budget BD-CDH extraction \
    bounds. Includes closed T = 1 concrete (3-party ZMod 257 in BF-ROM, AI-ROM, and pure-ROM) \
    and asymptotic (3-party prime-order ZMod (p n)) non-vacuity witnesses. Scope note (tracking \
    issue #25914): conditional *_of_cdh_le theorems are intermediate reduction steps for \
    computationally unbounded query-bounded adversaries without an efficiency class or reduction \
    efficiency certificate; standalone computational BD-CDH security remains open."

register_result "airom-salted-group-ka-separation" where
  title := "Unsalted preprocessing break and concrete salted separation for group key agreement"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedGroupKA.advantage_unsaltedGroupKATableAdversary_realRand_eq,
    Cslib.Crypto.AIROM.SaltedGroupKA.advantage_unsaltedGroupKALRTableAdversary_lr_eq,
    Cslib.Crypto.AIROM.SaltedGroupKA.salted_vs_unsalted_group_ka_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedGroupKA.isQueryBounded_unsaltedGroupKATableAdversary,
    Cslib.Crypto.AIROM.SaltedGroupKA.isQueryBounded_unsaltedGroupKALRTableAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing table distinguishers (unsaltedGroupKATableAdversary and \
    unsaltedGroupKALRTableAdversary) storing the round-1-indexed one-bit table in S >= |G| ^ m \
    advice bits break unsalted (Salt = Unit) Burmester-Desmedt group key agreement with exact \
    advantage 1 / 2 in both real-vs-random and left-vs-right (for all q, with no injectivity \
    assumption on k |-> k * g). Yields the concrete 3-party ZMod 3 separation witness \
    salted_vs_unsalted_group_ka_separation (= 1 / 2 unsalted vs < 1 / 4 for Salt = BitString 15 \
    at S = 27, q = 1, T = 0 in both games), plus non-degenerate 3-party ZMod 3 negative witnesses \
    for every public experiment and game."
