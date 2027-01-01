/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK

/-!
# Collected results: Salted random-oracle Fiat-Shamir NIZK
-/

register_result "airom-salted-nizk-completeness" where
  title := "Salted Fiat-Shamir NIZK from an abstract Sigma protocol: exact completeness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedNIZK.fsVerify_fsProve
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedNIZK.isQueryBounded_nizkSoundExp,
    Cslib.Crypto.AIROM.SaltedNIZK.forgeWin_eq_bad,
    Cslib.Crypto.AIROM.SaltedNIZK.isQueryBounded_nizkZkRealExp,
    Cslib.Crypto.AIROM.SaltedNIZK.isQueryBounded_nizkZkSimExp
  ]
  review := .recorded
  scope := "Abstract Sigma protocol with explicit prover randomness compiled with the salted \
    Fiat-Shamir challenge c = H(a, (x, com)) for H : Salt x (Stmt x Com) -> Chal. Proves exact \
    completeness for every oracle, salt, and prover randomness from perfect Sigma completeness \
    (fsVerify_fsProve), query bounds for the adaptive soundness and zero-knowledge experiments, \
    and that under a unique bad challenge every accepting false-statement outcome hits bad x com."

register_result "airom-salted-nizk-soundness" where
  title := "Salted Fiat-Shamir NIZK: adaptive soundness in the BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedNIZK.bfrom_nizkSound_le,
    Cslib.Crypto.AIROM.SaltedNIZK.airom_nizkSound_le,
    Cslib.Crypto.AIROM.SaltedNIZK.rom_nizkSound_le
  ]
  review := .recorded
  scope := "Adaptive soundness for false statements x notin L of the salted Fiat-Shamir NIZK, \
    assuming a unique bad challenge bad x com for every false x. BF-ROM bound \
    P / |Salt| + (T + 1) / |Chal| for all P, T (bfrom_nizkSound_le); AI-ROM bound \
    exp(log 2 * (S + slack) * (T + 1) / P) * (P / |Salt| + (T + 1) / |Chal|) + 2^(-slack) \
    assuming 1 <= P and 0 < slack (airom_nizkSound_le); junk-free S = 0 pure-ROM bound \
    (T + 1) / |Chal| (rom_nizkSound_le)."

register_result "airom-salted-nizk-zero-knowledge" where
  title := "Salted Fiat-Shamir NIZK: adaptive zero knowledge in the BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedNIZK.bfrom_nizkZk_le,
    Cslib.Crypto.AIROM.SaltedNIZK.airom_nizkZk_exp_le,
    Cslib.Crypto.AIROM.SaltedNIZK.airom_nizkZk_le,
    Cslib.Crypto.AIROM.SaltedNIZK.airom_nizkZk_le_sqrt,
    Cslib.Crypto.AIROM.SaltedNIZK.rom_nizkZk_le
  ]
  review := .recorded
  scope := "Adaptive q-prove-query, T-RO-query-per-round zero knowledge for any Sigma protocol \
    with SpecialHVZK and delta-unpredictable commitments. BF-ROM bound \
    P / |Salt| + (q * ((q + 1) * T) + q.choose 2) * delta for all P, q, T (bfrom_nizkZk_le); \
    AI-ROM exponential, linear (1 <= P, 0 < slack), and square-root bounds; junk-free S = 0 \
    pure-ROM bound (q * ((q + 1) * T) + q.choose 2) * delta (rom_nizkZk_le)."

register_result "airom-salted-nizk-asymptotic" where
  title := "Salted Fiat-Shamir NIZK: asymptotic AI-ROM soundness and zero knowledge"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedNIZK.negligible_airom_nizkSound,
    Cslib.Crypto.AIROM.SaltedNIZK.negligible_airom_nizkZk
  ]
  review := .recorded
  scope := "Negligible adaptive soundness and adaptive zero-knowledge errors in the AI-ROM under \
    sharp Filter.Eventually hypotheses (T, q polynomially bounded, Negligible (S n / |Salt n|), \
    eventually 2^n <= |Chal n| for soundness, Negligible delta for zero knowledge), splitting \
    S n = 0 via the pure-ROM bounds so no lower bound on |Salt n| is required."

register_result "airom-salted-nizk-separation" where
  title := "Salted Fiat-Shamir NIZK: concrete unsalted-vs-salted soundness and ZK separations"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedNIZK.salted_vs_unsalted_nizkSound_separation,
    Cslib.Crypto.AIROM.SaltedNIZK.salted_vs_unsalted_nizkZk_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedNIZK.succProbability_unsaltedNizkSound_eq,
    Cslib.Crypto.AIROM.SaltedNIZK.three_fifths_le_unsaltedNizkSound,
    Cslib.Crypto.AIROM.SaltedNIZK.advantage_unsaltedNizkZk_eq
  ]
  review := .recorded
  scope := "Concrete XOR-mask Sigma protocol xorSigma k showing that without salting \
    (Salt = Unit), zero-RO-query preprocessing adversaries break soundness with probability \
    >= 3/5 (at S = 6) and distinguish real vs simulated proofs with exact advantage 31/32 (at \
    k = 5, S = 160, q = 1), whereas salting keeps every (S, 1)-AI-ROM adversary strictly \
    below 1/4."

register_result "airom-salted-nizk-example" where
  title := "Salted Fiat-Shamir NIZK: closed concrete and asymptotic non-vacuity examples"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedNIZK.toySigma_rom_sound_lt,
    Cslib.Crypto.AIROM.SaltedNIZK.xorSigma_rom_zk_lt,
    Cslib.Crypto.AIROM.SaltedNIZK.xorSigma_rom_zk_exact_q1_t0,
    Cslib.Crypto.AIROM.SaltedNIZK.xorSigma_bfrom_zk_zero,
    Cslib.Crypto.AIROM.SaltedNIZK.xorSigma_airom_asymptotic_sound,
    Cslib.Crypto.AIROM.SaltedNIZK.xorSigma_airom_asymptotic_zk
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedNIZK.toySigma_isComplete,
    Cslib.Crypto.AIROM.SaltedNIZK.toySigma_uniqueBadChallenge,
    Cslib.Crypto.AIROM.SaltedNIZK.xorSigma_isComplete,
    Cslib.Crypto.AIROM.SaltedNIZK.xorSigma_uniqueBadChallenge,
    Cslib.Crypto.AIROM.SaltedNIZK.xorSigma_specialHVZK,
    Cslib.Crypto.AIROM.SaltedNIZK.xorSigma_unpredictableCommitments
  ]
  review := .recorded
  scope := "Closed non-vacuity witnesses instantiating toySigma (T = 1 soundness < 1/4) and \
    xorSigma (T = 1, q = 1 ZK < 1/4; sharp q = 1, T = 0 exact 0; boundary P = 0, q = 0, T = 0 \
    exact 0; and closed asymptotic AI-ROM soundness and ZK for Salt n = BitString n, S n = n)."
