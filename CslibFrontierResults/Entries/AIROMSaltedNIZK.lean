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
    Cslib.Crypto.AIROM.SaltedNIZK.forgeWin_eq_bad
  ]
  review := .recorded
  scope := "Abstract Sigma protocol with explicit prover randomness compiled with the salted \
    Fiat-Shamir challenge c = H(a, (x, com)) for H : Salt x (Stmt x Com) -> Chal. Proves exact \
    completeness for every oracle, salt, and prover randomness from perfect Sigma completeness \
    (fsVerify_fsProve), the one-query overhead of the adaptive soundness experiment, and that \
    under a unique bad challenge every accepting false-statement outcome hits bad x com."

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
    (T + 1) / |Chal| (rom_nizkSound_le). Zero knowledge is not covered."

register_result "airom-salted-nizk-asymptotic" where
  title := "Salted Fiat-Shamir NIZK: asymptotic AI-ROM adaptive soundness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedNIZK.negligible_airom_nizkSound
  ]
  review := .recorded
  scope := "Negligible adaptive soundness error of the salted Fiat-Shamir NIZK for every \
    (S n, T n)-AI-ROM prover family, assuming exactly: unique bad challenges at every security \
    parameter, T polynomially bounded, Negligible (S n / |Salt n|), and eventually \
    2^n <= |Salt n| and 2^n <= |Chal n|. Obtained from the concrete AI-ROM bound with \
    P = (S + (n + 1)) * (T + 1) and slack = n + 1."

register_result "airom-salted-nizk-example" where
  title := "Salted Fiat-Shamir NIZK: closed T = 1 non-vacuity example"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedNIZK.toySigma_rom_sound_lt
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedNIZK.toySigma_isComplete,
    Cslib.Crypto.AIROM.SaltedNIZK.toySigma_uniqueBadChallenge
  ]
  review := .recorded
  scope := "Toy Sigma protocol on Stmt = Bool with language {x | x = true} and challenge space \
    BitString 8, accepting iff the statement is true or the challenge is all-zero. It is \
    perfectly complete with unique bad challenge 0, and every zero-advice 1-query adaptive \
    prover against its salted Fiat-Shamir compilation (any finite nonempty Salt) has soundness \
    error at most 2 / 256 < 1 / 4."
