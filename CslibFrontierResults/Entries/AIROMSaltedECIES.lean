/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Security
import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Asymptotic
import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Separation

/-!
# Collected results: Salted random-oracle hashed-ElGamal / ECIES in AI-ROM and BF-ROM
-/

register_result "airom-salted-ecies-defs" where
  title := "Salted hashed-ElGamal / ECIES correctness and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedECIES.saltedECIESDecrypt_encrypt
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_saltedECIESRealExp,
    Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_saltedECIESRandExp,
    Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_saltedECIESLRExp,
    Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_saltedCDHExperiment
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle hashed-ElGamal / ECIES \
    encryption Enc(a, pk, r, m) = (r smul g, m + H(a, pk, r smul g, r smul pk)) over a \
    ZMod q-module (G, g), exact decryption correctness, single-challenge IND$-CPA and \
    left-vs-right IND-CPA experiments and AI-ROM games, the salted CDH experiment \
    saltedCDHExperiment, and per-experiment query bounds."

register_result "airom-salted-ecies-security" where
  title := "Concrete BF-ROM and AI-ROM IND-CPA bounds for salted hashed-ElGamal / ECIES"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedECIES.bfrom_saltedECIESRealRand_le,
    Cslib.Crypto.AIROM.SaltedECIES.bfrom_saltedECIESLR_le,
    Cslib.Crypto.AIROM.SaltedECIES.airom_saltedECIESRealRand_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedECIES.airom_saltedECIESRealRand_le,
    Cslib.Crypto.AIROM.SaltedECIES.airom_saltedECIESLR_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_eciesToCDH
  ]
  review := .recorded
  scope := "Black-box 2 * T-query CDH reduction eciesToCDH, concrete (P, T)-BF-ROM bounds \
    P / (|Salt| * q ^ 2) + 2 * T * \
    Pr[evalAgainstOracle O.toPMF (saltedECIESExtractCDHExperiment q g T B)] \
    (running saltedCDHExperiment q g on eciesToCDH T B) \
    (IND$-CPA) and 2 * that bound (left-vs-right IND-CPA), and concrete (S, T)-AI-ROM lifts \
    with caller-chosen P >= 1 and 0 < slack, built on CslibFrontier.Crypto.Models.AIROM.Core."

register_result "airom-salted-ecies-asymptotic" where
  title := "Asymptotic AI-ROM IND-CPA security for salted hashed-ElGamal / ECIES"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedECIES.negligible_airom_saltedECIESRealRand,
    Cslib.Crypto.AIROM.SaltedECIES.negligible_airom_saltedECIESLR
  ]
  review := .recorded
  scope := "Asymptotic Negligible lifts for single-challenge IND$-CPA and left-vs-right IND-CPA \
    in the AI-ROM using the polynomial-factor bit-fixing budget family \
    P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1) via \
    negligible_iff_eventually_le_inv_pow, so the BF-ROM CDH assumption only quantifies over \
    polynomially bounded (P, Q)."

register_result "airom-salted-ecies-separation" where
  title := "Unsalted hashed-ElGamal preprocessing break and concrete salted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedECIES.advantage_unsaltedECIESTableAdversary_realRand_eq,
    Cslib.Crypto.AIROM.SaltedECIES.advantage_unsaltedECIESTableAdversary_lr_eq,
    Cslib.Crypto.AIROM.SaltedECIES.salted_vs_unsalted_ecies_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_unsaltedECIESTableAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing break against unsalted (Salt = Unit) hashed-ElGamal \
    using S >= |G| * |G| advice bits (no Function.Injective hypothesis), achieving exact \
    advantage 1 / 2 (IND$-CPA) and 1 (IND-CPA), yielding salted_vs_unsalted_ecies_separation at \
    q = 3, G = ZMod 3, g = 1, mLen = 1, S = 9, T = 0, and Salt = BitString 12 (< 1 / 4 in both \
    games)."
