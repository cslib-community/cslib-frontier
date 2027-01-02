/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE

/-!
# Collected results: Salted random-oracle hybrid KEM-DEM PKE in AI-ROM and BF-ROM
-/

register_result "airom-salted-hybrid-pke-defs" where
  title := "Salted random-oracle hybrid KEM-DEM PKE construction and correctness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.saltedHybridPKE_dec_enc
  ]
  corollaries := [
    Cslib.Crypto.AIROM.TrapdoorBijection.fwd_inv,
    Cslib.Crypto.AIROM.isQueryBounded_saltedHybridPKERealExp,
    Cslib.Crypto.AIROM.isQueryBounded_saltedHybridPKERandExp,
    Cslib.Crypto.AIROM.isQueryBounded_saltedHybridPKELRExp
  ]
  review := .recorded
  scope := "Library-original construction of domain-separated, salted random-oracle hybrid \
    KEM-DEM public-key encryption built from an abstract trapdoor bijection fwd pk : X -> X and a \
    salted random oracle H : Salt x PK x (X + X x BitString n) -> BitString n deriving both the \
    message mask H(a, pk, inl x) and the body-bound authentication tag H(a, pk, inr (x, c1)), with \
    exact decryption correctness (saltedHybridPKE_dec_enc) and forward-only security game \
    definitions (neither SK nor inv appears in any security game)."

register_result "airom-salted-hybrid-pke-security" where
  title := "Concrete BF-ROM reductions and AI-ROM presampling steps for salted hybrid KEM-DEM PKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedHybridPKERealRand_le,
    Cslib.Crypto.AIROM.bfrom_saltedHybridPKERealRand_uniformPK_le,
    Cslib.Crypto.AIROM.bfrom_saltedHybridPKELR_le,
    Cslib.Crypto.AIROM.airom_saltedHybridPKERealRand_le_of_hybridInv_le,
    Cslib.Crypto.AIROM.airom_saltedHybridPKERealRand_uniformPK_le_of_hybridInv_le,
    Cslib.Crypto.AIROM.airom_saltedHybridPKELR_le_of_hybridInv_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM reductions for IND$-CPA (arbitrary and uniform pkGen) and \
    left-vs-right IND-CPA of salted random-oracle hybrid KEM-DEM PKE to saltedOWFInvExperiment \
    against the explicit 2 * T-query reduction hybridInvRed (isQueryBounded_hybridInvRed, \
    independent of P, O, advice, message selector, and trapdoor sk, with no computational \
    efficiency certificate), plus intermediate rule-2 (S, T)-AI-ROM presampling steps \
    (airom_*_of_hybridInv_le, not standalone security theorems). Because AIROMAdversary is \
    computationally unbounded, each AI-ROM theorem assumes a bound directly on the proof-built \
    reduction hybridInvRed T (A.online sigma) without an adversary efficiency class or inverter \
    efficiency witness; computational one-wayness security remains open. Moreover, \
    saltedHybridPKERandExp retains honest fwd pk x in ct.kem, so full ciphertext pseudorandomness \
    requires bijective fwd pk."

register_result "airom-salted-hybrid-pke-asymptotic" where
  title := "Asymptotic AI-ROM presampling reduction steps for salted hybrid KEM-DEM PKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.negligible_airom_saltedHybridPKERealRand_of_hybridInv_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedHybridPKELR_of_hybridInv_le
  ]
  review := .recorded
  scope := "Intermediate rule-2 asymptotic Negligible reduction steps (not standalone \
    computational IND$-CPA or IND-CPA security theorems) using polynomial-factor presampling \
    budgets Q_d(n) = if S n = 0 then 0 else (n + 1)^(d + 1) * (S n + n + 1) * (2 * T n + 2) via \
    negligible_iff_eventually_le_inv_pow and salt hypothesis Negligible (S n / |Salt n|). \
    AIROMAdversary is computationally unbounded, both theorems assume a Negligible bound directly \
    on the proof-built reduction hybridInvRed (T n) ((A n).online (sigma n)) without an \
    adversary efficiency class or inverter efficiency witness, and computational one-wayness \
    security remains open. Includes a closed T = 1, S = 1 non-vacuity witness."

register_result "airom-salted-hybrid-pke-separation" where
  title := "Salted vs. unsalted AI-ROM separation for hybrid KEM-DEM PKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.advantage_unsaltedHybridPKETableAdversary_realRand_eq,
    Cslib.Crypto.AIROM.advantage_unsaltedHybridPKETableAdversary_lr_eq,
    Cslib.Crypto.AIROM.salted_vs_unsalted_hybridPKE_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedHybridPKETableAdversary
  ]
  review := .recorded
  scope := "Unsalted (Salt = Unit, PK = Unit) vs salted (Salt = BitString 20) separation witness \
    valid for every bijection fwd on X = BitString 2 with mLen = 1, S = 4, and T = 0 (exact \
    advantage 1/2 in IND$-CPA and 1 in LR IND-CPA without salt vs < 1/8 with salt)."
