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
  title := "Concrete BF-ROM and AI-ROM IND-CPA bounds for salted hybrid KEM-DEM PKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedHybridPKERealRand_le,
    Cslib.Crypto.AIROM.bfrom_saltedHybridPKERealRand_uniformPK_le,
    Cslib.Crypto.AIROM.bfrom_saltedHybridPKELR_le,
    Cslib.Crypto.AIROM.airom_saltedHybridPKERealRand_le,
    Cslib.Crypto.AIROM.airom_saltedHybridPKERealRand_uniformPK_le,
    Cslib.Crypto.AIROM.airom_saltedHybridPKELR_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM reductions for IND$-CPA (arbitrary and uniform pkGen) and \
    left-vs-right IND-CPA of salted random-oracle hybrid KEM-DEM PKE to the forward-only \
    one-wayness inversion experiment saltedOWFInvExperiment, each yielding a single uniform \
    2 * T-query inverter independent of O, advice, message selector, and trapdoor sk, lifted to \
    concrete (S, T)-AI-ROM bounds via Coretti-Dodis-Guo-Steinberger bit-fixing presampling."

register_result "airom-salted-hybrid-pke-asymptotic" where
  title := "Asymptotic AI-ROM IND-CPA security of salted hybrid KEM-DEM PKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.negligible_airom_saltedHybridPKERealRand,
    Cslib.Crypto.AIROM.negligible_airom_saltedHybridPKELR
  ]
  review := .recorded
  scope := "Asymptotic Negligible IND$-CPA and left-vs-right IND-CPA security lifts using \
    polynomial-factor presampling budgets P_d(n) = (n + 1)^(d + 1) * (S n + n + 1) * (2 * T n + 2) \
    via negligible_iff_eventually_le_inv_pow."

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
