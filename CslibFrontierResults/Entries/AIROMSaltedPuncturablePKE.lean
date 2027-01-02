/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Security
import CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Asymptotic
import CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Separation

/-!
# Collected results: Salted random-oracle tag-puncturable PKE in AI-ROM and BF-ROM
-/

register_result "airom-salted-puncturable-pke-defs" where
  title := "Salted tag-puncturable PKE correctness, rejection soundness, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.saltedPunPKEDecrypt_encrypt_of_not_mem,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.saltedPunPKEDecrypt_of_mem
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.punc_comm,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.punc_idem,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.puncList_apply,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.puncList_append,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.puncList_congr_mem,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.saltedPunPKEEncrypt_eq_ecies,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.isQueryBounded_saltedPunPKERealExp,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.isQueryBounded_saltedPunPKERandExp,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.isQueryBounded_saltedPunPKELRExp,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.isQueryBounded_wrapPunToECIES,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.isQueryBounded_saltedPunPKEExtractCDHExperiment
  ]
  review := .recorded
  scope := "Exact tag-puncturable hashed-ElGamal public-key encryption over a cyclic \
    ZMod q-module (G, g), finite tag space Tag, and tag-domain-separated salted random oracle \
    H : Salt x Tag x G x G x G -> BitString mLen. Proves exact unpunctured decryption \
    correctness (tag not in tags -> some m), exact punctured-tag rejection soundness \
    (ct.tag in tags -> none), algebraic puncturing lemmas, and query bounds for adaptive \
    forward-secret PUN-IND$-CPA and left-vs-right PUN-IND-CPA experiments where stage 2 receives \
    the full punctured secret key puncList (some . x) (tag* :: extra)."

register_result "airom-salted-puncturable-pke-security" where
  title := "BF-ROM and AI-ROM forward-secret PUN-IND-CPA bounds for salted tag-puncturable PKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.bfrom_saltedPunPKERealRand_le,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.bfrom_saltedPunPKELR_le,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.airom_saltedPunPKERealRand_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.airom_saltedPunPKELR_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.airom_saltedPunPKERealRand_zero_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.airom_saltedPunPKELR_zero_of_cdh_le
  ]
  review := .recorded
  scope := "Adaptive tag-guessing reduction from salted tag-puncturable PKE directly \
    to SaltedECIES.bfrom_saltedECIESRealRand_le and bfrom_saltedECIESLR_le over Salt x Tag \
    (exact 1 / |Tag| advantage identity cancels |Tag| in the bit-fixing term \
    P / (|Salt| * q ^ 2) and incurs a |Tag| factor on the CDH extraction term). Proves concrete \
    (P, T)-BF-ROM bounds, intermediate (S, T)-AI-ROM \
    reduction steps, and junk-free S = 0 pure-ROM corollaries. Scope disclosure (cf. #25914): \
    AI-ROM and pure-ROM theorems are intermediate reduction steps (not standalone computational \
    security theorems) whose hcdh hypothesis directly bounds the proof-built query-extraction \
    game saltedPunPKEExtractCDHExperiment for computationally unbounded AIROMAdversary without an \
    adversary efficiency class or reduction efficiency certificate; for T >= 1, cryptographic \
    plausibility of hcdh against general BF-ROM adversaries requires P < q (more generally P << q, \
    since a worst-case P-bit-fixing oracle can encode up to P discrete logs), though P < q is not \
    a formal Lean precondition."

register_result "airom-salted-puncturable-pke-asymptotic" where
  title := "Asymptotic AI-ROM PUN-IND-CPA negligible lifts for salted tag-puncturable PKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.negligible_airom_saltedPunPKERealRand_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.negligible_airom_saltedPunPKELR_of_cdh_le
  ]
  review := .recorded
  scope := "Sharp Filter.Eventually Negligible lifts of the concrete (S, T)-AI-ROM reduction \
    steps at the single balanced budget punPKEBudget S T q n = \
    ((S n + (n + 1)) * (2 * T n + 1)) * Nat.sqrt (q n). Scope disclosure (cf. #25914): both \
    theorems are intermediate reduction steps (not standalone computational security theorems) \
    whose hCdhBound hypothesis directly bounds the proof-built query-extraction game \
    saltedPunPKEExtractCDHExperiment for computationally unbounded AIROMAdversary without an \
    adversary efficiency class or reduction efficiency certificate; for T n >= 1, cryptographic \
    plausibility of hCdhBound against general BF-ROM adversaries requires \
    punPKEBudget S T q n < q n (more generally << q n, since a worst-case P-bit-fixing oracle \
    can encode up to P discrete logs; not a formal Lean precondition, and \
    punPKEBudget S T q n < q n holds eventually for polynomially bounded S, T and \
    2 ^ n <= q n)."

register_result "airom-salted-puncturable-pke-separation" where
  title := "Unsalted preprocessing break and concrete salted separation for tag-puncturable PKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.advantage_unsaltedPunPKETableAdversary_realRand_eq,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.advantage_unsaltedPunPKETableAdversary_lr_eq,
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.salted_vs_unsalted_puncturable_pke_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedPuncturablePKE.isQueryBounded_unsaltedPunPKETableAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing break against unsalted (Salt = Unit) tag-puncturable \
    PKE using S >= |G| * |G| advice bits (independent of |Tag|, no Function.Injective \
    hypothesis), achieving exact advantage 1 / 2 (PUN-IND$-CPA) and 1 (PUN-IND-CPA). Yields \
    salted_vs_unsalted_puncturable_pke_separation at q = 3, G = ZMod 3, g = 1, Tag = Bool, \
    mLen = 1, S = 9, T = 0, and Salt = BitString 20 (< 1 / 4 in both games). Closed T = 1 \
    concrete (BF-ROM, AI-ROM, S = 0 pure-ROM) and prime-order asymptotic Negligible non-vacuity \
    witnesses cover every public security game."
