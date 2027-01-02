/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc

/-!
# Collected results: Salted verifiable encryption of discrete logarithms in AI-ROM and BF-ROM
-/

register_result "airom-salted-verifiable-enc-correctness" where
  title := "Correctness and Sigma-protocol special soundness for salted verifiable encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncDecrypt_encrypt,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncDecrypt_sound,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncVerify_encrypt,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncSigma_complete,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncSigma_specialSoundness,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncSigma_extract_eq_decrypt
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncDecryptSlot_encrypt,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncVerifyWith_commit_respond,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncVerifyWith_slot_extract,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.isQueryBounded_saltedVEncRealExp,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.isQueryBounded_vencToCDH,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.isQueryBounded_saltedVEncSoundExp,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.isQueryBounded_saltedVEncFalseStmtExp
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle verifiable encryption of \
    discrete logarithms over a ZMod q-module (G, g) with cut-and-choose parameter kappa and \
    associated-data labels Lbl: each slot i : Fin kappa additively shares witness w into w0 i and \
    w - w0 i, encrypts both shares under salted hashed-ElGamal masks \
    H (a, .enc pkT eph dh lbl i b), and attaches a salted Fiat-Shamir proof combining a Schnorr \
    commitment with a kappa-slot cut-and-choose opening. Honest ciphertexts decrypt to w in every \
    slot (saltedVEncDecryptSlot_encrypt), checked decryption returns some w whenever \
    kappa != 0 (saltedVEncDecrypt_encrypt), any output some w satisfies w * g = stmt \
    (saltedVEncDecrypt_sound), and honest encryptions always verify (saltedVEncVerify_encrypt). \
    The underlying SigmaProtocol \
    saltedVEncSigma is complete (saltedVEncSigma_complete), special sound for prime q \
    (saltedVEncSigma_specialSoundness), and bridges any two accepting transcripts with distinct \
    cut-and-choose challenges to checked trustee decryption for arbitrary q >= 1 \
    (saltedVEncSigma_extract_eq_decrypt). All secrecy, CDH-extraction, and soundness experiments \
    satisfy explicit oracle query bounds."

register_result "airom-salted-verifiable-enc-bfrom-secrecy" where
  title := "BF-ROM ciphertext secrecy reduction for salted verifiable encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.bfrom_saltedVEncRealSelRand_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.bfrom_saltedVEncRealRand_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.bfrom_saltedVEncLR_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM ciphertext secrecy bounds for salted verifiable encryption: \
    real-vs-random IND$-CPA advantage is at most P / (|Salt| * q ^ 2) + 2 * T * Pr[CDH] \
    (bfrom_saltedVEncRealRand_le) and left-vs-right IND-CPA advantage is at most \
    P / (|Salt| * q ^ 2) + 4 * T * Pr[CDH] (bfrom_saltedVEncLR_le), where CDH is the explicit \
    2 * T-query random-self-reducible extraction game saltedVEncExtractCDHGame built from \
    vencToCDH. All 2 * kappa branch ephemeral keys are coupled via uniform shifts to a single CDH \
    challenge rStar * g, giving zero kappa and |Lbl| loss in the fixed-coordinate term and \
    charging P / (|Salt| * q ^ 2) only once in left-vs-right IND-CPA. Secrecy covers the \
    ciphertext ct alone (excluding the publicly verifiable proof binding stmt = w * g, which \
    trivially distinguishes distinct witnesses)."

register_result "airom-salted-verifiable-enc-bfrom-soundness" where
  title := "Unconditional BF-ROM extractability and soundness for salted verifiable encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.bfrom_saltedVEncSound_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.bfrom_saltedVEncFalseStmt_le
  ]
  review := .recorded
  scope := "Unconditional concrete (P, T)-BF-ROM soundness bounds for salted verifiable encryption \
    against every P-bit-fixing oracle and every T-query adversary: the probability of outputting a \
    verifying (ct, proof) for which checked trustee decryption saltedVEncDecrypt returns none is \
    at most P / (|Salt| * q) + (T + 1) / 2 ^ kappa for arbitrary q >= 1 and kappa \
    (bfrom_saltedVEncSound_le), and for prime q the probability of verifying a false statement \
    (no discrete logarithm) is at most P / (|Salt| * q) + (T + 1) / (q * 2 ^ kappa) \
    (bfrom_saltedVEncFalseStmt_le). Both bounds hold without any computational assumption."

register_result "airom-salted-verifiable-enc-airom-bounds" where
  title := "AI-ROM and asymptotic secrecy and soundness bounds for salted verifiable encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.airom_saltedVEncRealRand_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.airom_saltedVEncLR_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.rom_saltedVEncRealRand_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.rom_saltedVEncLR_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.airom_saltedVEncSound_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.airom_saltedVEncSound_le_two,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.rom_saltedVEncSound_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.airom_saltedVEncFalseStmt_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.airom_saltedVEncFalseStmt_le_two,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.rom_saltedVEncFalseStmt_le,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.negligible_airom_saltedVEncRealRand_of_cdh,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.negligible_airom_saltedVEncLR_of_cdh,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.negligible_airom_saltedVEncSound,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.negligible_airom_saltedVEncFalseStmt
  ]
  review := .recorded
  scope := "Concrete (S, T)-AI-ROM, junk-free S = 0 pure-ROM, and asymptotic Negligible lifts for \
    salted verifiable encryption. Soundness and false-statement bounds \
    (airom_saltedVEncSound_le, airom_saltedVEncSound_le_two, rom_saltedVEncSound_le, \
    airom_saltedVEncFalseStmt_le, airom_saltedVEncFalseStmt_le_two, rom_saltedVEncFalseStmt_le, \
    negligible_airom_saltedVEncSound, negligible_airom_saltedVEncFalseStmt) are unconditional, \
    using the tight search presampling budgets P n = (S n + n + 1) * (T n + 2 * kappa n + 1) and \
    (S n + n + 1) * (T n + kappa n + 1) with only Negligible (S n / (|Salt n| * q n)). Secrecy \
    bounds (airom_saltedVEncRealRand_of_cdh_le, airom_saltedVEncLR_of_cdh_le, \
    rom_saltedVEncRealRand_of_cdh_le, rom_saltedVEncLR_of_cdh_le, \
    negligible_airom_saltedVEncRealRand_of_cdh, negligible_airom_saltedVEncLR_of_cdh) are \
    conditional reduction steps assuming an upper bound on saltedVEncExtractCDHGame against every \
    P-bit-fixing oracle and advice string without an adversary efficiency class (see #25914 for \
    the open standalone computational CDH AI-ROM efficiency gap); computational CDH hardness of \
    any concrete group is not formalized."

register_result "airom-salted-verifiable-enc-separation" where
  title := "Unsalted attacks and salted separations for verifiable encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.advantage_unsaltedVEncSec_realRand_eq,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.advantage_unsaltedVEncSec_lr_eq,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.salted_vs_unsalted_venc_secrecy_separation,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.succProb_unsaltedVEncSound_ge,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.salted_vs_unsalted_venc_soundness_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.isQueryBounded_unsaltedVEncSecAdversary,
    Cslib.Crypto.AIROM.SaltedVerifiableEnc.isQueryBounded_unsaltedVEncSoundAdversary
  ]
  review := .recorded
  scope := "Two concrete zero-query salted-vs-unsalted separations. For secrecy (q = 2, \
    G = ZMod 2, g = 1, kappa = 1, Lbl = Unit, S = 8, T = 0), unsaltedVEncSecAdversary achieves \
    exact advantage 1 / 2 in IND$-CPA and 1 in IND-CPA when Salt = Unit, whereas every \
    (8, 0)-AI-ROM adversary against Salt = BitString 12 has advantage < 1 / 4 in both games \
    (salted_vs_unsalted_venc_secrecy_separation). For soundness (q = 2, G = ZMod 2, g = 1, \
    kappa = 4, Lbl = Fin 32, S = 26, T = 0), unsaltedVEncSoundAdversary breaks decryption \
    extractability with probability >= 3 / 5 when Salt = Unit, whereas every (26, 0)-AI-ROM \
    adversary against Salt = BitString 16 wins with probability < 1 / 4 \
    (salted_vs_unsalted_venc_soundness_separation)."
