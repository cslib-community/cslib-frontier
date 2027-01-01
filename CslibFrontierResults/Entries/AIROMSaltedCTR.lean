/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedCTR

/-!
# Collected results: Salted random-oracle multi-block CTR encryption in AI-ROM and BF-ROM
-/

register_result "airom-salted-ctr-defs" where
  title := "Salted random-oracle multi-block CTR encryption definitions, correctness, and query \
    bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.saltedCTRDecrypt_encrypt
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_saltedCTRRealExp,
    Cslib.Crypto.AIROM.isQueryBounded_saltedCTRRandExp,
    Cslib.Crypto.AIROM.isQueryBounded_saltedCTRLRExp
  ]
  review := .recorded
  scope := "Library-original definitions of salted random-oracle L-block CTR encryption over \
    BitString m, Enc(a, k, iv, ms) = (iv, fun i => ms i + H(a, k, iv, i)), using XOR (+) from \
    CslibFrontier.Foundations.Data.BitString.Basic and List.mapM ProbOracleComp.query. \
    Covers decryption correctness (saltedCTRDecrypt_encrypt), adaptive q-encryption-query \
    IND$-CPA and left-vs-right IND-CPA experiments/games at all boundaries (q = 0, L = 0, m = 0), \
    and query-budget bounds ((q + 1) * T + q * L real/LR, (q + 1) * T ideal)."

register_result "airom-salted-ctr-indcpa" where
  title := "BF-ROM and AI-ROM IND-CPA bounds for salted random-oracle multi-block CTR encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedCTRRealRand_le,
    Cslib.Crypto.AIROM.bfrom_saltedCTRLR_le,
    Cslib.Crypto.AIROM.airom_saltedCTRRealRand_le,
    Cslib.Crypto.AIROM.airom_saltedCTRRealRand_le_sqrt,
    Cslib.Crypto.AIROM.airom_saltedCTRLR_le,
    Cslib.Crypto.AIROM.airom_saltedCTRLR_le_sqrt,
    Cslib.Crypto.AIROM.negligible_airom_saltedCTRRealRand,
    Cslib.Crypto.AIROM.negligible_airom_saltedCTRLR
  ]
  review := .recorded
  scope := "Library-original concrete (P, T)-BF-ROM and (S, T)-AI-ROM IND$-CPA and left-vs-right \
    IND-CPA bounds for salted L-block CTR encryption over BitString m, valid at all boundaries \
    (P = 0, T = 0, q = 0, L = 0, m = 0). By grouping the L counter blocks per (a, k, iv) into \
    BitString (L * m) and lifting adversaries via ProbOracleComp.simulate (using \
    BitFixingOracle.toPMF_eq_pi and Probability.PMF.pi_uniformOfFintype), the BF-ROM \
    bounds reduce to CslibFrontier.Crypto.Models.AIROM.SaltedSymEnc (which reuses \
    BitFixingOracle.toPMF_bind_bind_extend), yielding P / (|Salt| * |K|) + ((q + 1) * T) / |K| + \
    q.choose 2 / |Nonce| (IND$-CPA) and P / (|Salt| * |K|) + 2 * ((q + 1) * T) / |K| + \
    q.choose 2 / |Nonce| (LR IND-CPA). Lifting AIROMAdversary directly across the currying \
    equivalence gives exact game equalities with SaltedSymEnc, yielding concrete and balanced \
    square-root (S, T)-AI-ROM bounds with experiment query bound (q + 1) * T + q and asymptotic \
    Negligible security for polynomially bounded (q, T) (with unconstrained L, m : Nat -> Nat) \
    whenever Negligible (fun n => (S n : NNReal) / (|Salt n| * |K n|)), 2 ^ n <= |K n|, and \
    2 ^ n <= |Nonce n| (instantiated on Salt n = K n = Nonce n = BitString n, m n = n, \
    S n <= 2 ^ n)."

register_result "airom-salted-ctr-separation" where
  title := "Unsalted multi-block CTR preprocessing attack and salted separation in AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.advantage_unsaltedCTRTableAdversary_realRand_ge,
    Cslib.Crypto.AIROM.advantage_unsaltedCTRTableAdversary_lr_ge,
    Cslib.Crypto.AIROM.salted_vs_unsalted_ctr_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedCTRTableAdversary
  ]
  review := .recorded
  scope := "Library-original zero-RO-query, one-encryption-query lookup-table preprocessing \
    attack (unsaltedCTRTableAdversary) against unsalted (Salt = Unit) L-block CTR encryption \
    over BitString m using |K| * |Nonce| * L * m <= S advice bits, achieving advantage at least \
    1 - |K| / 2 ^ (L * m) (IND$-CPA) and 1 - (|K| - 1) / 2 ^ (L * m) (LR IND-CPA, for 0 < L, \
    0 < m). Instantiated on K = Nonce = BitString 2, L = m = 2, S = 64, q = 1, T = 0 in \
    salted_vs_unsalted_ctr_separation: unsalted advantage >= 1 / 2 vs salted (Salt = BitString 20) \
    advantage < 1 / 4 in both games."
