/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.TargetGame
import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Asymptotic
import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Separation

/-!
# Collected results: Salted random-oracle Revocable IBE in AI-ROM and BF-ROM
-/

register_result "airom-salted-revocable-ibe-defs" where
  title := "Salted Revocable IBE correctness, revocation monotonicity, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedRevocableIBE.revIbeDecrypt_encrypt,
    Cslib.Crypto.AIROM.SaltedRevocableIBE.revIbeIsRevoked_mono
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedRevocableIBE.isQueryBounded_saltedRevIbeRealExp,
    Cslib.Crypto.AIROM.SaltedRevocableIBE.isQueryBounded_saltedRevIbeRandExp,
    Cslib.Crypto.AIROM.SaltedRevocableIBE.isQueryBounded_saltedRevIbeLRExp
  ]
  review := .recorded
  scope := "Library-original formalization of Boneh-Franklin-style salted random-oracle Revocable \
    Identity-Based Encryption over a bilinear pairing pair : G1 ->_l[F] G2 ->_l[F] Gt with \
    per-identity private keys sk_id = msk * H_id(a, id), epoch key updates \
    ku_{id,ep} = msk * H_ep(a, id, ep) gated by a monotone revocation list, and decryption keys \
    dk_{id,ep} = sk_id + ku_{id,ep}. Proves exact decryption correctness for non-revoked \
    identities across epochs, revocation monotonicity, adaptive IND-RID-CPA Real-vs-Random and \
    Left-vs-Right experiments and AI-ROM games with private-key extraction, epoch key-update, and \
    revocation oracles, and query bounds."

register_result "airom-salted-revocable-ibe-target-game" where
  title := "Trapdoor-free BDH target game and constant-pad success bound for Salted Revocable IBE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedRevocableIBE.succProbability_saltedRevIbeBDHGame_const_pad_le
  ]
  review := .recorded
  scope := "Defines the trapdoor-free BDH target game saltedRevIbeBDHGame for salted revocable \
    IBE and proves the 1 / |F| upper bound for constant-pad-query adversaries whenever \
    k |-> k * pair g1 g2 is injective, powering closed T = 1 non-vacuity witnesses."

register_result "airom-salted-revocable-ibe-bfrom" where
  title := "Concrete BF-ROM adaptive IND-RID-CPA bounds for Salted Revocable IBE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedRevocableIBE.bfrom_saltedRevIbe_real_rand_zero_le,
    Cslib.Crypto.AIROM.SaltedRevocableIBE.bfrom_saltedRevIbe_lr_zero_le,
    Cslib.Crypto.AIROM.SaltedRevocableIBE.bfrom_saltedRevIbe_real_rand_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedRevocableIBE.bfrom_saltedRevIbe_lr_le_of_bdh_le
  ]
  review := .recorded
  scope := "Unconditional T = 0 (P, 0)-BF-ROM Real-vs-Random and Left-vs-Right bounds (<= P / \
    |Salt|) without a G2 generator assumption, plus conditional (P, T)-BF-ROM adaptive \
    IND-RID-CPA reduction steps to saltedRevIbeBDHGame (charging P / |Salt| only once for \
    Left-vs-Right). Per tracking issue #25914, conditional *_of_bdh_le theorems are per-adversary \
    reduction steps without an adversary efficiency class or reduction efficiency certificate."

register_result "airom-salted-revocable-ibe-airom" where
  title := "Concrete AI-ROM and pure-ROM adaptive IND-RID-CPA bounds for Salted Revocable IBE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_real_rand_zero_le,
    Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_lr_zero_le,
    Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_real_rand_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_lr_le_of_bdh_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_real_rand_pure_zero_eq,
    Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_lr_pure_zero_eq,
    Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_real_rand_pure_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_lr_pure_le_of_bdh_le
  ]
  review := .recorded
  scope := "Lifts the BF-ROM bounds to (S, T)-AI-ROM via bit-fixing presampling: unconditional \
    T = 0 bounds, exact S = 0, T = 0 pure-ROM = 0 identities, conditional (S, T)-AI-ROM BDH \
    reduction steps (charging P / |Salt| and presampling overhead only once for Left-vs-Right), \
    and junk-free S = 0 pure-ROM corollaries (tracking issue #25914)."

register_result "airom-salted-revocable-ibe-asymptotic" where
  title := "Sharp asymptotic Negligible AI-ROM lifts for Salted Revocable IBE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedRevocableIBE.negligible_airom_saltedRevIbe_real_rand_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedRevocableIBE.negligible_airom_saltedRevIbe_lr_of_bdh_le
  ]
  review := .recorded
  scope := "Sharp Filter.Eventually Negligible AI-ROM lifts for adaptive IND-RID-CPA \
    Real-vs-Random and Left-vs-Right security via AIROM.negligible_of_airom_poly along the \
    polynomial-factor budget family P_d(n) = (n + 1)^(d + 1) * (S n + n + 1) * \
    revIbeExpQueries (q1 n) (q2 n) (T n), requiring no redundant 2 ^ n <= |Salt n| assumption \
    (tracking issue #25914). Closed T = 1 concrete and asymptotic non-vacuity witnesses are \
    checked in Asymptotic.lean."

register_result "airom-salted-revocable-ibe-separation" where
  title := "Unsalted Revocable IBE preprocessing break and concrete salted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedRevocableIBE.advantage_unsaltedRevIbeTableAdversary_realRand_eq,
    Cslib.Crypto.AIROM.SaltedRevocableIBE.advantage_unsaltedRevIbeTableAdversary_lr_eq,
    Cslib.Crypto.AIROM.SaltedRevocableIBE.salted_vs_unsalted_revocable_ibe_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedRevocableIBE.isQueryBounded_unsaltedRevIbeTableAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing break unsaltedRevIbeTableAdversary against unsalted \
    (Salt = Unit) revocable IBE using S >= |G1| * |G1| advice bits (with no injectivity assumption \
    on k |-> k * g1), achieving exact advantage 1 / 2 (Real-vs-Random) and 1 (Left-vs-Right). \
    Combined with the unconditional T = 0 bounds, salted_vs_unsalted_revocable_ibe_separation \
    separates unsalted (1 / 2 and 1) from salted (Salt = BitString 16, strictly < 1 / 4 for every \
    (9, 0)-AI-ROM adversary) at F = G1 = G2 = Gt = ZMod 3, Id = Bool, Epoch = Fin 2, mLen = 1, \
    q1 = q2 = 0, S = 9, T = 0."
