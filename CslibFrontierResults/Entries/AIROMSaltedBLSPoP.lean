/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP

/-!
# Collected results: Salted random-oracle PoP-BLS multi-signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-bls-pop-defs" where
  title := "Salted PoP-BLS multi-signature correctness, robustness, uniqueness, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPPopVerify_popGen,
    Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPVerify_aggSig,
    Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPVerifyWithPoP_aggSig,
    Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPVerify_aggSig_of_verify,
    Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoP_unique,
    Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPPop_unique
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedBLSPoP.isQueryBounded_checkPoPs,
    Cslib.Crypto.AIROM.SaltedBLSPoP.isQueryBounded_saltedBLSPoPExp,
    Cslib.Crypto.AIROM.SaltedBLSPoP.isQueryBounded_saltedBLSPoPKoaExp,
    Cslib.Crypto.AIROM.SaltedBLSPoP.isQueryBounded_naiveBLSMultiSigExp
  ]
  review := .recorded
  scope := "Library-original formalization of Ristenpart-Yilek / BDN-style pairing-based salted \
    random-oracle Proof-of-Possession (PoP) BLS multi-signatures over a finite field F and \
    bilinear pairing pair : G0 -> G1 -> Gt with a single domain-separated salted random oracle \
    H : Salt x (M + G1) -> G0 (H_sig(a, m) = H(a, Sum.inl m), H_pop(a, pk) = H(a, Sum.inr pk)). \
    Covers PoP generation/verification, partial signing, key and signature aggregation, exact \
    completeness, unconditional aggregation robustness, signature and PoP uniqueness, adaptive \
    q-signing-query EUF-CMA and key-only EUF-KOA experiments/games (with and without PoP checks \
    and at most k cosigners besides the honest key), and query bounds ((q + 1) * (T + 1) + k + 1 \
    and T + k + 2)."

register_result "airom-salted-bls-pop-zero-query" where
  title := "Unconditional zero-query BF-ROM bounds for salted PoP-BLS multi-signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBLSPoP.bfrom_saltedBLSPoP_zero_le,
    Cslib.Crypto.AIROM.SaltedBLSPoP.bfrom_saltedBLSPoPKoa_zero_le
  ]
  review := .recorded
  scope := "Unconditional T = 0 blind-MAC BF-ROM bounds (P / |Salt| + 1 / |G0|) via \
    SaltedSlice.cylinderAcc_blindMacLoop_le (covering key cancellation signers.sum = 0 via a \
    fresh nonzero cosigner PoP query)."

register_result "airom-salted-bls-pop-bfrom-reduction" where
  title := "Conditional BF-ROM reductions for salted PoP-BLS multi-signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBLSPoP.bfrom_saltedBLSPoP_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedBLSPoP.bfrom_saltedBLSPoPKoa_le_of_cdh_le
  ]
  review := .recorded
  scope := "Conditional (P, T)-BF-ROM reduction steps (#25914, not standalone computational \
    co-CDH security theorems) programming H_pop(a, pk) = rPop pk * y (with rPop pk in F*) to \
    extract sk * y via bilinear cancellation without rewinding, AGM, or KOSK assumptions. \
    Explicit game-to-game reduction inequalities are kept private; public theorems assume eps_cdh \
    directly on the trapdoor-free Bellare-Rogaway co-CDH target games (saltedBLSPoPCDHGame / \
    saltedBLSPoPKoaCDHGame)."

register_result "airom-salted-bls-pop-airom-bounds" where
  title := "Conditional AI-ROM, pure-ROM, and asymptotic bounds for salted PoP-BLS multi-signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBLSPoP.airom_saltedBLSPoP_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedBLSPoP.airom_saltedBLSPoP_le_two_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedBLSPoP.airom_saltedBLSPoP_zero_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedBLSPoP.airom_saltedBLSPoPKoa_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedBLSPoP.airom_saltedBLSPoPKoa_le_two_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedBLSPoP.airom_saltedBLSPoPKoa_zero_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedBLSPoP.negligible_airom_saltedBLSPoP_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedBLSPoP.negligible_airom_saltedBLSPoPKoa_of_cdh_le
  ]
  review := .recorded
  scope := "Conditional (S, T)-AI-ROM presampling reduction steps (#25914, not standalone \
    computational co-CDH security theorems), junk-free S = 0 pure-ROM corollaries (no P or slack), \
    and sharp Filter.Eventually Negligible lifts requiring PolynomiallyBounded k, q (EUF-CMA), T, \
    Negligible (S n / |Salt n|), eventually 2 ^ n <= |G0 n|, Negligible eps_cdh, and eventually \
    hCdhBound on saltedBLSPoPCDHGame / saltedBLSPoPKoaCDHGame, with NO 2 ^ n <= |Salt n| \
    assumption (splitting S n = 0 via the pure-ROM corollary). Standalone computational co-CDH \
    security remains open. Closed T = 1 concrete (ZMod 257) and asymptotic (ZMod (p n), S = 0, \
    Salt = Unit) non-vacuity witnesses live in Bounds.lean."

register_result "airom-salted-bls-pop-separations" where
  title := "Rogue-key break without PoP and unsalted preprocessing separations for PoP-BLS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBLSPoP.succProbability_rogueKeyAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedBLSPoP.succProbability_unsaltedBLSPoPForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedBLSPoP.succProbability_unsaltedBLSPoPKoaForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedBLSPoP.salted_vs_unsalted_bls_pop_separation,
    Cslib.Crypto.AIROM.SaltedBLSPoP.pop_vs_naive_bls_multisig_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedBLSPoP.isQueryBounded_rogueKeyAdversary,
    Cslib.Crypto.AIROM.SaltedBLSPoP.isQueryBounded_unsaltedBLSPoPForgeAdversary,
    Cslib.Crypto.AIROM.SaltedBLSPoP.isQueryBounded_unsaltedBLSPoPKoaForgeAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query rogue-key attack (rogueKeyAdversary, signers = [pk, -pk], sig = (a, 0)) \
    breaking naive (no-PoP) BLS multi-signatures with exact probability 1 for any salt space Salt \
    whenever (2 : F) != 0 and g1 != 0; information-theoretic zero-RO-query unsalted (Salt = Unit) \
    preprocessing breaks (noncomputable, unbounded Function.invFun discrete-log recovery) for \
    PoP-BLS EUF-CMA and EUF-KOA with exact probability 1 whenever |G0| <= 2 ^ S; and concrete \
    ZMod 17 separation witnesses (= 1 vs < 1 / 4 at S = 5, q = 1, k = 1, T = 0, Salt = BitString \
    12)."
