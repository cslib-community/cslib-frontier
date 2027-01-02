/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedDKG

/-!
# Collected results: Salted random-oracle Feldman/Pedersen DKG in BF-ROM and AI-ROM
-/

register_result "airom-salted-dkg-protocol" where
  title := "Threshold Feldman and Pedersen DKG complaint handling and qualified-set consistency"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDKG.feldmanDealerQualified_honest,
    Cslib.Crypto.AIROM.SaltedDKG.pedersenDealerQualified_honest,
    Cslib.Crypto.AIROM.SaltedDKG.verifyShare_feldmanEffShare_of_qualified,
    Cslib.Crypto.AIROM.SaltedDKG.verifyShare_pedersenEffShare_of_qualified,
    Cslib.Crypto.AIROM.SaltedDKG.feldman_dealer_existsUnique_poly,
    Cslib.Crypto.AIROM.SaltedDKG.feldman_dealer_reconstruct_eq,
    Cslib.Crypto.AIROM.SaltedDKG.dkg_reconstruct_smul_eq_pk,
    Cslib.Crypto.AIROM.SaltedDKG.dkg_reconstruct_eq_of_verified,
    Cslib.Crypto.AIROM.SaltedDKG.dkg_honest_reconstruct_eq,
    Cslib.Crypto.AIROM.SaltedDKG.pedersen_dkg_reconstruct_eq_pk,
    Cslib.Crypto.AIROM.SaltedDKG.pedersen_dkg_extractDLog,
    Cslib.Crypto.AIROM.SaltedDKG.pedersen_feldman_dkg_consistent
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDKG.verifyShare_dkgPartyShare,
    Cslib.Crypto.AIROM.SaltedDKG.verifyShare_pedersen_dkgPartyShare,
    Cslib.Crypto.AIROM.SaltedDKG.dkg_reconstruct_eq_sum
  ]
  review := .recorded
  scope := "Library-original formalization of n-party threshold Feldman and Pedersen DKG over a \
    field F, Shamir.Params F Party (quorum t = params.threshold + 1), and additive F-module \
    (G, g) (with optional Pedersen base h : G), reusing Shamir.Feldman and Shamir.Pedersen. Covers \
    complaint verification and effective shares, honest dealer completeness under spurious \
    complaints, honest-complaint verification for qualified dealers, per-dealer polynomial \
    soundness for g != 0, exact qualified-set verification, secret reconstruction, public-key \
    consistency, cross-coalition secret uniqueness, Pedersen blinding consistency and discrete-log \
    witness extraction, and combined Pedersen-Feldman qualified-set consistency. Honest-dealer \
    perfect hiding is provided directly by Shamir.Pedersen.coalitionViewDist_eq. Does not \
    formalize synchronous interactive rushing rounds."

register_result "airom-salted-dkg-bfrom" where
  title := "BF-ROM derived-session-key secrecy bounds and DLog equivalence for salted DKG"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDKG.bfrom_saltedDKG_le_hit,
    Cslib.Crypto.AIROM.SaltedDKG.bfrom_saltedDKGHit_eq_dlog,
    Cslib.Crypto.AIROM.SaltedDKG.bfrom_saltedDKG_le,
    Cslib.Crypto.AIROM.SaltedDKG.bfrom_saltedDKG_le_salt,
    Cslib.Crypto.AIROM.SaltedDKG.bfrom_saltedDKG_zero_le,
    Cslib.Crypto.AIROM.SaltedDKG.bfrom_saltedDKG_zero_le_salt
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDKG.isQueryBounded_saltedDKGRealExp,
    Cslib.Crypto.AIROM.SaltedDKG.isQueryBounded_saltedDKGIdealExp,
    Cslib.Crypto.AIROM.SaltedDKG.isQueryBounded_saltedDKGHitExp,
    Cslib.Crypto.AIROM.SaltedDKG.isQueryBounded_saltedDKGDLogExp,
    Cslib.Crypto.AIROM.SaltedDKG.succProbability_saltedDKGHitExp_zero
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM derived-session-key (K = H(a, sk, info)) secrecy bounds for \
    salted Feldman/Pedersen DKG against static corrupt coalition I subset J (J.card = \
    params.threshold < t) and qualified set Q containing an honest dealer hStar. Uses a two-sided \
    latch sandwich over SaltedSlice.plantOracle (no factor-of-2 loss) to prove \
    P / (|Salt| * |F|) + Pr[Hit], identifies Hit identically with the trapdoor-free DLog target \
    game saltedDKGDLogExp when g != 0 (receiving only pkStar = skStar * g), and proves \
    unconditional T = 0 bounds <= P / (|Salt| * |F|) <= P / |Salt|."

register_result "airom-salted-dkg-airom-bounds" where
  title := "AI-ROM unconditional T = 0 bounds and DLog reduction steps for salted DKG"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDKG.airom_saltedDKG_zero_le,
    Cslib.Crypto.AIROM.SaltedDKG.airom_saltedDKG_zero_le_salt,
    Cslib.Crypto.AIROM.SaltedDKG.airom_saltedDKG_pure_zero_eq,
    Cslib.Crypto.AIROM.SaltedDKG.airom_saltedDKG_le_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedDKG.airom_saltedDKGHit_le_two_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedDKG.airom_saltedDKG_pure_le_dlog,
    Cslib.Crypto.AIROM.SaltedDKG.negligible_airom_saltedDKG_of_dlog_le
  ]
  review := .recorded
  scope := "Unconditional T = 0 (S, 0)-AI-ROM derived-key secrecy bounds \
    (P / (|Salt| * |F|) + 2 * log 2 * (S + slack) / P + 2 ^ (-slack) and its P / |Salt| \
    weakening for any 1 <= P and 0 < slack, plus exact 0 at S = 0, T = 0), plus conditional \
    intermediate reduction steps (not standalone computational DLog security theorems) lifting the \
    BF-ROM bounds via airom_to_bfrom_distinguish_of_le, airom_to_bfrom_search_two_of_le, \
    airomGame_zero_advice_eq_bfromGame, and PolyLift.negligible_of_airom_poly. Every conditional \
    T >= 1 theorem assumes a per-adversary bound directly on the proof-built saltedDKGDLogExp \
    without an adversary efficiency class or reduction efficiency certificate; standalone \
    computational DLog secrecy remains open. At T = 1, saltedDKGDLogExp inspects only query \
    inputs and is independent of O and P (requiring superpolynomial |F n| for the 1 / |F n| \
    guessing floor); at T >= 2, a budget-P oracle can embed min(P, |F|) DLog entries on a fixed \
    salt, so P < |F| is necessary for < 1 bounds and negligible eps_dlog requires P_d(n) / |F n| \
    negligible. Closed T = 1 concrete (2-out-of-3 ZMod 257 in BF-ROM and AI-ROM) and asymptotic \
    (prime-order 2-out-of-3 ZMod (p n)) non-vacuity witnesses appear in Bounds.lean."

register_result "airom-salted-dkg-unsalted-separation" where
  title := "Game negative witnesses, unsalted attack, and salted separation for DKG"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDKG.succProbability_saltedDKGRealGame_const_true,
    Cslib.Crypto.AIROM.SaltedDKG.succProbability_saltedDKGIdealGame_const_true,
    Cslib.Crypto.AIROM.SaltedDKG.succProbability_saltedDKGHitGame_const_guess,
    Cslib.Crypto.AIROM.SaltedDKG.succProbability_saltedDKGDLogGame_const_guess,
    Cslib.Crypto.AIROM.SaltedDKG.advantage_unsaltedDKGTableAdversary_eq,
    Cslib.Crypto.AIROM.SaltedDKG.salted_vs_unsalted_dkg_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDKG.isQueryBounded_unsaltedDKGTableAdversary
  ]
  review := .recorded
  scope := "Checked negative witnesses for all four public AI-ROM games (= 1 for real/ideal, \
    = 1 / |F| for hit/dlog), zero-RO-query preprocessing table distinguisher breaking unsalted \
    (Salt = Unit) DKG derived-key secrecy with exact advantage 1 - 1 / |Out| whenever |F -> Out| \
    <= 2 ^ S, and concrete 2-out-of-3 ZMod 5 Pedersen-Feldman separation witness (= 3 / 4 unsalted \
    vs < 1 / 4 with Salt = BitString 16, Out = BitString 2, Info = Unit, S = 10, T = 0)."
