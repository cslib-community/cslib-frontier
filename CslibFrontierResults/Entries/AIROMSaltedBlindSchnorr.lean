/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr

/-!
# Collected results: Salted random-oracle Blind Schnorr signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-blind-schnorr-correctness" where
  title := "Salted Blind Schnorr correctness, linking, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrVerifyBlind_honest,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrVerify_unblind_iff,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrVerify_unblind_sign,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrBlind_eq_iff_eq_linkFactor,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.existsUnique_blindFactor_of_verify
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.isQueryBounded_blindSchnorrVerifyAll,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.isQueryBounded_blindSchnorrExp,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.isQueryBounded_blindSchnorrOmLoop,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.succProbability_blindSchnorrOmGame_const
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle Blind Schnorr signatures over \
    a finite field F and additive F-module (G, g) with salted key-prefixed challenge \
    H(a, (pk, R', m)) in F. Covers blinding, honest signing, unblinding, verification, exact \
    correctness, unique blinding-factor linking, adaptive concurrent q-session OMUF with \
    one-time session nonces, OracleComp.pi parallel batch verification, tight \
    (2 * q + 1) * T + (q + 1) and (2 * remOpen + openCount + 1) * T + (2 * remOpen + openCount) \
    query bounds, and an exact 1 / |F| constant-adversary sanity check for the trapdoor-free \
    One-More Schnorr target game."

register_result "airom-salted-blind-schnorr-blindness" where
  title := "Exact information-theoretic blindness for salted Blind Schnorr"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrSessionViewGame_eq_uniform,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.advantage_blindSchnorrSessionViewGame_eq_zero,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.advantage_blindSchnorrSessionView_pair_eq_zero,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrBlindnessGame_false_eq_true,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.advantage_blindSchnorrBlindnessGame_eq_zero
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.succProbability_blindSchnorrBlindnessGame_honest_eq_one
  ]
  review := .recorded
  scope := "Exact information-theoretic blindness against unbounded malicious stateful \
    (possibly aborting) signers whenever k |-> k * g is surjective (handling both g != 0 and \
    degenerate g = 0). Proves single-session uniformity of (R', c') and parallel two-session \
    exact zero distinguishing advantage for arbitrary (pk, a0, a1, m0, m1, H), stated purely via \
    Game and Game.advantage (no ENNReal, PMF, or ProbComp.eval in public signatures). Includes an \
    honest-signer non-vacuity witness outputting true with exact probability 1."

register_result "airom-salted-blind-schnorr-zero-query" where
  title := "Unconditional zero-RO-query BF-ROM bound for salted Blind Schnorr"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.bfrom_blindSchnorr_zero_le
  ]
  review := .recorded
  scope := "Unconditional (P, 0)-BF-ROM bound P / |Salt| + 1 / |F| for adaptive concurrent \
    q-session salted Blind Schnorr forgers making zero random-oracle queries per round, valid for \
    all P, q, and |Salt| under [Nonempty Salt] and g != 0 (no surjectivity hypothesis and no \
    One-More Schnorr premise)."

register_result "airom-salted-blind-schnorr-bfrom-reduction" where
  title := "BF-ROM one-more unforgeability reduction for salted Blind Schnorr"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.bfrom_blindSchnorr_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.bfrom_blindSchnorr_le_of_om_le
  ]
  review := .recorded
  scope := "Zero-loss concrete BF-ROM reduction reusing SaltedSlice.bfrom_weighted_resample_le \
    and CslibFrontier.Languages.Probabilistic.Oracle.Vector: every adaptive concurrent q-session \
    forger wins blindSchnorrExp with \
    probability at most P / |Salt| + Pr[blindSchnorrOmGame F g q O B], valid for all P, q, \
    |Salt|, and g with no query bound required. Simulation helpers remain private and exported \
    theorems bound the trapdoor-free target game directly (conditional computational step under \
    #25914; no adversary efficiency class or reduction efficiency certificate)."

register_result "airom-salted-blind-schnorr-airom-bounds" where
  title := "AI-ROM bounds, pure-ROM corollaries, and Negligible lifts for Blind Schnorr"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.airom_blindSchnorr_le_of_om_le,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.airom_blindSchnorr_le_two_of_om_le,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.rom_blindSchnorr_le_of_om_le,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.airom_blindSchnorr_zero_ro_le,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.airom_blindSchnorr_zero_ro_le_two,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.rom_blindSchnorr_zero_ro_le,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.negligible_airom_blindSchnorr_of_om_le,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.negligible_airom_blindSchnorr_zero_ro
  ]
  review := .recorded
  scope := "Concrete (S, T)-AI-ROM bounds via airom_to_bfrom_search_of_le and \
    airom_to_bfrom_search_two_of_le, junk-free S = 0 pure-ROM corollaries (no P, T, or slack), \
    and sharp Filter.Eventually Negligible lifts via AIROM.PolyLift.negligible_of_airom_poly \
    requiring only Negligible (S n / |Salt n|) (plus Negligible (1 / |F n|) for T = 0), with no \
    2 ^ n <= |Salt n| assumption. Unconditional for T = 0; conditional intermediate reduction \
    steps under #25914 for general T. Closed T = 1 concrete (ZMod 257) and asymptotic (prime \
    ZMod (p n)) non-vacuity witnesses appear in Bounds.lean."

register_result "airom-salted-blind-schnorr-unsalted-separation" where
  title := "Unsalted preprocessing attack and salted separation for Blind Schnorr"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.succProbability_unsaltedBlindSchnorrForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.salted_vs_unsalted_blindSchnorr_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedBlindSchnorr.isQueryBounded_unsaltedBlindSchnorrForgeAdversary
  ]
  review := .recorded
  scope := "Purely information-theoretic AI-ROM separation (not an efficient preprocessing \
    attack): the computationally unbounded noncomputable adversary \
    unsaltedBlindSchnorrForgeAdversary stores pk |-> H((), (pk, 0, m0)) in S advice bits whenever \
    |G -> F| <= 2 ^ S and recovers a discrete logarithm on pk unconditionally via Function.invFun \
    (recoverDlog), breaking unsalted (Salt = Unit) Blind Schnorr with exact probability 1 for \
    all q and T = 0 (with no non-degeneracy hypothesis on g). The concrete ZMod 5 witness \
    salted_vs_unsalted_blindSchnorr_separation shows exact probability 1 unsalted versus < 1 / 2 \
    for every (even unbounded) (12, 0)-AI-ROM adversary with Salt = BitString 12, M = BitString 8, \
    and q = 1."
