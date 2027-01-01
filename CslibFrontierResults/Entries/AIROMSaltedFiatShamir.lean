/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedFiatShamir

/-!
# Collected results: Salted random-oracle Fiat-Shamir soundness in BF-ROM and AI-ROM
-/

register_result "airom-salted-fiat-shamir-soundness" where
  title := "BF-ROM and AI-ROM adaptive soundness of salted Fiat-Shamir for Sigma protocols and \
    unsalted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.boundedBadChallenges_one_of_unique,
    Cslib.Crypto.AIROM.boundedBadChallenges_one_of_specialSoundness,
    Cslib.Crypto.AIROM.bfrom_saltedFS_le,
    Cslib.Crypto.AIROM.bfrom_saltedFS_twoSpecialSound_le,
    Cslib.Crypto.AIROM.airom_saltedFS_le,
    Cslib.Crypto.AIROM.airom_saltedFS_le_two,
    Cslib.Crypto.AIROM.airom_saltedFS_twoSpecialSound_le_two,
    Cslib.Crypto.AIROM.negligible_airom_saltedFS,
    Cslib.Crypto.AIROM.succProbability_unsaltedFSAdversary_eq,
    Cslib.Crypto.AIROM.succProbability_unsaltedFSAdversary_ge,
    Cslib.Crypto.AIROM.salted_vs_unsalted_fs_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_saltedFSSoundExp,
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedFSAdversary,
    Cslib.Crypto.AIROM.sepSigmaProtocol_complete,
    Cslib.Crypto.AIROM.sepSigmaProtocol_specialSound
  ]
  review := .recorded
  scope := "Library-original formalization of adaptive soundness for the salted random-oracle \
    Fiat-Shamir transform H(a, stmt, com) -> ch in the BF-ROM and AI-ROM, built on the \
    bit-fixing presampling engine in CslibFrontier.Crypto.Models.AIROM.Core. For any verifier \
    with at most m bad challenges per false statement and commitment (BoundedBadChallenges, \
    bridged from Cslib.Crypto.Protocols.SigmaProtocol.SpecialSoundness at m = 1), \
    saltedFSSoundExp draws a uniform salt a <- K, lets the online adversary adaptively output \
    (stmt, com, resp), and accepts iff stmt notin L and verify stmt com (H (a, stmt, com)) resp \
    = true. Direct cylinderAcc induction proves the sharp (P, T)-BF-ROM bound P / |K| + \
    (T + 1) * m / |Ch| (bfrom_saltedFS_le; P / |K| + (T + 1) / |Ch| for 2-special-sound Sigma \
    protocols). Lifting via airom_to_bfrom_search_of_le gives concrete (S, T)-AI-ROM bounds for \
    all real slack (airom_saltedFS_le, airom_saltedFS_le_two, \
    airom_saltedFS_twoSpecialSound_le_two) and an asymptotic Negligible corollary \
    (negligible_airom_saltedFS) for polynomially bounded (S, T) with eventually 2 ^ n <= |K n| \
    and 2 ^ n * m n <= |Ch n|. Finally, unsaltedFSAdversary (zero online queries, K = Unit) \
    achieves exact false-proof existence probability (succProbability_unsaltedFSAdversary_eq), \
    bounded below by 1 - (1 - 1 / |Ch|) ^ |Com| whenever some false statement admits an \
    accepting challenge for every commitment (succProbability_unsaltedFSAdversary_ge), and \
    salted_vs_unsalted_fs_separation instantiates a concrete complete 2-special-sound Sigma \
    protocol separating unsalted (>= 3/4) from salted (< 1/4 with K = BitString 10, S = 6, \
    T = 0)."
