/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.Preimage
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.SecondPreimageBFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.SecondPreimage
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.Separation

/-!
# Collected results: Salted tweakable random-oracle hash multi-target security
-/

register_result "airom-salted-tweak-hash-defs" where
  title := "Salted tweakable hash multi-target preimage and second-preimage definitions"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTweakHash.isQueryBounded_saltedTweakMtPreimageExperiment,
    Cslib.Crypto.AIROM.SaltedTweakHash.isQueryBounded_evalTweaksM,
    Cslib.Crypto.AIROM.SaltedTweakHash.run_evalTweaksM,
    Cslib.Crypto.AIROM.SaltedTweakHash.isQueryBounded_saltedTweakMtSecPreimageExperiment,
    Cslib.Crypto.AIROM.SaltedTweakHash.isQueryBounded_saltedTweakMtSecPreimageWithDigestsExperiment
  ]
  review := .recorded
  scope := "Defines multi-target preimage and second-preimage experiments (both without and with \
    precomputed challenge digests) and AI-ROM games for a salted tweakable random oracle \
    H : Salt x Tweak x X -> R across m tweaks tw : Fin m -> Tweak, with Option (Fin m x X) \
    outputs so m = 0 is inhabited. Proves experiment query bounds: T + 1 for preimage, T + 2 for \
    second-preimage without digests, and T + m + 1 with digests."

register_result "airom-salted-tweak-hash-preimage" where
  title := "Salted tweakable hash multi-target preimage resistance in BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTweakHash.avg_exists_tweak_eq_le,
    Cslib.Crypto.AIROM.SaltedTweakHash.cylinderAcc_mtHitTarget_le,
    Cslib.Crypto.AIROM.SaltedTweakHash.bfrom_saltedTweakMtPreimage_zero_targets,
    Cslib.Crypto.AIROM.SaltedTweakHash.bfrom_saltedTweakMtPreimage_le,
    Cslib.Crypto.AIROM.SaltedTweakHash.airom_saltedTweakMtPreimage_le,
    Cslib.Crypto.AIROM.SaltedTweakHash.airom_saltedTweakMtPreimage_le_two,
    Cslib.Crypto.AIROM.SaltedTweakHash.airom_saltedTweakMtPreimage_zero_advice,
    Cslib.Crypto.AIROM.SaltedTweakHash.negligible_airom_saltedTweakMtPreimage
  ]
  review := .recorded
  scope := "For pairwise distinct tweaks tw : Fin m -> Tweak, multi-target preimage resistance \
    over H(a, tw i, x) suffers no m-factor blowup on either the bit-fixing or online term: \
    exact 0 in the BF-ROM at m = 0, BF-ROM bound P / (|Salt| * |R|) + (T + 1) / |R| for all \
    m, P, T : Nat, AI-ROM presampling lifts (general form for 1 <= P and 0 < slack; factor-two \
    form in the regime (S + slack) * (T + 1) <= P), and the S = 0 pure-ROM bound (T + 1) / |R|. \
    The asymptotic lift proves the success probability Negligible assuming: tw n injective for \
    every n, T polynomially bounded, S n / (|Salt n| * |R n|) Negligible, and 2^n <= |R n| \
    eventually. The target count m is unrestricted, and S and |Salt n| are constrained only \
    through the stated ratio."

register_result "airom-salted-tweak-hash-second-preimage-bfrom" where
  title := "Salted tweakable hash multi-target second-preimage resistance in BF-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTweakHash.bfrom_saltedTweakMtSecPreimageWithDigests_zero_targets,
    Cslib.Crypto.AIROM.SaltedTweakHash.bfrom_saltedTweakMtSecPreimage_zero_targets,
    Cslib.Crypto.AIROM.SaltedTweakHash.bfrom_saltedTweakMtSecPreimageWithDigests_le,
    Cslib.Crypto.AIROM.SaltedTweakHash.bfrom_saltedTweakMtSecPreimage_le
  ]
  review := .recorded
  scope := "Proves m-free multi-target second-preimage resistance in the BF-ROM over injective \
    tweaks tw : Fin m -> Tweak by resampling the challenge coordinates, simulating oracle \
    queries at those coordinates with the sampled digests, and reducing to the multi-target \
    hitting bound cylinderAcc_mtHitTarget_le. Establishes exact 0 at m = 0 and the BF-ROM bound \
    P / (|Salt| * |X|) + P / (|Salt| * |R|) + (T + 1) / |R| both without and with precomputed \
    digests."

register_result "airom-salted-tweak-hash-second-preimage" where
  title := "Salted tweakable hash multi-target second-preimage resistance in AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTweakHash.airom_saltedTweakMtSecPreimage_le,
    Cslib.Crypto.AIROM.SaltedTweakHash.airom_saltedTweakMtSecPreimage_le_two,
    Cslib.Crypto.AIROM.SaltedTweakHash.airom_saltedTweakMtSecPreimage_zero_advice,
    Cslib.Crypto.AIROM.SaltedTweakHash.airom_saltedTweakMtSecPreimageWithDigests_le,
    Cslib.Crypto.AIROM.SaltedTweakHash.airom_saltedTweakMtSecPreimageWithDigests_le_two,
    Cslib.Crypto.AIROM.SaltedTweakHash.airom_saltedTweakMtSecPreimageWithDigests_zero_advice,
    Cslib.Crypto.AIROM.SaltedTweakHash.negligible_airom_saltedTweakMtSecPreimage,
    Cslib.Crypto.AIROM.SaltedTweakHash.negligible_airom_saltedTweakMtSecPreimageWithDigests
  ]
  review := .recorded
  scope := "For pairwise distinct tweaks tw : Fin m -> Tweak, lifts the m-free BF-ROM \
    multi-target second-preimage bound \
    P / (|Salt| * |X|) + P / (|Salt| * |R|) + (T + 1) / |R| to the AI-ROM, both without and with \
    precomputed digests: general presampling form for 1 <= P and 0 < slack; factor-two form in \
    the regime (S + slack) * (T + 2) <= P without digests and (S + slack) * (T + m + 1) <= P with \
    digests; and the S = 0 pure-ROM bound (T + 1) / |R| for both. The asymptotic lifts prove the \
    success probability Negligible assuming: tw n injective for every n, T polynomially bounded, \
    S n / (|Salt n| * |X n|) and S n / (|Salt n| * |R n|) both Negligible, and 2^n <= |X n| and \
    2^n <= |R n| eventually; the with-digests lift additionally assumes m polynomially bounded, \
    while m is unrestricted without digests. S and |Salt n| are constrained only through the \
    stated ratios."

register_result "airom-salted-tweak-hash-separation" where
  title := "Tweak-independence and salted-vs-unsalted separations for tweakable hashing"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTweakHash.isQueryBounded_repeatedTweakPreimageAdversary,
    Cslib.Crypto.AIROM.SaltedTweakHash.succProbability_repeatedTweakPreimage_eq,
    Cslib.Crypto.AIROM.SaltedTweakHash.tweak_vs_repeated_mtPreimage_separation,
    Cslib.Crypto.AIROM.SaltedTweakHash.isQueryBounded_unsaltedMtPreimageAdversary,
    Cslib.Crypto.AIROM.SaltedTweakHash.succProbability_unsaltedMtPreimage_ge,
    Cslib.Crypto.AIROM.SaltedTweakHash.salted_vs_unsalted_mtPreimage_separation,
    Cslib.Crypto.AIROM.SaltedTweakHash.isQueryBounded_unsaltedMtSecPreimageAdversary,
    Cslib.Crypto.AIROM.SaltedTweakHash.succProbability_unsaltedMtSecPreimage_ge,
    Cslib.Crypto.AIROM.SaltedTweakHash.salted_vs_unsalted_mtSecPreimage_separation
  ]
  review := .recorded
  scope := "Three concrete separations with zero-query preprocessing adversaries: (1) repeated \
    vs. distinct tweaks in the preimage game at Salt = Unit, m = 256, X = R = BitString 8, S = 8, \
    T = 0 (exactly 1 - (1 - 1/|R|)^m >= 1/2 vs. < 1/4); (2) unsalted vs. salted multi-target \
    preimage at m = 4, X = R = BitString 6, S = 384, T = 0 (>= 1 - (1 - 1/|R|)^|X| >= 1/2 vs. \
    < 1/4 with Salt = BitString 12); (3) unsalted vs. salted multi-target second-preimage in the \
    game without precomputed digests (saltedTweakMtSecPreimageGame) at m = 4, \
    X = R = BitString 6, S = 384, T = 0 (>= 1 - (1 - 1/|R|)^(|X| - 1) >= 1/2 vs. < 1/4 with \
    Salt = BitString 12)."
