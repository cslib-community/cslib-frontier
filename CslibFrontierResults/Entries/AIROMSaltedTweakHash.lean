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
    Cslib.Crypto.AIROM.SaltedTweakHash.isQueryBounded_saltedTweakMtSecPreimageWithDigestsExperiment,
    Cslib.Crypto.AIROM.SaltedTweakHash.emptyBitFixingOracle_toPMF,
    Cslib.Crypto.AIROM.SaltedTweakHash.airomGame_zero_advice_eq_bfromGame
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) defining multi-target \
    preimage and second-preimage experiments (both without and with precomputed challenge digests) \
    and AI-ROM games for a salted tweakable random oracle H : Salt x Tweak x X -> R across m \
    tweaks tw : Fin m -> Tweak, with Option (Fin m x X) outputs so m = 0 is inhabited. Proves \
    exact query bounds (T + 1 preimage, T + 2 second-preimage without digests, T + m + 1 with \
    digests) and the zero-advice pure-ROM bridge airomGame_zero_advice_eq_bfromGame."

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
  scope := "Original formalization (original := true, sources := []) proving that for pairwise \
    distinct tweaks tw : Fin m -> Tweak, multi-target preimage resistance over H(a, tw i, x) \
    suffers no m-factor blowup on either the bit-fixing or online term: exact 0 at m = 0, \
    BF-ROM bound P / (|Salt| * |R|) + (T + 1) / |R| valid for all m, P, T : Nat, AI-ROM \
    presampling lifts (with 1 <= P and in the regime (S + slack) * (T + 1) <= P), a junk-free \
    S = 0 pure-ROM corollary (T + 1) / |R|, and an asymptotic Negligible lift without \
    PolynomiallyBounded m, PolynomiallyBounded S, or 2^n <= |Salt n| hypotheses."

register_result "airom-salted-tweak-hash-second-preimage-bfrom" where
  title := "Salted tweakable hash multi-target second-preimage resistance in BF-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTweakHash.isQueryBounded_interceptProg,
    Cslib.Crypto.AIROM.SaltedTweakHash.run_interceptProg,
    Cslib.Crypto.AIROM.SaltedTweakHash.bfrom_saltedTweakMtSecPreimageWithDigests_zero_targets,
    Cslib.Crypto.AIROM.SaltedTweakHash.bfrom_saltedTweakMtSecPreimage_zero_targets,
    Cslib.Crypto.AIROM.SaltedTweakHash.bfrom_saltedTweakMtSecPreimageWithDigests_le,
    Cslib.Crypto.AIROM.SaltedTweakHash.bfrom_saltedTweakMtSecPreimage_le
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) defining generic \
    oracle-point interception (interceptProg) and proving m-free multi-target second-preimage \
    resistance in the BF-ROM over injective tweaks tw : Fin m -> Tweak by resampling challenge \
    coordinates via BitFixingOracle.toPMF_bind_bind_extend and intercepting challenge queries to \
    reduce to cylinderAcc_mtHitTarget_le. Establishes exact 0 at m = 0 and the BF-ROM bound \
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
  scope := "Original formalization (original := true, sources := []) lifting the m-free BF-ROM \
    multi-target second-preimage bounds to AI-ROM presampling bounds (both without and with \
    precomputed digests), junk-free S = 0 pure-ROM corollaries, and asymptotic Negligible lifts \
    without PolynomiallyBounded S or 2^n <= |Salt n| hypotheses (and without \
    PolynomiallyBounded m when digests are not precomputed)."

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
  scope := "Original formalization (original := true, sources := []) proving three concrete \
    separations with zero-query preprocessing adversaries: (1) repeated vs. distinct tweaks at \
    Salt = Unit, m = 256, X = R = BitString 8, S = 8, T = 0 (exact 1 - (1 - 1/|R|)^m >= 1/2 vs \
    < 1/4); (2) unsalted vs. salted multi-target preimage at m = 4, X = R = BitString 6, S = 384, \
    T = 0 (>= 1 - (1 - 1/|R|)^|X| >= 1/2 vs < 1/4 with Salt = BitString 12); (3) unsalted vs. \
    salted multi-target second-preimage at m = 4, X = R = BitString 6, S = 384, T = 0 \
    (>= 1 - (1 - 1/|R|)^(|X| - 1) >= 1/2 vs < 1/4 with Salt = BitString 12)."
