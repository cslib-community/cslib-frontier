/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedORProof.ZeroKnowledge
import CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Soundness
import CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Separation

/-!
# Collected results: Salted random-oracle 1-out-of-2 Schnorr OR-proofs in BF-ROM and AI-ROM
-/

register_result "airom-salted-or-proof-defs" where
  title := "Salted 1-out-of-2 Schnorr OR-proof definitions, completeness, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedORProof.orVerify_orProveDet_false,
    Cslib.Crypto.AIROM.SaltedORProof.orVerify_orProveDet_true,
    Cslib.Crypto.AIROM.SaltedORProof.orTranscriptVerify_orSimDet,
    Cslib.Crypto.AIROM.SaltedORProof.prob_orVerify_orProve_false,
    Cslib.Crypto.AIROM.SaltedORProof.prob_orVerify_orProve_true
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedORProof.isQueryBounded_saltedOrSoundnessExp,
    Cslib.Crypto.AIROM.SaltedORProof.isQueryBounded_saltedOrAdaptiveSoundnessExp
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle Fiat-Shamir \
    Cramer-Damgard-Schoenmakers 1-out-of-2 Schnorr OR-proofs over an additive F-module (G, g) \
    with c0 + c1 = H(a, (pk0, pk1, R0, R1)). Covers deterministic and randomized provers for both \
    branches, special-HVZK simulator, exact completeness for b = false and b = true, fixed- and \
    adaptive-statement soundness experiments/games, and (T + 1)-query bounds. Soundness games \
    model plain language-membership soundness (pk0, pk1 not in span F {g}), which is vacuous in a \
    1D/prime-order cyclic group G = <g> and requires a proper submodule span F {g} != top; \
    knowledge soundness (PoK / witness extraction) is not established. The salt a is modeled as \
    an experiment/verifier-sampled CRS independent of preprocessing (not prover-chosen)."

register_result "airom-salted-or-proof-zk" where
  title := "Exact witness indistinguishability and special HVZK for salted OR-proofs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedORProof.orWiGame_false_eq_true,
    Cslib.Crypto.AIROM.SaltedORProof.advantage_orWiGame_eq_zero,
    Cslib.Crypto.AIROM.SaltedORProof.prob_orProve_false_eq_true,
    Cslib.Crypto.AIROM.SaltedORProof.orHvzkRealGame_false_eq_sim,
    Cslib.Crypto.AIROM.SaltedORProof.orHvzkRealGame_true_eq_sim,
    Cslib.Crypto.AIROM.SaltedORProof.advantage_orHvzk_false_eq_zero,
    Cslib.Crypto.AIROM.SaltedORProof.advantage_orHvzk_true_eq_zero
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedORProof.prob_orProveWithChallenge_false_eq_orSim,
    Cslib.Crypto.AIROM.SaltedORProof.prob_orProveWithChallenge_true_eq_orSim,
    Cslib.Crypto.AIROM.SaltedORProof.prob_orTranscriptVerify_orSim
  ]
  review := .recorded
  scope := "Unconditional exact witness indistinguishability (honest proof distribution using sk0 \
    equals honest proof distribution using sk1 for every fixed oracle H and salt a whenever both \
    witnesses exist, with zero Game.advantage and identical event probabilities) and exact special \
    HVZK (interactive honest prover matches orSim for every fixed challenge c and both witness \
    branches, without assuming injectivity of k |-> k * g). Non-interactive programmable-RO \
    zero-knowledge (NIZK / AI-ROM ZK against adversaries with RO queries and/or preprocessing \
    advice) is not proved; only exact fixed-oracle WI of the non-interactive prover and exact \
    special HVZK of the underlying interactive Sigma protocol are established."

register_result "airom-salted-or-proof-bfrom-soundness" where
  title := "Unconditional BF-ROM soundness bounds for salted 1-out-of-2 Schnorr OR-proofs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedORProof.unique_challenge_of_not_inSpan,
    Cslib.Crypto.AIROM.SaltedORProof.unique_or_challenge_of_not_inSpan,
    Cslib.Crypto.AIROM.SaltedORProof.bfrom_saltedOrAdaptiveSoundness_le,
    Cslib.Crypto.AIROM.SaltedORProof.bfrom_saltedOrSoundness_le
  ]
  review := .recorded
  scope := "Unconditional adaptive and fixed-statement BF-ROM soundness bounds for salted \
    1-out-of-2 Schnorr OR-proofs: unique bad challenge when neither pk0 nor pk1 lies in the \
    F-span of g, yielding P / |Salt| + (T + 1) / |F| for every P-bit-fixing oracle and T-query \
    adversary. Covers only plain language-membership soundness (pk0, pk1 not in span F {g}), \
    which is vacuous in a 1D/prime-order cyclic group G = <g> and requires a strictly larger \
    ambient F-module (span F {g} != top); knowledge soundness / witness extraction (forking lemma \
    or PoK) is not established. Assumes the salt a is sampled uniformly by the experiment/verifier \
    independently of preprocessing (not chosen by the prover)."

register_result "airom-salted-or-proof-airom-bounds" where
  title := "Concrete and asymptotic AI-ROM soundness bounds for salted OR-proofs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedORProof.airom_saltedOrAdaptiveSoundness_le,
    Cslib.Crypto.AIROM.SaltedORProof.airom_saltedOrAdaptiveSoundness_le_two,
    Cslib.Crypto.AIROM.SaltedORProof.airom_saltedOrAdaptiveSoundness_zero_le,
    Cslib.Crypto.AIROM.SaltedORProof.airom_saltedOrSoundness_le,
    Cslib.Crypto.AIROM.SaltedORProof.airom_saltedOrSoundness_le_two,
    Cslib.Crypto.AIROM.SaltedORProof.airom_saltedOrSoundness_zero_le,
    Cslib.Crypto.AIROM.SaltedORProof.negligible_airom_saltedOrAdaptiveSoundness,
    Cslib.Crypto.AIROM.SaltedORProof.negligible_airom_saltedOrSoundness
  ]
  review := .recorded
  scope := "Concrete (S, T)-AI-ROM soundness lifts via airom_to_bfrom_search_of_le and \
    airom_to_bfrom_search_two_of_le, junk-free S = 0 pure-ROM corollaries ((T + 1) / |F|), and \
    sharp Filter.Eventually Negligible lifts via airom_saltedOrAdaptiveSoundness_le_two requiring \
    PolynomiallyBounded T, Negligible (S n / |Salt n|), and Negligible (1 / |F n|) (no redundant \
    2 ^ n <= |Salt n| assumption). Includes closed T = 1 concrete (ZMod 257) and asymptotic \
    non-vacuity witnesses in Bounds.lean. Covers only plain language-membership soundness (pk0, \
    pk1 not in span F {g}), which is vacuous in a 1D/prime-order cyclic group G = <g> and \
    requires span F {g} != top; knowledge soundness / witness extraction (PoK) is not \
    established. Assumes the salt a is sampled uniformly by the experiment/verifier independently \
    of preprocessing (not chosen by the prover)."

register_result "airom-salted-or-proof-unsalted-separation" where
  title := "Unsalted preprocessing soundness break and salted separation for OR-proofs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedORProof.succProbability_unsaltedOrSoundnessAdversary_eq,
    Cslib.Crypto.AIROM.SaltedORProof.succProbability_unsaltedOrAdaptiveSoundnessAdversary_eq,
    Cslib.Crypto.AIROM.SaltedORProof.salted_vs_unsalted_or_soundness_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedORProof.isQueryBounded_unsaltedOrSoundnessAdversary,
    Cslib.Crypto.AIROM.SaltedORProof.isQueryBounded_unsaltedOrAdaptiveSoundnessAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing soundness breakers (unsaltedOrSoundnessAdversary and \
    unsaltedOrAdaptiveSoundnessAdversary) break unsalted (Salt = Unit) fixed-statement soundness \
    whenever g != 0 and |F| <= 2 ^ S (for any statement (pk0, pk1), hence any false statement \
    pk0, pk1 not in span F {g}) and adaptive soundness whenever g != 0, pk0, pk1 not in \
    span F {g} (hence span F {g} != top), and |F| <= 2 ^ S, with exact probability \
    1 - (1 - 1 / |F|) ^ |F|. Yields the concrete ZMod 17 separation witness \
    salted_vs_unsalted_or_soundness_separation over G = ZMod 17 x ZMod 17 with g = (1, 0) and \
    pk0 = pk1 = (0, 1) (> 1 / 2 unsalted vs < 1 / 4 with Salt = BitString 12 at S = 5, T = 0)."
