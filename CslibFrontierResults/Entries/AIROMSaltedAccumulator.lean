/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedAccumulator

/-!
# Collected results: salted hash-tree accumulator soundness in `BF-ROM` and `AI-ROM`
-/

register_result "airom-salted-accumulator-core" where
  title := "Salted interval-partition hash-tree accumulator model, completeness, and collision \
    extraction"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAccumulator.verifyMemPure_proveMem,
    Cslib.Crypto.AIROM.SaltedAccumulator.verifyNonMemPure_proveNonMem,
    Cslib.Crypto.AIROM.SaltedAccumulator.isCollision_extractAccCollision
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedAccumulator.steps_length_proveMem_le,
    Cslib.Crypto.AIROM.SaltedAccumulator.steps_length_proveNonMem_le
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) of a salted, \
    domain-separated interval-partition hash-tree universal accumulator over a random oracle \
    H : Salt x AccInput Elem Out -> Out. Proves completeness and witness-length bounds (<= |S|) \
    for both membership and non-membership proofs, and deterministic salt-a collision extraction \
    from contradictory accepted openings."

register_result "airom-salted-accumulator-target-bounds" where
  title := "Sharp BF-ROM and AI-ROM target-digest soundness bounds for a salted hash-tree \
    accumulator"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAccumulator.bfrom_saltedAccTargetPreimage_le,
    Cslib.Crypto.AIROM.SaltedAccumulator.bfrom_saltedAccTargetMem_le,
    Cslib.Crypto.AIROM.SaltedAccumulator.bfrom_saltedAccTargetNonMem_le,
    Cslib.Crypto.AIROM.SaltedAccumulator.airom_saltedAccTargetPreimage_le,
    Cslib.Crypto.AIROM.SaltedAccumulator.airom_saltedAccTargetMem_le,
    Cslib.Crypto.AIROM.SaltedAccumulator.airom_saltedAccTargetNonMem_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedAccumulator.airom_saltedAccTargetPreimage_le_two,
    Cslib.Crypto.AIROM.SaltedAccumulator.airom_saltedAccTargetMem_le_two,
    Cslib.Crypto.AIROM.SaltedAccumulator.airom_saltedAccTargetNonMem_le_two
  ]
  review := .recorded
  scope := "Original formalization proving sharp (P, T)-BF-ROM target-digest soundness bounds \
    P / (|Salt| * |Out|) + (T + maxDepth + 1) / |Out| (covering P = 0 and T = 0) for preimage, \
    membership, and non-membership forgery, together with (S, T)-AI-ROM presampling lifts valid \
    for arbitrary real slack."

register_result "airom-salted-accumulator-collision-bounds" where
  title := "BF-ROM and AI-ROM universal and fixed-set soundness bounds for a salted hash-tree \
    accumulator"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAccumulator.bfrom_saltedAccUniversal_le,
    Cslib.Crypto.AIROM.SaltedAccumulator.bfrom_saltedAccSetMem_le,
    Cslib.Crypto.AIROM.SaltedAccumulator.bfrom_saltedAccSetNonMem_le,
    Cslib.Crypto.AIROM.SaltedAccumulator.airom_saltedAccUniversal_le,
    Cslib.Crypto.AIROM.SaltedAccumulator.airom_saltedAccSetMem_le,
    Cslib.Crypto.AIROM.SaltedAccumulator.airom_saltedAccSetNonMem_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedAccumulator.airom_saltedAccUniversal_le_two,
    Cslib.Crypto.AIROM.SaltedAccumulator.airom_saltedAccSetMem_le_two,
    Cslib.Crypto.AIROM.SaltedAccumulator.airom_saltedAccSetNonMem_le_two
  ]
  review := .recorded
  scope := "Original formalization proving universal and fixed-set (P, T)-BF-ROM soundness bounds \
    via deterministic reduction through extractAccCollision to \
    SaltedCollision.bfrom_saltedRoCollision_le, together with (S, T)-AI-ROM presampling lifts \
    valid for arbitrary real slack."

register_result "airom-salted-accumulator-soundness" where
  title := "Asymptotic AI-ROM soundness and unsalted separation for a salted hash-tree \
    accumulator"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAccumulator.negligible_airom_saltedAccTargetPreimage,
    Cslib.Crypto.AIROM.SaltedAccumulator.negligible_airom_saltedAccTargetMem,
    Cslib.Crypto.AIROM.SaltedAccumulator.negligible_airom_saltedAccTargetNonMem,
    Cslib.Crypto.AIROM.SaltedAccumulator.negligible_airom_saltedAccUniversal,
    Cslib.Crypto.AIROM.SaltedAccumulator.succProbability_unsaltedAccTargetMem_ge,
    Cslib.Crypto.AIROM.SaltedAccumulator.succProbability_unsaltedAccSetMemEmpty_ge,
    Cslib.Crypto.AIROM.SaltedAccumulator.succProbability_unsaltedAccUniversal_eq_one,
    Cslib.Crypto.AIROM.SaltedAccumulator.salted_vs_unsalted_accumulator_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedAccumulator.half_le_succProbability_unsaltedAccTargetMem
  ]
  review := .recorded
  scope := "Original formalization proving asymptotic Negligible AI-ROM soundness theorems with \
    Filter.Eventually hypotheses including tight S lam * 2 ^ lam <= |Salt lam| * |Out lam| scaling \
    (admitting canonical lam-bit salt and output even at S = 0 or S = 2 ^ lam), zero-query \
    unsalted (Salt = Unit) preprocessing attacks (target-digest membership, empty-set membership, \
    and probability-1 universal break), and a concrete separation witness on Elem = Fin 16, \
    Out = BitString 4, S = 64, maxDepth = 0, T = 0 (>= 1/2 unsalted vs < 1/4 for \
    Salt = BitString 8)."
