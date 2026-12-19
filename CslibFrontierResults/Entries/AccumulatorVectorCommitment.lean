/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.Accumulator.Basic
import CslibFrontier.Crypto.Primitives.Accumulator.VectorCommitment

/-!
# Collected results: Dynamic/universal accumulators, vector commitments, and Verkle trees
-/

open Cslib.Crypto.Primitives.Accumulator

register_result "dynamic-universal-accumulator-updates-and-soundness" where
  title := "Dynamic and universal accumulators: set-oblivious GUO/RSA witness updates and \
    concrete soundness reductions"
  topic := "cryptography"
  sources := [
    { paper := BenalohDeMare1993, theorem := unverified, locator := unverified },
    { paper := CamenischLysyanskaya2002, theorem := unverified, locator := unverified },
    { paper := LiLiXue2007, theorem := unverified, locator := unverified },
    { paper := BonehBunzFisch2019, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := "§10.9 GUO accumulator", locator := "§10.9, pp. 421–423" }
  ]
  theorems := [
    UniversalAccumulator.succProbability_memSoundnessGame_le_universalSoundnessGame,
    guoVerifySubset_updateMemOnAdd,
    guoVerifySubset_updateMemOnDelete,
    guoVerifyNonMem_updateNonMemOnAdd,
    guoVerifyNonMem_updateNonMemOnDelete,
    succProbability_guoUniversalAccumulator_universalSoundnessGame_le,
    succProbability_merkleDynamicAccumulator_memSoundnessGame_le
  ]
  review := .recorded
  scope := "Formalizes dynamic and universal cryptographic accumulator interfaces, canonical \
    Game-based membership soundness and universal contradiction-freeness experiments, \
    set-oblivious GUO/RSA membership and non-membership dynamic witness updates on addition and \
    deletion, concrete algebraic Strong-RSA root extraction from universal contradictions, and \
    deterministic hash-collision extraction for a domain-separated Merkle-tree dynamic \
    accumulator. Concrete bounds hold for arbitrary (even unbounded) adversaries in ℝ≥0 without \
    PPT runtime certificates; uniform strict-PPT computational security lives in \
    GUOAccumulator/Security.lean and MerkleTree/Binding.lean."

register_result "vector-subvector-commitments-and-verkle-trees" where
  title := "Vector commitments, KZG subvector commitments, and 2-level Verkle tree position binding"
  topic := "cryptography"
  sources := [
    { paper := CatalanoFiore2013, theorem := unverified, locator := unverified },
    { paper := KateZaveruchaGoldberg2010, theorem := unverified, locator := unverified },
    { paper := BonehBunzFisch2019, theorem := unverified, locator := unverified },
    { paper := Kuszmaul2019, theorem := unverified, locator := unverified },
    { paper := BonehShoup2023, theorem := "§8.9 Merkle trees", locator := "§8.9" }
  ]
  theorems := [
    VectorCommitment.verify_updateCommit_updateOpen,
    succProbability_merkleVC_positionBindingGame_le,
    catalanoFioreVC_statelessUpdateCorrect,
    succProbability_catalanoFioreVC_positionBindingGame_le,
    kzgSubvectorVC_subvectorCorrect,
    kzgSubvectorVC_statelessUpdateCorrect,
    succProbability_kzgSubvectorVC_positionBindingGame_le,
    VerkleTree.succProbability_positionBindingGame_le,
    VerkleTree.succProbability_positionBindingGame_le_homogeneous
  ]
  review := .recorded
  scope := "Formalizes updatable vector commitments, batch subvector commitments, and 2-level \
    Verkle trees over shared-parameter node VCs, with canonical Game-based position-binding and \
    subvector-binding experiments. Instantiates Merkle-tree VCs (with collision extraction), \
    Catalano–Fiore fixed-group VCs (with stateless updates and algebraic prime-exponent root \
    extraction), KZG Lagrange-basis subvector commitments (with single/multi-point completeness, \
    stateless Lagrange-basis updates, algebraic 1-SDH trapdoor extraction, and multi-point \
    equivocation relation), and 2-level Verkle trees (with union-bound and tight homogeneous \
    position-binding reductions to node VCs). Concrete game bounds hold for arbitrary adversaries \
    without PPT certificates; uniform strict-PPT computational binding lives in \
    MerkleTree/Binding.lean, CatalanoFioreVC/RSA.lean, and KZG/Security.lean."
