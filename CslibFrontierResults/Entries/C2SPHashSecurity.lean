/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.Hash.Blake3Security
import CslibFrontier.Crypto.Protocols.Hash.SequenceHashSecurity

/-!
# Collected results: Probabilistic security games for C2SP BLAKE3 and SequenceHash/SequenceMAC
-/

open Cslib.Crypto.Protocols.Hash

register_result "blake3-tree-crhf-security" where
  title := "Collision-resistance game reduction for BLAKE3 binary tree hashing mode"
  topic := "cryptography"
  sources := [
    { paper := C2SPBLAKE3,
      theorem := "Tree hashing mode collision resistance (multi-mode and fixed-mode)",
      locator := "Sections 1.1–1.3, 2.4, 3.1, 4.1–4.3, and 5.1" }
  ]
  theorems := [
    Blake3.succProbability_blake3CollisionGame_le,
    Blake3.succProbability_blake3FixedModeCollisionGame_le,
    Blake3.collisionResistantForOn_blake3Tree,
    Blake3.collisionResistantForOn_blake3FixedMode
  ]
  corollaries := [
    Blake3.isPPTOn_blake3ToCompressCollisionFinder
  ]
  review := .recorded
  scope := "Parameterized by an abstract chaining-value carrier CV, block carrier Block, \
    polynomial-time compression family compress with polynomial CV length bound cvBound, and \
    polynomial-time parent pairing pairCV that is injective on compress outputs \
    (directly instantiating raw fixed-length concatenation l ++ r as well as globally injective \
    pairings). Wires Blake3Tree.extractTreeCollision into Cslib.Crypto.collisionGameFor over \
    strict canonical PartialDecoder encodings for both multi-mode (key, mode, chunks) and \
    fixed-(key, mode) queries with zero probability loss and a strict-PPT reduction certificate \
    (isPPTOn_blake3ToCompressCollisionFinder). Counters are modeled in ℕ (exact on inputs below \
    2^64 bytes) and the 7-round ChaCha permutation is abstracted by compress."

register_result "sequencehash-crhf-security" where
  title := "Collision-resistance game reductions for SequenceFunction, SequenceHash, and \
    cross-mode SequenceHash/SequenceMAC"
  topic := "cryptography"
  sources := [
    { paper := C2SPSequenceHash,
      theorem := "SequenceFunction, SequenceHash, and cross-mode collision resistance",
      locator := "v1.0.0, Sections 'Function indicators', 'Header blocks', and \
        'SequenceHash and SequenceMAC specification'" }
  ]
  theorems := [
    SequenceHash.succProbability_sequenceCollisionGame_le,
    SequenceHash.succProbability_sequenceHashCollisionGame_le,
    SequenceHash.succProbability_sequenceHashMACCollisionGame_le,
    SequenceHash.collisionResistantForOn_sequenceFunction,
    SequenceHash.collisionResistantForOn_sequenceHash,
    SequenceHash.collisionResistantForOn_sequenceHashMAC
  ]
  corollaries := [
    SequenceHash.isPPTOn_sequenceToUnderlyingCollisionFinder
  ]
  review := .recorded
  scope := "Parameterized by a polynomial-time HashSpec family H with fixed output length \
    (∀ x, (H d).hash x |>.length = (H d).digestLen) and (H d).digestLen ≤ (H d).blockSize. Wires \
    extractSequenceCollision into Cslib.Crypto.collisionGameFor over strict canonical \
    PartialDecoder encodings for generalized SequenceFunction, SequenceHash, and combined \
    cross-mode SequenceHash/SequenceMAC games with zero probability loss and a strict-PPT \
    reduction certificate (isPPTOn_sequenceToUnderlyingCollisionFinder)."
