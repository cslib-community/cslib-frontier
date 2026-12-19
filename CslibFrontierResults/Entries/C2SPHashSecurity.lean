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
      locator := "v1.0.0, Sections 2.4, 3.1, 4.1–4.4, and 5.1" }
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
    injective polynomial-time parent pairing pairCV. Wires Blake3Tree.extractTreeCollision into \
    Cslib.Crypto.collisionGameFor over strict canonical PartialDecoder encodings for both \
    multi-mode (key, mode, chunks) and fixed-(key, mode) queries with zero probability loss and a \
    strict-PPT reduction certificate (isPPTOn_blake3ToCompressCollisionFinder). Counters are \
    modeled in ℕ (exact on inputs below 2^64 bytes) and the 7-round ChaCha permutation is \
    abstracted by compress."

register_result "blake3-keyed-prf-mac-security" where
  title := "Keyed-hash PRF and EUF-CMA MAC security reductions for BLAKE3 tree mode"
  topic := "cryptography"
  sources := [
    { paper := C2SPBLAKE3,
      theorem := "Keyed hashing mode (Mode.keyedHash) PRF and MAC security",
      locator := "v1.0.0, Sections 1.3, 2.4, and 4.1–4.4" },
    { paper := BonehShoup2023,
      theorem := "Theorems 6.2 and 7.7 (PRF-to-MAC and Hash-then-PRF)",
      locator := "v0.6, Section 6.3, p. 224; Section 7.3, pp. 262–265" }
  ]
  theorems := [
    Blake3.prfAdvantage_blake3Keyed_le,
    Blake3.succProbability_blake3MacEufCmaGame_le,
    Blake3.succProbability_blake3MacEufCmaGame_le_rootPRF_add_crhf,
    Blake3.treeRoot_splitCompress_eq
  ]
  corollaries := [
    Blake3.isOraclePPTOn_blake3ToRootPRFAdversary,
    Blake3.isPPTOn_blake3SubtreeCollisionFinder,
    Blake3.isOraclePPTOn_blake3MacToPRFDistinguisher,
    Blake3.blake3_concrete_nonvacuous_witness
  ]
  review := .recorded
  scope := "Split-compression / domain-separated hash-then-PRF model for keyed BLAKE3 \
    (Mode.keyedHash): non-root tree evaluation calls compressNonRoot strictly on inputs with \
    flags &&& flagRoot = 0#32, while the final root call evaluates \
    compressRoot k (o.toRootInput 0) under a uniform root key k in [Fintype RootKey] into \
    [Fintype CV] (strictly disjoint from every non-root call by rootInput_flags_ne_nonRoot, and \
    agreeing identically with treeRoot on split compressions by treeRoot_splitCompress_eq). Proves \
    concrete game-hopping bounds with strict PPT/oracle-PPT reduction certificates for root-PRF + \
    non-root subtree CRHF, PRF-to-MAC EUF-CMA with 1 / Fintype.card CV guessing loss, and their \
    end-to-end composition, plus a concrete BitString 4 witness (1/16 < 1). Collapsing independent \
    root and non-root keys into a single key without a related-key compression assumption is \
    outside scope."

register_result "blake3-multimode-domain-separation-prf" where
  title := "Multi-mode keyed domain-separation PRF security for BLAKE3"
  topic := "cryptography"
  sources := [
    { paper := C2SPBLAKE3,
      theorem := "Cross-mode domain separation across keyedHash, deriveKeyContext, and \
        deriveKeyMaterial",
      locator := "v1.0.0, Sections 1.3, 2.4, and 4.1–4.4" },
    { paper := BonehShoup2023,
      theorem := "Theorem 7.7 (Hash-then-PRF)",
      locator := "v0.6, Section 7.3, pp. 262–265" }
  ]
  theorems := [
    Blake3.prfAdvantage_blake3MultiMode_le,
    Blake3.extractNonRootSubtreeCollision_spec
  ]
  corollaries := [
    Blake3.isOraclePPTOn_blake3MultiModeToRootPRFAdversary,
    Blake3.isPPTOn_blake3MultiModeSubtreeCollisionFinder
  ]
  review := .recorded
  scope := "Joint multi-mode PRF game serving KeyedModeQuery queries across all three keyed \
    BLAKE3 modes (keyedHash, deriveKeyContext, deriveKeyMaterial) under the same single root-PRF \
    oracle compressRoot. Exploits rootInput_flags_ne_of_mode_ne and \
    extractNonRootSubtreeCollision_spec to bound the joint multi-mode PRF advantage by the same \
    single-oracle rootPRFAdvantage plus non-root compressNonRoot collision probability (zero \
    cross-mode leakage), with strict PPT/oracle-PPT reduction certificates."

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

register_result "sequencemac-prf-eufcma-security" where
  title := "Hash-then-PRF and EUF-CMA MAC security reductions for SequenceMAC"
  topic := "cryptography"
  sources := [
    { paper := C2SPSequenceHash,
      theorem := "SequenceMAC PRF and EUF-CMA unforgeability",
      locator := "v1.0.0, Sections 'Header blocks' and \
        'SequenceHash and SequenceMAC specification'" },
    { paper := BonehShoup2023,
      theorem := "Theorems 6.2 and 7.7 (PRF-to-MAC and Hash-then-PRF)",
      locator := "v0.6, Section 6.3, p. 224; Section 7.3, pp. 262–265" }
  ]
  theorems := [
    SequenceHash.prfAdvantage_sequenceMAC_le,
    SequenceHash.succProbability_sequenceMACEufCmaGame_le,
    SequenceHash.succProbability_sequenceMACEufCmaGame_le_outerPRF_add_crhf,
    SequenceHash.sequenceMAC_eq_outerBody
  ]
  corollaries := [
    SequenceHash.extractSequenceMACInnerCollision_spec,
    SequenceHash.isOraclePPTOn_sequenceMACToOuterPRFAdversary,
    SequenceHash.isPPTOn_sequenceMACInnerCollisionFinder,
    SequenceHash.isOraclePPTOn_sequenceMACForgerToPRFDistinguisher,
    SequenceHash.sequenceMAC_concrete_nonvacuous_witness
  ]
  review := .recorded
  scope := "Two-key NMAC / hash-then-PRF model for SequenceMAC: (HInner, keyInner) computes \
    sequenceMACOuterBody and an independent uniform outer key evaluates outerF into \
    [Fintype Digest] (matching sequenceMAC identically on the diagonal keyOuter = keyInner for \
    ≥ 32-byte keys by sequenceMAC_eq_outerBody, with strict inner-vs-outer disjointness via \
    extractSequenceMACInnerCollision_spec and innerInput_ne_outerInput). Proves concrete \
    game-hopping bounds with strict PPT/oracle-PPT reduction certificates for outer-PRF + inner \
    CRHF, PRF-to-MAC EUF-CMA with 1 / Fintype.card Digest guessing loss, their end-to-end \
    composition, and a concrete BitString 4 witness (1/16 < 1). Collapsing independent inner and \
    outer keys into one key without a related-key/KDF PRF assumption is outside scope."
