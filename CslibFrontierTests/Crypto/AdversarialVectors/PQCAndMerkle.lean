/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.Falcon.Compression
public import CslibFrontier.Crypto.Computational.MerkleTree
public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204.Encoding
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.CiphertextEncoding
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Compress
public import CslibFrontier.Crypto.Primitives.SLHDSA.Address
public import CslibFrontier.Crypto.Primitives.SLHDSA.WOTS.Digits
public import CslibFrontier.Crypto.Protocols.FAEST.Challenge

/-!
# Wycheproof-style adversarial edge-case vectors: post-quantum schemes and Merkle trees

Kernel-checked adversarial edge-case theorems for FIPS 203 ML-KEM, FIPS 204 ML-DSA, FIPS 205
SLH-DSA, Falcon v1.2, FAEST v3, and Merkle-tree openings, covering all six Wycheproof failure
categories:

1. **Non-canonical lengths & malformed encodings:** ML-KEM width-12 non-canonical coefficients
   `3329` and `4095` rejected by `IsCanonical width12` despite colliding under raw `byteDecode`;
   ML-DSA-44/65/87 `HintBitUnpack` (`unpackHint`) rejecting non-monotone endpoints, over-limit
   weight, unsorted/duplicate hint indices, and nonzero padding bytes; SLH-DSA `Address.WellFormed`
   rejecting malformed padding words across all six constrained address types; and Merkle
   trailing-empty-leaf ambiguity.
2. **Truncated & oversized inputs:** ML-DSA-44/65/87 `unpackHint` (`83`/`85`, `60`/`62`, `82`/`84`
   bytes) and ML-DSA-44 `sigDecode` (`2419`/`2421` bytes) rejection, SLH-DSA `Base2bInput`
   byte-truncation rejection, Falcon byte-capacity truncation (`2` vs. `3` bytes), and FAEST
   out-of-range repetition index rejection.
3. **Empty / zero / all-ones edge cases:** all-zero and all-`0xff` ML-KEM encodings, empty all-zero
   and max-weight (`ω = 80`) ML-DSA hints, all-zero (`checksum = 480`) and all-`0xff`
   (`checksum = 0`) WOTS+ messages, and Falcon zero-coefficient encoding.
4. **1-bit & 1-byte tamper / avalanche checks:** ML-KEM 1-bit noise-budget flip (`832` vs. `833`),
   SLH-DSA WOTS+ 1-bit checksum shift (`480` → `479`), FAEST single-bit grinding-suffix tamper
   rejection, and Merkle leaf/path 1-bit tamper rejection plus `extractMerkleCollision`.
5. **Domain-separation & framing collision attacks:** SLH-DSA `Address.setTypeAndClear` stale-word
   clearing and cross-type separation, and the classic Merkle internal-node-as-leaf second-preimage
   attack when path length is unpinned.
6. **Boundary overflows & modular wraparound:** ML-KEM `compress` modulo-`2 ^ d` wraparound at
   `q - 1 = 3328`, SLH-DSA compressed-address collisions at `layer = 256` and `tree = 2 ^ 64`,
   Falcon `±2047` vs. `±2048` range rejection and `127` → `128` unary spill, and Merkle position
   wraparound modulo `2 ^ d`.
-/

public section

namespace CslibFrontierTests.Crypto.AdversarialVectors.PQCAndMerkle

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM Cslib.Crypto.MLDSA.FIPS204
open Cslib.Crypto.SLHDSA Cslib.Crypto.SLHDSA.WOTS Cslib.Crypto.Falcon Cslib.Crypto.FAEST
open Turing.MultiTapeTM

/-! ## FIPS 203 ML-KEM non-canonical encodings and compression boundaries -/

/-- Width-12 byte string encoding raw first coefficient `3329 = q` (non-canonical: `0x01`, `0x0d`,
then zeros). -/
def mlkemNonCanon3329 : EncodedBytes width12 := fun r =>
  if r.val = 0 then 0x01 else if r.val = 1 then 0x0d else 0

/-- All-`0xff` width-12 byte string whose raw 12-bit fields equal `4095 ≥ 3329`. -/
def mlkemAllOnes12 : EncodedBytes width12 := fun _ => 0xff

/-- FIPS 203 Section 7.2 non-canonical key check: raw coefficient `3329 = q` is rejected by
`IsCanonical width12`, yet raw `byteDecode` silently reduces it to `0`, colliding with the all-zero
canonical encoding. -/
theorem mlkem_width12_nonCanonical_3329_rejected_and_collides :
    rawCoefficient width12 mlkemNonCanon3329 0 = 3329 ∧
      ¬ IsCanonical width12 mlkemNonCanon3329 ∧
      byteDecode width12 mlkemNonCanon3329 0 = 0 := by
  have hraw : rawCoefficient width12 mlkemNonCanon3329 0 = 3329 := by decide +kernel
  refine ⟨hraw, ?_, ?_⟩
  · rw [isCanonical_width12_iff]
    intro h
    have h0 := h 0
    omega
  · rw [byteDecode, hraw]
    change (3329 : ZMod 3329) = 0
    decide

/-- All-`0xff` width-12 bytes have raw field `4095`, fail `IsCanonical width12`, and reduce silently
to `4095 mod 3329 = 766` under `byteDecode`. -/
theorem mlkem_width12_allOnes_4095_rejected_and_collides :
    rawCoefficient width12 mlkemAllOnes12 0 = 4095 ∧
      ¬ IsCanonical width12 mlkemAllOnes12 ∧
      byteDecode width12 mlkemAllOnes12 0 = (766 : ZMod 3329) := by
  have hraw : rawCoefficient width12 mlkemAllOnes12 0 = 4095 := by decide +kernel
  refine ⟨hraw, ?_, ?_⟩
  · rw [isCanonical_width12_iff]
    intro h
    have h0 := h 0
    omega
  · rw [byteDecode, hraw]
    change (4095 : ZMod 3329) = 766
    decide

/-- The maximum valid coefficient `3328 = q - 1` produced by `byteEncode width12` is canonical and
round-trips cleanly, and every exact-length width-10 byte string (including all-`0xff`) is
unconditionally canonical. -/
theorem mlkem_width12_boundary_3328_and_width10_canonical :
    let f : Coefficients width12 := fun i => if i = 0 then (3328 : ZMod 3329) else 0
    IsCanonical width12 (byteEncode width12 f) ∧
      byteDecode width12 (byteEncode width12 f) 0 = (3328 : ZMod 3329) ∧
      IsCanonical width10 (fun _ => 0xff) :=
  ⟨byteEncode_isCanonical width12 _, by
      rw [byteDecode_byteEncode]
      rfl,
    isCanonical_of_le_eleven width10 (by decide) _⟩

/-- FIPS 203 `Compress_1` decision thresholds around `q / 4` (`832` vs. `833`) and `3q / 4`
(`2496` vs. `2497`), plus modulo-2 wraparound at `q - 1 = 3328`. -/
theorem mlkem_compress1_thresholds_and_wraparound :
    compress 3329 1 0 = 0 ∧
      compress 3329 1 832 = 0 ∧
      compress 3329 1 833 = 1 ∧
      compress 3329 1 1665 = 1 ∧
      compress 3329 1 2496 = 1 ∧
      compress 3329 1 2497 = 0 ∧
      compress 3329 1 3328 = 0 := by
  decide

/-- Exact 1-bit ML-KEM decryption noise-budget boundary: adding centered error `+832` preserves bit
`0` (`0 + 832 ↦ 0`), whereas `+833` causes a bit flip (`0 + 833 ↦ 1`); subtracting `832` preserves
bit `1` (`1665 - 832 = 833 ↦ 1`), whereas subtracting `833` flips bit `1` to `0`. -/
theorem mlkem_compress1_noise_budget_flip_boundary :
    decompress 3329 1 0 = 0 ∧
      decompress 3329 1 1 = 1665 ∧
      compress 3329 1 (decompress 3329 1 0 + 832) = 0 ∧
      compress 3329 1 (decompress 3329 1 0 + 833) = 1 ∧
      compress 3329 1 (decompress 3329 1 1 - 832) = 1 ∧
      compress 3329 1 (decompress 3329 1 1 - 833) = 0 := by
  decide

/-- Higher-width compression wraparound (`d = 4, 10`): `3328 = q - 1` wraps modulo `2 ^ d` to `0`,
and `compress 3329 d` is a left inverse of `decompress 3329 d` while compression itself is lossy. -/
theorem mlkem_compress4_compress10_wraparound :
    compress 3329 4 3328 = 0 ∧
      compress 3329 10 3328 = 0 ∧
      compress 3329 4 (decompress 3329 4 15) = 15 ∧
      decompress 3329 4 (compress 3329 4 3328) = 0 := by
  decide

/-- Standardized FIPS 203 ML-KEM ciphertext wire lengths (`768`, `1088`, `1568` bytes). -/
theorem mlkem_standard_ciphertext_wire_lengths :
    ciphertextByteLength mlkem512 (Or.inl rfl) = 768 ∧
      ciphertextByteLength mlkem768 (Or.inr (Or.inl rfl)) = 1088 ∧
      ciphertextByteLength mlkem1024 (Or.inr (Or.inr rfl)) = 1568 :=
  ⟨rfl, rfl, rfl⟩

/-! ## FIPS 204 ML-DSA-44 `HintBitUnpack` and `sigDecode` adversarial parsing -/

/-- ML-DSA-44 `unpackHint` (exact wire length `80 + 4 = 84` bytes) rejects empty, 1-byte truncated
(`83` bytes), and 1-byte oversized (`85` bytes) inputs. -/
theorem mldsa44_unpackHint_length_boundaries_rejected :
    unpackHint .mlDSA44 [] = none ∧
      unpackHint .mlDSA44 (List.replicate 83 0) = none ∧
      unpackHint .mlDSA44 (List.replicate 85 0) = none := by
  decide

/-- ML-DSA-44 `unpackHint` rejects non-monotone row endpoints (`end[0] = 2 > end[1] = 1`) and
endpoints exceeding `ω = 80` (`81` and `255`). -/
theorem mldsa44_unpackHint_nonMonotone_and_overLimit_rejected :
    let nonMono : List Byte := [0x01, 0x02] ++ List.replicate 78 0 ++ [2, 1, 1, 1]
    let over81 : List Byte := List.replicate 80 0 ++ [0, 0, 0, 81]
    let over255 : List Byte := List.replicate 80 0 ++ [0, 0, 0, 255]
    unpackHint .mlDSA44 nonMono = none ∧
      unpackHint .mlDSA44 over81 = none ∧
      unpackHint .mlDSA44 over255 = none := by
  decide

/-- ML-DSA-44 `unpackHint` rejects unsorted (`[10, 5]`) and duplicate (`[5, 5]`) hint indices within
a polynomial row. -/
theorem mldsa44_unpackHint_unsorted_and_duplicate_rejected :
    let unsorted : List Byte := [10, 5] ++ List.replicate 78 0 ++ [2, 2, 2, 2]
    let dup : List Byte := [5, 5] ++ List.replicate 78 0 ++ [2, 2, 2, 2]
    unpackHint .mlDSA44 unsorted = none ∧
      unpackHint .mlDSA44 dup = none := by
  decide

/-- ML-DSA-44 signature-malleability defense: any nonzero padding byte in the unused slots after
`end[k]` is rejected by `unpackHint`. -/
theorem mldsa44_unpackHint_nonzero_padding_rejected :
    let padAfterEmpty : List Byte := [0x01] ++ List.replicate 79 0 ++ [0, 0, 0, 0]
    let padAfterOne : List Byte := [0x07, 0x01] ++ List.replicate 78 0 ++ [1, 1, 1, 1]
    unpackHint .mlDSA44 padAfterEmpty = none ∧
      unpackHint .mlDSA44 padAfterOne = none := by
  decide

/-- Valid ML-DSA-44 `unpackHint` edge cases: all-zero empty hint, single hint at max index `255`
(`0xff`), and exact maximum weight `ω = 80` strictly increasing indices `0..79` are all accepted. -/
theorem mldsa44_unpackHint_valid_edges_accepted :
    let single255 : List Byte := [0xff] ++ List.replicate 79 0 ++ [1, 1, 1, 1]
    let maxWeight80 : List Byte :=
      ((List.range 80).map fun i => (⟨i % 256, Nat.mod_lt _ (by decide)⟩ : Byte)) ++
        [80, 80, 80, 80]
    (unpackHint .mlDSA44 (List.replicate 84 0)).isSome = true ∧
      (unpackHint .mlDSA44 single255).isSome = true ∧
      (unpackHint .mlDSA44 maxWeight80).isSome = true := by
  decide

/-- ML-DSA-44 `sigDecode` rejects empty, 1-byte truncated (`2419`), and 1-byte oversized (`2421`)
signature byte lists (exact ML-DSA-44 length is `2420`). -/
theorem mldsa44_sigDecode_length_rejected :
    sigDecode .mlDSA44 [] = none ∧
      (∀ bs : List Byte, bs.length = 2419 → sigDecode .mlDSA44 bs = none) ∧
      (∀ bs : List Byte, bs.length = 2421 → sigDecode .mlDSA44 bs = none) := by
  refine ⟨by decide, fun bs hbs => ?_, fun bs hbs => ?_⟩
  · simp [sigDecode, digestBytes, hintLimit, Level.params, MLDSA.Params.mldsa44, hbs]
  · simp [sigDecode, digestBytes, hintLimit, Level.params, MLDSA.Params.mldsa44, hbs]

/-! ## FIPS 205 SLH-DSA address well-formedness, compression overflow, and WOTS+ digits -/

/-- `Address.WellFormed` rejects nonzero padding/fixed words across all six constrained FIPS 205
address types (`wotsPK`, `tree`, `forsTree`, `forsRoots`, `wotsPRF`, `forsPRF`). -/
theorem slhdsa_address_malformed_padding_allTypes_rejected :
    ¬ ({ Address.wotsPK 0 0 0 with word6 := 1 }).WellFormed ∧
      ¬ ({ Address.wotsPK 0 0 0 with word7 := 1 }).WellFormed ∧
      ¬ ({ Address.tree 0 0 0 0 with word5 := 1 }).WellFormed ∧
      ¬ ({ Address.forsTree 0 0 0 0 with layerAddress := 1 }).WellFormed ∧
      ¬ ({ Address.forsRoots 0 0 with layerAddress := 1 }).WellFormed ∧
      ¬ ({ Address.forsRoots 0 0 with word6 := 1 }).WellFormed ∧
      ¬ ({ Address.wotsPRF 0 0 0 0 with word7 := 1 }).WellFormed ∧
      ¬ ({ Address.forsPRF 0 0 0 with layerAddress := 1 }).WellFormed ∧
      ¬ ({ Address.forsPRF 0 0 0 with word6 := 1 }).WellFormed := by
  decide

/-- SLH-DSA `setTypeAndClear` clears stale type-dependent payload words (`≠` naive type overwrite),
and distinct FIPS 205 address types produce distinct canonical 256-bit encodings. -/
theorem slhdsa_address_stalePayload_and_domainSeparation :
    let a := Address.wotsHash 1 2 3 4 5
    a.setTypeAndClear .tree ≠ { a with addressType := .tree } ∧
      (Address.wotsHash 0 0 0 0 0).toBits ≠ (Address.wotsPK 0 0 0).toBits ∧
      (Address.tree 0 0 0 0).toBits ≠ (Address.forsTree 0 0 0 0).toBits ∧
      (Address.wotsPRF 0 0 0 0).toBits ≠ (Address.forsPRF 0 0 0).toBits := by
  decide +kernel

/-- Compressed SHA2 address overflow collisions: `layer = 255` fits in 1 byte while `layer = 256`
fails `FitsCompressed` and silently collides with `layer = 0` in `toCompressedBits`; likewise
`tree = 2 ^ 64 - 1` fits in 8 bytes while `tree = 2 ^ 64` fails `FitsCompressed` and silently
collides with `tree = 0`. -/
theorem slhdsa_compressedAddress_overflow_collisions :
    let layer255 : AddressWord := ⟨255, by decide⟩
    let layer256 : AddressWord := ⟨256, by decide⟩
    let treeMax : TreeAddress := ⟨2 ^ 64 - 1, by decide⟩
    let treeOvf : TreeAddress := ⟨2 ^ 64, by decide⟩
    (Address.wotsHash layer255 0 0 0 0).FitsCompressed ∧
      ¬ (Address.wotsHash layer256 0 0 0 0).FitsCompressed ∧
      (Address.wotsHash layer256 0 0 0 0).toCompressedBits =
        (Address.wotsHash 0 0 0 0 0).toCompressedBits ∧
      (Address.wotsHash 0 treeMax 0 0 0).FitsCompressed ∧
      ¬ (Address.wotsHash 0 treeOvf 0 0 0).FitsCompressed ∧
      (Address.wotsHash 0 treeOvf 0 0 0).toCompressedBits =
        (Address.wotsHash 0 0 0 0 0).toCompressedBits := by
  decide +kernel

/-- WOTS+ `Base2bInput` truncation boundary (`[0x0f]` suffices for 2 nibbles but not 3, `[]` fails
for 1 nibble), extreme checksums (`480` on all-zero, `0` on all-`0xff`), and 1-bit tamper dropping
the checksum strictly from `480` to `479`. -/
theorem slhdsa_wots_base2b_truncation_and_checksum_tamper :
    let zeroMsg : Message .bytes16 := fun _ => 0x00
    let oneBitMsg : Message .bytes16 := fun i => if i.val = 0 then 0x01 else 0x00
    let maxMsg : Message .bytes16 := fun _ => 0xff
    ¬ Base2bInput [] 4 1 ∧
      Base2bInput [0x0f] 4 2 ∧
      ¬ Base2bInput [0x0f] 4 3 ∧
      checksum zeroMsg = 480 ∧
      checksum oneBitMsg = 479 ∧
      checksum maxMsg = 0 := by
  decide +kernel

/-! ## Falcon v1.2 compression boundaries and independent candidate rejection -/

/-- One-coefficient toy Falcon verification parameters (`q = 12289`, `squaredNormBound = 10`). -/
def falconOneParams : VerificationParams where
  n := 1
  q := 12289
  squaredNormBound := 10
  q_pos := by decide

/-- Falcon Algorithm 17 unary transition (`127` → `128` adds one unary zero bit for both signs) and
canonical sign bit (`0` positive; `-5` differs from `+5` only in the sign bit). -/
theorem falcon_unary_transition_and_sign_canonical :
    (coefficientCompressionBits 0).head? = some false ∧
      (coefficientCompressionBits (-5)).head? = some true ∧
      (coefficientCompressionBits 5).tail = (coefficientCompressionBits (-5)).tail ∧
      (coefficientCompressionBits 127).length = 9 ∧
      (coefficientCompressionBits 128).length = 10 ∧
      (coefficientCompressionBits (-128)).length = 10 := by
  decide

/-- Falcon reference encoder range and byte-capacity boundaries: `±2047` needs exactly 24 bits (3
bytes), failing a 2-byte buffer, while `±2048` is rejected even with a 100-byte buffer; norm and
compression rejections operate independently in `signingCandidateAccepts`. -/
theorem falcon_range_capacity_and_independent_rejection :
    let c (x : ℤ) : IntegerPolynomial falconOneParams := fun _ => x
    ReferenceCompressible 3 falconOneParams (c 2047) ∧
      ReferenceCompressible 3 falconOneParams (c (-2047)) ∧
      ¬ ReferenceCompressible 2 falconOneParams (c 2047) ∧
      ¬ ReferenceCompressible 100 falconOneParams (c 2048) ∧
      ¬ ReferenceCompressible 100 falconOneParams (c (-2048)) ∧
      signingCandidateAccepts 1 falconOneParams (c 0) (c 0) = false ∧
      signingCandidateAccepts 2 falconOneParams (c 4) (c 0) = false ∧
      signingCandidateAccepts 2 falconOneParams (c 1) (c 0) = true := by
  decide

/-! ## FAEST v3 grinding-suffix tamper and out-of-range index rejection -/

/-- Concrete 12-bit FAEST v3 challenge parameters (`repetitions = 3`, `grindingBits = 4`, so
`nonGrindingBits = 8` with block widths `3, 3, 2`). -/
@[expose] def toyFaestParams : ChallengeParams where
  securityBits := 12
  repetitions := 3
  grindingBits := 4
  grindingBits_le := by decide
  repetitions_pos := by decide
  repetitions_le := by decide

/-- FAEST v3 grinding-suffix tamper and index-range checks: valid zero/all-ones non-grinding
challenges are accepted, flipping any bit in the 4-bit grinding suffix (`bits 8..11`) forces
`grindingAccepted = false`, `decodeChallengeBlock = none`, and `decodeAllChallenge = none`, and
out-of-range repetition index `i = 3` is rejected even when grinding succeeds. -/
theorem faest_grinding_tamper_and_index_rejection :
    let validAllOnes : BitString 12 := fun i => decide (i.val < 8)
    let badGrind8 : BitString 12 := fun i => decide (i.val = 8)
    let badGrind11 : BitString 12 := fun i => decide (i.val = 11)
    grindingAccepted toyFaestParams 0 = true ∧
      grindingAccepted toyFaestParams validAllOnes = true ∧
      (decodeAllChallenge toyFaestParams validAllOnes).isSome = true ∧
      grindingAccepted toyFaestParams badGrind8 = false ∧
      decodeAllChallenge toyFaestParams badGrind8 = none ∧
      decodeChallengeBlock toyFaestParams badGrind11 0 = none ∧
      (decodeChallengeBlock toyFaestParams validAllOnes 2).isSome = true ∧
      decodeChallengeBlock toyFaestParams validAllOnes 3 = none := by
  decide

/-! ## Merkle-tree verifier pitfalls: second-preimage, index wraparound, and extraction -/

/-- Concrete injective bitstring hash prefixing `true` for fast executable Merkle checks. -/
def toyInjHash (_k x : List Bool) : List Bool := true :: x

/-- Concrete 1-bit colliding bitstring hash returning `[x.headD false]` to test extraction. -/
def toyColHash (_k x : List Bool) : List Bool := [x.headD false]

/-- Classic Merkle internal-node-as-leaf second-preimage attack: without domain separation or
pinned path length `d = 1`, the encoded pair of hashed children opens at position `0` with empty
path `[]` to the exact same `merkleRoot` as leaves `[[false], [true]]`. -/
theorem merkle_internalNode_as_leaf_secondPreimage :
    let leaves : List (List Bool) := [[false], [true]]
    let forgedLeaf : List Bool :=
      encProd encBits encBits (toyInjHash [] [false], toyInjHash [] [true])
    forgedLeaf ∉ leaves ∧
      merkleRootOfPath toyInjHash [] forgedLeaf 0 [] = merkleRoot toyInjHash [] leaves := by
  decide

/-- Merkle position-index wraparound: `merkleRootOfPath` reads only the low `path.length` bits of
the position, so out-of-range indices `2` and `4` (`≡ 0 mod 2`) accept leaf `0`'s path against the
root of a depth-1 tree unless the verifier explicitly enforces `i < 2 ^ d`. -/
theorem merkle_position_index_wraparound :
    let leaves : List (List Bool) := [[false], [true]]
    let p0 := merklePath toyInjHash [] leaves 0
    merkleRootOfPath toyInjHash [] [false] 0 p0 = merkleRoot toyInjHash [] leaves ∧
      merkleRootOfPath toyInjHash [] [false] 2 p0 = merkleRoot toyInjHash [] leaves ∧
      merkleRootOfPath toyInjHash [] [false] 4 p0 = merkleRoot toyInjHash [] leaves := by
  decide

/-- Merkle tree-size padding ambiguity: `[a, b, c]` and `[a, b, c, []]` pad to the exact same 4-leaf
tree and produce identical `merkleRoot` digests. -/
theorem merkle_trailing_emptyLeaf_ambiguity :
    let l3 : List (List Bool) := [[true], [false], [true, true]]
    let l4 : List (List Bool) := [[true], [false], [true, true], []]
    l3 ≠ l4 ∧ merkleRoot toyInjHash [] l3 = merkleRoot toyInjHash [] l4 := by
  decide

/-- Single-bit tamper rejection and deterministic collision extraction: under `toyInjHash`, flipping
1 bit in the leaf or sibling node breaks root recomputation; under `toyColHash`, distinct leaves
`[false]` and `[false, true]` sharing the same root yield an explicit hash collision via
`extractMerkleCollision`. -/
theorem merkle_singleBit_tamper_and_collisionExtraction :
    let leaves : List (List Bool) := [[false], [true]]
    let root := merkleRoot toyInjHash [] leaves
    let p0 := merklePath toyInjHash [] leaves 0
    let badPath := p0.map fun sib => match sib with | b :: bs => (!b) :: bs | [] => [true]
    let colPair := extractMerkleCollision toyColHash [] [false] [false, true] 0 [[true]] [[true]]
    merkleRootOfPath toyInjHash [] [true] 0 p0 ≠ root ∧
      merkleRootOfPath toyInjHash [] [false] 0 badPath ≠ root ∧
      colPair.1 ≠ colPair.2 ∧
      toyColHash [] colPair.1 = toyColHash [] colPair.2 := by
  decide

/-- ML-DSA-65 (`ω = 55, k = 6`, exact length `61`) and ML-DSA-87 (`ω = 75, k = 8`, exact length
`83`) `unpackHint` reject truncated, oversized, over-limit, and nonzero-padding hint arrays while
accepting empty all-zero hints. -/
theorem mldsa65_mldsa87_unpackHint_boundaries :
    let over65 : List Byte := List.replicate 55 0 ++ [0, 0, 0, 0, 0, 56]
    let pad65 : List Byte := [0x01] ++ List.replicate 54 0 ++ List.replicate 6 0
    let over87 : List Byte := List.replicate 75 0 ++ [0, 0, 0, 0, 0, 0, 0, 76]
    let pad87 : List Byte := [0x01] ++ List.replicate 74 0 ++ List.replicate 8 0
    (unpackHint .mlDSA65 (List.replicate 61 0)).isSome = true ∧
      unpackHint .mlDSA65 (List.replicate 60 0) = none ∧
      unpackHint .mlDSA65 (List.replicate 62 0) = none ∧
      unpackHint .mlDSA65 over65 = none ∧
      unpackHint .mlDSA65 pad65 = none ∧
      (unpackHint .mlDSA87 (List.replicate 83 0)).isSome = true ∧
      unpackHint .mlDSA87 (List.replicate 82 0) = none ∧
      unpackHint .mlDSA87 (List.replicate 84 0) = none ∧
      unpackHint .mlDSA87 over87 = none ∧
      unpackHint .mlDSA87 pad87 = none := by
  decide

/-- ML-KEM width-10 ciphertext polynomial decoding maps all-`0x00` bytes to coefficient `0`,
all-`0xff` bytes to coefficient `1023`, and flipping bit 0 of byte 0 alters decoded coefficient `0`.
-/
theorem mlkem_width10_zero_allOnes_and_singleBit_tamper :
    let bZero : EncodedBytes width10 := fun _ => 0x00
    let bFlip : EncodedBytes width10 := fun r => if r.val = 0 then 0x01 else 0x00
    let bOnes : EncodedBytes width10 := fun _ => 0xff
    rawCoefficient width10 bZero 0 = 0 ∧
      rawCoefficient width10 bFlip 0 = 1 ∧
      rawCoefficient width10 bOnes 0 = 1023 := by
  decide +kernel

/-- Flipping the LSB of any canonical SLH-DSA address word (`layer`, `tree`, `keyPair`, `chain`,
or `hash`) changes the 256-bit `Address.toBits` encoding. -/
theorem slhdsa_address_singleBit_word_tamper :
    let base := Address.wotsHash 0 0 0 0 0
    (Address.wotsHash 1 0 0 0 0).toBits ≠ base.toBits ∧
      (Address.wotsHash 0 1 0 0 0).toBits ≠ base.toBits ∧
      (Address.wotsHash 0 0 1 0 0).toBits ≠ base.toBits ∧
      (Address.wotsHash 0 0 0 1 0).toBits ≠ base.toBits ∧
      (Address.wotsHash 0 0 0 0 1).toBits ≠ base.toBits := by
  decide +kernel

end CslibFrontierTests.Crypto.AdversarialVectors.PQCAndMerkle
