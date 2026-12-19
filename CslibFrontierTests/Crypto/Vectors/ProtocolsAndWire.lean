/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Compress
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
public import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.WireFormat
public import CslibFrontier.Crypto.Protocols.PAKE.CPace.Framing
public import CslibFrontier.Crypto.Protocols.PAKE.PQPAKE.Encoding

/-!
# Official RFC 8017, RFC 9497, CPace, PQ-PAKE, and FIPS 203 protocol and wire test vectors

Centralized kernel-checked known-answer test (KAT) suite invoking the canonical wire-encoding,
domain-separation, framing, and compression definitions in `CslibFrontier.Crypto` directly (zero
local redefinitions, zero `#guard`, zero `native_decide`, zero `maxHeartbeats` overrides):

1. **RFC 8017 (`I2OSP` / `OS2IP` big-endian and little-endian byte codecs) [RFC8017]:**
   Sections 4.1–4.2 exact byte encodings, round-trips, and out-of-range overflow rejections
   (`256 ^ len ≤ n`), plus 2-, 4-, and 8-byte little-endian boundaries (`natToFixedBytesLE`,
   `fixedBytesToNatLE`) and big-endian truncation comparison (`natToFixedBytesBE`).
2. **RFC 9497 (OPRF / VOPRF / POPRF ciphersuites, DSTs, and transcripts)
   [DavidsonFazHernandezSullivanWood2023]:**
   All five standardized ciphersuite parameter records (`p256Sha256`, `p384Sha384`, `p521Sha512`,
   `ristretto255Sha512`, `decaf448Shake256`), exact raw byte encodings of `createContextString`,
   all four standalone DSTs (`hashToGroupDST`, `hashToScalarDST`, no-hyphen `deriveKeyPairDST`,
   `seedDST`), 2-byte length-prefixed framing (`lenPrefixed`, `parseLenPrefixed`, `frameFields`),
   and all seven hash transcripts (`finalizeInput`, `poprfFinalizeInput`, `seedInput`,
   `compositeInput`, `challengeInput`, `framedInfo`, `deriveKeyPairInput`).
3. **`draft-irtf-cfrg-cpace` (Sections 6.3, 7.2, 8.1 and Appendices A–B):**
   Single-byte, 2-byte, and 3-byte unsigned LEB128 boundaries (`0`, `127`, `128`, `16383`,
   `16384`, `624485`), canonical decoder rejection of truncated and overlong continuations,
   Appendix A `prependLen`/`parsePrependLen`/`lvCat`/`lexGreater`/`oCat`/`transcriptIR`/
   `transcriptOC` vectors, multi-suite Section 8.1 `generatorString` first-block zero-padding
   (`CPaceP256` 64 B, `CPace255` & `CPaceRistretto255` 128 B, `CPace448` 136 B), and Appendix B.1
   `iskInput` preimages.
4. **`draft-vos-cfrg-pqpake` (Sections 3.1, 4.2.1, 5, 9.5 and Appendices C–D):**
   `lvEncodeOpt`/`lvDecodeExact` exact and malformed checks, Appendix C.1 `encodePublicContext`/
   `decodePublicContext` (empty, populated 4-field context, truncated/trailing rejection, and
   65535/65536 length boundary), Section 3.1 `xorBytes` Feistel cancellation, all six Appendix
   C.2–C.6 wire message codecs, and all 15 Appendix D.1 `CPaceOQUAKE+` message-size entries.
5. **FIPS 203 (ML-KEM coefficient compression and decompression) [NISTFIPS203]:**
   Section 4.2.1 `compress` and `decompress` at `q = 3329` across all standardized widths
   `d ∈ {1, 4, 5, 10, 11}`, checking exact ties-rounded-up thresholds and round-trip points.
-/

public section

namespace CslibFrontierTests.Crypto.Vectors.ProtocolsAndWire

open Cslib.Crypto
open Cslib.Crypto.Protocols.OPRF.RFC9497
open Cslib.Crypto.Protocols.PAKE
open Cslib.Crypto.MLKEM

/-! ### 1. RFC 8017: `I2OSP` / `OS2IP` big-endian and little-endian byte-string boundaries -/

/-- RFC 8017 Sections 4.1–4.2 [RFC8017]: exact `i2osp` / `os2ip` encodings across 0-, 1-, 2-,
and 4-byte widths, including exact overflow rejections at `256 ^ len`. -/
theorem rfc8017_i2osp_os2ip_boundaries :
    i2osp 0 0 = some [] ∧
    i2osp 0 1 = none ∧
    i2osp 1 0 = some [0x00] ∧
    i2osp 1 255 = some [0xff] ∧
    i2osp 1 256 = none ∧
    i2osp 2 0 = some [0x00, 0x00] ∧
    i2osp 2 1 = some [0x00, 0x01] ∧
    i2osp 2 256 = some [0x01, 0x00] ∧
    i2osp 2 0x0102 = some [0x01, 0x02] ∧
    i2osp 2 65535 = some [0xff, 0xff] ∧
    i2osp 2 65536 = none ∧
    i2osp 4 0x01020304 = some [0x01, 0x02, 0x03, 0x04] ∧
    i2osp 4 0xffffffff = some [0xff, 0xff, 0xff, 0xff] ∧
    i2osp 4 (2 ^ 32) = none ∧
    os2ip [] = 0 ∧
    os2ip [0x01, 0x02] = 0x0102 ∧
    os2ip [0xff, 0xff] = 65535 ∧
    os2ip [0x01, 0x02, 0x03, 0x04] = 0x01020304 ∧
    os2ip [0xff, 0xff, 0xff, 0xff] = 0xffffffff := by
  decide

/-- RFC 8017 Section 4.1 [RFC8017] and fixed-width little-endian codecs: exact 2-, 4-, and
8-byte little-endian serializations (`natToFixedBytesLE`, `fixedBytesToNatLE`), modular wraparound
at `2 ^ (8 * k)`, and big-endian agreement between `i2osp` and `natToFixedBytesBE`. -/
theorem rfc8017_endianness_and_fixed_width_boundaries :
    (natToFixedBytesLE 2 0x1234).toList = [0x34, 0x12] ∧
    (natToFixedBytesLE 4 0x01020304).toList = [0x04, 0x03, 0x02, 0x01] ∧
    (natToFixedBytesLE 8 0x0102030405060708).toList =
      [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01] ∧
    fixedBytesToNatLE (natToFixedBytesLE 2 0xffff) = 0xffff ∧
    fixedBytesToNatLE (natToFixedBytesLE 4 0x01020304) = 0x01020304 ∧
    fixedBytesToNatLE (natToFixedBytesLE 8 0x0102030405060708) = 0x0102030405060708 ∧
    (natToFixedBytesLE 2 (2 ^ 16)).toList = [0x00, 0x00] ∧
    (natToFixedBytesLE 4 (2 ^ 32 + 1)).toList = [0x01, 0x00, 0x00, 0x00] ∧
    i2osp 4 0x01020304 = some (natToFixedBytesBE 4 0x01020304).toList ∧
    os2ip (natToFixedBytesBE 2 (65536 + 7)).toList = 7 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    i2osp_eq_natToFixedBytesBE (by decide), ?_⟩
  rw [os2ip_natToFixedBytesBE]

/-! ### 2. RFC 9497: OPRF / VOPRF / POPRF ciphersuites, DSTs, framing, and transcripts -/

/-- RFC 9497 Section 4 [DavidsonFazHernandezSullivanWood2023]: exact parameter records
(`suiteID`, `Ne`, `Ns`, `Nh`) for all five standardized ciphersuites and all three mode bytes. -/
theorem rfc9497_ciphersuite_parameter_table :
    Wire.modeOPRF = 0x00 ∧
    Wire.modeVOPRF = 0x01 ∧
    Wire.modePOPRF = 0x02 ∧
    Wire.Ciphersuite.p256Sha256.params = ⟨"P256-SHA256", 33, 32, 32⟩ ∧
    Wire.Ciphersuite.p384Sha384.params = ⟨"P384-SHA384", 49, 48, 48⟩ ∧
    Wire.Ciphersuite.p521Sha512.params = ⟨"P521-SHA512", 67, 66, 64⟩ ∧
    Wire.Ciphersuite.ristretto255Sha512.params = ⟨"ristretto255-SHA512", 32, 32, 64⟩ ∧
    Wire.Ciphersuite.decaf448Shake256.params = ⟨"decaf448-SHAKE256", 56, 56, 64⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- RFC 9497 Section 3.1 and Appendix A [DavidsonFazHernandezSullivanWood2023]: exact raw byte
vectors of `CreateContextString(mode, suiteID)` across all five ciphersuites and modes. -/
theorem rfc9497_context_strings_all_suites :
    Wire.createContextString Wire.modeOPRF Wire.p256Sha256.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x00, 0x2d,
       0x50, 0x32, 0x35, 0x36, 0x2d, 0x53, 0x48, 0x41, 0x32, 0x35, 0x36] ∧
    Wire.createContextString Wire.modeOPRF Wire.p384Sha384.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x00, 0x2d,
       0x50, 0x33, 0x38, 0x34, 0x2d, 0x53, 0x48, 0x41, 0x33, 0x38, 0x34] ∧
    Wire.createContextString Wire.modeOPRF Wire.p521Sha512.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x00, 0x2d,
       0x50, 0x35, 0x32, 0x31, 0x2d, 0x53, 0x48, 0x41, 0x35, 0x31, 0x32] ∧
    Wire.createContextString Wire.modeOPRF Wire.ristretto255Sha512.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x00, 0x2d,
       0x72, 0x69, 0x73, 0x74, 0x72, 0x65, 0x74, 0x74, 0x6f,
       0x32, 0x35, 0x35, 0x2d, 0x53, 0x48, 0x41, 0x35, 0x31, 0x32] ∧
    Wire.createContextString Wire.modeOPRF Wire.decaf448Shake256.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x00, 0x2d,
       0x64, 0x65, 0x63, 0x61, 0x66, 0x34, 0x34, 0x38, 0x2d,
       0x53, 0x48, 0x41, 0x4b, 0x45, 0x32, 0x35, 0x36] := by
  decide

/-- RFC 9497 Sections 3.2 and 4 [DavidsonFazHernandezSullivanWood2023]: exact raw hex encodings
of all four standalone DST tags (`HashToGroup-`, `HashToScalar-`, no-hyphen `DeriveKeyPair`,
and `Seed-`). -/
theorem rfc9497_standalone_dst_vectors :
    Wire.hashToGroupDST Wire.modeOPRF Wire.p256Sha256.suiteIDBytes =
      [0x48, 0x61, 0x73, 0x68, 0x54, 0x6f, 0x47, 0x72, 0x6f, 0x75, 0x70, 0x2d,
       0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x00, 0x2d,
       0x50, 0x32, 0x35, 0x36, 0x2d, 0x53, 0x48, 0x41, 0x32, 0x35, 0x36] ∧
    Wire.hashToScalarDST Wire.modePOPRF Wire.p384Sha384.suiteIDBytes =
      [0x48, 0x61, 0x73, 0x68, 0x54, 0x6f, 0x53, 0x63, 0x61, 0x6c, 0x61, 0x72, 0x2d,
       0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x02, 0x2d,
       0x50, 0x33, 0x38, 0x34, 0x2d, 0x53, 0x48, 0x41, 0x33, 0x38, 0x34] ∧
    Wire.deriveKeyPairDST Wire.modeVOPRF Wire.ristretto255Sha512.suiteIDBytes =
      [0x44, 0x65, 0x72, 0x69, 0x76, 0x65, 0x4b, 0x65, 0x79, 0x50, 0x61, 0x69, 0x72,
       0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x01, 0x2d,
       0x72, 0x69, 0x73, 0x74, 0x72, 0x65, 0x74, 0x74, 0x6f,
       0x32, 0x35, 0x35, 0x2d, 0x53, 0x48, 0x41, 0x35, 0x31, 0x32] ∧
    Wire.seedDST Wire.modeVOPRF Wire.p256Sha256.suiteIDBytes =
      [0x53, 0x65, 0x65, 0x64, 0x2d,
       0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x01, 0x2d,
       0x50, 0x32, 0x35, 0x36, 0x2d, 0x53, 0x48, 0x41, 0x32, 0x35, 0x36] ∧
    Wire.seedDST Wire.modePOPRF Wire.decaf448Shake256.suiteIDBytes =
      [0x53, 0x65, 0x65, 0x64, 0x2d,
       0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x02, 0x2d,
       0x64, 0x65, 0x63, 0x61, 0x66, 0x34, 0x34, 0x38, 0x2d,
       0x53, 0x48, 0x41, 0x4b, 0x45, 0x32, 0x35, 0x36] := by
  decide

/-- RFC 9497 [DavidsonFazHernandezSullivanWood2023]: 2-byte big-endian length-prefixed framing
(`lenPrefixed`, `parseLenPrefixed`, `frameFields`), trailing-byte preservation, truncation
rejection, and exact 65535/65536 overflow boundary. -/
theorem rfc9497_lenPrefixed_and_frameFields_vectors :
    Wire.lenPrefixed [] = some [0x00, 0x00] ∧
    Wire.lenPrefixed [0xaa, 0xbb, 0xcc] = some [0x00, 0x03, 0xaa, 0xbb, 0xcc] ∧
    Wire.parseLenPrefixed [0x00, 0x03, 0xaa, 0xbb, 0xcc, 0xdd] =
      some ([0xaa, 0xbb, 0xcc], [0xdd]) ∧
    Wire.parseLenPrefixed [] = none ∧
    Wire.parseLenPrefixed [0x00] = none ∧
    Wire.parseLenPrefixed [0x00, 0x03, 0xaa, 0xbb] = none ∧
    Wire.frameFields [[0x01, 0x02], [], [0x03]] =
      some [0x00, 0x02, 0x01, 0x02, 0x00, 0x00, 0x00, 0x01, 0x03] ∧
    (Wire.lenPrefixed (List.replicate 65535 0)).isSome ∧
    Wire.lenPrefixed (List.replicate 65536 0) = none := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [Wire.lenPrefixed_isSome_iff]
    simp only [List.length_replicate]
    decide
  · rw [Wire.lenPrefixed_eq_none_iff]
    simp only [List.length_replicate]
    decide

/-- RFC 9497 Sections 2.2 and 3.3 [DavidsonFazHernandezSullivanWood2023]: exact byte layouts for
all seven RFC 9497 hash transcripts (`finalizeInput`, `poprfFinalizeInput`, `seedInput`,
`compositeInput`, `challengeInput`, `framedInfo`, and `deriveKeyPairInput`). -/
theorem rfc9497_hash_transcript_vectors :
    Wire.finalizeInput [0x00] [0x01, 0x02, 0x03] =
      some [0x00, 0x01, 0x00, 0x00, 0x03, 0x01, 0x02, 0x03,
            0x46, 0x69, 0x6e, 0x61, 0x6c, 0x69, 0x7a, 0x65] ∧
    Wire.poprfFinalizeInput [0x00] (Wire.asciiBytes "test info") [0x01, 0x02, 0x03] =
      some [0x00, 0x01, 0x00,
            0x00, 0x09, 0x74, 0x65, 0x73, 0x74, 0x20, 0x69, 0x6e, 0x66, 0x6f,
            0x00, 0x03, 0x01, 0x02, 0x03,
            0x46, 0x69, 0x6e, 0x61, 0x6c, 0x69, 0x7a, 0x65] ∧
    Wire.seedInput [0xaa, 0xbb] Wire.modeVOPRF Wire.p256Sha256.suiteIDBytes =
      some ([0x00, 0x02, 0xaa, 0xbb, 0x00, 0x19] ++
        Wire.seedDST Wire.modeVOPRF Wire.p256Sha256.suiteIDBytes) ∧
    Wire.compositeInput [0x10, 0x20] 0 [0x30] [0x40, 0x50] =
      some [0x00, 0x02, 0x10, 0x20, 0x00, 0x00, 0x00, 0x01, 0x30, 0x00, 0x02, 0x40, 0x50,
            0x43, 0x6f, 0x6d, 0x70, 0x6f, 0x73, 0x69, 0x74, 0x65] ∧
    Wire.challengeInput [0x01] [0x02] [0x03] [0x04] [0x05] =
      some [0x00, 0x01, 0x01, 0x00, 0x01, 0x02, 0x00, 0x01, 0x03,
            0x00, 0x01, 0x04, 0x00, 0x01, 0x05,
            0x43, 0x68, 0x61, 0x6c, 0x6c, 0x65, 0x6e, 0x67, 0x65] ∧
    Wire.framedInfo (Wire.asciiBytes "test info") =
      some [0x49, 0x6e, 0x66, 0x6f, 0x00, 0x09,
            0x74, 0x65, 0x73, 0x74, 0x20, 0x69, 0x6e, 0x66, 0x6f] ∧
    Wire.deriveKeyPairInput [0x01, 0x02, 0x03, 0x04] (Wire.asciiBytes "test info") 0x00 =
      some [0x01, 0x02, 0x03, 0x04, 0x00, 0x09,
            0x74, 0x65, 0x73, 0x74, 0x20, 0x69, 0x6e, 0x66, 0x6f, 0x00] := by
  decide

/-! ### 3. `draft-irtf-cfrg-cpace`: LEB128, framing, ordered concatenation, and transcripts -/

/-- `draft-irtf-cfrg-cpace` Section 6.3 and Appendix A.1.1: unsigned LEB128 single-byte (`0`,
`1`, `127`), 2-byte (`128`, `129`, `255`, `16383`), and 3-byte (`16384`, `624485`) encodings,
canonical round-trip decoding, and rejection of truncated or overlong zero-padded streams. -/
theorem cpace_leb128_single_and_multibyte_vectors :
    CPace.leb128Encode 0 = [0x00] ∧
    CPace.leb128Encode 1 = [0x01] ∧
    CPace.leb128Encode 127 = [0x7f] ∧
    CPace.leb128Encode 128 = [0x80, 0x01] ∧
    CPace.leb128Encode 129 = [0x81, 0x01] ∧
    CPace.leb128Encode 255 = [0xff, 0x01] ∧
    CPace.leb128Encode 16383 = [0xff, 0x7f] ∧
    CPace.leb128Encode 16384 = [0x80, 0x80, 0x01] ∧
    CPace.leb128Encode 624485 = [0xe5, 0x8e, 0x26] ∧
    CPace.leb128Decode [0xe5, 0x8e, 0x26, 0xaa] = some (624485, [0xaa]) ∧
    CPace.leb128Decode [] = none ∧
    CPace.leb128Decode [0x80] = none ∧
    CPace.leb128Decode [0x80, 0x80] = none ∧
    CPace.leb128Decode [0x80, 0x00] = none ∧
    CPace.leb128Decode [0x81, 0x80, 0x00] = none := by
  have h16383 : CPace.leb128Encode 16383 = [0xff, 0x7f] := by
    rw [CPace.leb128Encode_of_ge (by decide), CPace.leb128Encode_of_lt (by decide)]
    decide
  have h16384 : CPace.leb128Encode 16384 = [0x80, 0x80, 0x01] := by
    rw [CPace.leb128Encode_of_ge (by decide), CPace.leb128Encode_of_ge (by decide),
      CPace.leb128Encode_of_lt (by decide)]
    decide
  have h624485 : CPace.leb128Encode 624485 = [0xe5, 0x8e, 0x26] := by
    rw [CPace.leb128Encode_of_ge (by decide), CPace.leb128Encode_of_ge (by decide),
      CPace.leb128Encode_of_lt (by decide)]
    decide
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    h16383, h16384, h624485,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `draft-irtf-cfrg-cpace` Appendices A.1.2 and A.1.4: `prepend_len`, `parsePrependLen`, and
`lv_cat` test vectors including streaming round-trip with trailing bytes and malformed rejection. -/
theorem cpace_prependLen_parsePrependLen_lvCat_vectors :
    CPace.prependLen [] = [0x00] ∧
    CPace.prependLen (CPace.asciiBytes "1234") = [0x04, 0x31, 0x32, 0x33, 0x34] ∧
    CPace.lvCat [CPace.asciiBytes "1234", CPace.asciiBytes "5", [], CPace.asciiBytes "678"] =
      [0x04, 0x31, 0x32, 0x33, 0x34, 0x01, 0x35, 0x00, 0x03, 0x36, 0x37, 0x38] ∧
    CPace.parsePrependLen [0x04, 0x31, 0x32, 0x33, 0x34, 0xff] =
      some (CPace.asciiBytes "1234", [0xff]) ∧
    CPace.parsePrependLen [0x04, 0x31, 0x32] = none ∧
    CPace.parsePrependLen [0x80, 0x00] = none := by
  decide

/-- `draft-irtf-cfrg-cpace` Appendix A.3.3: all six `lexiographically_larger` (`lexGreater`)
vectors and both `o_cat` vectors, together with explicit role-free commutativity checks. -/
theorem cpace_lexGreater_and_oCat_vectors :
    CPace.lexGreater [0x00] [0x00, 0x00] = false ∧
    CPace.lexGreater [0x01] [0x00, 0x00] = true ∧
    CPace.lexGreater [0x00, 0x00] [0x00] = true ∧
    CPace.lexGreater [0x00, 0x00] [0x01] = false ∧
    CPace.lexGreater [0x00, 0x01] [0x01] = false ∧
    CPace.lexGreater (CPace.asciiBytes "ABCD") (CPace.asciiBytes "BCD") = false ∧
    CPace.oCat (CPace.asciiBytes "ABCD") (CPace.asciiBytes "BCD") =
      [0x6f, 0x63, 0x42, 0x43, 0x44, 0x41, 0x42, 0x43, 0x44] ∧
    CPace.oCat (CPace.asciiBytes "BCD") (CPace.asciiBytes "ABCD") =
      CPace.oCat (CPace.asciiBytes "ABCD") (CPace.asciiBytes "BCD") ∧
    CPace.oCat (CPace.asciiBytes "BCD") (CPace.asciiBytes "ABCDE") =
      [0x6f, 0x63, 0x42, 0x43, 0x44, 0x41, 0x42, 0x43, 0x44, 0x45] := by
  decide

/-- `draft-irtf-cfrg-cpace` Section 8.1 and Appendix B.1.1: `zpadLen` and first-block padding
for four standard CPace cipher-suite hash block sizes (`CPaceP256` 64 B, `CPace255` 128 B,
`CPaceRistretto255` 128 B, and `CPace448` 136 B), plus the exact Appendix B.1.1 `generator_string`
wire layout (`170` bytes). -/
theorem cpace_generatorString_multisuite_padding :
    let prs := CPace.asciiBytes "Password"
    let ci := [0x0b] ++ CPace.asciiBytes "A_initiator" ++ [0x0b] ++ CPace.asciiBytes "B_responder"
    let sid : List Byte :=
      [0x7e, 0x4b, 0x47, 0x91, 0xd6, 0xa8, 0xef, 0x01,
       0x9b, 0x93, 0x6c, 0x79, 0xfb, 0x7f, 0x2c, 0x57]
    CPace.zpadLen (CPace.asciiBytes "CPaceP256") prs 64 = 44 ∧
    (CPace.lvCat [CPace.asciiBytes "CPaceP256", prs, CPace.zeroBytes 44]).length = 64 ∧
    CPace.zpadLen (CPace.asciiBytes "CPace255") prs 128 = 109 ∧
    CPace.zpadLen (CPace.asciiBytes "CPaceRistretto255") prs 128 = 100 ∧
    (CPace.lvCat [CPace.asciiBytes "CPaceRistretto255", prs, CPace.zeroBytes 100]).length = 128 ∧
    CPace.zpadLen (CPace.asciiBytes "CPace448") prs 136 = 117 ∧
    (CPace.lvCat [CPace.asciiBytes "CPace448", prs, CPace.zeroBytes 117]).length = 136 ∧
    (CPace.generatorString (CPace.asciiBytes "CPace255") prs ci sid 128).length = 170 ∧
    CPace.generatorString (CPace.asciiBytes "CPace255") prs ci sid 128 =
      [0x08] ++ CPace.asciiBytes "CPace255" ++ [0x08] ++ prs ++
        [0x6d] ++ CPace.zeroBytes 109 ++ [0x18] ++ ci ++ [0x10] ++ sid := by
  intro prs ci sid
  have h1 : (CPace.lvCat [CPace.asciiBytes "CPaceP256", prs, CPace.zeroBytes 44]).length = 64 := by
    simp only [CPace.lvCat_cons, CPace.lvCat_nil, List.append_nil, List.length_append,
      CPace.prependLen_length, List.length_replicate]
    decide
  have h2 :
      (CPace.lvCat [CPace.asciiBytes "CPaceRistretto255", prs, CPace.zeroBytes 100]).length =
        128 := by
    simp only [CPace.lvCat_cons, CPace.lvCat_nil, List.append_nil, List.length_append,
      CPace.prependLen_length, List.length_replicate]
    decide
  have h3 : (CPace.lvCat [CPace.asciiBytes "CPace448", prs, CPace.zeroBytes 117]).length = 136 := by
    simp only [CPace.lvCat_cons, CPace.lvCat_nil, List.append_nil, List.length_append,
      CPace.prependLen_length, List.length_replicate]
    decide
  have hz : CPace.zpadLen (CPace.asciiBytes "CPace255") prs 128 = 109 := by decide
  have hlen170 :
      (CPace.generatorString (CPace.asciiBytes "CPace255") prs ci sid 128).length = 170 := by
    simp only [CPace.generatorString, hz, CPace.lvCat_cons, CPace.lvCat_nil, List.append_nil,
      List.length_append, CPace.prependLen_length, List.length_replicate]
    decide
  have hgen :
      CPace.generatorString (CPace.asciiBytes "CPace255") prs ci sid 128 =
        [0x08] ++ CPace.asciiBytes "CPace255" ++ [0x08] ++ prs ++
          [0x6d] ++ CPace.zeroBytes 109 ++ [0x18] ++ ci ++ [0x10] ++ sid := by
    have hdsi : (CPace.asciiBytes "CPace255").length = 8 := by decide
    have hprs : prs.length = 8 := by decide
    have hci : ci.length = 24 := by decide
    have hsid : sid.length = 16 := by decide
    simp only [CPace.generatorString, hz, CPace.lvCat_cons, CPace.lvCat_nil, List.append_nil,
      CPace.prependLen, hdsi, hprs, hci, hsid, List.length_replicate,
      CPace.leb128Encode_of_lt (by decide : 8 < 128),
      CPace.leb128Encode_of_lt (by decide : 109 < 128),
      CPace.leb128Encode_of_lt (by decide : 24 < 128),
      CPace.leb128Encode_of_lt (by decide : 16 < 128), List.append_assoc]
    rfl
  exact ⟨by decide, h1, hz, by decide, h2, by decide, h3, hlen170, hgen⟩

/-- `draft-irtf-cfrg-cpace` Appendices A.3.5, A.3.7, B.1.5, and B.1.6: exact `transcript_ir`,
symmetric `transcript_oc` (with explicit party-swap commutativity), and `CPace255` `ISK` hash
preimage (`137` bytes for IR and `139` bytes for OC). -/
theorem cpace_transcripts_and_iskInput_vectors :
    CPace.transcriptIR (CPace.asciiBytes "123") (CPace.asciiBytes "PartyA")
        (CPace.asciiBytes "234") (CPace.asciiBytes "PartyB") =
      [0x03, 0x31, 0x32, 0x33, 0x06, 0x50, 0x61, 0x72, 0x74, 0x79, 0x41,
       0x03, 0x32, 0x33, 0x34, 0x06, 0x50, 0x61, 0x72, 0x74, 0x79, 0x42] ∧
    CPace.transcriptOC (CPace.asciiBytes "123") (CPace.asciiBytes "PartyA")
        (CPace.asciiBytes "234") (CPace.asciiBytes "PartyB") =
      [0x6f, 0x63,
       0x03, 0x32, 0x33, 0x34, 0x06, 0x50, 0x61, 0x72, 0x74, 0x79, 0x42,
       0x03, 0x31, 0x32, 0x33, 0x06, 0x50, 0x61, 0x72, 0x74, 0x79, 0x41] ∧
    CPace.transcriptOC (CPace.asciiBytes "234") (CPace.asciiBytes "PartyB")
        (CPace.asciiBytes "123") (CPace.asciiBytes "PartyA") =
      CPace.transcriptOC (CPace.asciiBytes "123") (CPace.asciiBytes "PartyA")
        (CPace.asciiBytes "234") (CPace.asciiBytes "PartyB") ∧
    CPace.iskInput (CPace.asciiBytes "CPace255") [0x01, 0x02] [0x03, 0x04]
        (CPace.transcriptIR [0x1d] (CPace.asciiBytes "ADa") [0x24] (CPace.asciiBytes "ADb")) =
      [0x0c, 0x43, 0x50, 0x61, 0x63, 0x65, 0x32, 0x35, 0x35, 0x5f, 0x49, 0x53, 0x4b,
       0x02, 0x01, 0x02, 0x02, 0x03, 0x04,
       0x01, 0x1d, 0x03, 0x41, 0x44, 0x61, 0x01, 0x24, 0x03, 0x41, 0x44, 0x62] ∧
    CPace.iskInput (CPace.asciiBytes "CPace255") [0x01, 0x02] [0x03, 0x04]
        (CPace.transcriptOC [0x1d] (CPace.asciiBytes "ADa") [0x24] (CPace.asciiBytes "ADb")) =
      [0x0c, 0x43, 0x50, 0x61, 0x63, 0x65, 0x32, 0x35, 0x35, 0x5f, 0x49, 0x53, 0x4b,
       0x02, 0x01, 0x02, 0x02, 0x03, 0x04,
       0x6f, 0x63,
       0x01, 0x24, 0x03, 0x41, 0x44, 0x62, 0x01, 0x1d, 0x03, 0x41, 0x44, 0x61] := by
  decide

/-! ### 4. `draft-vos-cfrg-pqpake`: public context, XOR, wire codecs, and Appendix D.1 sizes -/

/-- `draft-vos-cfrg-pqpake` Section 3.1 and Appendix C.1: `lvEncodeOpt`, `lvDecodeExact`, and
`encodePublicContext` / `decodePublicContext` vectors (empty, populated 4-field session context,
malformed/trailing rejection, and exact 65535/65536 combined-length boundary). -/
theorem pqpake_lv_and_publicContext_vectors :
    let ctx : PQPAKE.PublicContext :=
      { sid := Wire.asciiBytes "sid-1", clientID := Wire.asciiBytes "alice",
        serverID := Wire.asciiBytes "bob", extra := Wire.asciiBytes "aux" }
    let ctxBytes : List Byte :=
      [0x00, 0x05, 0x73, 0x69, 0x64, 0x2d, 0x31,
       0x00, 0x05, 0x61, 0x6c, 0x69, 0x63, 0x65,
       0x00, 0x03, 0x62, 0x6f, 0x62,
       0x00, 0x03, 0x61, 0x75, 0x78]
    PQPAKE.lvEncodeOpt none = some [0x00, 0x00] ∧
    PQPAKE.lvEncodeOpt (some []) = some [0x00, 0x00] ∧
    PQPAKE.lvEncodeOpt (some [0x00, 0x01, 0x02]) = some [0x00, 0x03, 0x00, 0x01, 0x02] ∧
    PQPAKE.lvDecodeExact [0x00, 0x03, 0x00, 0x01, 0x02] = some [0x00, 0x01, 0x02] ∧
    PQPAKE.lvDecodeExact [0x00, 0x01, 0xaa, 0xbb] = none ∧
    PQPAKE.lvDecodeExact [0x00, 0x02, 0xaa] = none ∧
    PQPAKE.encodePublicContext {} =
      some [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ∧
    PQPAKE.encodePublicContext ctx = some ctxBytes ∧
    PQPAKE.decodePublicContext ctxBytes = some ctx ∧
    PQPAKE.decodePublicContext (ctxBytes ++ [0x00]) = none ∧
    (PQPAKE.encodePublicContext
      { sid := List.replicate 32768 0, clientID := List.replicate 32759 0 }).isSome ∧
    PQPAKE.encodePublicContext
      { sid := List.replicate 32768 0, clientID := List.replicate 32760 0 } = none := by
  intro ctx ctxBytes
  have hctx : PQPAKE.encodePublicContext ctx = some ctxBytes := by decide
  have htrail : PQPAKE.decodePublicContext (ctxBytes ++ [0x00]) = none := by
    have hlt : (ctxBytes ++ [0x00]).length < 65536 := by decide
    have h1 : Wire.parseLenPrefixed (ctxBytes ++ [0x00]) =
        some (Wire.asciiBytes "sid-1", (ctxBytes ++ [0x00]).drop 7) := by decide
    have h2 : Wire.parseLenPrefixed ((ctxBytes ++ [0x00]).drop 7) =
        some (Wire.asciiBytes "alice", (ctxBytes ++ [0x00]).drop 14) := by decide
    have h3 : Wire.parseLenPrefixed ((ctxBytes ++ [0x00]).drop 14) =
        some (Wire.asciiBytes "bob", (ctxBytes ++ [0x00]).drop 19) := by decide
    have h4 : Wire.parseLenPrefixed ((ctxBytes ++ [0x00]).drop 19) =
        some (Wire.asciiBytes "aux", [0x00]) := by decide
    simp only [PQPAKE.decodePublicContext, hlt, ↓reduceIte, Option.bind_eq_bind,
      h1, h2, h3, h4, Option.bind_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    hctx, PQPAKE.decodePublicContext_encodePublicContext hctx, htrail, ?_, ?_⟩
  · rw [PQPAKE.encodePublicContext_isSome_iff]
    simp only [List.length_replicate, List.length_nil]
    decide
  · rw [← Option.not_isSome_iff_eq_none, PQPAKE.encodePublicContext_isSome_iff]
    simp only [List.length_replicate, List.length_nil]
    decide

/-- `draft-vos-cfrg-pqpake` Section 3.1: `xorByte` / `xorBytes` concrete vectors, two-round
Feistel mask cancellation, self-zeroing, and unequal-length truncation behavior. -/
theorem pqpake_xorBytes_feistel_vectors :
    PQPAKE.xorBytes [0x12, 0x34, 0x56, 0x78] [0xff, 0x0f, 0xf0, 0xaa] =
      [0xed, 0x3b, 0xa6, 0xd2] ∧
    PQPAKE.xorBytes (PQPAKE.xorBytes [0x12, 0x34, 0x56, 0x78] [0xff, 0x0f, 0xf0, 0xaa])
        [0xff, 0x0f, 0xf0, 0xaa] = [0x12, 0x34, 0x56, 0x78] ∧
    PQPAKE.xorBytes [0xde, 0xad, 0xbe, 0xef] [0xde, 0xad, 0xbe, 0xef] =
      [0x00, 0x00, 0x00, 0x00] ∧
    PQPAKE.xorBytes [0x12, 0x34] [0xff, 0x0f, 0xaa] = [0xed, 0x3b] := by
  decide

/-- `draft-vos-cfrg-pqpake` Appendices C.2–C.6: exact byte layouts, round-trips, and malformed
length rejections across all six wire message codecs (`OquakeInitMsg`, `OquakeRespMsg`,
`PCChallengeMsg`, `OquakePlusRespMsg`, `CPaceOquakeRespMsg`, and `RegistrationMsg`). -/
theorem pqpake_wire_message_codecs :
    let initMsg : PQPAKE.OquakeInitMsg :=
      { s := [0x01, 0x02], t := [0x03, 0x04, 0x05], rho := [0x06] }
    let respMsg : PQPAKE.OquakeRespMsg := { ct := [0x11, 0x12], confirm := [0x13, 0x14] }
    let chalMsg : PQPAKE.PCChallengeMsg :=
      { encCt := List.replicate 33 0x22, clientConfirm := [0x33, 0x44] }
    let plusMsg : PQPAKE.OquakePlusRespMsg := { oquakeResp := respMsg, challenge := chalMsg }
    let cpRespMsg : PQPAKE.CPaceOquakeRespMsg := { yb := [0xaa, 0xbb], oquakeInit := initMsg }
    let regMsg : PQPAKE.RegistrationMsg :=
      { salt := List.replicate 32 0x01, v := [0x02, 0x03], pk := [0x04, 0x05, 0x06],
        kemBlind := List.replicate 32 0x07,
        clientID := Wire.asciiBytes "u", serverID := Wire.asciiBytes "sv" }
    PQPAKE.encodeOquakeInit 2 3 1 initMsg = some [0x01, 0x02, 0x03, 0x04, 0x05, 0x06] ∧
    PQPAKE.decodeOquakeInit 2 3 1 [0x01, 0x02, 0x03, 0x04, 0x05, 0x06] = some initMsg ∧
    PQPAKE.decodeOquakeInit 2 3 1 [0x01, 0x02, 0x03, 0x04, 0x05] = none ∧
    PQPAKE.encodeOquakeResp 2 2 respMsg = some [0x11, 0x12, 0x13, 0x14] ∧
    PQPAKE.decodeOquakeResp 2 2 [0x11, 0x12, 0x13, 0x14] = some respMsg ∧
    (PQPAKE.encodePCChallenge 1 2 chalMsg).bind (PQPAKE.decodePCChallenge 1 2) = some chalMsg ∧
    (PQPAKE.encodeOquakePlusResp 2 1 2 plusMsg).bind (PQPAKE.decodeOquakePlusResp 2 1 2) =
      some plusMsg ∧
    PQPAKE.encodeCPaceOquakeResp 2 2 3 1 cpRespMsg =
      some [0xaa, 0xbb, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06] ∧
    PQPAKE.decodeCPaceOquakeResp 2 2 3 1 [0xaa, 0xbb, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06] =
      some cpRespMsg ∧
    PQPAKE.encodeRegistration 2 3 regMsg =
      some (List.replicate 32 0x01 ++ [0x02, 0x03, 0x04, 0x05, 0x06] ++
        List.replicate 32 0x07 ++ [0x00, 0x01, 0x75, 0x00, 0x02, 0x73, 0x76]) ∧
    (PQPAKE.encodeRegistration 2 3 regMsg).bind (PQPAKE.decodeRegistration 2 3) = some regMsg := by
  intro initMsg respMsg chalMsg plusMsg cpRespMsg regMsg
  have hreg :
      PQPAKE.encodeRegistration 2 3 regMsg =
        some (List.replicate 32 0x01 ++ [0x02, 0x03, 0x04, 0x05, 0x06] ++
          List.replicate 32 0x07 ++ [0x00, 0x01, 0x75, 0x00, 0x02, 0x73, 0x76]) := by
    decide
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hreg, ?_⟩
  rw [hreg, Option.bind_some]
  exact PQPAKE.decodeRegistration_encodeRegistration hreg

/-- `draft-vos-cfrg-pqpake` Sections 4.2.1, 9.5, and Appendix D.1: `ML-BUA-sKEM` parameter split
identities (`Nt + Nrho = Npk`) and all 15 message sizes across all three recommended
`CPaceOQUAKE+` cipher suites. -/
theorem pqpake_appendixD1_parameter_and_message_sizes :
    PQPAKE.mlBuaSkem768.nT + PQPAKE.mlBuaSkem768.nRho = PQPAKE.mlBuaSkem768.nPk ∧
    PQPAKE.mlBuaSkem1024.nT + PQPAKE.mlBuaSkem1024.nRho = PQPAKE.mlBuaSkem1024.nPk ∧
    PQPAKE.cpaceOquakePlusX25519MLKEM1024XWing.msg1Size = 32 ∧
    PQPAKE.cpaceOquakePlusX25519MLKEM1024XWing.msg2Size = 1692 ∧
    PQPAKE.cpaceOquakePlusX25519MLKEM1024XWing.msg3Size = 1600 ∧
    PQPAKE.cpaceOquakePlusX25519MLKEM1024XWing.msg4Size = 1184 ∧
    PQPAKE.cpaceOquakePlusX25519MLKEM1024XWing.msg5Size = 32 ∧
    PQPAKE.cpaceOquakePlusP384MLKEM1024MLKEM1024P384.msg1Size = 97 ∧
    PQPAKE.cpaceOquakePlusP384MLKEM1024MLKEM1024P384.msg2Size = 1757 ∧
    PQPAKE.cpaceOquakePlusP384MLKEM1024MLKEM1024P384.msg3Size = 1600 ∧
    PQPAKE.cpaceOquakePlusP384MLKEM1024MLKEM1024P384.msg4Size = 1729 ∧
    PQPAKE.cpaceOquakePlusP384MLKEM1024MLKEM1024P384.msg5Size = 32 ∧
    PQPAKE.cpaceOquakePlusX25519MLKEM768XWing.msg1Size = 32 ∧
    PQPAKE.cpaceOquakePlusX25519MLKEM768XWing.msg2Size = 1301 ∧
    PQPAKE.cpaceOquakePlusX25519MLKEM768XWing.msg3Size = 1120 ∧
    PQPAKE.cpaceOquakePlusX25519MLKEM768XWing.msg4Size = 1184 ∧
    PQPAKE.cpaceOquakePlusX25519MLKEM768XWing.msg5Size = 32 := by
  decide

/-! ### 5. FIPS 203: ML-KEM coefficient compression and decompression boundaries (`q = 3329`) -/

/-- FIPS 203 Section 4.2.1 [NISTFIPS203]: `Compress_d` and `Decompress_d` at `q = 3329` across
all standardized ML-KEM compression widths `d ∈ {1, 4, 5, 10, 11}`, checking exact rounding-half-up
boundaries, midpoint mapping `1665 ↔ 2^(d - 1)`, and wraparound at `q - 1 = 3328`. -/
theorem fips203_mlkem_compress_decompress_boundaries :
    compress 3329 1 0 = 0 ∧ compress 3329 1 832 = 0 ∧ compress 3329 1 833 = 1 ∧
    compress 3329 1 1665 = 1 ∧ compress 3329 1 2496 = 1 ∧ compress 3329 1 2497 = 0 ∧
    decompress 3329 1 0 = 0 ∧ decompress 3329 1 1 = 1665 ∧
    compress 3329 4 0 = 0 ∧ compress 3329 4 832 = 4 ∧ compress 3329 4 1665 = 8 ∧
    compress 3329 4 2496 = 12 ∧ compress 3329 4 3328 = 0 ∧
    decompress 3329 4 1 = 208 ∧ decompress 3329 4 8 = 1665 ∧ decompress 3329 4 15 = 3121 ∧
    compress 3329 5 832 = 8 ∧ compress 3329 5 1665 = 16 ∧ compress 3329 5 3328 = 0 ∧
    decompress 3329 5 1 = 104 ∧ decompress 3329 5 16 = 1665 ∧ decompress 3329 5 31 = 3225 ∧
    compress 3329 10 1665 = 512 ∧ compress 3329 10 3328 = 0 ∧
    decompress 3329 10 1 = 3 ∧ decompress 3329 10 512 = 1665 ∧ decompress 3329 10 1023 = 3326 ∧
    compress 3329 11 1 = 1 ∧ compress 3329 11 1665 = 1024 ∧ compress 3329 11 3328 = 2047 ∧
    decompress 3329 11 1 = 2 ∧ decompress 3329 11 1024 = 1665 ∧ decompress 3329 11 2047 = 3327 := by
  decide

end CslibFrontierTests.Crypto.Vectors.ProtocolsAndWire
