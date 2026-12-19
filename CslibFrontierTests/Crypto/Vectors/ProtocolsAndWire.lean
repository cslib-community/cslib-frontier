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
# Official RFC 9497 context/DST vectors and spec-derived protocol and wire boundary checks

Centralized kernel-checked test suite invoking the canonical wire-encoding, domain-separation,
framing, and compression definitions in `Cslib.Crypto` directly (zero local redefinitions, zero
`#guard`, zero `native_decide`, zero `maxHeartbeats` overrides, and zero duplication of inline
examples in `BigEndian.lean`, `LittleEndian.lean`, `WireFormat.lean`, `CPace/Framing.lean`,
`PQPAKE/Encoding.lean`, or `CslibFrontierTests/Crypto/MLKEM.lean`).

This module combines published standard wire constants (RFC 9497 context strings and standalone
domain-separation tags) with spec-derived multi-byte boundary and layout checks:

1. **RFC 8017 (spec-derived multi-byte `I2OSP` / `OS2IP` and little-endian boundaries) [RFC8017]:**
   2-, 3-, and 4-byte `i2osp` / `os2ip` encodings and overflow rejections (`256 ^ len ≤ n`), plus
   4- and 8-byte `natToFixedBytesLE` / `fixedBytesToNatLE` round-trips and modular wraparound.
2. **RFC 9497 (published context strings & DSTs; spec-derived framing & transcripts)
   [DavidsonFazHernandezSullivanWood2023]:**
   Exact byte-for-byte `createContextString` vectors across all five standardized ciphersuites and
   all three modes (`modeOPRF`, `modeVOPRF`, `modePOPRF`), all four standalone DST tags
   (`hashToGroupDST`, `hashToScalarDST`, no-hyphen `deriveKeyPairDST`, `seedDST`), non-duplicated
   `lenPrefixed`/`parseLenPrefixed`/`frameFields` checks, and exact raw hex layouts for all seven
   hash transcripts (`finalizeInput`, `poprfFinalizeInput`, `seedInput`, `compositeInput`,
   `challengeInput`, `framedInfo`, `deriveKeyPairInput`).
3. **`draft-irtf-cfrg-cpace` (spec-derived LEB128, streaming parse, and multi-suite padding):**
   1-, 2-, and 3-byte unsigned LEB128 boundaries (`0`, `1`, `127`, `129`, `255`, `16383`, `16384`,
   and the standard 3-byte vector `624485 ↔ [0xe5, 0x8e, 0x26]`), malformed/overlong 2- and 3-byte
   rejections, `parsePrependLen` streaming round-trips and rejections, and Section 8.1
   `generatorString` first-block zero-padding for `CPaceP256` (64 B), `CPaceRistretto255` (128 B),
   and `CPace448` (136 B). (Appendix A `lexGreater`/`oCat` and Appendix B.1 `CPace255`
   `generatorString`/`iskInput` vectors live inline in `CPace/Framing.lean`.)
4. **`draft-vos-cfrg-pqpake` (spec-derived public context and XOR checks):**
   Non-duplicated Section 3.1 `lvEncodeOpt`/`lvDecodeExact` checks, Appendix C.1 4-field populated
   `encodePublicContext`/`decodePublicContext` round-trip and trailing-byte rejection, and 4-byte
   `xorBytes` Feistel cancellation and truncation checks. (Empty `PublicContext`, Appendix C.2–C.6
   wire codecs, and Appendix D.1 sizes live inline in `PQPAKE/Encoding.lean`.)
5. **FIPS 203 (spec-derived ML-KEM compression boundaries for `d ∈ {4, 5, 10, 11}`) [NISTFIPS203]:**
   Section 4.2.1 `compress` and `decompress` at `q = 3329` across `d ∈ {4, 5, 10, 11}`
   (complementing the `d = 1` checks in `CslibFrontierTests.Crypto.MLKEM`).
-/

public section

namespace CslibFrontierTests.Crypto.Vectors.ProtocolsAndWire

open Cslib.Crypto
open Cslib.Crypto.Protocols.OPRF.RFC9497
open Cslib.Crypto.Protocols.PAKE
open Cslib.Crypto.MLKEM

/-! ### 1. RFC 8017: spec-derived multi-byte `I2OSP` / `OS2IP` and little-endian boundaries -/

/-- RFC 8017 Sections 4.1–4.2 [RFC8017]: spec-derived 2-, 3-, and 4-byte `i2osp` / `os2ip`
encodings and overflow rejections (`256 ^ 3`, `256 ^ 4`), disjoint from the 0–2 byte checks inline
in `ByteString/BigEndian.lean`. -/
theorem rfc8017_i2osp_os2ip_multibyte_boundaries :
    i2osp 2 1 = some [0x00, 0x01] ∧
    i2osp 2 0x0102 = some [0x01, 0x02] ∧
    i2osp 3 0x010203 = some [0x01, 0x02, 0x03] ∧
    i2osp 3 0xffffff = some [0xff, 0xff, 0xff] ∧
    i2osp 3 (2 ^ 24) = none ∧
    i2osp 4 0x01020304 = some [0x01, 0x02, 0x03, 0x04] ∧
    i2osp 4 0xffffffff = some [0xff, 0xff, 0xff, 0xff] ∧
    i2osp 4 (2 ^ 32) = none ∧
    os2ip [0x01, 0x02] = 0x0102 ∧
    os2ip [0x01, 0x02, 0x03] = 0x010203 ∧
    os2ip [0x01, 0x02, 0x03, 0x04] = 0x01020304 ∧
    os2ip [0xff, 0xff, 0xff, 0xff] = 0xffffffff := by
  decide

/-- Spec-derived 4-byte and 8-byte little-endian (`natToFixedBytesLE`, `fixedBytesToNatLE`)
serializations, round-trips, and modular wraparound at `2 ^ 32` and `2 ^ 64` (disjoint from the
2-byte check inline in `ByteString/LittleEndian.lean`). -/
theorem rfc8017_little_endian_multibyte_boundaries :
    (natToFixedBytesLE 4 0x01020304).toList = [0x04, 0x03, 0x02, 0x01] ∧
    (natToFixedBytesLE 8 0x0102030405060708).toList =
      [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01] ∧
    fixedBytesToNatLE (natToFixedBytesLE 4 0x01020304) = 0x01020304 ∧
    fixedBytesToNatLE (natToFixedBytesLE 4 0xffffffff) = 0xffffffff ∧
    fixedBytesToNatLE (natToFixedBytesLE 8 0x0102030405060708) = 0x0102030405060708 ∧
    (natToFixedBytesLE 4 (2 ^ 32 + 1)).toList = [0x01, 0x00, 0x00, 0x00] ∧
    (natToFixedBytesLE 8 (2 ^ 64 + 0x55)).toList =
      [0x55, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := by
  decide

/-! ### 2. RFC 9497: published context strings & DSTs; spec-derived framing & transcripts -/

/-- RFC 9497 Section 3.1 and Appendix A [DavidsonFazHernandezSullivanWood2023]: exact raw byte
vectors of `CreateContextString(mode, suiteID)` across all five standardized ciphersuites (in
`modeOPRF = 0x00`) and across `modeVOPRF = 0x01` and `modePOPRF = 0x02`. -/
theorem rfc9497_context_strings_all_suites_and_modes :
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
       0x53, 0x48, 0x41, 0x4b, 0x45, 0x32, 0x35, 0x36] ∧
    Wire.createContextString Wire.modeVOPRF Wire.p256Sha256.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x01, 0x2d,
       0x50, 0x32, 0x35, 0x36, 0x2d, 0x53, 0x48, 0x41, 0x32, 0x35, 0x36] ∧
    Wire.createContextString Wire.modeVOPRF Wire.ristretto255Sha512.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x01, 0x2d,
       0x72, 0x69, 0x73, 0x74, 0x72, 0x65, 0x74, 0x74, 0x6f,
       0x32, 0x35, 0x35, 0x2d, 0x53, 0x48, 0x41, 0x35, 0x31, 0x32] ∧
    Wire.createContextString Wire.modePOPRF Wire.p384Sha384.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x02, 0x2d,
       0x50, 0x33, 0x38, 0x34, 0x2d, 0x53, 0x48, 0x41, 0x33, 0x38, 0x34] ∧
    Wire.createContextString Wire.modePOPRF Wire.decaf448Shake256.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x02, 0x2d,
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

/-- RFC 9497 [DavidsonFazHernandezSullivanWood2023]: spec-derived `lenPrefixed`,
`parseLenPrefixed` (trailing-byte preservation, empty input, and 256-byte declared-length
rejection), and multi-field `frameFields` checks (disjoint from `RFC9497/WireFormat.lean`). -/
theorem rfc9497_lenPrefixed_and_frameFields_vectors :
    Wire.lenPrefixed [0x01, 0x02, 0x03, 0x04] = some [0x00, 0x04, 0x01, 0x02, 0x03, 0x04] ∧
    Wire.parseLenPrefixed [0x00, 0x03, 0xaa, 0xbb, 0xcc, 0xdd] =
      some ([0xaa, 0xbb, 0xcc], [0xdd]) ∧
    Wire.parseLenPrefixed [] = none ∧
    Wire.parseLenPrefixed [0x01, 0x00, 0xaa] = none ∧
    Wire.frameFields [[0x01, 0x02], [], [0x03]] =
      some [0x00, 0x02, 0x01, 0x02, 0x00, 0x00, 0x00, 0x01, 0x03] := by
  decide

/-- RFC 9497 Sections 2.2 and 3.3 [DavidsonFazHernandezSullivanWood2023]: spec-derived exact raw
hex byte layouts for all seven RFC 9497 hash transcripts (`finalizeInput`, `poprfFinalizeInput`,
`seedInput`, `compositeInput`, `challengeInput`, `framedInfo`, and `deriveKeyPairInput`). -/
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

/-! ### 3. `draft-irtf-cfrg-cpace`: LEB128, streaming parse, and multi-suite padding -/

/-- `draft-irtf-cfrg-cpace` Section 6.3 and Appendix A.1.1: spec-derived single-byte (`0`, `1`,
`127`), 2-byte (`129`, `255`, `16383`), and 3-byte (`16384`, and the standard DWARF/LEB128 vector
`624485 ↔ [0xe5, 0x8e, 0x26]`) encodings, streaming decode, and 0-, 2-, and 3-byte malformed or
overlong rejections (disjoint from the `[0x80]` / `[0x80, 0x00]` checks in `CPace/Framing.lean`). -/
theorem cpace_leb128_multibyte_vectors :
    CPace.leb128Encode 0 = [0x00] ∧
    CPace.leb128Encode 1 = [0x01] ∧
    CPace.leb128Encode 127 = [0x7f] ∧
    CPace.leb128Encode 129 = [0x81, 0x01] ∧
    CPace.leb128Encode 255 = [0xff, 0x01] ∧
    CPace.leb128Encode 16383 = [0xff, 0x7f] ∧
    CPace.leb128Encode 16384 = [0x80, 0x80, 0x01] ∧
    CPace.leb128Encode 624485 = [0xe5, 0x8e, 0x26] ∧
    CPace.leb128Decode [0xff, 0x7f, 0xbb] = some (16383, [0xbb]) ∧
    CPace.leb128Decode [0xe5, 0x8e, 0x26, 0xaa] = some (624485, [0xaa]) ∧
    CPace.leb128Decode [] = none ∧
    CPace.leb128Decode [0x80, 0x80] = none ∧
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
  exact ⟨by decide, by decide, by decide, by decide, by decide, h16383, h16384, h624485,
    by decide, by decide, by decide, by decide, by decide⟩

/-- `draft-irtf-cfrg-cpace` Section 6.3: spec-derived `parsePrependLen` streaming decode with
trailing bytes, truncated payload and overlong header rejection, and multi-field `lvCat` encoding
(disjoint from Appendix A.1.2/A.1.4 vectors inline in `CPace/Framing.lean`). -/
theorem cpace_parsePrependLen_and_lvCat_vectors :
    CPace.lvCat [[0xaa], [], [0xbb, 0xcc]] = [0x01, 0xaa, 0x00, 0x02, 0xbb, 0xcc] ∧
    CPace.parsePrependLen [0x04, 0x31, 0x32, 0x33, 0x34, 0xff] =
      some (CPace.asciiBytes "1234", [0xff]) ∧
    CPace.parsePrependLen [0x00, 0xaa] = some ([], [0xaa]) ∧
    CPace.parsePrependLen [0x04, 0x31, 0x32] = none ∧
    CPace.parsePrependLen [0x80, 0x00] = none := by
  decide

/-- `draft-irtf-cfrg-cpace` Section 8.1: spec-derived `zpadLen`, exact first-block padding, and
`generatorString` layout for three standard CPace cipher-suite block sizes not covered in
`CPace/Framing.lean`: `CPaceP256` (64 B SHA-256 block), `CPaceRistretto255` (128 B SHA-512 block),
and `CPace448` (136 B SHAKE256 rate). (`CPace255` Appendix B.1.1 lives in `CPace/Framing.lean`.) -/
theorem cpace_generatorString_multisuite_padding :
    let prs := CPace.asciiBytes "Password"
    let ci := CPace.asciiBytes "A_B"
    let sid : List Byte := [0x01, 0x02, 0x03, 0x04]
    CPace.zpadLen (CPace.asciiBytes "CPaceP256") prs 64 = 44 ∧
    (CPace.lvCat [CPace.asciiBytes "CPaceP256", prs, CPace.zeroBytes 44]).length = 64 ∧
    CPace.generatorString (CPace.asciiBytes "CPaceP256") prs ci sid 64 =
      [0x09] ++ CPace.asciiBytes "CPaceP256" ++ [0x08] ++ prs ++
        [0x2c] ++ CPace.zeroBytes 44 ++ [0x03] ++ ci ++ [0x04] ++ sid ∧
    CPace.zpadLen (CPace.asciiBytes "CPaceRistretto255") prs 128 = 100 ∧
    (CPace.lvCat [CPace.asciiBytes "CPaceRistretto255", prs, CPace.zeroBytes 100]).length = 128 ∧
    CPace.zpadLen (CPace.asciiBytes "CPace448") prs 136 = 117 ∧
    (CPace.lvCat [CPace.asciiBytes "CPace448", prs, CPace.zeroBytes 117]).length = 136 := by
  intro prs ci sid
  have hzP256 : CPace.zpadLen (CPace.asciiBytes "CPaceP256") prs 64 = 44 := by decide
  have h1 : (CPace.lvCat [CPace.asciiBytes "CPaceP256", prs, CPace.zeroBytes 44]).length = 64 := by
    simp only [CPace.lvCat_cons, CPace.lvCat_nil, List.append_nil, List.length_append,
      CPace.prependLen_length, List.length_replicate]
    decide
  have hgenP256 :
      CPace.generatorString (CPace.asciiBytes "CPaceP256") prs ci sid 64 =
        [0x09] ++ CPace.asciiBytes "CPaceP256" ++ [0x08] ++ prs ++
          [0x2c] ++ CPace.zeroBytes 44 ++ [0x03] ++ ci ++ [0x04] ++ sid := by
    have hdsi : (CPace.asciiBytes "CPaceP256").length = 9 := by decide
    have hprs : prs.length = 8 := by decide
    have hci : ci.length = 3 := by decide
    have hsid : sid.length = 4 := by decide
    simp only [CPace.generatorString, hzP256, CPace.lvCat_cons, CPace.lvCat_nil, List.append_nil,
      CPace.prependLen, hdsi, hprs, hci, hsid, List.length_replicate,
      CPace.leb128Encode_of_lt (by decide : 9 < 128),
      CPace.leb128Encode_of_lt (by decide : 8 < 128),
      CPace.leb128Encode_of_lt (by decide : 44 < 128),
      CPace.leb128Encode_of_lt (by decide : 3 < 128),
      CPace.leb128Encode_of_lt (by decide : 4 < 128), List.append_assoc]
    rfl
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
  exact ⟨hzP256, h1, hgenP256, by decide, h2, by decide, h3⟩

/-! ### 4. `draft-vos-cfrg-pqpake`: spec-derived public context and XOR boundary checks -/

/-- `draft-vos-cfrg-pqpake` Section 3.1 and Appendix C.1: spec-derived `lvEncodeOpt (some [])`,
empty/truncated `lvDecodeExact` checks, and direct byte-level encoding, concrete decoding, and
trailing-byte rejection of a populated 4-field `PublicContext` (disjoint from the inline checks in
`PQPAKE/Encoding.lean`). -/
theorem pqpake_lv_and_publicContext_vectors :
    let ctx : PQPAKE.PublicContext :=
      { sid := Wire.asciiBytes "sid-1", clientID := Wire.asciiBytes "alice",
        serverID := Wire.asciiBytes "bob", extra := Wire.asciiBytes "aux" }
    let ctxBytes : List Byte :=
      [0x00, 0x05, 0x73, 0x69, 0x64, 0x2d, 0x31,
       0x00, 0x05, 0x61, 0x6c, 0x69, 0x63, 0x65,
       0x00, 0x03, 0x62, 0x6f, 0x62,
       0x00, 0x03, 0x61, 0x75, 0x78]
    PQPAKE.lvEncodeOpt (some []) = some [0x00, 0x00] ∧
    PQPAKE.lvDecodeExact [0x00, 0x00] = some [] ∧
    PQPAKE.lvDecodeExact [0x00, 0x02, 0xaa] = none ∧
    PQPAKE.encodePublicContext ctx = some ctxBytes ∧
    PQPAKE.decodePublicContext ctxBytes = some ctx ∧
    PQPAKE.decodePublicContext (ctxBytes ++ [0x00]) = none := by
  intro ctx ctxBytes
  have hdec : PQPAKE.decodePublicContext ctxBytes = some ctx := by
    have hlt : ctxBytes.length < 65536 := by decide
    have h1 : Wire.parseLenPrefixed ctxBytes =
        some (Wire.asciiBytes "sid-1", ctxBytes.drop 7) := by decide
    have h2 : Wire.parseLenPrefixed (ctxBytes.drop 7) =
        some (Wire.asciiBytes "alice", ctxBytes.drop 14) := by decide
    have h3 : Wire.parseLenPrefixed (ctxBytes.drop 14) =
        some (Wire.asciiBytes "bob", ctxBytes.drop 19) := by decide
    have h4 : Wire.parseLenPrefixed (ctxBytes.drop 19) =
        some (Wire.asciiBytes "aux", []) := by decide
    simp only [PQPAKE.decodePublicContext, hlt, ↓reduceIte, Option.bind_eq_bind,
      h1, h2, h3, h4, Option.bind_some, List.isEmpty_nil, ↓reduceIte]
    rfl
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
  exact ⟨by decide, by decide, by decide, by decide, hdec, htrail⟩

/-- `draft-vos-cfrg-pqpake` Section 3.1: spec-derived 4-byte `xorBytes` Feistel cancellation,
self-zeroing, and unequal-length truncation checks (disjoint from the 2-byte example in
`PQPAKE/Encoding.lean`). -/
theorem pqpake_xorBytes_feistel_vectors :
    PQPAKE.xorBytes [0x5a, 0xa5, 0x3c, 0xc3] [0xf0, 0x0f, 0xff, 0x00] =
      [0xaa, 0xaa, 0xc3, 0xc3] ∧
    PQPAKE.xorBytes (PQPAKE.xorBytes [0x5a, 0xa5, 0x3c, 0xc3] [0xf0, 0x0f, 0xff, 0x00])
        [0xf0, 0x0f, 0xff, 0x00] = [0x5a, 0xa5, 0x3c, 0xc3] ∧
    PQPAKE.xorBytes [0xde, 0xad, 0xbe, 0xef] [0xde, 0xad, 0xbe, 0xef] =
      [0x00, 0x00, 0x00, 0x00] ∧
    PQPAKE.xorBytes [0x5a, 0xa5] [0xf0, 0x0f, 0xff] = [0xaa, 0xaa] := by
  decide

/-! ### 5. FIPS 203: ML-KEM compression boundaries (`q = 3329`, `d ∈ {4, 5, 10, 11}`) -/

/-- FIPS 203 Section 4.2.1 [NISTFIPS203]: spec-derived `Compress_d` and `Decompress_d` boundaries
at `q = 3329` across `d ∈ {4, 5, 10, 11}`, checking exact rounding-half-up points, midpoint
mapping `1665 ↔ 2^(d - 1)`, and wraparound at `q - 1 = 3328` (complementing the `d = 1` checks in
`CslibFrontierTests.Crypto.MLKEM`). -/
theorem fips203_mlkem_compress_decompress_boundaries :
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
