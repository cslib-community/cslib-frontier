/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.ByteString.Blocks
public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian

/-!
# Wycheproof-style adversarial edge-case vectors: byte-string codecs

Kernel-checked adversarial edge-case theorems for the byte-string primitives in
`CslibFrontier.Crypto.Primitives.ByteString.{Basic,BigEndian,LittleEndian,Blocks}`, covering all
six Wycheproof failure categories:

1. **Non-canonical lengths & malformed encodings:** leading-zero ambiguity in `os2ip`, canonical
   width separation in `i2osp`, and zero-width nonzero rejection.
2. **Truncated & oversized inputs:** exact rejection thresholds at `256 ^ k` (`k = 0, 1, 2, 3, 4,
   8`) for `i2osp` and bit-length boundaries for `bytesToBitsBE`.
3. **Empty / zero / all-ones edge cases:** empty byte strings, all-`0x00` and all-`0xFF` words at
   1-, 4-, and 8-byte widths, and zero-width little-endian collapse.
4. **1-bit & 1-byte tamper / endianness confusion:** LSB/MSB bit flips, big-endian vs.
   little-endian byte-order traps, and strict lexicographic order preservation.
5. **Domain-separation & framing collision attacks:** unframed concatenation collisions under raw
   `++` / `os2ip` contrasted with fixed-width slot separation in `FixedBytes.pairBlocks`.
6. **Boundary overflows & modular wraparound:** silent modulo-`2 ^ (8 * k)` wraparound in
   `natToFixedBytesBE` and `natToFixedBytesLE` contrasted with explicit `none` rejection in `i2osp`
   at `256`, `65536`, `2 ^ 32`, and `2 ^ 64`.
-/

public section

namespace CslibFrontierTests.Crypto.AdversarialVectors.ByteString

open Cslib.Crypto

/-! ## Category 1: Non-canonical lengths & malformed encodings -/

/-- Leading zero bytes create distinct byte strings that collapse to the same integer under `os2ip`
when callers omit an exact length check. -/
theorem os2ip_leadingZero_collision :
    os2ip [0x00, 0x01] = os2ip [0x01] ∧
      ([0x00, 0x01] : List Byte) ≠ [0x01] := by
  decide

/-- Empty, single-zero, and multi-zero byte strings all decode to `0` under `os2ip`. -/
theorem os2ip_multipleLeadingZeros_zero :
    os2ip [] = 0 ∧ os2ip [0x00] = 0 ∧ os2ip [0x00, 0x00, 0x00, 0x00] = 0 := by
  decide

/-- Fixed-width `i2osp` preserves width separation and encodes small values with leading zeros. -/
theorem i2osp_canonical_width_disjoint :
    i2osp 1 1 ≠ i2osp 2 1 ∧ i2osp 2 1 = some [0x00, 0x01] := by
  decide

/-- Zero-width `i2osp 0` accepts only `0` and rejects every positive integer. -/
theorem i2osp_zeroWidth_nonzero_rejected :
    i2osp 0 0 = some [] ∧ i2osp 0 1 = none ∧ i2osp 0 255 = none := by
  decide

/-! ## Category 2: Truncated & oversized inputs -/

/-- Single-byte `i2osp 1` accepts `0xff` (`255`) and rejects `256`. -/
theorem i2osp_oneByte_oversized_rejected :
    i2osp 1 255 = some [0xff] ∧ i2osp 1 256 = none := by
  decide

/-- Two-byte `i2osp 2` accepts `0xffff` (`65535`) and rejects `65536`. -/
theorem i2osp_twoByte_oversized_rejected :
    i2osp 2 65535 = some [0xff, 0xff] ∧ i2osp 2 65536 = none := by
  decide

/-- Three-byte `i2osp 3` accepts `256 ^ 3 - 1` and rejects `256 ^ 3`. -/
theorem i2osp_threeByte_oversized_rejected :
    i2osp 3 (256 ^ 3 - 1) = some [0xff, 0xff, 0xff] ∧ i2osp 3 (256 ^ 3) = none := by
  decide

/-- Four-byte (`u32`) `i2osp 4` accepts `2 ^ 32 - 1` and rejects `2 ^ 32`. -/
theorem i2osp_fourByte_u32_oversized_rejected :
    i2osp 4 (2 ^ 32 - 1) = some [0xff, 0xff, 0xff, 0xff] ∧ i2osp 4 (2 ^ 32) = none := by
  decide

/-- Eight-byte (`u64`) `i2osp 8` accepts `2 ^ 64 - 1` and rejects `2 ^ 64`. -/
theorem i2osp_eightByte_u64_oversized_rejected :
    i2osp 8 (2 ^ 64 - 1) = some [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] ∧
      i2osp 8 (2 ^ 64) = none := by
  decide

/-- Big-endian bit serialization produces exact multiples of eight bits across 0-, 1-, and 2-byte
inputs. -/
theorem bytesToBitsBE_length_truncation_gap :
    (bytesToBitsBE []).length = 0 ∧
      (bytesToBitsBE [0xaa]).length = 8 ∧
      (bytesToBitsBE [0xaa, 0xbb]).length = 16 := by
  decide

/-! ## Category 3: Empty / zero / all-ones edge cases -/

/-- Empty inputs and all-zero 4-byte strings map to zero under big-endian codecs. -/
theorem empty_and_zero_bigEndian_edges :
    os2ip [] = 0 ∧
      i2osp 4 0 = some [0x00, 0x00, 0x00, 0x00] ∧
      bytesToBitsBE [] = [] := by
  decide

/-- Extreme single-byte values `0x00` and `0xff` expand to all-`false` and all-`true` bit words. -/
theorem allOnes_byteBitsBE_and_zero :
    byteBitsBE 0x00 = List.replicate 8 false ∧
      byteBitsBE 0xff = List.replicate 8 true := by
  decide

/-- All-zero and all-ones 4-byte (`u32`) inputs evaluate to `0` and `2 ^ 32 - 1` in little-endian
order. -/
theorem allZero_allOnes_littleEndian_u32 :
    fixedBytesToNatLE (fun _ : Fin 4 => (0x00 : Byte)) = 0 ∧
      fixedBytesToNatLE (fun _ : Fin 4 => (0xff : Byte)) = 2 ^ 32 - 1 := by
  decide

/-- All-zero and all-ones 8-byte (`u64`) inputs evaluate to `0` and `2 ^ 64 - 1` in little-endian
order. -/
theorem allZero_allOnes_littleEndian_u64 :
    fixedBytesToNatLE (fun _ : Fin 8 => (0x00 : Byte)) = 0 ∧
      fixedBytesToNatLE (fun _ : Fin 8 => (0xff : Byte)) = 2 ^ 64 - 1 := by
  decide

/-- Zero-width little-endian encoding collapses every natural number to `0`. -/
theorem zeroWidth_littleEndian_collapses :
    fixedBytesToNatLE (natToFixedBytesLE 0 0) = 0 ∧
      fixedBytesToNatLE (natToFixedBytesLE 0 42) = 0 := by
  decide

/-! ## Category 4: 1-bit & 1-byte tamper / endianness confusion -/

/-- Endianness confusion: `[0x01, 0x00]` decodes to `256` in big-endian (`os2ip`) but encodes `1`
in little-endian (`natToFixedBytesLE 2 1`). -/
theorem endianness_confusion_twoByte :
    os2ip [0x01, 0x00] = 256 ∧
      (natToFixedBytesLE 2 1).toList = [0x01, 0x00] ∧
      fixedBytesToNatLE (natToFixedBytesLE 2 1) = 1 := by
  decide

/-- Flipping either the LSB (`0x01`) or MSB (`0x80`) of a zero byte changes both its bit expansion
and its decoded big-endian value. -/
theorem singleBit_lsb_msb_tamper_be :
    os2ip [0x00, 0x01] = 1 ∧
      os2ip [0x80, 0x00] = 32768 ∧
      byteBitsBE 0x00 ≠ byteBitsBE 0x01 ∧
      byteBitsBE 0x00 ≠ byteBitsBE 0x80 := by
  decide

/-- Flipping either the least-significant bit or the most-significant bit of a 32-bit little-endian
word strictly alters `fixedBytesToNatLE`. -/
theorem singleBit_tamper_le_u32 :
    fixedBytesToNatLE (natToFixedBytesLE 4 0x12345678) ≠
        fixedBytesToNatLE (natToFixedBytesLE 4 0x12345679) ∧
      fixedBytesToNatLE (natToFixedBytesLE 4 0x12345678) ≠
        fixedBytesToNatLE (natToFixedBytesLE 4 0x92345678) := by
  decide

/-- Single-byte carry and 1-bit increments preserve strict lexicographic order under
`bytesToBitsBE`. -/
theorem singleByte_tamper_lexOrder_preserved :
    bytesToBitsBE [0x12, 0x34] < bytesToBitsBE [0x12, 0x35] ∧
      bytesToBitsBE [0x12, 0xff] < bytesToBitsBE [0x13, 0x00] := by
  constructor
  · rw [bytesToBitsBE_lt_iff_lt (show ([0x12, 0x34] : List Byte).length =
      ([0x12, 0x35] : List Byte).length from rfl)]
    decide
  · rw [bytesToBitsBE_lt_iff_lt (show ([0x12, 0xff] : List Byte).length =
      ([0x13, 0x00] : List Byte).length from rfl)]
    decide

/-! ## Category 5: Domain-separation & framing collision attacks -/

/-- Unframed byte concatenation suffers boundary-shift collisions (`[0x01, 0x02] ++ [0x03] = [0x01]
++ [0x02, 0x03]`), which remain identical under `os2ip`. -/
theorem rawConcat_os2ip_ambiguity :
    ([0x01, 0x02] : List Byte) ++ [0x03] = [0x01] ++ [0x02, 0x03] ∧
      os2ip ([0x01, 0x02] ++ [0x03]) = os2ip ([0x01] ++ [0x02, 0x03]) := by
  decide

/-- Concrete 2-byte left block `0x01 0x02` for fixed-width block-pairing checks. -/
def leftBlock2 : FixedBytes 2 := natToFixedBytesLE 2 0x0201

/-- Concrete 2-byte right block `0x03 0x04` for fixed-width block-pairing checks. -/
def rightBlock2 : FixedBytes 2 := natToFixedBytesLE 2 0x0403

/-- Fixed-width `FixedBytes.pairBlocks` keeps left and right slots unambiguous and rejects block
swaps (`pairBlocks left right ≠ pairBlocks right left`). -/
theorem pairBlocks_slot_separation :
    FixedBytes.pairBlocks leftBlock2 rightBlock2 (finProdFinEquiv (0, ⟨0, by decide⟩)) = 0x01 ∧
      FixedBytes.pairBlocks leftBlock2 rightBlock2 (finProdFinEquiv (1, ⟨0, by decide⟩)) = 0x03 ∧
      FixedBytes.pairBlocks leftBlock2 rightBlock2 ≠
        FixedBytes.pairBlocks rightBlock2 leftBlock2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [FixedBytes.pairBlocks_left]
    decide
  · rw [FixedBytes.pairBlocks_right]
    decide
  · intro h
    have h0 := congrFun h (finProdFinEquiv (0, ⟨0, by decide⟩))
    rw [FixedBytes.pairBlocks_left, FixedBytes.pairBlocks_left] at h0
    exact absurd h0 (by decide)

/-! ## Category 6: Boundary overflows & modular wraparound -/

/-- Total big-endian encoding `natToFixedBytesBE` silently wraps modulo `256 ^ k` at `2 ^ 8`,
`2 ^ 16`, `2 ^ 32`, and `2 ^ 64`. -/
theorem natToFixedBytesBE_silent_wraparound :
    os2ip (natToFixedBytesBE 1 256).toList = 0 ∧
      os2ip (natToFixedBytesBE 2 65536).toList = 0 ∧
      os2ip (natToFixedBytesBE 4 (2 ^ 32)).toList = 0 ∧
      os2ip (natToFixedBytesBE 8 (2 ^ 64)).toList = 0 := by
  simp only [os2ip_natToFixedBytesBE]
  decide

/-- Little-endian `natToFixedBytesLE` silently wraps modulo `2 ^ (8 * k)` at byte, `u16`, and `u32`
boundaries, colliding `2 ^ 32 + 7` with `7`. -/
theorem natToFixedBytesLE_silent_wraparound_u16_u32 :
    natToFixedBytesLE 1 256 = natToFixedBytesLE 1 0 ∧
      natToFixedBytesLE 2 65536 = natToFixedBytesLE 2 0 ∧
      natToFixedBytesLE 4 (2 ^ 32) = natToFixedBytesLE 4 0 ∧
      natToFixedBytesLE 4 (2 ^ 32 + 7) = natToFixedBytesLE 4 7 := by
  decide

/-- Little-endian `natToFixedBytesLE 8` silently wraps modulo `2 ^ 64`, colliding `2 ^ 64` with `0`
and `2 ^ 64 + 0xdeadbeef` with `0xdeadbeef`. -/
theorem natToFixedBytesLE_silent_wraparound_u64 :
    natToFixedBytesLE 8 (2 ^ 64) = natToFixedBytesLE 8 0 ∧
      natToFixedBytesLE 8 (2 ^ 64 + 0xdeadbeef) = natToFixedBytesLE 8 0xdeadbeef := by
  decide

/-- At the `u16` boundary `65535` vs. `65536`, `i2osp 2` agrees with `natToFixedBytesBE 2` below
overflow and rejects `65536` with `none`, whereas `natToFixedBytesBE 2` wraps to `0`. -/
theorem i2osp_vs_natToFixedBytesBE_boundary_divergence :
    i2osp 2 65535 = some (natToFixedBytesBE 2 65535).toList ∧
      i2osp 2 65536 = none ∧
      os2ip (natToFixedBytesBE 2 65536).toList = 0 := by
  refine ⟨i2osp_eq_natToFixedBytesBE (by decide), by decide, ?_⟩
  rw [os2ip_natToFixedBytesBE]

end CslibFrontierTests.Crypto.AdversarialVectors.ByteString
