/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.ByteString.Automation.Init
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.ByteString.Blocks
public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
public import CslibFrontier.Crypto.Primitives.ByteString.Uniform
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Foundations.Data.BitString.List.ZipWith
import Mathlib.Data.List.OfFn

/-!
# Automation spine for byte strings, endian codecs, blocks, and XOR operations

This companion module provides the `byte_simps` simp set and scoped `grind` equations and patterns
across `ByteString`, `BigEndian`, `LittleEndian`, `Blocks`, `Uniform`, `BitString.Block`, and
pointwise bit/byte XOR operations:

* **Byte and fixed-length string lengths**: `FixedBytes.length_toList`, `toList_ofListExact`,
  `ofListExact_toList`, `getElem_toList`, `ofListExact_apply`, `length_byteBitsBE`,
  `length_bytesToBitsBE`, `bytesToBitsBE_append`, and `byte_val_lt`.
* **Endian and bit-byte round-trips**: `bitsToFixedBytesBE_bytesToBitsBE`, `os2ip_singleton`,
  `i2osp_length`, `os2ip_i2osp`, `fixedBytesToNatLE_natToFixedBytesLE_mod`, and
  `fixedBytesToNatLE_lt` alongside the existing `BigEndian` and `LittleEndian` round-trips.
* **Block pairing and slicing**: `FixedBytes.toList_pairBlocks`, `pairBlocks_left`,
  `pairBlocks_right`, `BitString.blocksEquiv` cancellation, and `length_listBlock` /
  `length_listBlock_le` / `length_listBlock_of_le`.
* **XOR involutions and lengths**: `Byte` bitwise XOR (`^^^`) laws (`byte_xor_val`, `byte_xor_self`,
  `byte_xor_zero`, `zero_xor_byte`, `byte_xor_self_left`, `byte_xor_self_right`, `byte_xor_comm`,
  `byte_xor_assoc`), `List Byte` pointwise XOR (`zipWith_byteXor_*`), and `List Bool` pointwise XOR
  (`zipWith_xor_*`, `listXor_*`).

All scoped `grind` rules live in `Cslib.Crypto` (matching `BigEndian` and `LittleEndian`), so
`open scoped Cslib.Crypto` activates the full byte-string `grind` theory at once.

## Main results

* `Cslib.Crypto.FixedBytes.ofListExact_toList`, `Cslib.Crypto.FixedBytes.getElem_toList`,
  `Cslib.Crypto.FixedBytes.ofListExact_apply`, `Cslib.Crypto.FixedBytes.toList_pairBlocks`:
  round-trip, indexing, and concatenation equations for `FixedBytes`.
* `Cslib.Crypto.byte_val_lt`, `Cslib.Crypto.length_byteBitsBE`,
  `Cslib.Crypto.bytesToBitsBE_nil`, `Cslib.Crypto.bytesToBitsBE_cons`,
  `Cslib.Crypto.bytesToBitsBE_append`, `Cslib.Crypto.bitsToFixedBytesBE_bytesToBitsBE`,
  `Cslib.Crypto.bitsToFixedBytesBE_bytesToBitsBE_append`:
  bit-serialization lengths, append homomorphism, and inverse round-trips.
* `Cslib.Crypto.os2ip_singleton`, `Cslib.Crypto.fixedBytesToNatLE_natToFixedBytesLE_mod`:
  big-endian singleton decoding and unconditional little-endian modulo round-trip.
* `Cslib.Crypto.length_listBlock`, `Cslib.Crypto.length_listBlock_le`,
  `Cslib.Crypto.length_listBlock_of_le`: chunk-length equations and bounds for
  `BitString.listBlock`.
* `Cslib.Crypto.byte_xor_val`, `Cslib.Crypto.byte_xor_self`, `Cslib.Crypto.byte_xor_zero`,
  `Cslib.Crypto.zero_xor_byte`, `Cslib.Crypto.byte_xor_comm`, `Cslib.Crypto.byte_xor_assoc`,
  `Cslib.Crypto.byte_xor_self_left`, `Cslib.Crypto.byte_xor_self_right`,
  `Cslib.Crypto.zipWith_byteXor_self_left`, `Cslib.Crypto.zipWith_byteXor_self_right`,
  `Cslib.Crypto.zipWith_byteXor_self`, `Cslib.Crypto.zipWith_byteXor_comm`,
  `Cslib.Crypto.zipWith_xor_self`, `Cslib.Crypto.zipWith_xor_comm`,
  `Cslib.Crypto.zipWith_xor_assoc`: byte and bit-list XOR algebra and involutions.
-/

public section

namespace Cslib.Crypto

open Cslib.BitString

/-! ### `FixedBytes` round-trips, indexing, and block concatenation -/

namespace FixedBytes

/-- Reconstructing a `FixedBytes n` from its list view recovers the original byte string. -/
@[byte_simps] theorem ofListExact_toList {n : ℕ} (X : FixedBytes n) :
    ofListExact X.toList X.length_toList = X :=
  List.ofFn_inj.mp (toList_ofListExact X.toList X.length_toList)

/-- Indexing into `X.toList` reads the corresponding coordinate of `X`. -/
@[byte_simps] theorem getElem_toList {n : ℕ} (X : FixedBytes n) {i : ℕ} (hi : i < X.toList.length) :
    X.toList[i] = X ⟨i, by simpa only [length_toList] using hi⟩ := by
  simp [toList]

/-- Evaluating `ofListExact X h` at index `i` reads `X[i.val]`. -/
@[byte_simps] theorem ofListExact_apply {n : ℕ} (X : List Byte) (h : X.length = n) (i : Fin n) :
    ofListExact X h i = X[i.val]'(h.symm ▸ i.isLt) := by
  have hget := getElem_toList (ofListExact X h)
    (i := i.val) (by rw [length_toList]; exact i.isLt)
  rw [← hget]
  simp [toList_ofListExact]

/-- The list view of `pairBlocks left right` is the concatenation `left.toList ++ right.toList`. -/
@[byte_simps] theorem toList_pairBlocks {width : ℕ} (left right : FixedBytes width) :
    (pairBlocks left right).toList = left.toList ++ right.toList := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
  have hi : i < 2 * width := by simpa only [length_toList] using hi₁
  rw [getElem_toList, List.getElem_append]
  by_cases hlt : i < width
  · have hlt' : i < left.toList.length := by simpa only [length_toList] using hlt
    rw [dite_eq_left hlt', getElem_toList]
    have hidx : (⟨i, hi⟩ : Fin (2 * width)) = finProdFinEquiv ((0 : Fin 2), ⟨i, hlt⟩) := by
      ext
      simp [finProdFinEquiv_apply_val]
    rw [hidx, pairBlocks_left]
  · have hnot : ¬ i < left.toList.length := by simpa only [length_toList] using hlt
    rw [dite_eq_right hnot, getElem_toList]
    have hidx :
        (⟨i, hi⟩ : Fin (2 * width)) = finProdFinEquiv ((1 : Fin 2), ⟨i - width, by omega⟩) := by
      ext
      simp only [finProdFinEquiv_apply_val, Fin.val_one]
      omega
    rw [hidx, pairBlocks_right]
    congr 1
    ext
    simp [length_toList]

end FixedBytes

/-! ### Byte bounds, bit serialization, and endian round-trips -/

/-- Every `Byte` has unsigned integer value strictly below `256`. -/
theorem byte_val_lt (b : Byte) : b.val < 256 := b.isLt

/-- Every byte serializes to exactly eight big-endian bits. -/
@[byte_simps, scoped grind =] theorem length_byteBitsBE (x : Byte) :
    (byteBitsBE x).length = 8 :=
  length_binaryWord x.isLt

/-- Serializing the empty byte list produces the empty bit list. -/
@[byte_simps, scoped grind =] theorem bytesToBitsBE_nil :
    bytesToBitsBE [] = [] := rfl

/-- Serializing a cons prepends the eight big-endian bits of the head byte. -/
@[byte_simps, scoped grind =] theorem bytesToBitsBE_cons (x : Byte) (X : List Byte) :
    bytesToBitsBE (x :: X) = byteBitsBE x ++ bytesToBitsBE X := rfl

/-- Big-endian bit serialization distributes over list concatenation. -/
@[byte_simps, scoped grind =] theorem bytesToBitsBE_append (X Y : List Byte) :
    bytesToBitsBE (X ++ Y) = bytesToBitsBE X ++ bytesToBitsBE Y := by
  induction X with
  | nil => rfl
  | cons x X ih => simp [bytesToBitsBE_cons, ih, List.append_assoc]

/-- Converting a fixed-length byte string to big-endian bits and back recovers the byte string. -/
@[byte_simps, scoped grind =] theorem bitsToFixedBytesBE_bytesToBitsBE {n : ℕ}
    (X : FixedBytes n) :
    bitsToFixedBytesBE n (bytesToBitsBE X.toList) = X := by
  have hlen : (bytesToBitsBE X.toList).length = 8 * n := by
    simp [length_bytesToBitsBE]
  have hbits : bytesToBitsBE (bitsToFixedBytesBE n (bytesToBitsBE X.toList)).toList =
      bytesToBitsBE X.toList :=
    bytesToBitsBE_bitsToFixedBytesBE n (bytesToBitsBE X.toList) hlen
  have hlist : (bitsToFixedBytesBE n (bytesToBitsBE X.toList)).toList = X.toList := by
    have hlt_iff := fun {A B : List Byte} (hl : A.length = B.length) =>
      bytesToBitsBE_lt_iff_lt (X := A) (Y := B) hl
    have hl : (bitsToFixedBytesBE n (bytesToBitsBE X.toList)).toList.length = X.toList.length := by
      simp
    rcases lt_trichotomy (bitsToFixedBytesBE n (bytesToBitsBE X.toList)).toList X.toList with
      h | h | h
    · exact absurd ((hlt_iff hl).mpr h) (by rw [hbits]; exact lt_irrefl _)
    · exact h
    · exact absurd ((hlt_iff hl.symm).mpr h) (by rw [hbits]; exact lt_irrefl _)
  exact funext fun i => by
    have := congrArg (fun l : List Byte => l[i.val]?) hlist
    simpa [FixedBytes.toList] using this

/-- Converting two fixed-length byte strings to big-endian bits, concatenating them, and decoding
into `FixedBytes (2 * w)` recovers `FixedBytes.pairBlocks L R`. -/
@[byte_simps, scoped grind =] theorem bitsToFixedBytesBE_bytesToBitsBE_append {w : ℕ}
    (L R : FixedBytes w) :
    bitsToFixedBytesBE (2 * w) (bytesToBitsBE L.toList ++ bytesToBitsBE R.toList) =
      FixedBytes.pairBlocks L R := by
  rw [← bytesToBitsBE_append, ← FixedBytes.toList_pairBlocks, bitsToFixedBytesBE_bytesToBitsBE]

/-- Big-endian decoding of a single byte is its unsigned value. -/
@[scoped grind =] theorem os2ip_singleton (b : Byte) :
    os2ip [b] = b.val := by
  simp

/-- Little-endian decoding of `natToFixedBytesLE k n` recovers `n % 2 ^ (8 * k)` for every `n`. -/
@[byte_simps, scoped grind =] theorem fixedBytesToNatLE_natToFixedBytesLE_mod (k n : ℕ) :
    fixedBytesToNatLE (natToFixedBytesLE k n) = n % 2 ^ (8 * k) := by
  have heq : natToFixedBytesLE k n = natToFixedBytesLE k (n % 2 ^ (8 * k)) := by
    funext i
    apply Fin.ext
    simp only [natToFixedBytesLE]
    have hdiv : 2 ^ (8 * i.val) * 2 ^ 8 ∣ 2 ^ (8 * k) := by
      rw [← Nat.pow_add]
      exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨m, hm⟩ := hdiv
    rw [hm, Nat.mul_assoc, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  rw [heq, fixedBytesToNatLE_natToFixedBytesLE (Nat.mod_lt n (Nat.two_pow_pos _))]

/-! ### Chunk / block length equations and bounds -/

/-- Exact length of the `i`-th `k`-element block of a list `z`. -/
@[byte_simps, scoped grind =] theorem length_listBlock {α : Type*} (k : ℕ) (z : List α) (i : ℕ) :
    (BitString.listBlock k z i).length = min k (z.length - i * k) := by
  simp [BitString.listBlock]

/-- Every `k`-element block extracted by `BitString.listBlock` has length at most `k`. -/
theorem length_listBlock_le {α : Type*} (k : ℕ) (z : List α) (i : ℕ) :
    (BitString.listBlock k z i).length ≤ k := by
  simp [BitString.listBlock]

/-- An in-bounds block extracted by `BitString.listBlock` has exact length `k`. -/
theorem length_listBlock_of_le {α : Type*} {k : ℕ} {z : List α} {i : ℕ}
    (h : (i + 1) * k ≤ z.length) :
    (BitString.listBlock k z i).length = k := by
  rw [length_listBlock, Nat.min_eq_left]
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

/-! ### Byte and bit-list XOR algebra, involutions, and lengths -/

/-- Bitwise XOR on `Byte` computes `Nat.xor` on unsigned values without wraparound. -/
@[byte_simps, scoped grind =] theorem byte_xor_val (a b : Byte) :
    (a ^^^ b).val = a.val ^^^ b.val := by
  change (a.val ^^^ b.val) % 2 ^ 8 = a.val ^^^ b.val
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt b.isLt)

/-- Bitwise XOR of a byte with itself is `0`. -/
@[byte_simps, scoped grind =] theorem byte_xor_self (a : Byte) : a ^^^ a = 0 := by
  apply Fin.ext
  simp

/-- Bitwise XOR with `0` on the right is the identity on `Byte`. -/
@[byte_simps, scoped grind =] theorem byte_xor_zero (a : Byte) : a ^^^ 0 = a := by
  apply Fin.ext
  simp

/-- Bitwise XOR with `0` on the left is the identity on `Byte`. -/
@[byte_simps, scoped grind =] theorem zero_xor_byte (a : Byte) : 0 ^^^ a = a := by
  apply Fin.ext
  simp

/-- Bitwise XOR on `Byte` is commutative. -/
theorem byte_xor_comm (a b : Byte) : a ^^^ b = b ^^^ a := by
  apply Fin.ext
  simp [Nat.xor_comm]

/-- Bitwise XOR on `Byte` is associative. -/
theorem byte_xor_assoc (a b c : Byte) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply Fin.ext
  simp [Nat.xor_assoc]

/-- Left involution of bitwise XOR on `Byte`. -/
@[byte_simps, scoped grind =] theorem byte_xor_self_left (a b : Byte) :
    a ^^^ (a ^^^ b) = b := by
  rw [← byte_xor_assoc, byte_xor_self, zero_xor_byte]

/-- Right involution of bitwise XOR on `Byte`. -/
@[byte_simps, scoped grind =] theorem byte_xor_self_right (a b : Byte) :
    (a ^^^ b) ^^^ b = a := by
  rw [byte_xor_assoc, byte_xor_self, byte_xor_zero]

/-- Pointwise XOR of equal-length byte lists is left-involutive. -/
@[byte_simps, scoped grind =] theorem zipWith_byteXor_self_left :
    ∀ pad msg : List Byte, pad.length = msg.length →
      List.zipWith (· ^^^ ·) pad (List.zipWith (· ^^^ ·) pad msg) = msg
  | [], [], _ => rfl
  | a :: pad, b :: msg, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zipWith_cons_cons, byte_xor_self_left, zipWith_byteXor_self_left pad msg h]

/-- Pointwise XOR of equal-length byte lists is right-involutive. -/
@[byte_simps, scoped grind =] theorem zipWith_byteXor_self_right :
    ∀ msg pad : List Byte, msg.length = pad.length →
      List.zipWith (· ^^^ ·) (List.zipWith (· ^^^ ·) msg pad) pad = msg
  | [], [], _ => rfl
  | a :: msg, b :: pad, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zipWith_cons_cons, byte_xor_self_right, zipWith_byteXor_self_right msg pad h]

/-- Pointwise XOR of a byte list with itself produces all zero bytes of the same length. -/
@[byte_simps, scoped grind =] theorem zipWith_byteXor_self :
    ∀ bs : List Byte, List.zipWith (· ^^^ ·) bs bs = List.replicate bs.length 0
  | [] => rfl
  | b :: bs => by
    simp only [List.zipWith_cons_cons, byte_xor_self, zipWith_byteXor_self bs, List.length_cons,
      List.replicate_succ]

/-- Pointwise XOR on byte lists is commutative. -/
theorem zipWith_byteXor_comm :
    ∀ xs ys : List Byte, List.zipWith (· ^^^ ·) xs ys = List.zipWith (· ^^^ ·) ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [List.zipWith_cons_cons, byte_xor_comm, zipWith_byteXor_comm xs ys]

/-- Pointwise XOR of a bit list with itself produces all `false` bits of the same length. -/
@[byte_simps, scoped grind =] theorem zipWith_xor_self :
    ∀ bs : List Bool, List.zipWith Bool.xor bs bs = List.replicate bs.length false
  | [] => rfl
  | b :: bs => by
    simp only [List.zipWith_cons_cons, Bool.xor_self, zipWith_xor_self bs, List.length_cons,
      List.replicate_succ]

/-- Pointwise XOR on bit lists is commutative. -/
theorem zipWith_xor_comm :
    ∀ xs ys : List Bool, List.zipWith Bool.xor xs ys = List.zipWith Bool.xor ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [List.zipWith_cons_cons, Bool.xor_comm, zipWith_xor_comm xs ys]

/-- Pointwise XOR on bit lists is associative. -/
theorem zipWith_xor_assoc :
    ∀ xs ys zs : List Bool,
      List.zipWith Bool.xor (List.zipWith Bool.xor xs ys) zs =
        List.zipWith Bool.xor xs (List.zipWith Bool.xor ys zs)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x :: xs, y :: ys, z :: zs => by
    simp only [List.zipWith_cons_cons, Bool.xor_assoc, zipWith_xor_assoc xs ys zs]

/-! ### Tier 4 (`byte_simps`) and Tier 2/3 (`scoped grind`) registrations -/

attribute [byte_simps]
  FixedBytes.length_toList
  FixedBytes.toList_ofListExact
  FixedBytes.pairBlocks_left
  FixedBytes.pairBlocks_right
  FixedBytes.card
  length_bytesToBitsBE
  byteOfBitsBE_byteBitsBE
  byteBitsBE_byteOfBitsBE
  bytesToBitsBE_bitsToFixedBytesBE
  os2ip_nil
  os2ip_cons
  os2ip_append
  i2osp_eq_none_iff
  i2osp_isSome_iff
  i2osp_os2ip
  os2ip_natToFixedBytesBE
  natToFixedBytesLE_fixedBytesToNatLE
  fixedBytesToNatLE_natToFixedBytesLE
  BitString.block_apply
  BitString.blocksEquiv_apply
  BitString.block_blocksEquiv_symm
  BitString.blocksEquiv_symm_block
  BitString.zipWith_xor_self_left
  BitString.zipWith_xor_self_right
  BitString.zipWith_xor_replicate_false_left
  BitString.zipWith_xor_replicate_false_right
  BitString.length_listXor
  BitString.ofList_listXor_pair
  BitString.listXor_pair_self_left
  BitString.listXor_pair_self_left_of_length
  List.length_append
  List.length_take
  List.length_drop
  List.length_cons
  List.length_nil
  List.length_replicate
  List.length_zipWith
  List.take_left'
  List.drop_left'
  Nat.pow_zero
  Nat.mul_one
  Nat.add_zero

attribute [scoped grind =]
  FixedBytes.length_toList
  FixedBytes.toList_ofListExact
  FixedBytes.ofListExact_toList
  FixedBytes.getElem_toList
  FixedBytes.ofListExact_apply
  FixedBytes.toList_pairBlocks
  FixedBytes.pairBlocks_left
  FixedBytes.pairBlocks_right
  length_bytesToBitsBE
  byteOfBitsBE_byteBitsBE
  byteBitsBE_byteOfBitsBE
  bytesToBitsBE_bitsToFixedBytesBE
  os2ip_append
  BitString.block_apply
  BitString.blocksEquiv_apply
  BitString.block_blocksEquiv_symm
  BitString.blocksEquiv_symm_block
  BitString.zipWith_xor_self_left
  BitString.zipWith_xor_self_right
  BitString.zipWith_xor_replicate_false_left
  BitString.zipWith_xor_replicate_false_right
  BitString.length_listXor
  BitString.ofList_listXor_pair
  BitString.listXor_pair_self_left
  BitString.listXor_pair_self_left_of_length

scoped grind_pattern byte_val_lt => b.val
scoped grind_pattern i2osp_length => i2osp len n, bs.length
scoped grind_pattern os2ip_i2osp => i2osp len n, os2ip bs
scoped grind_pattern fixedBytesToNatLE_lt => fixedBytesToNatLE b
scoped grind_pattern length_listBlock_le => (BitString.listBlock k z i).length

end Cslib.Crypto

end
