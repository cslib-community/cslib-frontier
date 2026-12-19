/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.SLHDSA.WOTS.Digits
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Shared Primitives for Stateful Hash-Based Signatures (RFC 8391 and RFC 8554)

This module provides the shared encoding, address, digit-checksum, uniform sampling, and binary
Merkle indexing primitives reused across `WOTSPlus`, `LMOTS`, `XMSS`, and `LMS`:

1. **Fixed-width big-endian integer encoders** (`u16Bytes`, `u32Bytes`, `u64Bytes`) built on
   `Cslib.Crypto.natToFixedBytesBE` / `Cslib.Crypto.i2osp`, with exact length and injectivity
   theorems.
2. **RFC 8391 Section 2.5 `ADRS` (32-byte address):** `ADRSType`, `ADRS`, typed constructors and
   mutators, `encodeADRS : ADRS → List Cslib.Crypto.Byte`, exact 32-byte length
   (`encodeADRS_length`), and full injectivity / domain separation (`encodeADRS_injective`).
3. **Shared `base_w` injectivity, checksum range, and complement-checksum incomparability**
   (`base2b_injective_of_mul_eq`, `sum_base2b_natToFixedBytesBE`, `checksum_vectors_exists_gt`,
   `complementChecksum_lt`).
4. **Uniform `FixedBytes` samplers, coordinate-update invariance, and strict-PPT certificates**
   (`sampleFixedBytes`, `sampleFixedBytesVec`, `sampleFixedBytesTable`,
   `eval_sampleFixedBytesVec_update`, `eval_sampleFixedBytesTable_update`,
   `isPPTOn_sampleFixedBytes`, `isPPTOn_sampleFixedBytesVec`, `isPPTOn_sampleFixedBytesTable`).
5. **Shared binary Merkle tree indexing and parity/sibling step** (`merkleSiblingPos`,
   `merkleSiblingPos_lt`, `div_two_pow_lt`, `two_mul_lt_pow_sub`, `merkle_parity_step`).

## References

* A. Huelsing, D. Butin, S. Gazdag, J. Rijneveld, and A. Mohaisen, *XMSS: eXtended Merkle
  Signature Scheme*, IETF RFC 8391 (May 2018), Section 2.5.
* D. McGrew, M. Curcio, and S. Fluhrer, *Leighton-Micali Hash-Based Signatures*, IETF RFC 8554
  (April 2019), Section 3.1.
* [NIST, *Stateless Hash-Based Digital Signature Standard*, Section 4.4][NISTFIPS205]
  (for the shared `base2b` bit-slicing layer).
-/

public section

namespace Cslib.Crypto.Protocols.HashSig

open Cslib Cslib.BitString Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Fixed-width big-endian integer encoders and RFC 8391 `ADRS` -/

/-- Encode a 16-bit unsigned integer as 2 big-endian bytes (`I2OSP(x, 2)`). -/
@[expose] def u16Bytes (x : Fin (2 ^ 16)) : List Byte :=
  (natToFixedBytesBE 2 x.val).toList

/-- Encode a 32-bit unsigned integer as 4 big-endian bytes (`I2OSP(x, 4)`). -/
@[expose] def u32Bytes (x : Fin (2 ^ 32)) : List Byte :=
  (natToFixedBytesBE 4 x.val).toList

/-- Encode a 64-bit unsigned integer as 8 big-endian bytes (`I2OSP(x, 8)`). -/
@[expose] def u64Bytes (x : Fin (2 ^ 64)) : List Byte :=
  (natToFixedBytesBE 8 x.val).toList

/-- `u16Bytes` always produces 2 bytes. -/
@[simp, scoped grind =] theorem u16Bytes_length (x : Fin (2 ^ 16)) :
    (u16Bytes x).length = 2 := FixedBytes.length_toList _

/-- `u32Bytes` always produces 4 bytes. -/
@[simp, scoped grind =] theorem u32Bytes_length (x : Fin (2 ^ 32)) :
    (u32Bytes x).length = 4 := FixedBytes.length_toList _

/-- `u64Bytes` always produces 8 bytes. -/
@[simp, scoped grind =] theorem u64Bytes_length (x : Fin (2 ^ 64)) :
    (u64Bytes x).length = 8 := FixedBytes.length_toList _

private theorem i2osp_u16Bytes (x : Fin (2 ^ 16)) : i2osp 2 x.val = some (u16Bytes x) :=
  i2osp_eq_natToFixedBytesBE x.isLt

private theorem i2osp_u32Bytes (x : Fin (2 ^ 32)) : i2osp 4 x.val = some (u32Bytes x) :=
  i2osp_eq_natToFixedBytesBE x.isLt

private theorem i2osp_u64Bytes (x : Fin (2 ^ 64)) : i2osp 8 x.val = some (u64Bytes x) :=
  i2osp_eq_natToFixedBytesBE x.isLt

/-- `u16Bytes` is injective. -/
theorem u16Bytes_injective : Function.Injective u16Bytes := fun a b h =>
  Fin.ext (i2osp_injective (i2osp_u16Bytes a) (h ▸ i2osp_u16Bytes b))

/-- `u32Bytes` is injective. -/
theorem u32Bytes_injective : Function.Injective u32Bytes := fun a b h =>
  Fin.ext (i2osp_injective (i2osp_u32Bytes a) (h ▸ i2osp_u32Bytes b))

private theorem u64Bytes_injective : Function.Injective u64Bytes := fun a b h =>
  Fin.ext (i2osp_injective (i2osp_u64Bytes a) (h ▸ i2osp_u64Bytes b))

/-- The three RFC 8391 Section 2.5 address types (`type = 0, 1, 2`). -/
inductive ADRSType where
  /-- OTS hash address (`type = 0`, RFC 8391 Section 2.5). -/
  | otsHash
  /-- L-tree address (`type = 1`, RFC 8391 Section 2.5). -/
  | ltree
  /-- Hash tree address (`type = 2`, RFC 8391 Section 2.5). -/
  | hashTree
  deriving DecidableEq, Repr

namespace ADRSType

/-- RFC 8391 Section 2.5 numeric type code (`0`, `1`, or `2`). -/
@[expose] def toNat : ADRSType → ℕ
  | .otsHash => 0
  | .ltree => 1
  | .hashTree => 2

/-- RFC 8391 Section 2.5 32-bit big-endian type word. -/
@[expose] def toWord (t : ADRSType) : Fin (2 ^ 32) :=
  ⟨t.toNat, by cases t <;> decide⟩

private theorem toWord_injective : Function.Injective toWord := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd (congrArg Fin.val h) (by decide)

end ADRSType

/-- RFC 8391 Section 2.5 32-byte hash function address (`ADRS`): a 4-byte layer address, an 8-byte
tree address, a 4-byte type word, three 4-byte type-specific words, and a 4-byte `keyAndMask`
word. -/
@[ext]
structure ADRS where
  /-- Layer address (bytes `0..3`). -/
  layerAddress : Fin (2 ^ 32)
  /-- Tree address (bytes `4..11`). -/
  treeAddress : Fin (2 ^ 64)
  /-- Address type (bytes `12..15`: `0` = OTS, `1` = L-tree, `2` = hash tree). -/
  addrType : ADRSType
  /-- Type-specific word 4 (bytes `16..19`: `OTS address`, `L-tree address`, or padding `0`). -/
  word4 : Fin (2 ^ 32)
  /-- Type-specific word 5 (bytes `20..23`: `chain address` or `tree height`). -/
  word5 : Fin (2 ^ 32)
  /-- Type-specific word 6 (bytes `24..27`: `hash address` or `tree index`). -/
  word6 : Fin (2 ^ 32)
  /-- Key-and-mask selector (bytes `28..31`: `0` for key, `1`/`2` for bitmasks). -/
  keyAndMask : Fin (2 ^ 32)
  deriving DecidableEq, Repr

namespace ADRS

/-- Construct an OTS hash address (`type = 0`). -/
@[expose] def ots (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (otsAddr chainAddr hashAddr keyMask : Fin (2 ^ 32)) : ADRS :=
  ⟨layer, tree, .otsHash, otsAddr, chainAddr, hashAddr, keyMask⟩

/-- Construct an L-tree address (`type = 1`). -/
@[expose] def ltree (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (ltreeAddr treeHeight treeIdx keyMask : Fin (2 ^ 32)) : ADRS :=
  ⟨layer, tree, .ltree, ltreeAddr, treeHeight, treeIdx, keyMask⟩

/-- Construct a hash-tree address (`type = 2`, with padding word `4` fixed to `0`). -/
@[expose] def hashTree (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (treeHeight treeIdx keyMask : Fin (2 ^ 32)) : ADRS :=
  ⟨layer, tree, .hashTree, 0, treeHeight, treeIdx, keyMask⟩

/-- Set the WOTS+ chain address (word 5). -/
@[expose] def setChainAddress (a : ADRS) (chainAddr : Fin (2 ^ 32)) : ADRS :=
  { a with word5 := chainAddr }

/-- Set the WOTS+ hash address (word 6). -/
@[expose] def setHashAddress (a : ADRS) (hashAddr : Fin (2 ^ 32)) : ADRS :=
  { a with word6 := hashAddr }

/-- Set the tree height (word 5). -/
@[expose] def setTreeHeight (a : ADRS) (height : Fin (2 ^ 32)) : ADRS :=
  { a with word5 := height }

/-- Set the tree index (word 6). -/
@[expose] def setTreeIndex (a : ADRS) (idx : Fin (2 ^ 32)) : ADRS :=
  { a with word6 := idx }

/-- Set the `keyAndMask` field (word 7). -/
@[expose] def setKeyAndMask (a : ADRS) (km : Fin (2 ^ 32)) : ADRS :=
  { a with keyAndMask := km }

end ADRS

/-- Canonical 32-byte big-endian serialization of an RFC 8391 `ADRS` (`toByte` on each field). -/
@[expose] def encodeADRS (a : ADRS) : List Byte :=
  u32Bytes a.layerAddress ++ u64Bytes a.treeAddress ++ u32Bytes a.addrType.toWord ++
    u32Bytes a.word4 ++ u32Bytes a.word5 ++ u32Bytes a.word6 ++ u32Bytes a.keyAndMask

/-- Every serialized RFC 8391 `ADRS` has exact length 32 bytes. -/
@[simp, scoped grind =] theorem encodeADRS_length (a : ADRS) : (encodeADRS a).length = 32 := by
  simp only [encodeADRS, List.length_append, u32Bytes_length, u64Bytes_length]

/-- **ADRS domain separation**: `encodeADRS` is injective on all `ADRS` values. -/
theorem encodeADRS_injective : Function.Injective encodeADRS := by
  intro a b h
  unfold encodeADRS at h
  obtain ⟨h, hkm⟩ := List.append_inj' h (by simp)
  obtain ⟨h, h6⟩ := List.append_inj' h (by simp)
  obtain ⟨h, h5⟩ := List.append_inj' h (by simp)
  obtain ⟨h, h4⟩ := List.append_inj' h (by simp)
  obtain ⟨h, ht⟩ := List.append_inj' h (by simp)
  obtain ⟨hlayer, htree⟩ := List.append_inj' h (by simp)
  exact ADRS.ext (u32Bytes_injective hlayer) (u64Bytes_injective htree)
    (ADRSType.toWord_injective (u32Bytes_injective ht))
    (u32Bytes_injective h4) (u32Bytes_injective h5) (u32Bytes_injective h6)
    (u32Bytes_injective hkm)

/-! ### 2. Shared `base_w` bit-slicing and complement-checksum incomparability -/

private theorem binaryValue_take_drop_mul (bits : List Bool) (b k : ℕ)
    (hlen : bits.length = k * b) :
    ∑ j : Fin k, binaryValue ((bits.drop (j.val * b)).take b) * (2 ^ b) ^ (k - 1 - j.val) =
      binaryValue bits := by
  induction k generalizing bits with
  | zero =>
    have hnil : bits = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst hnil
    rfl
  | succ k ih =>
    have hdrop_len : (bits.drop b).length = k * b := by
      rw [List.length_drop, hlen, Nat.succ_mul]
      omega
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, Nat.sub_zero, Fin.val_succ,
      Nat.add_sub_cancel]
    have htail :
        (∑ x : Fin k, binaryValue ((bits.drop ((x.val + 1) * b)).take b) *
          (2 ^ b) ^ (k - (x.val + 1))) = binaryValue (bits.drop b) := by
      rw [← ih (bits.drop b) hdrop_len]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hexp : k - (x.val + 1) = k - 1 - x.val := by omega
      rw [hexp, List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [htail]
    have hsplit : bits = bits.take b ++ bits.drop b := (List.take_append_drop b bits).symm
    conv_rhs => rw [hsplit, binaryValue_append, hdrop_len, Nat.mul_comm k b, Nat.pow_mul]

private theorem bytesToBitsBE_injective_of_length_eq {xs ys : List Byte}
    (hlen : xs.length = ys.length) (h : bytesToBitsBE xs = bytesToBitsBE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [bytesToBitsBE] at h
      have h8 : (byteBitsBE a).length = (byteBitsBE b).length := by
        simp only [byteBitsBE, length_binaryWord a.isLt, length_binaryWord b.isLt]
      obtain ⟨hhead, htail⟩ := List.append_inj h h8
      have hab : a = b := by
        simpa only [byteOfBitsBE_byteBitsBE] using congrArg byteOfBitsBE hhead
      exact congrArg₂ List.cons hab (ih hlen htail)

/-- `SLHDSA.base2b` is injective on equal-length byte lists whenever
`outLen * b = 8 * xs.length`. -/
theorem base2b_injective_of_mul_eq {b outLen : ℕ} {xs ys : List Byte}
    (hlen : xs.length = ys.length) (hmul : outLen * b = 8 * xs.length)
    (hx : SLHDSA.Base2bInput xs b outLen) (hy : SLHDSA.Base2bInput ys b outLen)
    (heq : SLHDSA.base2b xs b outLen hx = SLHDSA.base2b ys b outLen hy) : xs = ys := by
  refine bytesToBitsBE_injective_of_length_eq hlen ?_
  refine binaryValue_injective_of_length_eq
    (by rw [length_bytesToBitsBE, length_bytesToBitsBE, hlen]) ?_
  rw [← binaryValue_take_drop_mul (bytesToBitsBE xs) b outLen
        (by rw [length_bytesToBitsBE, hmul]),
      ← binaryValue_take_drop_mul (bytesToBitsBE ys) b outLen
        (by rw [length_bytesToBitsBE, ← hlen, hmul])]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := congrArg (fun f => (f j).val) heq
  simpa only [SLHDSA.base2b_val] using congrArg (· * (2 ^ b) ^ (outLen - 1 - j.val)) hj

private theorem binaryWord_mul_two_pow {w p c : ℕ} (hc : c < 2 ^ w) :
    binaryWord (w + p) (c * 2 ^ p) = binaryWord w c ++ List.replicate p false := by
  have hlt : c * 2 ^ p < 2 ^ (w + p) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos p)
  refine binaryValue_injective_of_length_eq ?_ ?_
  · rw [length_binaryWord hlt, List.length_append, length_binaryWord hc, List.length_replicate]
  · rw [binaryValue_binaryWord, binaryValue_append, binaryValue_binaryWord,
      List.length_replicate, binaryValue_replicate_false, Nat.add_zero]

/-- Reassembling the `k` consecutive `b`-bit big-endian digits extracted by `SLHDSA.base2b` from
`natToFixedBytesBE numBytes (c * 2 ^ pad)` recovers `c` whenever `c < 2 ^ (k * b)` and
`k * b + pad = 8 * numBytes`. -/
theorem sum_base2b_natToFixedBytesBE {b k pad numBytes c : ℕ}
    (hc : c < 2 ^ (k * b)) (hbits : k * b + pad = 8 * numBytes)
    (hin : SLHDSA.Base2bInput (natToFixedBytesBE numBytes (c * 2 ^ pad)).toList b k) :
    ∑ j : Fin k,
        (SLHDSA.base2b (natToFixedBytesBE numBytes (c * 2 ^ pad)).toList b k hin j).val *
          (2 ^ b) ^ (k - 1 - j.val) = c := by
  have hlt : c * 2 ^ pad < 2 ^ (8 * numBytes) := by
    rw [← hbits, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos pad)
  have hbe : bytesToBitsBE (natToFixedBytesBE numBytes (c * 2 ^ pad)).toList =
      binaryWord (k * b) c ++ List.replicate pad false := by
    rw [bytesToBitsBE_natToFixedBytesBE, Nat.mod_eq_of_lt hlt, ← hbits, binaryWord_mul_two_pow hc]
  have hchunk : ∀ j : Fin k,
      (((bytesToBitsBE (natToFixedBytesBE numBytes (c * 2 ^ pad)).toList).drop (j.val * b)).take
        b) = ((binaryWord (k * b) c).drop (j.val * b)).take b := fun j => by
    rw [hbe, List.drop_append_of_le_length, List.take_append_of_le_length]
    · rw [List.length_drop, length_binaryWord hc]
      have hmul : (j.val + 1) * b ≤ k * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt j.isLt)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · rw [length_binaryWord hc]
      exact Nat.mul_le_mul_right b (Nat.le_of_lt j.isLt)
  have hsum :
      ∑ j : Fin k,
          (SLHDSA.base2b (natToFixedBytesBE numBytes (c * 2 ^ pad)).toList b k hin j).val *
            (2 ^ b) ^ (k - 1 - j.val) =
        ∑ j : Fin k, binaryValue (((binaryWord (k * b) c).drop (j.val * b)).take b) *
          (2 ^ b) ^ (k - 1 - j.val) :=
    Finset.sum_congr rfl fun j _ => by simp only [SLHDSA.base2b_val, hchunk j]
  rw [hsum, binaryValue_take_drop_mul (binaryWord (k * b) c) b k (length_binaryWord hc),
    binaryValue_binaryWord]

/-- **Complement-checksum incomparability**: for any two distinct base-`w` message digit vectors
`m₁ ≠ m₂` whose checksum digit vectors `c₁, c₂` represent `∑ (w - 1 - m_i)` in base `w`, there
exists a combined coordinate `k : Fin (len₁ + len₂)` where the first vector strictly exceeds the
second. -/
theorem checksum_vectors_exists_gt {w len₁ len₂ : ℕ}
    {m₁ m₂ : Fin len₁ → Fin w} {c₁ c₂ : Fin len₂ → Fin w} (hne : m₁ ≠ m₂)
    (hc₁ : ∑ j : Fin len₂, (c₁ j).val * w ^ (len₂ - 1 - j.val) =
      ∑ i : Fin len₁, (w - 1 - (m₁ i).val))
    (hc₂ : ∑ j : Fin len₂, (c₂ j).val * w ^ (len₂ - 1 - j.val) =
      ∑ i : Fin len₁, (w - 1 - (m₂ i).val)) :
    ∃ k : Fin (len₁ + len₂), (Fin.append m₁ c₁ k).val > (Fin.append m₂ c₂ k).val := by
  by_cases hmsg : ∃ i : Fin len₁, (m₁ i).val > (m₂ i).val
  · obtain ⟨i, hi⟩ := hmsg
    exact ⟨Fin.castAdd len₂ i, by simpa only [Fin.append_left] using hi⟩
  · push Not at hmsg
    have hlt_exists : ∃ i : Fin len₁, (m₁ i).val < (m₂ i).val := by
      by_contra hall
      push Not at hall
      exact hne (funext fun i => Fin.ext (le_antisymm (hmsg i) (hall i)))
    obtain ⟨i₀, hi₀⟩ := hlt_exists
    have hcsum_gt :
        ∑ i : Fin len₁, (w - 1 - (m₂ i).val) < ∑ i : Fin len₁, (w - 1 - (m₁ i).val) := by
      refine Finset.sum_lt_sum (fun i _ => Nat.sub_le_sub_left (hmsg i) (w - 1)) ?_
      refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
      have h2 := (m₂ i₀).isLt
      omega
    rw [← hc₁, ← hc₂] at hcsum_gt
    by_contra hno
    push Not at hno
    have hle :
        ∑ j : Fin len₂, (c₁ j).val * w ^ (len₂ - 1 - j.val) ≤
          ∑ j : Fin len₂, (c₂ j).val * w ^ (len₂ - 1 - j.val) := by
      refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ ?_
      have hj := hno (Fin.natAdd len₁ j)
      simpa only [Fin.append_right] using hj
    omega

/-- A complement checksum `∑ i : Fin m, (base - 1 - (d i).val)` fits strictly below
`base ^ (Nat.log base (m * (base - 1)) + 1)` whenever `2 ≤ base`. -/
theorem complementChecksum_lt {m base : ℕ} (hbase : 2 ≤ base) (d : Fin m → Fin base) :
    ∑ i : Fin m, (base - 1 - (d i).val) < base ^ (Nat.log base (m * (base - 1)) + 1) := by
  have hle : ∑ i : Fin m, (base - 1 - (d i).val) ≤ m * (base - 1) :=
    (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _).trans_eq (by simp)
  exact hle.trans_lt (Nat.lt_pow_succ_log_self (by omega) _)

/-! ### 3. Fixed-byte encodings, uniform samplers, and coordinate-update invariance -/

/-- Canonical encoding of a `List Byte` as framed unary bytes. -/
abbrev encByteString : List Byte ↪ List Bool :=
  encList (encFinEnum Byte)

/-- Canonical encoding of a fixed-length `n`-byte block `FixedBytes n`. -/
abbrev encFixedBytes (n : ℕ) : FixedBytes n ↪ List Bool :=
  encFinFn n (encFinEnum Byte)

/-- Canonical encoding of `k` fixed-length `n`-byte blocks `Fin k → FixedBytes n`. -/
abbrev encFixedBytesVec (k n : ℕ) : (Fin k → FixedBytes n) ↪ List Bool :=
  encFinFn k (encFixedBytes n)

/-- Zero `n`-byte block. -/
@[expose] def zeroFixedBytes (n : ℕ) : FixedBytes n := fun _ => 0

/-- Lift a `Fin k → FixedBytes n` table to `Fin k → List Byte`. -/
@[expose] def toByteListVec {k n : ℕ} (v : Fin k → FixedBytes n) : Fin k → List Byte :=
  fun i => (v i).toList

/-- Converting `FixedBytes n` to `List Byte` is polynomial-time computable. -/
theorem computableInPolyTime_fixedBytes_toList (n : ℕ) :
    ComputableInPolyTime (fun x : FixedBytes n => x.toList)
      (encFixedBytes n) encByteString := by
  change ComputableInPolyTime (fun x : FixedBytes n => List.ofFn x) _ _
  realize_ppt

/-- Sample one uniform `n`-byte block from `8 * n` fair bits. -/
@[expose] noncomputable def sampleFixedBytes (n : ℕ) : ProbComp (FixedBytes n) :=
  bitsToFixedBytesBE n <$> BitString.sampleList (8 * n)

/-- Sample `k` independent uniform `n`-byte blocks as `Fin k → FixedBytes n`. -/
@[expose] noncomputable def sampleFixedBytesVec (k n : ℕ) : ProbComp (Fin k → FixedBytes n) :=
  OracleComp.replicateFin k (sampleFixedBytes n)

/-- Coordinate-update invariance specialized to `sampleFixedBytesVec`. -/
theorem eval_sampleFixedBytesVec_update (k n : ℕ) (i : Fin k) :
    ProbComp.eval (do
      let middle ← sampleFixedBytes n
      let v ← sampleFixedBytesVec k n
      return Function.update v i middle) =
    ProbComp.eval (sampleFixedBytesVec k n) := by
  simpa only [sampleFixedBytesVec, OracleComp.replicateFin, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map, Function.comp_def] using
    ProbComp.eval_bind_pi_update (fun _ : Fin k => sampleFixedBytes n) i

/-- `sampleFixedBytes n` is uniformly strict PPT (constant bit length `8 * n`). -/
theorem isPPTOn_sampleFixedBytes {γ : Type} (encIn : γ ↪ List Bool) (n : ℕ) :
    IsPPTOn encIn (encFixedBytes n) (fun _ => sampleFixedBytes n) := by
  have hbits : IsPPTOn encIn encBits (fun _ => BitString.sampleList (8 * n)) :=
    (ComputableInPolyTime.const (8 * n)).sampleList
  have hpad : ComputableInPolyTime
      (fun (bs : List Bool) (i : Fin (8 * n)) => bs.getD i.val false)
      encBits (encFinFn (8 * n) encBool) :=
    ComputableInPolyTime.finFn fun i => by realize_ppt
  have hfin : ComputableInPolyTime
      (fun v : Fin (8 * n) → Bool => bitsToFixedBytesBE n (List.ofFn v))
      (encFinFn (8 * n) encBool) (encFixedBytes n) :=
    ComputableInPolyTime.of_finite _
  refine (hbits.map (hfin.comp hpad)).congr fun _ => ?_
  simp only [sampleFixedBytes, ProbComp.eval_map, PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun bs hbs => ?_
  rw [BitString.eval_sampleList] at hbs
  have hlen : bs.length = 8 * n := BitString.length_of_mem_support_uniformList hbs
  have hof : List.ofFn (fun i : Fin (8 * n) => bs.getD i.val false) = bs := by
    refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_ofFn, List.getD_eq_getElem _ _ hi₂]
  simp only [Function.comp_def, hof]

/-- `sampleFixedBytesVec k n` is uniformly strict PPT (fixed `k` and `n`). -/
theorem isPPTOn_sampleFixedBytesVec {γ : Type} (encIn : γ ↪ List Bool) (k n : ℕ) :
    IsPPTOn encIn (encFixedBytesVec k n) (fun _ => sampleFixedBytesVec k n) :=
  (isPPTOn_sampleFixedBytes encIn n).replicateFin k

/-- Canonical encoding of an `m × k` table of `FixedBytes n` blocks (e.g., all `2 ^ h` leaf
one-time secret keys of an LMS or XMSS tree). -/
abbrev encFixedBytesTable (m k n : ℕ) : (Fin m → Fin k → FixedBytes n) ↪ List Bool :=
  encFinFn m (encFixedBytesVec k n)

/-- Sample an `m × k` table of independent uniform `FixedBytes n` blocks. -/
@[expose] noncomputable def sampleFixedBytesTable (m k n : ℕ) :
    ProbComp (Fin m → Fin k → FixedBytes n) :=
  OracleComp.replicateFin m (sampleFixedBytesVec k n)

/-- Coordinate-update invariance specialized to `sampleFixedBytesTable`. -/
theorem eval_sampleFixedBytesTable_update (m k n : ℕ) (u : Fin m) :
    ProbComp.eval (do
      let skU ← sampleFixedBytesVec k n
      let other ← sampleFixedBytesTable m k n
      return Function.update other u skU) =
    ProbComp.eval (sampleFixedBytesTable m k n) := by
  simpa only [sampleFixedBytesTable, OracleComp.replicateFin, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map, Function.comp_def] using
    ProbComp.eval_bind_pi_update (fun _ : Fin m => sampleFixedBytesVec k n) u

/-- `sampleFixedBytesTable m k n` is uniformly strict PPT (fixed `m`, `k`, and `n`). -/
theorem isPPTOn_sampleFixedBytesTable {γ : Type} (encIn : γ ↪ List Bool) (m k n : ℕ) :
    IsPPTOn encIn (encFixedBytesTable m k n) (fun _ => sampleFixedBytesTable m k n) :=
  (isPPTOn_sampleFixedBytesVec encIn k n).replicateFin m

/-- Wrapping a polytime `List Byte`-valued function of constant length `n` into
`FixedBytes.ofListExact` preserves `ComputableInPolyTime`. -/
theorem computableInPolyTime_ofListExact {α : Type} {encIn : α ↪ List Bool} {n : ℕ}
    {f : α → List Byte} (hf : ComputableInPolyTime f encIn encByteString)
    (hlen : ∀ x, (f x).length = n) :
    ComputableInPolyTime (fun x => FixedBytes.ofListExact (f x) (hlen x)) encIn
      (encFixedBytes n) := by
  refine ComputableInPolyTime.finFn fun i => ?_
  have hget : ComputableInPolyTime (fun x => (f x).getD i.val 0) encIn (encFinEnum Byte) := by
    realize_ppt
  exact hget.of_enc_eq fun x => congrArg (encFinEnum Byte) (by
    have h2 : (FixedBytes.ofListExact (f x) (hlen x)).toList.getD i.val 0 =
        FixedBytes.ofListExact (f x) (hlen x) i := by
      rw [List.getD_eq_getElem _ _ (by rw [FixedBytes.length_toList]; exact i.isLt)]
      simp [FixedBytes.toList]
    rw [← h2, FixedBytes.toList_ofListExact])

/-! ### 4. Shared binary Merkle tree indexing helpers -/

/-- Sibling horizontal index (`pos ⊕ 1`) at any level of a complete binary Merkle tree. -/
@[expose] def merkleSiblingPos (pos : ℕ) : ℕ :=
  if pos % 2 = 0 then pos + 1 else pos - 1

/-- Sibling horizontal index remains strictly below `2 ^ (h - l)` whenever `l < h`. -/
theorem merkleSiblingPos_lt {h l pos : ℕ} (hl : l < h) (hpos : pos < 2 ^ (h - l)) :
    merkleSiblingPos pos < 2 ^ (h - l) := by
  have hsub : h - l = (h - l - 1) + 1 := by omega
  have heven : 2 ^ (h - l) = 2 * 2 ^ (h - l - 1) := by
    conv_lhs => rw [hsub]
    rw [Nat.pow_succ, Nat.mul_comm]
  unfold merkleSiblingPos
  split_ifs <;> omega

/-- Dividing a leaf index `q < 2 ^ h` by `2 ^ l` yields an index `< 2 ^ (h - l)`. -/
theorem div_two_pow_lt {h l q : ℕ} (hq : q < 2 ^ h) : q / 2 ^ l < 2 ^ (h - l) := by
  by_cases hl : l ≤ h
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l)]
    rw [← Nat.pow_add, Nat.sub_add_cancel hl]
    exact hq
  · have h0 : h - l = 0 := by omega
    rw [h0, Nat.pow_zero, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l), Nat.one_mul]
    exact lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide) (by omega))

/-- Right child index `2 * pos + 1` at level `l` stays below `2 ^ (h - l)`. -/
theorem two_mul_lt_pow_sub {h l pos : ℕ} (hl : l + 1 ≤ h)
    (hpos : pos < 2 ^ (h - (l + 1))) : 2 * pos + 1 < 2 ^ (h - l) := by
  have hsub : h - l = (h - (l + 1)) + 1 := by omega
  rw [hsub, Nat.pow_succ]
  omega

/-- Binary-Merkle parity/sibling step: combining the node at `idx / 2 ^ l` and its sibling
`merkleSiblingPos (idx / 2 ^ l)` in parity order passes `(2 * (idx / 2 ^ (l + 1)),
2 * (idx / 2 ^ (l + 1)) + 1)` to `combine`. -/
theorem merkle_parity_step {α : Type*} {h l : ℕ} (hl : l < h) {idx : ℕ} (hidx : idx < 2 ^ h)
    (node : (pos : ℕ) → pos < 2 ^ (h - l) → α) (combine : α → α → α) :
    (if (idx / 2 ^ l) % 2 = 0 then
      combine (node (idx / 2 ^ l) (div_two_pow_lt hidx))
        (node (merkleSiblingPos (idx / 2 ^ l)) (merkleSiblingPos_lt hl (div_two_pow_lt hidx)))
    else
      combine (node (merkleSiblingPos (idx / 2 ^ l)) (merkleSiblingPos_lt hl (div_two_pow_lt hidx)))
        (node (idx / 2 ^ l) (div_two_pow_lt hidx))) =
    combine (node (2 * (idx / 2 ^ (l + 1))) (by
        have := two_mul_lt_pow_sub (h := h) (l := l) (by omega) (div_two_pow_lt hidx); omega))
      (node (2 * (idx / 2 ^ (l + 1)) + 1)
        (two_mul_lt_pow_sub (h := h) (l := l) (by omega) (div_two_pow_lt hidx))) := by
  have hdiv : idx / 2 ^ l / 2 = idx / 2 ^ (l + 1) := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  have hcongr : ∀ {p₁ p₂ : ℕ} (hp : p₁ = p₂) (h₁ : p₁ < 2 ^ (h - l)) (h₂ : p₂ < 2 ^ (h - l)),
      node p₁ h₁ = node p₂ h₂ := fun hp _ _ => by subst hp; rfl
  by_cases heven : (idx / 2 ^ l) % 2 = 0
  · have hlEq : idx / 2 ^ l = 2 * (idx / 2 ^ (l + 1)) := by omega
    have hrEq : merkleSiblingPos (idx / 2 ^ l) = 2 * (idx / 2 ^ (l + 1)) + 1 := by
      simp only [merkleSiblingPos, heven, ↓reduceIte]; omega
    simp only [heven, ↓reduceIte]
    rw [hcongr hlEq, hcongr hrEq]
  · have hlEq : merkleSiblingPos (idx / 2 ^ l) = 2 * (idx / 2 ^ (l + 1)) := by
      simp only [merkleSiblingPos, heven, ↓reduceIte]; omega
    have hrEq : idx / 2 ^ l = 2 * (idx / 2 ^ (l + 1)) + 1 := by omega
    simp only [heven, ↓reduceIte]
    rw [hcongr hlEq, hcongr hrEq]

end Cslib.Crypto.Protocols.HashSig
