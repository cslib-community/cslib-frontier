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
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Shared Primitives for Stateful Hash-Based Signatures (RFC 8391 and RFC 8554)

This module provides the shared encoding, address, digit-checksum, and uniform sampling primitives
reused across `WOTSPlus`, `LMOTS`, `XMSS`, and `LMS`:

1. **Fixed-width big-endian integer encoders** (`u16Bytes`, `u32Bytes`, `u64Bytes`) built on
   `Cslib.Crypto.natToFixedBytesBE` / `Cslib.Crypto.i2osp`, with exact length and injectivity
   theorems.
2. **RFC 8391 Section 2.5 `ADRS` (32-byte address):** `ADRSType`, `ADRS`, typed constructors and
   mutators, `encodeADRS : ADRS → List Cslib.Crypto.Byte`, exact 32-byte length
   (`encodeADRS_length`), and full injectivity / domain separation (`encodeADRS_injective`).
3. **Shared `base_w` injectivity and complement-checksum incomparability**
   (`base2b_injective_of_mul_eq`, `sum_base2b_natToFixedBytesBE`, `checksum_vectors_exists_gt`).
4. **Uniform `FixedBytes` samplers, coordinate-update invariance, strict-PPT certificates, and
   uniform-guess probability inequalities** (`sampleFixedBytes`, `sampleFixedBytesVec`,
   `eval_sampleVec_update`, `isPPTOn_sampleFixedBytes`, `isPPTOn_sampleFixedBytesVec`).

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

/-- `u16Bytes` agrees exactly with `i2osp 2`. -/
theorem i2osp_u16Bytes (x : Fin (2 ^ 16)) : i2osp 2 x.val = some (u16Bytes x) :=
  i2osp_eq_natToFixedBytesBE x.isLt

/-- `u32Bytes` agrees exactly with `i2osp 4`. -/
theorem i2osp_u32Bytes (x : Fin (2 ^ 32)) : i2osp 4 x.val = some (u32Bytes x) :=
  i2osp_eq_natToFixedBytesBE x.isLt

/-- `u64Bytes` agrees exactly with `i2osp 8`. -/
theorem i2osp_u64Bytes (x : Fin (2 ^ 64)) : i2osp 8 x.val = some (u64Bytes x) :=
  i2osp_eq_natToFixedBytesBE x.isLt

/-- `u16Bytes` is injective. -/
theorem u16Bytes_injective : Function.Injective u16Bytes := fun a b h =>
  Fin.ext (i2osp_injective (i2osp_u16Bytes a) (h ▸ i2osp_u16Bytes b))

/-- `u32Bytes` is injective. -/
theorem u32Bytes_injective : Function.Injective u32Bytes := fun a b h =>
  Fin.ext (i2osp_injective (i2osp_u32Bytes a) (h ▸ i2osp_u32Bytes b))

/-- `u64Bytes` is injective. -/
theorem u64Bytes_injective : Function.Injective u64Bytes := fun a b h =>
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

/-- `FixedBytes.toList` is injective. -/
theorem fixedBytes_toList_injective {n : ℕ} :
    Function.Injective (fun x : FixedBytes n => x.toList) := fun _ _ h =>
  List.ofFn_injective h

/-- Flattening equal-length byte-list vectors is injective. -/
theorem flatten_ofFn_injective {k n : ℕ} {f g : Fin k → List Byte}
    (hf : ∀ i, (f i).length = n) (hg : ∀ i, (g i).length = n)
    (heq : (List.ofFn f).flatten = (List.ofFn g).flatten) : f = g := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [List.ofFn_succ, List.flatten_cons] at heq
    obtain ⟨h0, htail⟩ := List.append_inj heq ((hf 0).trans (hg 0).symm)
    have hrest := ih (fun i => hf i.succ) (fun i => hg i.succ) htail
    funext i
    refine Fin.cases h0 (fun j => congrFun hrest j) i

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
  (fun xs (i : Fin k) => xs.getD i.val (zeroFixedBytes n)) <$>
    OracleComp.replicate k (sampleFixedBytes n)

/-- Replacing coordinate `i` of an i.i.d. sampled vector by an independent draw from the same
distribution leaves the joint law unchanged. -/
theorem eval_sampleVec_update {α : Type} (source : ProbComp α) (default : α)
    {k : ℕ} (i : Fin k) :
    ProbComp.eval (do
      let middle ← source
      let v ← (fun xs (j : Fin k) => xs.getD j.val default) <$> OracleComp.replicate k source
      return Function.update v i middle) =
    ProbComp.eval ((fun xs (j : Fin k) => xs.getD j.val default) <$>
      OracleComp.replicate k source) := by
  have hk : i.val + ((k - 1 - i.val) + 1) = k := by omega
  have hsp := ProbComp.eval_replicate_splice source i.val (k - 1 - i.val)
  rw [hk] at hsp
  have hrew : ProbComp.eval ((fun xs (j : Fin k) => xs.getD j.val default) <$>
      OracleComp.replicate k source) =
      ProbComp.eval (do
        let old ← source
        let front ← OracleComp.replicate i.val source
        let back ← OracleComp.replicate (k - 1 - i.val) source
        return fun j : Fin k => (front ++ old :: back).getD j.val default) := by
    have hmap := congrArg (PMF.map fun xs (j : Fin k) => xs.getD j.val default) hsp.symm
    simpa only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.map_bind,
      PMF.pure_map] using hmap
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  rw [hrew]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun middle _ => ?_
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun old _ => ?_).trans
    (PMF.bind_const (ProbComp.eval source) _)
  refine PMF.bind_congr_on_support _ _ _ fun front hfront =>
    PMF.bind_congr_on_support _ _ _ fun back _ => ?_
  have hfLen : front.length = i.val :=
    ((ProbComp.mem_support_replicate_iff _ _ _).mp hfront).1
  have hupd : Function.update (fun j : Fin k => (front ++ old :: back).getD j.val default)
      i middle = fun j : Fin k => (front ++ middle :: back).getD j.val default := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      rw [List.getD_eq_getElem _ _ (by simp [hfLen]), List.getElem_append_right (by omega)]
      simp [hfLen]
    · simp only [Function.update_of_ne hj]
      have hjv : j.val ≠ i.val := fun h => hj (Fin.ext h)
      by_cases hlt : j.val < i.val
      · rw [List.getD_eq_getElem _ _ (by simp [hfLen]; omega),
          List.getD_eq_getElem _ _ (by simp [hfLen]; omega),
          List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        have hsub : j.val - front.length = (j.val - front.length - 1) + 1 := by omega
        rw [hsub]
        rfl
  rw [hupd]

/-- Coordinate-update invariance specialized to `sampleFixedBytesVec`. -/
theorem eval_sampleFixedBytesVec_update (k n : ℕ) (i : Fin k) :
    ProbComp.eval (do
      let middle ← sampleFixedBytes n
      let v ← sampleFixedBytesVec k n
      return Function.update v i middle) =
    ProbComp.eval (sampleFixedBytesVec k n) :=
  eval_sampleVec_update (sampleFixedBytes n) (zeroFixedBytes n) i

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
    IsPPTOn encIn (encFixedBytesVec k n) (fun _ => sampleFixedBytesVec k n) := by
  have hrep : IsPPTOn encIn (encList (encFixedBytes n))
      (fun _ => OracleComp.replicate k (sampleFixedBytes n)) :=
    (isPPTOn_sampleFixedBytes encIn n).replicate (ComputableInPolyTime.const k)
  have hvec : ComputableInPolyTime
      (fun (xs : List (FixedBytes n)) (i : Fin k) => xs.getD i.val (zeroFixedBytes n))
      (encList (encFixedBytes n)) (encFixedBytesVec k n) :=
    ComputableInPolyTime.finFn fun i => by realize_ppt
  exact hrep.map hvec

/-- Canonical encoding of an `m × k` table of `FixedBytes n` blocks (e.g., all `2 ^ h` leaf
one-time secret keys of an LMS or XMSS tree). -/
abbrev encFixedBytesTable (m k n : ℕ) : (Fin m → Fin k → FixedBytes n) ↪ List Bool :=
  encFinFn m (encFixedBytesVec k n)

/-- Sample an `m × k` table of independent uniform `FixedBytes n` blocks. -/
@[expose] noncomputable def sampleFixedBytesTable (m k n : ℕ) :
    ProbComp (Fin m → Fin k → FixedBytes n) :=
  (fun xs (u : Fin m) => xs.getD u.val (fun _ => zeroFixedBytes n)) <$>
    OracleComp.replicate m (sampleFixedBytesVec k n)

/-- Coordinate-update invariance specialized to `sampleFixedBytesTable`. -/
theorem eval_sampleFixedBytesTable_update (m k n : ℕ) (u : Fin m) :
    ProbComp.eval (do
      let skU ← sampleFixedBytesVec k n
      let other ← sampleFixedBytesTable m k n
      return Function.update other u skU) =
    ProbComp.eval (sampleFixedBytesTable m k n) :=
  eval_sampleVec_update (sampleFixedBytesVec k n) (fun _ => zeroFixedBytes n) u

/-- `sampleFixedBytesTable m k n` is uniformly strict PPT (fixed `m`, `k`, and `n`). -/
theorem isPPTOn_sampleFixedBytesTable {γ : Type} (encIn : γ ↪ List Bool) (m k n : ℕ) :
    IsPPTOn encIn (encFixedBytesTable m k n) (fun _ => sampleFixedBytesTable m k n) := by
  have hrep : IsPPTOn encIn (encList (encFixedBytesVec k n))
      (fun _ => OracleComp.replicate m (sampleFixedBytesVec k n)) :=
    (isPPTOn_sampleFixedBytesVec encIn k n).replicate (ComputableInPolyTime.const m)
  have hvec : ComputableInPolyTime
      (fun (xs : List (Fin k → FixedBytes n)) (u : Fin m) =>
        xs.getD u.val (fun _ => zeroFixedBytes n))
      (encList (encFixedBytesVec k n)) (encFixedBytesTable m k n) :=
    ComputableInPolyTime.finFn fun _ => by realize_ppt
  exact hrep.map hvec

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

/-- Pointwise `PMF.bind` union-bound step: if `f a true ≤ g a true + ∑ u, h u a true` for all `a`,
then `(μ.bind f) true ≤ (μ.bind g) true + ∑ u, (μ.bind (h u)) true`. -/
theorem pmf_bind_sum_le {α : Type} {k : ℕ} (μ : PMF α) (f g : α → PMF Bool)
    (h : Fin k → α → PMF Bool)
    (hle : ∀ a, f a true ≤ g a true + ∑ u : Fin k, h u a true) :
    (μ.bind f) true ≤ (μ.bind g) true + ∑ u : Fin k, (μ.bind (h u)) true := by
  have hswap : ∀ {ι : Type} (s : Finset ι) (F : ι → α → ℝ≥0∞),
      (∑ u ∈ s, ∑' a, F u a) = ∑' a, ∑ u ∈ s, F u a := fun s F => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.sum_insert ha, ih, tsum_add]
  simp only [PMF.bind_apply]
  rw [hswap, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  simp_rw [← Finset.mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hle a) zero_le

/-- Uniform guessing inequality for a pair `(i : Fin k, j : Fin m)` with guarded outcomes:
used by one-time WOTS+ and LM-OTS chain-inversion reductions. -/
theorem tsum_double_fin_guard_le {α : Type} {k m : ℕ} [Nonempty (Fin k)] [Nonempty (Fin m)]
    (dist : PMF α) (guard : Fin k → Fin m → Prop) [∀ i j, Decidable (guard i j)]
    (hit : Fin k → Fin m → α → Bool) (fallback : Fin k → Fin m → Bool) :
    ∑' r, dist r *
        ∑ i : Fin k, ∑ j : Fin m,
          (if guard i j then (PMF.pure (hit i j r)) true else 0) ≤
      ((k : ℝ≥0∞) * (m : ℝ≥0∞)) *
        ((PMF.uniformOfFintype (Fin k)).bind fun i =>
          (PMF.uniformOfFintype (Fin m)).bind fun j =>
            if guard i j then dist.bind fun r => PMF.pure (hit i j r)
            else PMF.pure (fallback i j)) true := by
  have hk : 0 < k := Fin.pos (Classical.arbitrary (Fin k))
  have hm : 0 < m := Fin.pos (Classical.arbitrary (Fin m))
  have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrhs :
      ((k : ℝ≥0∞) * (m : ℝ≥0∞)) *
        ((PMF.uniformOfFintype (Fin k)).bind fun i =>
          (PMF.uniformOfFintype (Fin m)).bind fun j =>
            if guard i j then dist.bind fun r => PMF.pure (hit i j r)
            else PMF.pure (fallback i j)) true =
      ∑ i : Fin k, ∑ j : Fin m,
        (if guard i j then dist.bind fun r => PMF.pure (hit i j r)
          else PMF.pure (fallback i j)) true := by
    rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.bind_apply, tsum_fintype,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
    set v : ℝ≥0∞ :=
      (if guard i j then dist.bind fun r => PMF.pure (hit i j r) else PMF.pure (fallback i j)) true
    calc (k : ℝ≥0∞) * (m : ℝ≥0∞) * ((k : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞)⁻¹ * v))
        = ((k : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹) * ((m : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹) * v := by ac_rfl
      _ = 1 * 1 * v := by
          rw [ENNReal.mul_inv_cancel hk0 (ENNReal.natCast_ne_top _),
            ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top _)]
      _ = v := by simp
  rw [hrhs]
  have hswap : ∀ {ι : Type} (s : Finset ι) (f : α → ι → ℝ≥0∞),
      (∑' r, ∑ i ∈ s, f r i) = ∑ i ∈ s, ∑' r, f r i := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.sum_insert ha, tsum_add, ih]
  simp_rw [Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hswap]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hguard : guard i j
  · simp only [hguard, ↓reduceIte, PMF.bind_apply, le_refl]
  · simp only [hguard, ↓reduceIte, mul_zero, tsum_zero, zero_le]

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

end Cslib.Crypto.Protocols.HashSig
