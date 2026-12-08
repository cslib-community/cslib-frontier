/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
import Mathlib.Algebra.BigOperators.Fin

/-!
# Fixed-width conversions between `List Bool` and `Fin k → ZMod 2`

Provides the shared fixed-width bit-list interpretation `Cslib.BitString.bitsToZMod` (padding
missing coordinates with `0` and ignoring trailing bits) and its inverse serializer
`Cslib.BitString.zmodToBits`, together with round-trip, padding, zero, and 3-way XOR laws.
Kept beside `CslibFrontier.Foundations.Data.BitString.List.Operations` (rather than in
`CslibFrontier.Foundations.Data.BitString.ZModSpace`) so list-level callers do not pull in matrix
rank and finrank imports or rebuild `ZModSpace`'s importers.

## Main definitions

* `Cslib.BitString.bitsToZMod`: view a bit list as a vector in `Fin k → ZMod 2`, padding with `0`.
* `Cslib.BitString.zmodToBits`: serialize a vector in `Fin k → ZMod 2` as a length-`k` bit list.

## Main results

* `Cslib.BitString.length_zmodToBits`: `zmodToBits v` always has length `k`.
* `Cslib.BitString.bitsToZMod_zmodToBits`: `bitsToZMod` is a left inverse of `zmodToBits`.
* `Cslib.BitString.zmodToBits_bitsToZMod`: `zmodToBits` is a left inverse on lists of length `k`.
* `Cslib.BitString.zmodToBits_bitsToZMod_eq_listRow`: normalizing via `ZMod 2` equals `listRow`.
* `Cslib.BitString.bitsToZMod_replicate_false`: `List.replicate k false` maps to `0`.
* `Cslib.BitString.zmodToBits_add3`: serializing a 3-term sum over `ZMod 2` equals `listXor`.
-/

public section

namespace Cslib.BitString

/-- View a bit list as a length-`k` vector over `ZMod 2`, padding missing bits with `0`. -/
@[expose] def bitsToZMod (k : ℕ) (w : List Bool) : Fin k → ZMod 2 :=
  fun i => bitEquiv.symm (w.getD i.val false)

/-- Serialize a length-`k` vector over `ZMod 2` as a length-`k` bit list. -/
@[expose] def zmodToBits {k : ℕ} (v : Fin k → ZMod 2) : List Bool :=
  List.ofFn fun i => bitEquiv (v i)

/-- `zmodToBits v` has length `k`. -/
@[simp] theorem length_zmodToBits {k : ℕ} (v : Fin k → ZMod 2) :
    (zmodToBits v).length = k := by
  simp [zmodToBits]

/-- Decoding a serialized vector in `Fin k → ZMod 2` recovers the original vector. -/
@[simp] theorem bitsToZMod_zmodToBits {k : ℕ} (v : Fin k → ZMod 2) :
    bitsToZMod k (zmodToBits v) = v := by
  funext i
  simp [bitsToZMod, zmodToBits]

/-- Serializing a decoded bit list of length `k` recovers the original list. -/
theorem zmodToBits_bitsToZMod {k : ℕ} {w : List Bool} (hw : w.length = k) :
    zmodToBits (bitsToZMod k w) = w := by
  refine List.ext_getElem (by simp [hw]) fun i hi _ => ?_
  simp [zmodToBits, bitsToZMod, List.getD_eq_getElem?_getD, hw]

/-- Decoding and re-serializing at width `k` normalizes a bit list to `listRow k 0 w`. -/
theorem zmodToBits_bitsToZMod_eq_listRow (k : ℕ) (w : List Bool) :
    zmodToBits (bitsToZMod k w) = listRow k 0 w := by
  rw [listRow_zero]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [zmodToBits, bitsToZMod, ofList]

/-- `List.replicate k false` interprets as the zero vector in `Fin k → ZMod 2`. -/
theorem bitsToZMod_replicate_false (k : ℕ) :
    bitsToZMod k (List.replicate k false) = 0 := by
  funext i
  simp [bitsToZMod, i.isLt]

/-- Serializing the sum of three decoded bit lists matches `listXor`. -/
theorem zmodToBits_add3 {k : ℕ} (a b c : List Bool) :
    zmodToBits (bitsToZMod k a + bitsToZMod k b + bitsToZMod k c) =
      listXor k [a, b, c] := by
  have hsum : ofList k a + ofList k b + ofList k c =
      ∑ i : Fin 3, ofList k (![a, b, c] i) := by
    simp [Fin.sum_univ_three]
  have hlist : List.ofFn ![a, b, c] = [a, b, c] := by
    simp [List.ofFn_succ]
  rw [← hlist, listXor_eq_ofFn_sum, ← hsum]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [zmodToBits, bitsToZMod, ofList]

end Cslib.BitString
