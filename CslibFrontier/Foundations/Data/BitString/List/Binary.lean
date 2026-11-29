/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Data.List.Induction
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size

/-!
# Saturating binary decoding

Words are read most significant bit first. Saturating at every step keeps a unary accumulator
bounded on arbitrary input words; it agrees with capping the full mathematical binary value.

Finite indices also have a canonical fixed-width encoding with whole-word and prefix decoders.

## Main definitions

* `binaryValue`: the natural represented by a binary word, without a size bound.
* `boundedBinaryValue`: the same fold with a cap at every step.
* `binaryWord`: the word of a given width representing a number.
* `lowBits`: a fixed-width word in the opposite, least-significant-first order.
* `finWord`, `decodeFinWord`, `readFinWord`: fixed-width finite-index words and their decoders.

## Main results

* `binaryValue_injective_of_length_eq`: fixed-width words have distinct binary values.
* `boundedBinaryValue_eq`: incremental saturation equals a single final cap.
* `boundedBinaryValue_le`: every output is at most the cap.
* `binaryValue_lt_two_pow`, `exists_binaryValue_eq`: the words of `t` bits represent exactly the
  numbers below `2 ^ t`.
* `length_binaryWord`, `binaryValue_binaryWord`: the word of width `t` of a number below `2 ^ t`.
* `lowBits_two_pow`: `2 ^ width` has the same `width` low-order bits as `0`.
* `decodeFinWord_eq_some_iff`, `readFinWord_eq_some_iff`: exact finite-index decoding.

## References

Adapted from Probability/UniformNat.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`.
-/

@[expose] public section

namespace Cslib.BitString

/-- The first `width` digits of a natural, least significant first. Unlike `binaryWord`, this
always has the declared width: high digits are truncated and absent digits are `false`. -/
def lowBits (width value : ℕ) : List Bool := (List.range width).map value.testBit

/-- `lowBits width value` has `width` digits. -/
@[simp] theorem length_lowBits (width value : ℕ) : (lowBits width value).length = width := by
  simp [lowBits]

/-- The executable digit loop agrees with the finite coordinate view. -/
theorem lowBits_eq_ofFn (width value : ℕ) :
    lowBits width value = List.ofFn (fun i : Fin width => value.testBit i.val) := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp [lowBits]

/-- All `width` low-order bits of `2 ^ width` are `false`, matching `lowBits width 0`. -/
theorem lowBits_two_pow (width : ℕ) : lowBits width (2 ^ width) = lowBits width 0 := by
  simp only [lowBits]; refine List.map_congr_left fun i hi => ?_
  rw [Nat.testBit_two_pow_of_ne (ne_of_gt (List.mem_range.mp hi)), Nat.zero_testBit]

/-- Only the low `width` digits are read, so reducing modulo `2 ^ width` does not change
`lowBits`. -/
theorem lowBits_mod_two_pow (width value : ℕ) :
    lowBits width (value % 2 ^ width) = lowBits width value := by
  simp only [lowBits]
  refine List.map_congr_left fun i hi => ?_
  simp [Nat.testBit_mod_two_pow, List.mem_range.mp hi]

/-- The natural number represented by a word, most significant bit first. -/
def binaryValue (word : List Bool) : ℕ :=
  word.foldl (fun value bit => 2 * value + bit.toNat) 0

/-- Decode binary digits with a saturating accumulator. -/
def boundedBinaryValue (bound : ℕ) (word : List Bool) : ℕ :=
  word.foldl (fun value bit => min bound (2 * value + bit.toNat)) 0

private theorem min_binary_step (bound value : ℕ) (bit : Bool) :
    min bound (2 * min bound value + bit.toNat) = min bound (2 * value + bit.toNat) := by
  by_cases h : value ≤ bound
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by lia), Nat.min_eq_left (by lia)]

/-- Saturating at each step agrees with capping the final mathematical value. -/
theorem boundedBinaryValue_eq (bound : ℕ) (word : List Bool) :
    boundedBinaryValue bound word = min bound (binaryValue word) := by
  simpa only [boundedBinaryValue, binaryValue, Nat.min_zero] using
    (List.foldl_hom (min bound) (l := word) (init := 0)
      (min_binary_step bound))

/-- The unary result never exceeds the declared bound. -/
theorem boundedBinaryValue_le (bound : ℕ) (word : List Bool) :
    boundedBinaryValue bound word ≤ bound := by
  rw [boundedBinaryValue_eq]
  exact Nat.min_le_left _ _

/-- Append a low-order bit to a most-significant-first binary word. -/
theorem binaryValue_snoc (word : List Bool) (bit : Bool) :
    binaryValue (word ++ [bit]) = 2 * binaryValue word + bit.toNat := by
  simp [binaryValue, List.foldl_append]

/-- Reversing the little-endian digits gives the corresponding most-significant-first value. -/
theorem binaryValue_reverse_bits (n : ℕ) : binaryValue n.bits.reverse = n := by
  simpa only [binaryValue, List.foldl_reverse, ← Nat.bit_val] using Nat.foldr_bit_bits n

/-- An all-one binary word represents one less than the corresponding power of two. -/
theorem binaryValue_replicate_true (k : ℕ) :
    binaryValue (List.replicate k true) + 1 = 2 ^ k := by
  induction k with
  | zero => simp [binaryValue]
  | succ k ih =>
    rw [List.replicate_succ']
    simp only [binaryValue, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Bool.toNat_true] at *
    rw [Nat.pow_succ]
    lia

/-- A word of `n` bits represents a number below `2 ^ n`. -/
theorem binaryValue_lt_two_pow (word : List Bool) : binaryValue word < 2 ^ word.length := by
  induction word using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton word bit ih =>
    rw [binaryValue_snoc, List.length_append, List.length_singleton, Nat.pow_succ]
    cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Leading zeros do not change the represented number. -/
theorem binaryValue_replicate_false_append (n : ℕ) (word : List Bool) :
    binaryValue (List.replicate n false ++ word) = binaryValue word := by
  have h : (List.replicate n false).foldl (fun value bit => 2 * value + bit.toNat) 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ', List.foldl_append, ih]; rfl
  rw [binaryValue, List.foldl_append, h, ← binaryValue]

/-- The word of width `w` representing `a` in binary, most significant bit first, padded with
leading zeros; it has width `w` when `a < 2 ^ w` (`length_binaryWord`). -/
def binaryWord (w a : ℕ) : List Bool := List.replicate (w - a.bits.length) false ++ a.bits.reverse

/-- The word of width `w` representing `a` has `w` bits when `a < 2 ^ w`. -/
theorem length_binaryWord {w a : ℕ} (ha : a < 2 ^ w) : (binaryWord w a).length = w := by
  have : a.bits.length ≤ w := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.2 ha
  simp only [binaryWord, List.length_append, List.length_replicate, List.length_reverse]
  omega

/-- The word `binaryWord w a` represents `a`, whatever the width `w`. -/
@[simp] theorem binaryValue_binaryWord (w a : ℕ) : binaryValue (binaryWord w a) = a := by
  rw [binaryWord, binaryValue_replicate_false_append, binaryValue_reverse_bits]

/-- Every number below `2 ^ t` is represented by a word of `t` bits. -/
theorem exists_binaryValue_eq {t k : ℕ} (hk : k < 2 ^ t) :
    ∃ u : Fin t → Bool, binaryValue (List.ofFn u) = k := by
  have hwlen := length_binaryWord hk
  refine ⟨fun i => (binaryWord t k)[i.val]'(by omega), ?_⟩
  rw [show (List.ofFn fun i : Fin t => (binaryWord t k)[i.val]'(by omega)) = binaryWord t k from
    List.ext_getElem (by simp [hwlen]) fun i _ _ => by simp, binaryValue_binaryWord]

/-- Fixed-width binary words represent their values injectively. -/
theorem binaryValue_injective_of_length_eq {u v : List Bool} (hlen : u.length = v.length)
    (h : binaryValue u = binaryValue v) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact (List.length_eq_zero_iff.1 hlen.symm).symm
  | append_singleton u b ih =>
    obtain ⟨v, c, rfl⟩ : ∃ w b, v = w ++ [b] := by
      rcases List.eq_nil_or_concat v with h' | ⟨w, b, h'⟩
      · simp [h'] at hlen
      · exact ⟨w, b, by simpa using h'⟩
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
    rw [binaryValue_snoc, binaryValue_snoc] at h
    have hb : b = c := by
      cases b <;> cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] at h <;>
        first | rfl | lia
    subst hb
    rw [ih hlen (by lia)]

section FinWord

variable {N : ℕ}

/-- Encode an index in `Fin N` with exactly `N.size` bits, most significant first.
When `N` is a power of two, the leading bit is zero. -/
def finWord (v : Fin N) : List Bool := binaryWord N.size v.val

/-- Every ID has the declared width. -/
@[simp] theorem length_finWord (v : Fin N) : (finWord v).length = N.size :=
  length_binaryWord (v.isLt.trans (Nat.lt_size_self N))

/-- Decode a whole ID, rejecting wrong widths and out-of-range values. -/
def decodeFinWord (bits : List Bool) : Option (Fin N) :=
  if bits.length = N.size then
    if h : binaryValue bits < N then some ⟨binaryValue bits, h⟩ else none
  else none

/-- Exact canonical ID decoding. -/
theorem decodeFinWord_eq_some_iff (bits : List Bool) (v : Fin N) :
    decodeFinWord bits = some v ↔ bits = finWord v := by
  refine ⟨fun h => ?_, ?_⟩
  · simp only [decodeFinWord, Option.ite_none_right_eq_some, Option.dite_none_right_eq_some,
      Option.some.injEq] at h
    obtain ⟨hlen, _, rfl⟩ := h
    exact binaryValue_injective_of_length_eq (hlen.trans (length_finWord _).symm)
      (by simp [finWord])
  · rintro rfl
    rw [decodeFinWord, ite_eq_left (length_finWord v)]
    simp [finWord]

/-- A value outside the finite range is rejected regardless of the word's length. -/
theorem decodeFinWord_out_of_range (bits : List Bool) (h : N ≤ binaryValue bits) :
    decodeFinWord (N := N) bits = none := by
  simp [decodeFinWord, Nat.not_lt.mpr h]

/-- Read the first index from a word stream, retaining the unused suffix. -/
def readFinWord (bits : List Bool) : Option (Fin N × List Bool) :=
  (decodeFinWord (bits.take N.size)).map (fun v => (v, bits.drop N.size))

/-- Prefix decoding recovers precisely the ID and its suffix. -/
theorem readFinWord_eq_some_iff (bits rest : List Bool) (v : Fin N) :
    readFinWord bits = some (v, rest) ↔ bits = finWord v ++ rest := by
  simp only [readFinWord, Option.map_eq_some_iff, Prod.mk.injEq,
    decodeFinWord_eq_some_iff]
  refine ⟨?_, fun h => ⟨v, by simp [h], rfl, by simp [h]⟩⟩
  rintro ⟨_, ha, rfl, rfl⟩
  exact ha ▸ (List.take_append_drop N.size bits).symm

end FinWord

end Cslib.BitString
