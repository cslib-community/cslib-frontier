/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.List.Induction

/-!
# Big-endian bit-string value order and predecessor

Algebraic identities, lexicographic order agreement, dyadic prefix-interval characterization, and
fixed-width predecessor operations for most-significant-bit-first binary words (`List Bool`)
decoded by `Cslib.BitString.binaryValue` and encoded by `Cslib.BitString.binaryWord`.

## Main definitions

* `Cslib.BitString.LexOrder.predWord`: the fixed-width predecessor of a binary word.

## Main results

* `Cslib.BitString.LexOrder.binaryValue_append`, `Cslib.BitString.LexOrder.binaryValue_cons`:
  concatenation and leading-bit identities for `Cslib.BitString.binaryValue`.
* `Cslib.BitString.LexOrder.binaryValue_append_replicate_true`: appending `k` trailing `true` bits
  reaches one below `(binaryValue u + 1) * 2 ^ k`.
* `Cslib.BitString.LexOrder.binaryValue_replicate_false`: an all-`false` word represents `0`.
* `Cslib.BitString.LexOrder.binaryWord_binaryValue`: fixed-width re-encoding recovers the word.
* `Cslib.BitString.LexOrder.binaryValue_lt_iff_lt`,
  `Cslib.BitString.LexOrder.binaryValue_le_iff_le`: on equal-length words, numeric order agrees
  with lexicographic order.
* `Cslib.BitString.LexOrder.isPrefix_iff_binaryValue`: prefix membership is equivalent to lying in
  the corresponding dyadic value interval.
* `Cslib.BitString.LexOrder.length_predWord`, `Cslib.BitString.LexOrder.binaryValue_predWord`:
  width preservation and value of `Cslib.BitString.LexOrder.predWord`.
-/

public section

namespace Cslib.BitString.LexOrder

/-- Interpreting the concatenation of two big-endian bit lists shifts the high-order word left by
the low-order word's length and adds the low-order word's value. -/
theorem binaryValue_append (u v : List Bool) :
    binaryValue (u ++ v) = binaryValue u * 2 ^ v.length + binaryValue v := by
  induction v using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton v b ih =>
    rw [← List.append_assoc, binaryValue_snoc, binaryValue_snoc, ih, List.length_append,
      List.length_singleton, Nat.pow_succ, Nat.mul_add,
      Nat.mul_comm 2 (binaryValue u * 2 ^ v.length), Nat.mul_assoc, Nat.add_assoc]

/-- Prepending a most-significant bit `b` adds `b.toNat * 2 ^ t.length` to the decoded value. -/
theorem binaryValue_cons (b : Bool) (t : List Bool) :
    binaryValue (b :: t) = b.toNat * 2 ^ t.length + binaryValue t := by
  simpa [binaryValue] using binaryValue_append [b] t

/-- Appending `k` trailing `true` bits produces the maximum `(|u| + k)`-bit value with prefix `u`,
stated additively on `ℕ`. -/
theorem binaryValue_append_replicate_true (u : List Bool) (k : ℕ) :
    binaryValue (u ++ List.replicate k true) + 1 = (binaryValue u + 1) * 2 ^ k := by
  rw [binaryValue_append, List.length_replicate, Nat.add_assoc, binaryValue_replicate_true,
    Nat.add_mul, Nat.one_mul]

/-- Any word consisting solely of `false` bits represents `0`. -/
theorem binaryValue_replicate_false (k : ℕ) :
    binaryValue (List.replicate k false) = 0 := by
  simpa [binaryValue] using binaryValue_replicate_false_append k []

/-- Re-encoding the big-endian value of `w` at width `w.length` recovers `w`. -/
theorem binaryWord_binaryValue (w : List Bool) :
    binaryWord w.length (binaryValue w) = w :=
  binaryValue_injective_of_length_eq
    (length_binaryWord (binaryValue_lt_two_pow w))
    (binaryValue_binaryWord w.length (binaryValue w))

/-- On bit lists of equal length, strict numeric order coincides with strict lexicographic order
(`false < true`). -/
theorem binaryValue_lt_iff_lt {x y : List Bool} (h : x.length = y.length) :
    binaryValue x < binaryValue y ↔ x < y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨fun hlt => (Nat.lt_irrefl _ hlt).elim, fun hlt => nomatch hlt⟩
    | cons _ _ => simp only [List.length_nil, List.length_cons] at h; omega
  | cons a xs ih =>
    cases y with
    | nil => simp only [List.length_cons, List.length_nil] at h; omega
    | cons b ys =>
      have hlen : xs.length = ys.length := Nat.succ.inj h
      have hxs : binaryValue xs < 2 ^ ys.length := hlen ▸ binaryValue_lt_two_pow xs
      have hys : binaryValue ys < 2 ^ ys.length := binaryValue_lt_two_pow ys
      rw [binaryValue_cons, binaryValue_cons, hlen]
      cases a <;> cases b
      · simp only [Bool.toNat_false, Nat.zero_mul, Nat.zero_add]
        exact (ih hlen).trans ⟨List.Lex.cons, fun hlt => by
          cases hlt with
          | rel hr => exact absurd hr (by decide)
          | cons ht => exact ht⟩
      · simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
        exact iff_of_true (by omega) (List.Lex.rel (by decide : false < true))
      · simp only [Bool.toNat_true, Bool.toNat_false, Nat.one_mul, Nat.zero_mul, Nat.zero_add]
        exact iff_of_false (by omega) fun hlt => by
          cases hlt with
          | rel hr => exact absurd hr (by decide)
      · simp only [Bool.toNat_true, Nat.one_mul, Nat.add_lt_add_iff_left]
        exact (ih hlen).trans ⟨List.Lex.cons, fun hlt => by
          cases hlt with
          | rel hr => exact absurd hr (by decide)
          | cons ht => exact ht⟩

/-- On bit lists of equal length, non-strict numeric order coincides with non-strict lexicographic
order (`List.instLE`). -/
theorem binaryValue_le_iff_le {x y : List Bool} (h : x.length = y.length) :
    binaryValue x ≤ binaryValue y ↔ x ≤ y := by
  rw [← Nat.not_lt, binaryValue_lt_iff_lt h.symm]
  rfl

/-- For `|h| ≤ |r|`, `h` is a prefix of `r` if and only if `binaryValue r` falls in the dyadic
interval `[binaryValue h * 2 ^ (|r| - |h|), (binaryValue h + 1) * 2 ^ (|r| - |h|))`. -/
theorem isPrefix_iff_binaryValue {h r : List Bool} (hlen : h.length ≤ r.length) :
    h <+: r ↔ binaryValue h * 2 ^ (r.length - h.length) ≤ binaryValue r ∧
      binaryValue r < (binaryValue h + 1) * 2 ^ (r.length - h.length) := by
  constructor
  · rintro ⟨t, rfl⟩
    have hsub : (h ++ t).length - h.length = t.length := by
      rw [List.length_append, Nat.add_sub_cancel_left]
    rw [hsub, binaryValue_append, Nat.add_mul, Nat.one_mul]
    have ht := binaryValue_lt_two_pow t
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ht _⟩
  · rintro ⟨hlo, hhi⟩
    set p := r.take h.length
    set t := r.drop h.length
    have hr : p ++ t = r := List.take_append_drop h.length r
    have hp : p.length = h.length := List.length_take_of_le hlen
    have htlen : t.length = r.length - h.length := List.length_drop
    have hval : binaryValue r = binaryValue p * 2 ^ (r.length - h.length) + binaryValue t := by
      rw [← htlen, ← binaryValue_append, hr]
    have ht : binaryValue t < 2 ^ (r.length - h.length) := htlen ▸ binaryValue_lt_two_pow t
    have hp_le : binaryValue p ≤ binaryValue h :=
      Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right
        (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hval ▸ hhi)))
    have hh_le : binaryValue h ≤ binaryValue p := by
      have hlt : binaryValue h * 2 ^ (r.length - h.length) <
          (binaryValue p + 1) * 2 ^ (r.length - h.length) := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.lt_of_le_of_lt (hval ▸ hlo) (Nat.add_lt_add_left ht _)
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
    have hpeq : p = h := binaryValue_injective_of_length_eq hp (Nat.le_antisymm hp_le hh_le)
    exact ⟨t, hpeq ▸ hr⟩

/-- The `|x|`-bit big-endian word representing `binaryValue x - 1` (clamping `0` to the all-`false`
word of length `|x|`). -/
@[expose] def predWord (x : List Bool) : List Bool :=
  binaryWord x.length (binaryValue x - 1)

/-- `predWord` preserves bit-list length. -/
theorem length_predWord (x : List Bool) : (predWord x).length = x.length :=
  length_binaryWord (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (binaryValue_lt_two_pow x))

/-- The big-endian value of `predWord x` equals `binaryValue x - 1`. -/
@[simp] theorem binaryValue_predWord (x : List Bool) :
    binaryValue (predWord x) = binaryValue x - 1 :=
  binaryValue_binaryWord x.length (binaryValue x - 1)

end Cslib.BitString.LexOrder
