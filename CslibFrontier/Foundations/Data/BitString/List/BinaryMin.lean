/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder

/-!
# Least binary witnesses

On words of fixed length, minimizing the whole word minimizes every prefix. Without a length
restriction, `IsLeastBinary` compares numbers, so leading zeros do not affect minimality.
-/

public section

namespace Cslib.BitString

/-- Taking a prefix discards the low bits, or none if `m` exceeds the word length. -/
theorem binaryValue_take (s : List Bool) (m : ℕ) :
    binaryValue (s.take m) = binaryValue s / 2 ^ (s.length - m) := by
  have h := (isPrefix_iff_binaryValue (List.take_prefix m s).length_le).mp (List.take_prefix m s)
  rw [show s.length - m = s.length - (s.take m).length by rw [List.length_take]; omega]
  exact (Nat.div_eq_of_lt_le h.1 h.2).symm

/-- For equal widths, numeric order is equivalent to comparing every pair of prefixes. -/
theorem binaryValue_le_iff_forall_take {s t : List Bool} (hlen : s.length = t.length) :
    binaryValue s ≤ binaryValue t ↔ ∀ m, binaryValue (s.take m) ≤ binaryValue (t.take m) := by
  constructor
  · intro h m
    rw [binaryValue_take, binaryValue_take, hlen]
    exact Nat.div_le_div_right h
  · intro h
    simpa only [List.take_length, List.take_of_length_le hlen.ge] using h s.length

/-- `s` satisfies `P` with minimum binary value, hence is lexicographically first at fixed width. -/
@[expose] def IsLeastBinary (P : List Bool → Prop) (s : List Bool) : Prop :=
  P s ∧ ∀ t, P t → binaryValue s ≤ binaryValue t

/-- For a fixed-width predicate, a least witness is exactly a witness least at every prefix. -/
theorem isLeastBinary_iff_forall_take {P : List Bool → Prop} {n : ℕ} {s : List Bool}
    (hlen : ∀ t, P t → t.length = n) :
    IsLeastBinary P s ↔ P s ∧ ∀ t, P t → ∀ m, binaryValue (s.take m) ≤ binaryValue (t.take m) :=
  and_congr_right fun hs => forall_congr' fun t => forall_congr' fun ht =>
    binaryValue_le_iff_forall_take ((hlen s hs).trans (hlen t ht).symm)

end Cslib.BitString
