/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Counter

/-!
# Binary square-and-multiply

Read exponent digits from least to most significant using a caller-supplied multiplication.
This supports executable multiplication on encoded values and proves correctness after decoding.

## Main definitions

* `Cslib.BitString.powStep`: square the running power and conditionally update the accumulator.

## Main results

* `Cslib.BitString.map_foldl_powStep_snd`: the decoded accumulator after a fold over the digits.
-/

public section

namespace Cslib.BitString

/-- Square the running power and multiply the accumulator by that power when the bit is set.
The first component is the power and the second is the accumulator. -/
@[expose] def powStep {α : Type*} (mul : α → α → α) (state : α × α) (bit : Bool) : α × α :=
  (mul state.1 state.1, if bit then mul state.2 state.1 else state.2)

/-- After reading little-endian bits, the decoded accumulator is multiplied by the decoded
base raised to the value of those bits. The encoded multiplication need only be correct
after decoding. -/
theorem map_foldl_powStep_snd {α M : Type*} [Monoid M] {mul : α → α → α} (decode : α → M)
    (hmul : ∀ a b, decode (mul a b) = decode a * decode b)
    (word : List Bool) (power acc : α) :
    decode (word.foldl (powStep mul) (power, acc)).2 =
      decode acc * decode power ^ lsbValue word := by
  induction word generalizing power acc with
  | nil => simp [lsbValue]
  | cons bit word ih =>
    rw [List.foldl_cons, ih]
    cases bit
    · simp [powStep, hmul, lsbValue, pow_mul, pow_two]
    · simp [powStep, hmul, lsbValue, pow_add, pow_mul, pow_two, mul_assoc]

end Cslib.BitString
