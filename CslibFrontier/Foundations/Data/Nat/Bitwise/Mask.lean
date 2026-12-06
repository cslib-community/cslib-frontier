/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate (Lean core, beside `Nat.and_lt_two_pow` in
-- `Init/Data/Nat/Bitwise/Lemmas.lean`)

public import CslibFrontier.Init

/-!
# Low-bit masks and disjoint bit-slice reconstruction

Masking a natural number with `2 ^ n - 1` keeps its low `n` bits, so the result is below `2 ^ n`
(`Nat.and_two_pow_sub_one_lt`). Core's `Nat.and_two_pow_sub_one_eq_mod` identifies the masked
value with `a % 2 ^ n`; `Nat.or_eq_xor_of_and_eq_zero`,
`Nat.and_two_pow_sub_one_and_shiftLeft`, `Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft`, and
`Nat.and_two_pow_sub_one_xor_shiftRight_shiftLeft` relate disjoint OR/XOR bit-slice reconstruction.
-/

public section

namespace Nat

/-- Masking with `2 ^ n - 1` gives a value below `2 ^ n`. -/
theorem and_two_pow_sub_one_lt (a n : ℕ) : a &&& (2 ^ n - 1) < 2 ^ n :=
  Nat.and_lt_two_pow a (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)

/-- Disjoint natural numbers have identical bitwise OR and bitwise XOR. -/
theorem or_eq_xor_of_and_eq_zero {a b : ℕ} (h : a &&& b = 0) : a ||| b = a ^^^ b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have hi := congrArg (fun x => x.testBit i) h
  rw [Nat.testBit_and, Nat.zero_testBit] at hi
  rw [Nat.testBit_or, Nat.testBit_xor]
  cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp_all

/-- A `c`-bit low mask and a `c`-bit left-shifted value are bitwise disjoint. -/
theorem and_two_pow_sub_one_and_shiftLeft (a b c : ℕ) :
    (a &&& (2 ^ c - 1)) &&& (b <<< c) = 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
    Nat.zero_testBit]
  by_cases h : c ≤ i <;> simp [← not_le, h]

/-- Reconstructing a natural number from its low `c` bits and shifted high bits via bitwise OR. -/
theorem and_two_pow_sub_one_or_shiftRight_shiftLeft (a c : ℕ) :
    (a &&& (2 ^ c - 1)) ||| ((a >>> c) <<< c) = a := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases hi : c ≤ i <;> simp [← not_le, hi]

/-- Reconstructing a natural number from its low `c` bits and shifted high bits via bitwise XOR. -/
theorem and_two_pow_sub_one_xor_shiftRight_shiftLeft (a c : ℕ) :
    (a &&& (2 ^ c - 1)) ^^^ ((a >>> c) <<< c) = a :=
  (Nat.or_eq_xor_of_and_eq_zero (Nat.and_two_pow_sub_one_and_shiftLeft a (a >>> c) c)).symm.trans
    (Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft a c)

end Nat
