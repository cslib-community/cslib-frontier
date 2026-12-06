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
# Low-bit masks

Masking a natural number with `2 ^ n - 1` keeps its low `n` bits, so the result is below `2 ^ n`
(`Nat.and_two_pow_sub_one_lt`). Core's `Nat.and_two_pow_sub_one_eq_mod` identifies the masked
value with `a % 2 ^ n`; this is the bound callers use to show a masked field fits in `n` bits.
`Nat.mask_split_pow` packages the low/high split `(s &&& ((1 <<< k) - 1)) + (s >>> k) * 2 ^ k = s`
together with the low-part bound, and `Nat.two_pow_pred_add_sub_one` constructs `2 ^ k - 1` from
`1 <<< (k - 1)` when `1 ≤ k`.
-/

public section

namespace Nat

/-- Masking with `2 ^ n - 1` gives a value below `2 ^ n`. -/
theorem and_two_pow_sub_one_lt (a n : ℕ) : a &&& (2 ^ n - 1) < 2 ^ n :=
  Nat.and_lt_two_pow a (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)

/-- Split a natural number into its low `k` masked bits and high `s >>> k` quotient, together with
the `2 ^ k` upper bound on the masked low part. -/
theorem mask_split_pow (s k : ℕ) :
    (s &&& ((1 <<< k) - 1)) + (s >>> k) * 2 ^ k = s ∧ (s &&& ((1 <<< k) - 1)) < 2 ^ k := by
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.mul_comm _ (2 ^ k)]
  exact ⟨Nat.mod_add_div s (2 ^ k), Nat.mod_lt _ (Nat.two_pow_pos k)⟩

/-- Adding `2 ^ (k - 1)` to `(2 ^ (k - 1) - 1)` yields `2 ^ k - 1` when `1 ≤ k`, constructing a
`k`-bit mask from two `(k - 1)`-bit halves without shifting by `k`. -/
theorem two_pow_pred_add_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (1 <<< (k - 1)) + ((1 <<< (k - 1)) - 1) = 2 ^ k - 1 := by
  rw [Nat.one_shiftLeft]
  have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  omega

end Nat
