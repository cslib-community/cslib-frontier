/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Nat/Log.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log

/-!
# The leading binary digit

Dividing a positive number by the largest power of two that is at most it gives one: the
leading binary digit of a positive number is one.

## Main results

* `Cslib.ForMathlib.Nat.div_two_pow_log`: `n / 2 ^ ⌊log₂ n⌋ = 1` for `n ≠ 0`.
-/

public section

namespace Cslib.ForMathlib.Nat

open _root_.Nat

/-- `n / 2 ^ ⌊log₂ n⌋ = 1` for `n ≠ 0`. -/
theorem div_two_pow_log {n : ℕ} (hn : n ≠ 0) : n / 2 ^ log 2 n = 1 :=
  Nat.div_eq_of_lt_le (by simpa using pow_log_le_self 2 hn)
    (by simpa [Nat.pow_succ, Nat.mul_comm] using lt_pow_succ_log_self (by decide : 1 < 2) n)

end Cslib.ForMathlib.Nat
