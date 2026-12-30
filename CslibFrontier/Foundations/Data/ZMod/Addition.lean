/-
Copyright (c) 2026 Samuel Schlesinger, Rasoul Akhavan Mahdavi, chris-ai1, Dave Golland.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Rasoul Akhavan Mahdavi, chris-ai1, Dave Golland
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/ZMod/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic

/-!
# Canonical representatives of sums in `ZMod`

## Main results

* `Cslib.ForMathlib.ZMod.val_add_eq_ite`: the representative of a sum wraps at most once.
* `Cslib.ForMathlib.ZMod.val_add_half`: the representative after adding half the modulus.
  The lower half moves up by `d`, and the upper half wraps down by `d`.
-/

public section

namespace Cslib.ForMathlib.ZMod

open _root_.ZMod

/-- To find the canonical representative of a sum, subtract the modulus if the sum of the
representatives reaches or exceeds it. -/
theorem val_add_eq_ite {n : ℕ} [NeZero n] (x y : ZMod n) :
    (x + y).val = if x.val + y.val < n then x.val + y.val else x.val + y.val - n := by
  split_ifs with h
  · exact val_add_of_lt h
  · exact val_add_of_le (Nat.le_of_not_gt h)

/-- In `ZMod (2 * d)` for nonzero `d`, adding `d` switches the two halves of the residue range. -/
theorem val_add_half {d : ℕ} [NeZero d] (x : ZMod (2 * d)) :
    (x + (d : ZMod (2 * d))).val = if x.val < d then x.val + d else x.val - d := by
  have hd := NeZero.pos d
  have hlt : d < 2 * d := by omega
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  rw [val_add_eq_ite, val_natCast_of_lt hlt]
  split_ifs <;> omega

private example :
    ((2 : ZMod 6) + ((3 : ℕ) : ZMod 6)).val = 5 ∧
      ((3 : ZMod 6) + ((3 : ℕ) : ZMod 6)).val = 0 := by
  constructor <;> rw [val_add_half (d := 3)] <;> decide

end Cslib.ForMathlib.ZMod
