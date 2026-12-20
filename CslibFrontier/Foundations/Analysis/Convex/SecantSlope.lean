/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Convex/Slope.lean`)

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exterior secant-slope bound for antitone slopes

If the secant slopes of `E : α → ℝ` with respect to a strictly increasing coordinate `x : α → ℝ`
on a set `s : Set α` are antitone across all triples `u < v < w` in `s`, then `E` lies below the
secant line through `(x a, E a)` and `(x b, E b)` at every `r ∈ s` outside `(a, b)`
(`Cslib.le_secant_outside_of_slope_anti`).

## Main results

* `Cslib.le_secant_outside_of_slope_anti`: exterior secant bound from antitone secant slopes on `s`.
-/

public section

namespace Cslib

/-- For any function `E` whose secant slopes against a strictly increasing `x` are antitone on `s`,
`E r` lies below the secant line through `(x a, E a)` and `(x b, E b)` whenever `r ∉ (a, b)`. -/
theorem le_secant_outside_of_slope_anti {α : Type*} [LinearOrder α] {s : Set α}
    {x E : α → ℝ} (hx : StrictMonoOn x s)
    (hanti : ∀ ⦃u v w : α⦄, u ∈ s → v ∈ s → w ∈ s → u < v → v < w →
      (E w - E v) / (x w - x v) ≤ (E v - E u) / (x v - x u))
    {a b r : α} (ha : a ∈ s) (hb : b ∈ s) (hr : r ∈ s) (hab : a < b) (hout : r ≤ a ∨ b ≤ r) :
    E r ≤ E a + ((E b - E a) / (x b - x a)) * (x r - x a) := by
  set m : ℝ := (E b - E a) / (x b - x a)
  have hba : 0 < x b - x a := sub_pos.2 (hx ha hb hab)
  rcases hout with hra | hbr
  · rcases hra.eq_or_lt with rfl | hra
    · simp
    · have hs := (le_div_iff₀ (sub_pos.2 (hx hr ha hra))).1 (hanti hr ha hb hra hab)
      linarith [show m * (x r - x a) = -(m * (x a - x r)) by ring]
  · have hba_eq : m * (x b - x a) = E b - E a := div_mul_cancel₀ _ hba.ne'
    rcases hbr.eq_or_lt with rfl | hbr
    · linarith
    · have hs := (div_le_iff₀ (sub_pos.2 (hx hb hr hbr))).1 (hanti ha hb hr hab hbr)
      linarith [show m * (x r - x a) = m * (x r - x b) + m * (x b - x a) by ring]

end Cslib
