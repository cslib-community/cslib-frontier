/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Rat/Floor.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Rat.Floor

/-!
# Rounding rationals to a grid

`Rat.roundDown` and `Rat.roundUp` round a rational to an integer multiple of `1 / c` for a
positive rational scale `c`. The rounded values bracket the input (`Rat.roundDown_le` and
`Rat.le_roundUp`).
-/

public section

namespace Rat

/-- For `0 < c`, the greatest integer multiple of `1 / c` at most `q`, computed as `⌊q * c⌋ / c`.
The formula gives `0` when `c = 0`. -/
@[expose] def roundDown (c q : ℚ) : ℚ := ⌊q * c⌋ / c

/-- For `0 < c`, the least integer multiple of `1 / c` at least `q`, computed as `⌈q * c⌉ / c`.
The formula gives `0` when `c = 0`. -/
@[expose] def roundUp (c q : ℚ) : ℚ := ⌈q * c⌉ / c

/-- Rounding down at a positive scale gives a lower bound on the input. -/
theorem roundDown_le {c : ℚ} (hc : 0 < c) (q : ℚ) : roundDown c q ≤ q :=
  (div_le_iff₀ hc).2 (Int.floor_le _)

/-- Rounding up at a positive scale gives an upper bound on the input. -/
theorem le_roundUp {c : ℚ} (hc : 0 < c) (q : ℚ) : q ≤ roundUp c q :=
  (le_div_iff₀ hc).2 (Int.le_ceil _)

end Rat
