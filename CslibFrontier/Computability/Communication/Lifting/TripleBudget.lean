/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.Lifting.PromiseBudget
import Mathlib.Tactic.NormNum

/-!
# Parameters for triple restrictions

The restriction estimate has exponent `8/7`. Taking `336` halvings per comparison
makes the corresponding decay exceed the growth of the exceptional family and
the loss in private density. The seventh power in the regularity threshold offsets
the seventh root in the estimate for the remaining influences.

## Main results

* `triple_long_budget` and `triple_seed_budget` bound the two seed selection errors.
* `triple_hit_budget` bounds the loss from revealing a probe.
* `triple_list_budget` bounds the cost of sending the seed index.
-/

public section

namespace Cslib.Communication.Lifting

/-- The long histories together use at most one quarter of the squared private fraction. -/
theorem triple_long_budget {c : ℕ} (hc : 1 ≤ c) {r : ℝ}
    (hr : r ≤ (33 / 16 : ℝ) ^ (336 * c) * 32 ^ c) :
    4 * r * ((2 : ℝ) ^ (336 * c))⁻¹ ^ (8 / 7 : ℝ) ≤
      ((127 / 128 : ℝ) ^ (336 * c) * (1 / 128 : ℝ) ^ c) ^ 2 := by
  refine long_history_budget (k := 384) hc hr (by norm_num) (by norm_num) (by norm_num) ?_
  rw [show (336 : ℕ) = 21 * 16 by decide, show (384 : ℕ) = 24 * 16 by decide,
    pow_mul, pow_mul, pow_mul]
  norm_num

/-- The small influences also use at most one quarter of the squared private fraction. -/
theorem triple_seed_budget {c m : ℕ} (hc : 1 ≤ c) (hm : m ≤ 4 ^ (336 * c)) :
    4 * (2 : ℝ) ^ (3000 * c) * (m : ℝ) * 4096 *
        (((2 : ℝ) ^ (7000 * c))⁻¹ ^ 7) ^ (1 / 7 : ℝ) ≤
      ((127 / 128 : ℝ) ^ (336 * c) * (1 / 128 : ℝ) ^ c) ^ 2 := by
  simpa only [Nat.cast_ofNat] using influence_budget (n := 7) (A := 4096)
    (t := 127 / 128) (u := 1 / 128) hc (by omega) hm (by decide) le_rfl
    (by norm_num) (by norm_num)

/-- The reveal error fits within the product of the two density fourth powers. -/
theorem triple_hit_budget {c : ℕ} (hc : 1 ≤ c) :
    (2 : ℝ) ^ 256 * (((127 / 128 : ℝ) ^ (336 * c) * (1 / 128 : ℝ) ^ c) ^ 2 /
        (2 : ℝ) ^ (3000 * c)) ≤
      ((127 / 128 : ℝ) ^ (336 * c) * (1 / 128 : ℝ) ^ c) ^ 4 * (((2 : ℝ) ^ c)⁻¹) ^ 4 := by
  exact reveal_budget hc (by omega) (by norm_num) (by norm_num)

/-- The seed index for three bits per chosen coordinate costs at most `50000 * c` bits. -/
theorem triple_list_budget {c d m : ℕ} (hc : 1 ≤ c) (hm : m ≤ 4 ^ (336 * c))
    (hd : (d : ℝ) * (((2 : ℝ) ^ (7000 * c))⁻¹) ^ 7 ≤ 64 * (m : ℝ)) :
    Nat.clog 2 (d * 3 + 1) ≤ 50000 * c := by
  exact selector_budget hc (by omega) hm hd le_rfl (by decide)

end Cslib.Communication.Lifting
