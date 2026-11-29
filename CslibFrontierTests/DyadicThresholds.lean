/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Foundations.MeasureTheory.Integral.DyadicThresholds

/-! Threshold-loss tests: the positive-part bound, and dyadic integration of a decaying
exponential. -/

public section

namespace CslibFrontierTests.DyadicThresholds

open Set

-- The positive part of `3 - 1` is at most `3² / 4`.
example : max ((3 : ℝ) - 1) 0 ≤ 3 ^ 2 / (4 * 1) := Real.max_sub_zero_le_sq_div 3 one_pos

-- The decaying exponential satisfies every hypothesis of dyadic integration.
example (M T : ℝ) (J : ℕ) (hM : 0 ≤ M) (hJ : 1 ≤ J) (hT : 2 * M ≤ T) :
    ∫ t in (0 : ℝ)..T, Real.exp (-t) ≤
      M * (1 + 2 * 1 + (J + 2) * 0) + Real.exp (-M) * Real.exp (-M) := by
  refine AntitoneOn.intervalIntegral_le_of_dyadic hM zero_le_one (Real.exp_pos _).le hJ hT
    (fun x _ y _ hxy => Real.exp_le_exp.mpr (neg_le_neg hxy)) ?_ ?_ ?_
  · simpa using one_le_pow₀ (M₀ := ℝ) (by norm_num : (1 : ℝ) ≤ 2)
  · intro j _ _
    simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ M / 2 ^ j))
  · intro t _
    rw [← Real.exp_add]; ring_nf; rfl

end CslibFrontierTests.DyadicThresholds
