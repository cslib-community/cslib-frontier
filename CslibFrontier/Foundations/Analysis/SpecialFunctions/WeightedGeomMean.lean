/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, real powers)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Algebra of weighted geometric means

For weights `w` and a nonnegative vector `t`, the weighted geometric mean is
`∏ i ∈ s, t i ^ w i`. This file records how it interacts with division and with a common scalar
factor.

## Main results

* `Real.prod_div_rpow`: `∏ i ∈ s, (a i / c i) ^ w i = (∏ i ∈ s, a i ^ w i) / ∏ i ∈ s, c i ^ w i`.
* `Real.prod_mul_rpow_of_sum_eq_one_of_pos`, `Real.prod_mul_rpow_of_sum_eq_one`: when the weights
  sum to `1`, `∏ i ∈ s, (k * t i) ^ w i = k * ∏ i ∈ s, t i ^ w i` (for `k > 0` with arbitrary
  weights, and for `k ≥ 0` with nonnegative weights).
-/

public section

namespace Real

open Finset

variable {ι : Type*} {s : Finset ι}

/-- A weighted geometric mean of quotients is the quotient of the weighted geometric means. -/
theorem prod_div_rpow {w a c : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hc : ∀ i ∈ s, 0 ≤ c i) :
    ∏ i ∈ s, (a i / c i) ^ w i = (∏ i ∈ s, a i ^ w i) / ∏ i ∈ s, c i ^ w i := by
  rw [← prod_div_distrib]
  exact prod_congr rfl fun i hi => div_rpow (ha i hi) (hc i hi) _

/-- With weights summing to `1`, a weighted geometric mean is homogeneous of degree `1`: a common
factor `k > 0` comes out of `∏ i ∈ s, (k * t i) ^ w i`. -/
theorem prod_mul_rpow_of_sum_eq_one_of_pos {w t : ι → ℝ} (hsum : ∑ i ∈ s, w i = 1) {k : ℝ}
    (hk : 0 < k) (ht : ∀ i ∈ s, 0 ≤ t i) :
    ∏ i ∈ s, (k * t i) ^ w i = k * ∏ i ∈ s, t i ^ w i := by
  rw [prod_congr rfl fun i hi => mul_rpow hk.le (ht i hi), prod_mul_distrib,
    ← rpow_sum_of_pos hk, hsum, rpow_one]

/-- With nonnegative weights summing to `1`, a common factor `k ≥ 0` comes out of
`∏ i ∈ s, (k * t i) ^ w i`. -/
theorem prod_mul_rpow_of_sum_eq_one {w t : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) {k : ℝ} (hk : 0 ≤ k) (ht : ∀ i ∈ s, 0 ≤ t i) :
    ∏ i ∈ s, (k * t i) ^ w i = k * ∏ i ∈ s, t i ^ w i := by
  rw [prod_congr rfl fun i hi => mul_rpow hk (ht i hi), prod_mul_distrib,
    ← rpow_sum_of_nonneg hk hw, hsum, rpow_one]

end Real
