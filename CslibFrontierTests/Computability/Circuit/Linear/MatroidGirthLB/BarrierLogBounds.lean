/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.BarrierLogBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for Elementary Log/Exp Bounds and Geometric Scale Schedule

Concrete witness checks for
`CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.BarrierLogBounds` under a strict `module`
import.
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.BarrierLogBounds

open Cslib.Circuits.Linear.MatroidGirthLB

/-- Concrete instances of the numeric log/exp bounds and `r_bounds_of_X_ge_5888`. -/
example :
    Real.exp 3 < 20.1 ∧
      (23 : ℝ) ≤ Real.log ((10 ^ 10 : ℕ) : ℝ) ∧
      Real.log 9 ≤ (9 : ℝ) / 3 ∧
      Real.log 729 ≤ (729 : ℝ) ^ (1 / 3 : ℝ) ∧
      25 < Real.sqrt (5888 / Real.log 5888) ∧
      Real.log 25 ≤ (2 / 5 : ℝ) * 25 := by
  have hr := r_bounds_of_X_ge_5888 (X := 5888) le_rfl
  exact ⟨exp_three_lt, log_ge_23_of_ge_10pow10 le_rfl, log_le_third_of_ge_nine le_rfl,
    log_le_cbrt le_rfl, hr.1, log_le_two_fifths_of_ge_25 le_rfl⟩

/-- Concrete geometric scale schedule checks for `r = 25`, `d_top = 100`. -/
example :
    let hr : (1 : ℝ) < 25 := by norm_num
    1 ≤ geomLen hr 100 ∧
      geomScale 25 100 0 = 1 ∧
      geomScale 25 100 (geomLen hr 100) = 100 ∧
      (∑ t : Fin (geomLen hr 100), (geomScale 25 100 (t.val + 1) : ℝ)) ≤ 3 * (100 : ℝ) ∧
      (∃ t : Fin (geomLen hr 100),
        geomScale 25 100 t.val ≤ 10 ∧ 10 ≤ geomScale 25 100 (t.val + 1)) := by
  intro hr
  have hL := geomLen_pos hr (d_top := 100) (by omega)
  have h0 := geomScale_zero (r := 25) (d_top := 100) (by omega)
  have hlast := geomScale_last hr 100
  have hsum := geomScale_sum_le (r := 25) le_rfl (d_top := 100) (by omega)
  have hbuck := exists_scale_bucket (L := geomLen hr 100) (w := 10) (s := geomScale 25 100)
    hL (by rw [h0]; omega) (by rw [hlast]; omega)
  exact ⟨hL, h0, hlast, hsum, hbuck⟩

/-- Concrete checks for the low-weight binomial tail bound and depth-3 helpers. -/
example :
    (∑ s ∈ Finset.range (256 / 256 + 1), (Nat.choose 256 s : ℝ)) ≤
        Real.exp (0.026 * (256 : ℝ)) ∧
      (5 : ℝ) ≤ (2 : ℝ) ^ 5 ∧
      Real.exp (10 / 3 : ℝ) < 28.1 ∧
      (10 : ℝ) < Real.exp (10 / 3 : ℝ) ∧
      Real.log (Real.exp 1 * 10000) ≤ (2 / 3 : ℝ) * (10000 : ℝ) ^ (1 / 3 : ℝ) ∧
      (1 / 5 : ℝ) ≤ Real.log (5 / 4 : ℝ) ∧
      Nat.choose 10 2 ≤ Nat.choose 10 4 :=
  ⟨sum_choose_le_256e_pow, d3_nat_le_two_pow 5, d3_exp_ten_thirds_lt, d3_exp_ten_thirds_gt_ten,
    d3_log_eR_le le_rfl, d3_log_five_fourths_ge, d3_choose_mono_half (by omega) (by omega)⟩

end CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.BarrierLogBounds
