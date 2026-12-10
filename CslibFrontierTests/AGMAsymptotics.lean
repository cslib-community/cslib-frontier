/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module

import CslibFrontier.Foundations.Analysis.SpecialFunctions.AGMAsymptotics
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tests for Gauss's AGM integral and the asymptotics of `agm 1 y`

Checks for `CslibFrontier/Foundations/Analysis/SpecialFunctions/AGMIntegral.lean` and
`AGMAsymptotics.lean`. Gauss's theorem with one AGM step brackets `agmIntegral 2 1 = π / agm 2 1`
in `(2, 9 / 4)` (its value is about `2.157`). The lower bound `Real.log_one_div_sub_log_two_le`
is checked at the `y ≥ 1` boundary (`y = 1` and `y = 2`). The limit `agm 1 y * log (4 / y) → π / 2`
puts the product in `(3 / 2, 8 / 5)` for all small `y > 0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AGMAsymptotics

open Filter Topology NNReal Real

/-- Gauss's integral at `(2, 1)` lies in `(2, 9 / 4)`: `sqrt 2 ≤ agm 2 1 ≤ 3 / 2` after one AGM
step, and `3 < π < 3.15`. -/
example : 2 < agmIntegral 2 1 ∧ agmIntegral 2 1 < 9 / 4 := by
  have h := agmIntegral_eq_pi_div_agm (a := 2) (b := 1) two_pos one_pos
  have hhi := agm_le_agmSequences_snd (x := 2) (y := 1) 0
  have hlo := agmSequences_fst_le_agm (x := 2) (y := 1) 0
  simp only [agmSequences_zero, mul_one] at hhi hlo
  have hs : (7 / 5 : ℝ≥0) ≤ NNReal.sqrt 2 :=
    NNReal.le_sqrt_iff_sq_le.mpr (by rw [← coe_le_coe]; norm_num)
  have hlo' : (7 / 5 : ℝ) ≤ agm 2 1 := by exact_mod_cast hs.trans hlo
  have hhi' : (agm 2 1 : ℝ) ≤ 3 / 2 := by
    have : ((2 + 1) / 2 : ℝ≥0) = 3 / 2 := by norm_num
    rw [this] at hhi
    exact_mod_cast hhi
  push_cast at h
  rw [h]
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith [pi_gt_three]
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith [pi_lt_d2]

/-- For all small `y > 0`, `3 / 2 < agm 1 y * log (4 / y) < 8 / 5`. -/
example : ∀ᶠ y : ℝ≥0 in 𝓝[>] 0,
    3 / 2 < (agm 1 y : ℝ) * Real.log (4 / y) ∧ (agm 1 y : ℝ) * Real.log (4 / y) < 8 / 5 :=
  tendsto_agm_one_mul_log.eventually (Ioo_mem_nhds (by linarith [pi_gt_three])
    (by linarith [pi_lt_d2]))

/-- Boundary check for `Real.log_one_div_sub_log_two_le` at `y = 1`. -/
example : Real.log (1 / ((1 : ℝ≥0) : ℝ)) - Real.log 2 ≤ π / (2 * agm 1 1) :=
  Real.log_one_div_sub_log_two_le one_pos

/-- Boundary check for `Real.log_one_div_sub_log_two_le` at `y = 2 > 1`. -/
example : Real.log (1 / ((2 : ℝ≥0) : ℝ)) - Real.log 2 ≤ π / (2 * agm 1 2) :=
  Real.log_one_div_sub_log_two_le two_pos

end CslibFrontierTests.AGMAsymptotics
