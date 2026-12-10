/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict-`module` tests for `RealWPluck.HarnikRazAsymptotics`

Verifies non-trivial positivity of the fan-in-2 asymptotic constants `1 / (4 √3)` and `1 / (8 √3)`
and extracts a concrete active-regime witness where the asymptotic base-2 lower bound is strictly
positive.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Monotone.RealWPluck.HarnikRazAsymptotics

open Cslib.Circuits.Monotone.RealWPluck

/-- The fan-in-2 base-2 asymptotic slope `1 / (4 √3)` strictly exceeds `1 / 10`, so the
`harnikRaz_asymptotic_kary_lb` exponent bound is strictly positive at `ε = 1 / 10`. -/
example : (1 : ℝ) / 10 < 1 / (4 * Real.sqrt 3) := by
  have hsq : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < 4 * Real.sqrt 3 := by
    have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rw [div_lt_div_iff₀ (by norm_num) hpos]
  linarith

/-- The exponentially-weak-advantage slope `1 / (8 √3)` strictly exceeds `1 / 20`. -/
example : (1 : ℝ) / 20 < 1 / (8 * Real.sqrt 3) := by
  have hsq : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < 8 * Real.sqrt 3 := by
    have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rw [div_lt_div_iff₀ (by norm_num) hpos]
  linarith

/-- In the active regime `N ≥ hrN 2 10`, `harnikRaz_asymptotic_kary_lb` and `eventually_hrEll_ge`
yield a concrete witness `N` with `100 ≤ hrEll 2 N` and strictly positive base-2 bound. -/
example : ∃ N : ℕ, hrN 2 10 ≤ N ∧ 100 ≤ hrEll 2 N ∧
    (0 : ℝ) < Real.logb 2 ((1 : ℝ) * (4 : ℝ) ^ hrEll 2 N) := by
  obtain ⟨N₁, hN₁⟩ := eventually_hrEll_ge (k := 2) le_rfl 100
  have hEv := harnikRaz_asymptotic_kary_lb.right 1 ((1 : ℝ) / 10) (by norm_num) (by norm_num)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N₂, hN₂⟩ := hEv
  let N := max (max 2 (hrN 2 10)) (max N₁ N₂)
  refine ⟨N, le_trans (le_max_right _ _) (le_max_left _ _),
    hN₁ N (le_trans (le_max_left _ _) (le_max_right _ _)), ?_⟩
  have hbound := (hN₂ N (le_trans (le_max_right _ _) (le_max_right _ _))).left
  have hslope : (0 : ℝ) < 1 / (4 * Real.sqrt 3) - 1 / 10 := by
    have hsq : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hpos : (0 : ℝ) < 4 * Real.sqrt 3 := by
      have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hlt : (1 : ℝ) / 10 < 1 / (4 * Real.sqrt 3) := by
      rw [div_lt_div_iff₀ (by norm_num) hpos]
      linarith
    linarith
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (N : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
  have hlog_pos : (0 : ℝ) < Real.logb 2 (N : ℝ) :=
    div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) (Real.log_pos (by norm_num))
  have hrhs_pos : (0 : ℝ) < (1 / (4 * Real.sqrt 3) - 1 / 10) *
      (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) :=
    mul_pos hslope (div_pos hsqrt_pos hlog_pos)
  linarith

end CslibFrontierTests.Computability.Circuit.Monotone.RealWPluck.HarnikRazAsymptotics
