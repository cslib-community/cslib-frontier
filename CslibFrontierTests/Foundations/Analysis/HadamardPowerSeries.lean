/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Foundations.Analysis.HadamardPowerSeries

/-!
# Ordinary-Import Tests for Hadamard Three Circles and Extremal Power Series

Exercises `hadamard_three_circles` on `f z = z` over the annulus `1 ≤ ‖z‖ ≤ 4` at `r = 2`,
alongside the matching `Ω(1 / (log M)^2)` / `O(1 / (log M)^2)` power-series bounds.
-/

open Cslib.Analysis

namespace CslibFrontierTests.Foundations.Analysis.HadamardPowerSeries

/-- Hadamard Three Circles on `f z = z` over `1 ≤ ‖z‖ ≤ 4` at `r = 2`. -/
example {z : ℂ} (hz : ‖z‖ = 2) :
    ‖z‖ ≤ (1 : ℝ) ^ ((Real.log 4 - Real.log 2) / (Real.log 4 - Real.log 1)) *
      (4 : ℝ) ^ ((Real.log 2 - Real.log 1) / (Real.log 4 - Real.log 1)) := by
  have h := hadamard_three_circles_rpow (f := fun w : ℂ ↦ w)
    (r₁ := 1) (r₂ := 4) (r := 2) (M₁ := 1) (M₂ := 4)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    differentiableOn_id continuousOn_id (by norm_num) (by norm_num)
    (fun w hw ↦ le_of_eq hw) (fun w hw ↦ le_of_eq hw) hz
  simpa using h

/-- Existence of the matching `Ω(1 / (log M)^2)` lower and `O(1 / (log M)^2)` upper bounds. -/
example :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (c : ℕ → ℂ) (M : ℝ),
      c 0 = 0 → c 1 = 1 → Summable (fun i ↦ ‖c i‖) → ∑' i, ‖c i‖ ≤ M → (3 / 2 : ℝ) ≤ M →
        c₀ / (Real.log M) ^ 2 ≤ ⨆ t ∈ Set.Icc (0 : ℝ) 1, ‖∑' i : ℕ, c i * (t : ℂ) ^ i‖) ∧
    (∃ (C M₀ : ℝ), 0 < C ∧ (3 / 2 : ℝ) ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∃ p : Polynomial ℝ,
        p.coeff 0 = 0 ∧ p.coeff 1 = 1 ∧
        (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) ≤ M ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval t| ≤ C / (Real.log M) ^ 2) :=
  ⟨power_series_sup_lower_bound, best_possible_power_series⟩

end CslibFrontierTests.Foundations.Analysis.HadamardPowerSeries
