/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.RademacherBerryEsseen
import CslibFrontier.Foundations.Probability.Gaussian.CDF
import Mathlib.Tactic.NormNum

/-!
# Client tests for `RademacherBerryEsseen`

Concrete non-vacuity and boundary witnesses for `gaussianErf`, `rademacher_antiConcentration`,
`rademacher_berryEsseen`, and `rademacher_abs_sub_lt_le_gaussianErf`.
-/

set_option linter.privateModule false

open Finset ProbabilityTheory Cslib.BitString
open scoped BigOperators

namespace CslibFrontierTests.RademacherBerryEsseen

-- Error function boundary value `gaussianErf 0 = 0` via the CDF identity.
example : gaussianErf 0 = 0 := by
  rw [gaussianErf_eq_two_mul_cdf_sub_one, mul_zero, cdf_gaussianReal_zero_zero one_ne_zero]
  norm_num

-- Nonnegativity, monotonicity, and linear upper bound on `gaussianErf`.
example : 0 ≤ gaussianErf 1 ∧ gaussianErf 0 ≤ gaussianErf 1 ∧
    gaussianErf 1 ≤ 2 / √Real.pi * 1 :=
  ⟨gaussianErf_nonneg zero_le_one, gaussianErf_mono zero_le_one,
    gaussianErf_le_two_div_sqrt_pi_mul zero_le_one⟩

-- Increment bound on `gaussianErf` over `[1, 2]`.
example : gaussianErf 2 - gaussianErf 1 ≤ 2 / √Real.pi * (2 - 1) * Real.exp (-(1 ^ 2)) :=
  gaussianErf_sub_le zero_le_one (by norm_num)

-- Finite Jensen inequality for `gaussianErf` on a concrete two-point function.
example :
    (𝔼 i : Fin 2, gaussianErf (if i = 0 then (0 : ℝ) else 2)) ≤
      gaussianErf (𝔼 i : Fin 2, if i = 0 then (0 : ℝ) else 2) :=
  expect_gaussianErf_le _ fun i => by split_ifs <;> norm_num

-- Elementary anti-concentration at the degenerate single-point interval `[0, 0]` (`ℓ = 1`).
example :
    (𝔼 ε : Fin 1 → Bool,
      if (0 : ℝ) ≤ signVal (ε 0) ∧ signVal (ε 0) ≤ 0 then (1 : ℝ) else 0) ≤ 8 := by
  have h := rademacher_antiConcentration (c := fun _ : Fin 1 => (1 : ℝ))
    (fun _ => zero_le_one) (by norm_num) (a := 0) (b := 0) le_rfl
  norm_num at h
  exact h

-- Elementary anti-concentration on uniform weights `c : Fin 4 → ℝ := fun _ => 1 / 2`.
example :
    (𝔼 ε : Fin 4 → Bool,
      if (0 : ℝ) ≤ ∑ r : Fin 4, signVal (ε r) * (1 / 2 : ℝ) ∧
          ∑ r : Fin 4, signVal (ε r) * (1 / 2 : ℝ) ≤ 1 then (1 : ℝ) else 0) ≤ 5 := by
  have h := rademacher_antiConcentration (c := fun _ : Fin 4 => (1 / 2 : ℝ))
    (fun _ => by norm_num) (by norm_num) (a := 0) (b := 1) (by norm_num)
  norm_num at h
  exact h

-- 1D Berry–Esseen bound on uniform weights `c : Fin 4 → ℝ := fun _ => 1 / 2` at `z = 0`.
example :
    |(𝔼 ε : Fin 4 → Bool,
        if ∑ r : Fin 4, signVal (ε r) * (1 / 2 : ℝ) ≤ 0 then (1 : ℝ) else 0) -
      cdf (gaussianReal 0 1) 0| ≤ 15 := by
  have h := rademacher_berryEsseen (c := fun _ : Fin 4 => (1 / 2 : ℝ))
    (fun _ => by norm_num) (by norm_num) 0
  norm_num at h
  exact h

-- 1D Berry–Esseen bound on the negative reflection branch `z = -1`.
example :
    |(𝔼 ε : Fin 4 → Bool,
        if ∑ r : Fin 4, signVal (ε r) * (1 / 2 : ℝ) ≤ -1 then (1 : ℝ) else 0) -
      cdf (gaussianReal 0 1) (-1)| ≤ 15 := by
  have h := rademacher_berryEsseen (c := fun _ : Fin 4 => (1 / 2 : ℝ))
    (fun _ => by norm_num) (by norm_num) (-1)
  norm_num at h
  exact h

-- Centered-interval erf bound at the boundary `B = 0`.
example :
    (𝔼 ε : Fin 4 → Bool, if |∑ r : Fin 4, signVal (ε r) * (1 : ℝ) - 0| < 0 then (1 : ℝ) else 0) ≤
    gaussianErf (0 / √(2 * ∑ _r : Fin 4, (1 : ℝ) ^ 2)) +
      60 * (∑ _r : Fin 4, (1 : ℝ) ^ 3) / (∑ _r : Fin 4, (1 : ℝ) ^ 2) ^ (3 / 2 : ℝ) :=
  rademacher_abs_sub_lt_le_gaussianErf (D := fun _ : Fin 4 => (1 : ℝ))
    (fun _ => zero_le_one) (by norm_num) 0 le_rfl

-- Centered-interval Gaussian erf comparison on `D : Fin 4 → ℝ := fun _ => 1`, `θ = 0`, `B = 1`.
example :
    (𝔼 ε : Fin 4 → Bool, if |∑ r : Fin 4, signVal (ε r)| < 1 then (1 : ℝ) else 0) ≤
    gaussianErf (√8)⁻¹ + 30 := by
  have h := rademacher_abs_sub_lt_le_gaussianErf (D := fun _ : Fin 4 => (1 : ℝ))
    (fun _ => zero_le_one) (by norm_num) 0 (B := 1) zero_le_one
  norm_num at h
  exact h

-- Off-center interval Gaussian erf comparison (`θ = 1`, `B = 1`).
example :
    (𝔼 ε : Fin 4 → Bool, if |∑ r : Fin 4, signVal (ε r) - 1| < 1 then (1 : ℝ) else 0) ≤
    gaussianErf (√8)⁻¹ + 30 := by
  have h := rademacher_abs_sub_lt_le_gaussianErf (D := fun _ : Fin 4 => (1 : ℝ))
    (fun _ => zero_le_one) (by norm_num) 1 (B := 1) zero_le_one
  norm_num at h
  exact h

end CslibFrontierTests.RademacherBerryEsseen
