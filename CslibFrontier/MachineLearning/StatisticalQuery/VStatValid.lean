/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith

/-!
# Shared Bernoulli `VSTAT` Tolerance

Provides the shared Bernoulli-variance `VSTAT` tolerance `vstatTol` imported by both
`CslibFrontier.MachineLearning.StatisticalQuery.VStat` and
`CslibFrontier.MachineLearning.StatisticalQuery.DistributionalLowerBound`.

## Main definitions

* `Cslib.MachineLearning.StatisticalQuery.vstatTol`: Bernoulli-variance `VSTAT(t)` tolerance
  $\max\{1/t, \sqrt{p(1 - p)/t}\}$.

## Main results

* `Cslib.MachineLearning.StatisticalQuery.vstatTol_anti`: antitonicity of `vstatTol` in `t`.
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

/-- The `VSTAT(t)` / `MVSTAT(t, L)` tolerance $\tau(p, t) = \max\{1 / t, \sqrt{p(1 - p) / t}\}$. -/
@[expose] noncomputable def vstatTol (p t : ℝ) : ℝ :=
  max (1 / t) (Real.sqrt (p * (1 - p) / t))

/-- Antitonicity of `vstatTol` in the sample-size parameter `t` for `p ∈ [0, 1]`. -/
theorem vstatTol_anti {p t₁ t₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    vstatTol p t₂ ≤ vstatTol p t₁ := by
  unfold vstatTol
  have h1 : 1 / t₂ ≤ 1 / t₁ := one_div_le_one_div_of_le ht₁ hle
  have h2 : Real.sqrt (p * (1 - p) / t₂) ≤ Real.sqrt (p * (1 - p) / t₁) := by
    apply Real.sqrt_le_sqrt
    have hnn : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
    rw [div_eq_mul_inv, div_eq_mul_inv, ← one_div, ← one_div]
    exact mul_le_mul_of_nonneg_left h1 hnn
  exact max_le_max h1 h2

end Cslib.MachineLearning.StatisticalQuery
