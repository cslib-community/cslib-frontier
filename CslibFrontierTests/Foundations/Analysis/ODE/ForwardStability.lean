/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

import CslibFrontier.Foundations.Analysis.ODE.Autonomous
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Forward stability and finite-time escape

The stability notions `IsLyapunovStableAt` and `IsExponentiallyStableAt` of
`CslibFrontier/Foundations/Analysis/ODE/Autonomous.lean` require a solution on `[0, ∞)` from every
point near the equilibrium. This module checks that this existence clause does its job on the
standard example of finite-time escape: for `ẋ = x ^ 2` no solution on `[0, ∞)` starts at any
`c > 0` (the solution `c / (1 - c t)` blows up at `t = 1 / c`), so the equilibrium `0` is neither
Lyapunov nor exponentially stable. A definition that quantified only over global solutions would
hold vacuously here, since the only global solution near `0` is `x ≡ 0`.

For `ẋ = -x`, the forward solution from `a` is `a * exp (-t)`. Uniqueness yields the
exponential estimate at rate `1` for every forward solution, including nonzero initial values.
-/

namespace CslibFrontierTests.ODEForwardStability

/-- No solution of `ẋ = x ^ 2` on `[0, ∞)` starts at `c > 0`: it would be nondecreasing, hence
positive, and `1 / x t + t` would be constant, so `1 / x (1 / c) = 0`. (The solution
`c / (1 - c t)` blows up at `t = 1 / c`.) -/
theorem not_exists_sq_solution {c : ℝ} (hc : 0 < c) :
    ¬ ∃ x : ℝ → ℝ, x 0 = c ∧ IsIntegralCurveOn x (fun _ y => y ^ 2) (Set.Ici 0) := by
  rintro ⟨x, hx0, hx⟩
  have hmono : MonotoneOn x (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hx.continuousOn
      (fun t ht => by
        rw [interior_Ici] at ht ⊢
        exact (hx t (Set.Ioi_subset_Ici_self ht)).mono Set.Ioi_subset_Ici_self)
      (fun t _ => sq_nonneg (x t))
  have hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < x t := fun t ht => by
    have := hmono (Set.mem_Ici.2 le_rfl) ht ht
    rw [hx0] at this
    linarith
  have hg : ∀ t ∈ Set.Ico 0 (1 / c),
      HasDerivWithinAt (fun s => (x s)⁻¹ + s) 0 (Set.Ici t) t := fun t ht => by
    have hne := (hpos t ht.1).ne'
    have h1 := ((hx t ht.1).mono (Set.Ici_subset_Ici.2 ht.1)).inv hne
    refine (h1.add (hasDerivWithinAt_id t _)).congr_deriv ?_
    change -(x t ^ 2) / x t ^ 2 + 1 = 0
    rw [neg_div, div_self (pow_ne_zero 2 hne)]
    ring
  have hcont : ContinuousOn (fun s => (x s)⁻¹ + s) (Set.Icc 0 (1 / c)) :=
    ((hx.continuousOn.mono Set.Icc_subset_Ici_self).inv₀ fun t ht => (hpos t ht.1).ne').add
      continuousOn_id
  have hconst := constant_of_has_deriv_right_zero hcont hg (1 / c) ⟨by positivity, le_rfl⟩
  simp only [hx0, add_zero, one_div] at hconst
  have h1 := inv_pos.2 (hpos c⁻¹ (by simp only [Set.mem_Ici]; positivity))
  linarith

/-- `0` is not a Lyapunov-stable equilibrium of `ẋ = x ^ 2`: the existence clause fails. -/
theorem not_isLyapunovStableAt_sq : ¬ IsLyapunovStableAt (fun x : ℝ => x ^ 2) 0 := by
  intro h
  obtain ⟨δ, hδ, hex, -⟩ := h 1 one_pos
  refine not_exists_sq_solution (half_pos hδ) (hex (δ / 2) ?_)
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

/-- Hence `0` is not exponentially stable at any rate. -/
theorem not_isExponentiallyStableAt_sq (α : ℝ) :
    ¬ IsExponentiallyStableAt (fun x : ℝ => x ^ 2) 0 α :=
  fun h => not_isLyapunovStableAt_sq h.isLyapunovStableAt

private noncomputable def decay (a t : ℝ) : ℝ := a * Real.exp (-t)

private theorem decay_zero (a : ℝ) : decay a 0 = a := by simp [decay]

private theorem decay_solution (a : ℝ) :
    IsIntegralCurve (decay a) (fun _ (x : ℝ) => -x) := by
  intro t
  have h := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).const_mul a
  change HasDerivAt (fun y : ℝ => a * Real.exp (-y)) (-(a * Real.exp (-t))) t
  simpa using h

/-- Every forward solution of `ẋ = -x` obeys the rate `1` estimate. -/
theorem isExponentiallyStableAt_neg : IsExponentiallyStableAt (fun x : ℝ => -x) 0 1 := by
  refine ⟨one_pos, 1, one_pos, 1, ?_, ?_⟩
  · intro a _
    exact ⟨decay a, decay_zero a, (decay_solution a).isIntegralCurveOn _⟩
  · intro x hx _ t ht
    have hneg : LipschitzWith 1 (fun y : ℝ => -y) := isometry_neg.lipschitzWith
    rw [hx.eqOn_Ici hneg ((decay_solution (x 0)).isIntegralCurveOn _) (decay_zero _).symm ht]
    simp only [decay, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    rw [mul_comm]

example : IsLyapunovStableAt (fun x : ℝ => -x) 0 :=
  isExponentiallyStableAt_neg.isLyapunovStableAt

example : ∃ x : ℝ → ℝ, x 0 = 1 / 2 ∧ IsIntegralCurveOn x (fun _ (y : ℝ) => -y) (Set.Ici 0) :=
  ⟨decay (1 / 2), decay_zero _, (decay_solution _).isIntegralCurveOn _⟩

end CslibFrontierTests.ODEForwardStability
