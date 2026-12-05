/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

import CslibFrontier.Foundations.Analysis.ODE.Adler
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The first-order PLL (Adler's equation) at rational parameters

Instances of `CslibFrontier/Foundations/Analysis/ODE/Adler.lean` for the loop gain `K = 3/2` in
the three regimes of the frequency offset `Δω`:

* `Δω = 3/4` (`|Δω| < K`, lock): `Δω / K = 1/2`, so the stable equilibria are `π/6 + 2πk`, the
  unstable ones `5π/6 + 2πk`, and the rate is `√(K² - Δω²) = √(27/16) = 3√3/4`. The solution
  from `φ 0 = 0` locks to `π/6` exponentially at that rate; the equilibrium `5π/6` is not
  Lyapunov stable, and the solution started there converges but does not lock.
* `Δω = 3/2` (`|Δω| = K`): every solution converges to an equilibrium, yet none locks. The
  solution from `0` converges to `π/2`, which is not Lyapunov stable.
* `Δω = 2` (`|Δω| > K`): `|φ̇| ≥ 1/2`, `φ t ≥ φ 0 + t/2` and `φ → ∞`.

Each block also checks that its solution exists (`Adler.exists_solution`), so the statements are
not vacuous.

The last block checks that the shared notions `IsLyapunovStableAt` and `IsExponentiallyStableAt`
behind `Adler.Locks` reject an equilibrium near which solutions escape in finite time: for
`ẋ = x ^ 2` no solution on `[0, ∞)` starts at any `c > 0`, so `0` is neither Lyapunov nor
exponentially stable.
-/

namespace CslibFrontierTests.PLLAdler

open Real Filter Topology Adler

/-- `arcsin (1/2) = π/6`. -/
private theorem arcsin_half : arcsin ((3 / 4 : ℝ) / (3 / 2)) = π / 6 := by
  rw [show (3 / 4 : ℝ) / (3 / 2) = 1 / 2 by norm_num]
  exact arcsin_eq_of_sin_eq sin_pi_div_six ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- `√((3/2)² - (3/4)²) = 3√3/4`. -/
private theorem rate_eq : √((3 / 2 : ℝ) ^ 2 - (3 / 4) ^ 2) = 3 * √3 / 4 := by
  rw [show (3 / 2 : ℝ) ^ 2 - (3 / 4) ^ 2 = (3 / 4) ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

/-! ### Lock: `K = 3/2`, `Δω = 3/4` -/

/-- The equilibria are `π/6 + 2πk` and `5π/6 + 2πk`. -/
example (y : ℝ) : field (3 / 2) (3 / 4) y = 0 ↔
    ∃ k : ℤ, y = π / 6 + k * (2 * π) ∨ y = 5 * π / 6 + k * (2 * π) := by
  rw [field_eq_zero_iff (by norm_num) (by norm_num [abs_of_pos]), arcsin_half]
  refine exists_congr fun k => or_congr Iff.rfl ?_
  constructor <;> intro h <;> linarith

/-- The solution from `φ 0 = 0` exists, locks to `π/6`, and does so at the rate `3√3/4`. -/
example : ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ IsIntegralCurve φ (fun _ => field (3 / 2) (3 / 4)) ∧
    Locks (3 / 2) (3 / 4) φ ∧ Tendsto φ atTop (𝓝 (π / 6)) ∧
    ∃ C, ∀ t ≥ 0, |φ t - π / 6| ≤ C * exp (-(3 * √3 / 4 * t)) := by
  obtain ⟨φ, h0, hφ⟩ := exists_solution (3 / 2) (3 / 4) 0
  have hK : (0 : ℝ) < 3 / 2 := by norm_num
  have h : |(3 / 4 : ℝ)| < 3 / 2 := by norm_num [abs_of_pos]
  have hlim := tendsto_of_mem_Ioo hK h.le hφ 0 (by
    rw [h0, arcsin_half]; push_cast; constructor <;> linarith [pi_pos])
  have hexp :=
    (isExponentiallyStableAt hK h 0).exists_le_of_tendsto (hφ.isIntegralCurveOn _) hlim
  simp only [Int.cast_zero, zero_mul, add_zero, arcsin_half, rate_eq] at hlim hexp
  obtain ⟨C, hC⟩ := hexp
  refine ⟨φ, h0, hφ, ⟨π / 6, ?_, hlim⟩, hlim, C, fun t ht => ?_⟩
  · simpa [arcsin_half] using isLyapunovStableAt hK h 0
  · simpa only [Real.dist_eq] using hC t ht

/-- `5π/6` is not Lyapunov stable, and the solution resting there does not lock. -/
example : ¬ IsLyapunovStableAt (field (3 / 2) (3 / 4)) (5 * π / 6) ∧
    ∃ φ : ℝ → ℝ, φ 0 = 5 * π / 6 ∧ IsIntegralCurve φ (fun _ => field (3 / 2) (3 / 4)) ∧
      ¬ Locks (3 / 2) (3 / 4) φ := by
  have hK : (0 : ℝ) < 3 / 2 := by norm_num
  have h : |(3 / 4 : ℝ)| < 3 / 2 := by norm_num [abs_of_pos]
  have hu : π - arcsin ((3 / 4 : ℝ) / (3 / 2)) + ((0 : ℤ) : ℝ) * (2 * π) = 5 * π / 6 := by
    rw [arcsin_half]; push_cast; ring
  obtain ⟨φ, h0, hφ⟩ := exists_solution (3 / 2) (3 / 4) (5 * π / 6)
  refine ⟨?_, φ, h0, hφ, fun hl => (locks_iff hK h hφ).1 hl 0 (by rw [h0, hu])⟩
  rw [← hu]
  exact not_isLyapunovStableAt hK h.le 0

/-! ### The boundary: `K = Δω = 3/2` -/

/-- Every solution converges to an equilibrium but none locks; from `0` the limit is `π/2`. -/
example : (∀ φ : ℝ → ℝ, IsIntegralCurve φ (fun _ => field (3 / 2) (3 / 2)) →
      (∃ e, field (3 / 2) (3 / 2) e = 0 ∧ Tendsto φ atTop (𝓝 e)) ∧ ¬ Locks (3 / 2) (3 / 2) φ) ∧
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ IsIntegralCurve φ (fun _ => field (3 / 2) (3 / 2)) ∧
      Tendsto φ atTop (𝓝 (π / 2)) ∧ ¬ IsLyapunovStableAt (field (3 / 2) (3 / 2)) (π / 2) := by
  have hK : (0 : ℝ) < 3 / 2 := by norm_num
  have h : |(3 / 2 : ℝ)| = 3 / 2 := abs_of_pos hK
  have ha : arcsin ((3 / 2 : ℝ) / (3 / 2)) = π / 2 := by rw [div_self hK.ne', arcsin_one]
  refine ⟨fun φ hφ => ⟨tendsto_equilibrium hK h.le hφ, not_locks_of_abs_eq hK h hφ⟩, ?_⟩
  obtain ⟨φ, h0, hφ⟩ := exists_solution (3 / 2) (3 / 2) 0
  have hlim := tendsto_of_mem_Ioo hK h.le hφ 0 (by
    rw [h0, ha]; push_cast; constructor <;> linarith [pi_pos])
  simp only [ha, Int.cast_zero, zero_mul, add_zero] at hlim
  refine ⟨φ, h0, hφ, hlim, not_isLyapunovStableAt_of_abs_eq hK h ?_⟩
  exact (field_eq_zero_iff hK h.le _).2 ⟨0, Or.inl (by simp)⟩

/-! ### Cycle slipping: `K = 3/2`, `Δω = 2` -/

/-- A solution exists; for every solution `|φ̇| ≥ 1/2`, `φ t ≥ φ 0 + t/2` for `t ≥ 0`, and
`φ → ∞`; no solution locks. -/
example : (∃ φ : ℝ → ℝ, φ 0 = 0 ∧ IsIntegralCurve φ (fun _ => field (3 / 2) 2)) ∧
    ∀ φ : ℝ → ℝ, IsIntegralCurve φ (fun _ => field (3 / 2) 2) →
      (∀ t, 1 / 2 ≤ |deriv φ t|) ∧ (∀ t ≥ 0, φ 0 + t / 2 ≤ φ t) ∧ Tendsto φ atTop atTop ∧
        ¬ Locks (3 / 2) 2 φ := by
  have hK : (0 : ℝ) ≤ 3 / 2 := by norm_num
  refine ⟨exists_solution _ _ _, fun φ hφ => ⟨fun t => ?_, fun t ht => ?_,
    tendsto_atTop hK (by norm_num) hφ, not_locks_of_lt_abs hK (by norm_num [abs_of_pos]) hφ⟩⟩
  · have := abs_deriv_ge hK hφ t
    norm_num [abs_of_pos] at this
    linarith
  · have := add_mul_le hK hφ ht
    linarith

/-! ### Finite-time escape: `ẋ = x ^ 2` -/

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

end CslibFrontierTests.PLLAdler
