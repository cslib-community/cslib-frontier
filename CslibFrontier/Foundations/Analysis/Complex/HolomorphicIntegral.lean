/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CslibFrontier.Foundations.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz

/-!
# Holomorphic parametric integrals and real-restriction derivative bounds

Tools from multivariable complex analysis and real Taylor expansion used in Gaussian convolution
smoothness and derivative estimates (adapted from `QL.Analysis.Calculus.Holomorphic` and
`QL.P04.Prelim.Average` of the fourth paper in `anthropics/formal-math`, *Public-key encryption
from GapSVP, classically*, commit `6bb031d7`, Section 2.4):

* Cauchy's estimate for the Fréchet derivative of a bounded holomorphic map on a ball
  (`Complex.norm_fderiv_le_of_ball`);
* holomorphicity under the Bochner integral sign (`Complex.differentiableOn_integral`);
* smoothness of holomorphic maps of several complex variables
  (`Complex.contDiffOn_of_differentiableOn`);
* Cauchy bounds for iterated derivatives of real restrictions of holomorphic functions
  (`Complex.iteratedDeriv_re`, `Complex.abs_iteratedDeriv_re_le`);
* second-derivative identification from even-part expansions
  (`Real.iteratedDeriv_two_eq_of_even_isLittleO`) and the fourth-order even-part Lagrange bound
  (`Real.abs_even_sub_le`), built on `abs_sub_sum_iteratedDeriv_le`.

## Main results

* `Complex.norm_fderiv_le_of_ball`: Cauchy estimate `‖fderiv ℂ G x‖ ≤ 2 / ρ * M` on a ball.
* `Complex.differentiableOn_integral`: differentiation under the integral sign for holomorphic
  integrands with an integrable dominating bound.
* `Complex.contDiffOn_of_differentiableOn`: holomorphic maps on open subsets of finite-dimensional
  complex spaces are `ContDiffOn ℂ n` for every `n : ℕ`.
* `Complex.iteratedDeriv_re`, `Complex.abs_iteratedDeriv_re_le`: derivatives and Cauchy bounds for
  `t ↦ (U t).re` along the real axis.
* `Real.iteratedDeriv_two_eq_of_even_isLittleO`: read off `iteratedDeriv 2 g 0` from an even-part
  `o(t ^ 2)` expansion.
* `Real.abs_even_sub_le`: fourth-order Taylor remainder bound for the even part at `±1`.
-/

public section

open MeasureTheory Metric Set Filter Topology Asymptotics

namespace Complex

section Multivariable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : E → ℂ} {s : Set E}

private theorem hasDerivAt_along_line {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {f : V → W} {x v y : V} {t : ℂ}
    (h : DifferentiableAt ℂ f y) (ht : y = x + t • v := by simp) :
    HasDerivAt (fun ξ : ℂ => f (x + ξ • v)) (fderiv ℂ f y v) t := by
  have hline : HasDerivAt (fun ξ : ℂ => x + ξ • v) v t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq t hline ht

/-- Cauchy's estimate for the first Fréchet derivative of a bounded holomorphic map on a ball:
`G` maps `ball x ρ` into `closedBall (G x) (2 * M)`, so `‖fderiv ℂ G x‖ ≤ 2 / ρ * M`. -/
theorem norm_fderiv_le_of_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : E → F} {x : E} {ρ M : ℝ} (hρ : 0 < ρ) (hG : DifferentiableOn ℂ G (ball x ρ))
    (hM : ∀ y ∈ ball x ρ, ‖G y‖ ≤ M) :
    ‖fderiv ℂ G x‖ ≤ 2 / ρ * M := by
  refine (Complex.norm_fderiv_le_div_of_mapsTo_ball (R₂ := M + M) hG (fun y hy => ?_)
    hρ).trans_eq (by ring)
  exact mem_closedBall_iff_norm.2 (norm_sub_le_of_le (hM y hy) (hM x (mem_ball_self hρ)))

private theorem aestronglyMeasurable_fderiv [FiniteDimensional ℂ E] {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {F : E → α → ℂ} (hs : IsOpen s)
    (hm : ∀ z ∈ s, AEStronglyMeasurable (F z) μ)
    (hd : ∀ᵐ ω ∂μ, DifferentiableOn ℂ (F · ω) s) {x : E} (hx : x ∈ s) :
    AEStronglyMeasurable (fun ω => fderiv ℂ (F · ω) x) μ := by
  have directional (v : E) : AEStronglyMeasurable (fun ω => fderiv ℂ (F · ω) x v) μ := by
    classical
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℂ))
      (f := fun t ω => if x + t • v ∈ s then t⁻¹ • (F (x + t • v) ω - F x ω) else 0)
      (fun t => ?_) ?_
    · split_ifs with h
      exacts [((hm _ h).sub (hm x hx)).const_smul t⁻¹, aestronglyMeasurable_const]
    · filter_upwards [hd] with ω hω
      have along := hasDerivAt_along_line (x := x) (v := v) (t := 0)
        (hω.differentiableAt (hs.mem_nhds hx))
      have inside : ∀ᶠ t : ℂ in 𝓝 0, x + t • v ∈ s :=
        ContinuousAt.eventually_mem (f := fun t : ℂ => x + t • v) (by fun_prop)
          (by simpa only [zero_smul, add_zero] using hs.mem_nhds hx)
      refine along.tendsto_slope_zero.congr' ?_
      filter_upwards [nhdsWithin_le_nhds inside] with t ht
      simp [show x + t • v ∈ s from ht]
  let e := Module.finBasis ℂ E
  have expansion (ω) : fderiv ℂ (F · ω) x =
      ∑ i, fderiv ℂ (F · ω) x (e i) • LinearMap.toContinuousLinearMap (e.coord i) :=
    ContinuousLinearMap.coe_injective (e.ext fun j => by simp [Finsupp.single_apply])
  rw [funext expansion]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (directional _).smul_const _

/-- An integral of holomorphic functions with an integrable dominating bound is holomorphic. -/
theorem differentiableOn_integral [FiniteDimensional ℂ E] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : E → α → ℂ} (hs : IsOpen s)
    (hm : ∀ z ∈ s, AEStronglyMeasurable (F z) μ)
    (hd : ∀ᵐ ω ∂μ, DifferentiableOn ℂ (F · ω) s) {b : α → ℝ} (hb : Integrable b μ)
    (hF : ∀ᵐ ω ∂μ, ∀ z ∈ s, ‖F z ω‖ ≤ b ω) :
    DifferentiableOn ℂ (fun z => ∫ ω, F z ω ∂μ) s := by
  intro x hx
  obtain ⟨r, hr, ball_subset⟩ := Metric.isOpen_iff.1 hs x hx
  have small_ball (z) (hz : z ∈ ball x (r / 2)) : ball z (r / 4) ⊆ s :=
    (ball_subset_ball' (by linarith [mem_ball.1 hz])).trans ball_subset
  have fderiv_le : ∀ᵐ ω ∂μ, ∀ z ∈ ball x (r / 2), ‖fderiv ℂ (F · ω) z‖ ≤ 2 / (r / 4) * b ω := by
    filter_upwards [hd, hF] with ω holomorphic bounded z hz
    exact norm_fderiv_le_of_ball (by positivity) (holomorphic.mono (small_ball z hz))
      fun y hy => bounded y (small_ball z hz hy)
  have hasFDeriv :
      ∀ᵐ ω ∂μ, ∀ z ∈ ball x (r / 2), HasFDerivAt (F · ω) (fderiv ℂ (F · ω) z) z := by
    filter_upwards [hd] with ω holomorphic z hz
    exact (holomorphic.differentiableAt
      (hs.mem_nhds (small_ball z hz (mem_ball_self (by positivity))))).hasFDerivAt
  have integral := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x (half_pos hr))
    (by filter_upwards [hs.mem_nhds hx] using hm)
    (hb.mono' (hm x hx) (hF.mono fun ω h => h x hx))
    (aestronglyMeasurable_fderiv hs hm hd hx) fderiv_le (hb.const_mul _) hasFDeriv
  exact integral.differentiableAt.differentiableWithinAt

private theorem differentiableOn_fderiv_apply [FiniteDimensional ℂ E] (hs : IsOpen s)
    (hU : DifferentiableOn ℂ U s) (v : E) :
    DifferentiableOn ℂ (fun x => fderiv ℂ U x v) s := by
  intro x hx
  have cont := (hU.differentiableAt (hs.mem_nhds hx)).continuousAt
  obtain ⟨R, hR, near⟩ : ∃ R > 0, ∀ y ∈ ball x R, ‖U y‖ < ‖U x‖ + 1 ∧ y ∈ s :=
    Metric.eventually_nhds_iff_ball.1
      ((cont.norm.eventually (gt_mem_nhds (lt_add_one _))).and (hs.mem_nhds hx))
  obtain ⟨r, hr, small⟩ : ∃ r > 0, r * ‖v‖ ≤ R / 2 :=
    ⟨R / 2 / (‖v‖ + 1), by positivity, by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]⟩
  have disc (z) (hz : z ∈ ball x (R / 2)) (ξ) (hξ : ξ ∈ closedBall (0 : ℂ) r) :
      z + ξ • v ∈ ball x R := by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    calc ‖z + ξ • v - x‖ = ‖z - x + ξ • v‖ := by rw [add_sub_right_comm]
      _ ≤ ‖z - x‖ + ‖ξ‖ * ‖v‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ ≤ ‖z - x‖ + r * ‖v‖ := by
        gcongr
        exact mem_closedBall_zero_iff.1 hξ
      _ < R := by linarith
  have circle (z) (hz : z ∈ ball x (R / 2)) (θ : ℝ) :=
    near _ (disc z hz _ (circleMap_mem_closedBall 0 hr.le θ))
  let kernel (z : E) (θ : ℝ) :=
    deriv (circleMap 0 r) θ • (1 / (circleMap 0 r θ - 0) ^ 2) • U (z + circleMap 0 r θ • v)
  have cont_kernel (z) (hz : z ∈ ball x (R / 2)) : Continuous (kernel z) := by
    have values : Continuous fun θ : ℝ => U (z + circleMap 0 r θ • v) :=
      hU.continuousOn.comp_continuous (by fun_prop) fun θ => (circle z hz θ).2
    have ne (θ : ℝ) : (circleMap 0 r θ - 0) ^ 2 ≠ 0 := by simp [hr.ne']
    simp only [kernel, deriv_circleMap]
    exact Continuous.fun_smul (by fun_prop)
      ((continuous_const.div₀ (by fun_prop) ne).fun_smul values)
  have holomorphic_kernel (θ) : DifferentiableOn ℂ (kernel · θ) (ball x (R / 2)) :=
    ((hU.comp (f := fun z => z + circleMap 0 r θ • v) (by fun_prop) fun z hz =>
      (circle z hz θ).2).fun_const_smul _).fun_const_smul _
  have kernel_le (θ) (z) (hz : z ∈ ball x (R / 2)) :
      ‖kernel z θ‖ ≤ r * (1 / r ^ 2 * (‖U x‖ + 1)) := by
    simp only [kernel, norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I,
      mul_one, sub_zero, norm_div, norm_one, norm_pow, abs_of_pos hr]
    gcongr
    exact (circle z hz θ).1.le
  have cauchy (z) (hz : z ∈ ball x (R / 2)) :
      fderiv ℂ U z v = (2 * Real.pi * Complex.I)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), kernel z θ := by
    have mem : z ∈ s := (near z (ball_subset_ball (half_le_self hR.le) hz)).2
    have formula := DifferentiableOn.deriv_eq_smul_circleIntegral
      (f := fun ξ : ℂ => U (z + ξ • v)) (c := 0) hr
      (hU.comp (by fun_prop) fun ξ hξ => (near _ (disc z hz ξ hξ)).2)
    rw [(hasDerivAt_along_line (hU.differentiableAt (hs.mem_nhds mem))).deriv, circleIntegral,
      intervalIntegral.integral_of_le (by positivity)] at formula
    rw [formula, smul_eq_mul, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]
  have integral := differentiableOn_integral (μ := volume.restrict (Ioc 0 (2 * Real.pi)))
    isOpen_ball (fun z hz => (cont_kernel z hz).aestronglyMeasurable)
    (.of_forall holomorphic_kernel) (integrable_const _) (.of_forall kernel_le)
  exact (((integral.const_mul _).congr cauchy).differentiableAt
    (ball_mem_nhds x (half_pos hR))).differentiableWithinAt

/-- Every holomorphic function on an open subset of a finite-dimensional complex normed space is
`ContDiffOn ℂ n` for every `n : ℕ`. -/
theorem contDiffOn_of_differentiableOn [FiniteDimensional ℂ E] (hs : IsOpen s) (n : ℕ)
    (hU : DifferentiableOn ℂ U s) : ContDiffOn ℂ n U s := by
  induction n generalizing U with
  | zero => exact contDiffOn_zero.2 hU.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs, contDiffOn_clm_apply]
    exact ⟨hU, by simp, fun v => ih (differentiableOn_fderiv_apply hs hU v)⟩

end Multivariable

/-- The iterated derivatives of the real part of a holomorphic function restricted to `ℝ` equal the
real parts of its complex iterated derivatives. -/
theorem iteratedDeriv_re {U : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hU : DifferentiableOn ℂ U s)
    (j : ℕ) {x : ℝ} (hx : (x : ℂ) ∈ s) :
    iteratedDeriv j (fun t : ℝ => (U t).re) x = (iteratedDeriv j U x).re := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have near : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ s :=
      Complex.continuous_ofReal.continuousAt.eventually_mem (hs.mem_nhds hx)
    have differentiable : DifferentiableAt ℂ (iteratedDeriv j U) x := by
      rw [iteratedDeriv_eq_iterate]
      exact (((hU.analyticOnNhd hs).iterated_deriv j) _ hx).differentiableAt
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      Filter.EventuallyEq.deriv_eq (near.mono fun t ht => ih ht)]
    exact differentiable.hasDerivAt.real_of_complex.deriv

/-- Cauchy's estimate for the real part of a holomorphic function restricted to `ℝ`. -/
theorem abs_iteratedDeriv_re_le {U : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hU : DifferentiableOn ℂ U s) {x r C : ℝ} (hr : 0 < r) (hx : closedBall (x : ℂ) r ⊆ s)
    (hC : ∀ z ∈ closedBall (x : ℂ) r, ‖U z‖ ≤ C) (j : ℕ) :
    |iteratedDeriv j (fun t : ℝ => (U t).re) x| ≤ j.factorial * C / r ^ j := by
  rw [iteratedDeriv_re hs hU j (hx (mem_closedBall_self hr.le))]
  exact (Complex.abs_re_le_norm _).trans
    (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
      (hU.diffContOnCl_ball hx) fun z hz => hC z (sphere_subset_closedBall hz))

end Complex

namespace Real

/-- The second derivative at `0` is read off from an `o(t ^ 2)` expansion of the even part. -/
theorem iteratedDeriv_two_eq_of_even_isLittleO {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {c : ℝ}
    (h : (fun t => (g t + g (-t)) / 2 - g 0 - c * t ^ 2) =o[𝓝 0] fun t => t ^ 2) :
    iteratedDeriv 2 g 0 = 2 * c := by
  have taylor := taylor_isLittleO_univ (x₀ := 0) (n := 2) hg
  have reflected := taylor.comp_tendsto
    (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by simpa using continuous_neg.tendsto (0 : ℝ))
  have difference :
      (fun t : ℝ => (iteratedDeriv 2 g 0 / 2 - c) * t ^ 2) =o[𝓝 0] fun t => t ^ 2 := by
    refine (h.sub (((taylor.congr_right fun t => by simp).add
      (reflected.congr_right fun t => by simp)).const_mul_left (1 / 2))).congr_left fun t => ?_
    simp only [Function.comp_apply, taylor_within_apply, iteratedDerivWithin_univ,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, inv_one,
      sub_zero, pow_zero, mul_one, iteratedDeriv_zero, pow_one, smul_eq_mul, zero_add]
    ring
  by_contra hne
  have square := (isLittleO_const_mul_left_iff (c := iteratedDeriv 2 g 0 / 2 - c)
    (fun e => hne (by linarith))).1 difference
  refine isLittleO_irrefl' (f' := fun t : ℝ => t ^ 2) (l := 𝓝[≠] 0) (Eventually.frequently ?_)
    (square.mono nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa using ht

/-- Fourth-order Taylor remainder bound for the even part of a `C⁴` function at `±1`. -/
theorem abs_even_sub_le {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) {C : ℝ}
    (hC : ∀ t, |iteratedDeriv 4 g t| ≤ 24 * C) :
    |(g 1 + g (-1)) / 2 - g 0 - 1 / 2 * iteratedDeriv 2 g 0| ≤ C := by
  have hright := abs_le.1 (abs_sub_sum_iteratedDeriv_le (n := 3) hg hC 0 1)
  have hleft := abs_le.1 (abs_sub_sum_iteratedDeriv_le (n := 3) hg hC 0 (-1))
  simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, pow_one, one_pow, abs_one, abs_neg, mul_one, div_one, iteratedDeriv_zero]
    at hright hleft
  rw [abs_le]
  constructor <;> linarith [hright.1, hright.2, hleft.1, hleft.2]

end Real
