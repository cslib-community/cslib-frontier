/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.ExtremalLength.Capacity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.SmoothSwitch
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.Algebra.Polynomial

/-!
# Base bounds for the capacity of a two-slit ring

The two-slit ring `T(κ)` is the condenser with plates `[0, κ ^ 2]` and `[1, ∞]` on the real axis.
Its capacity is `2 K(κ) / K'(κ)` ([Dubinin2014], Exercises 5.5(1)–(2), p. 154, stated as an
exercise). This file proves two elementary bounds on it, with no elliptic integrals, in the
normalizations of #10482, milestone 6:

* the **semicircle lower bound** `(2 / π) * log ((1 + κ²) / (1 - κ²)) ≤ condenserCap`
  (`Cslib.ForMathlib.Complex.ofReal_two_div_pi_mul_log_le_condenserCap_twoSlit`, with `s = κ ^ 2`);
* the **annulus upper bound** `condenserCap ≤ 2 * π / log (1 / t)` for `κ ^ 2 = 4 t / (1 + t) ^ 2`,
  i.e. `2 * π / log ((1 + κ') / (1 - κ'))` (`Cslib.ForMathlib.Complex.condenserCap_twoSlit_le`).

Both are far from sharp for small `κ`; the Landen steps of the next stage (degree-2 maps, through
the pull-back lemma `Cslib.ForMathlib.Complex.condenserCap_le_mul_of_rational`) sharpen them.

## Main results

* `Cslib.ForMathlib.Complex.ofReal_two_div_pi_mul_log_le_lintegral`: a `C¹` function that is `0` at
  `c - r` and `1` at `c + r` for `r ∈ (a, b)` has Dirichlet energy at least
  `(2 / π) * log (b / a)`. Each semicircle of radius `r` about `c` joins the two points; the
  fundamental theorem of calculus, the Cauchy–Schwarz inequality on the circle and polar
  coordinates give the bound.
* `Cslib.ForMathlib.Complex.condenserCap_closedBall_le`: the condenser with plates the closed disc
  of radius `ρ₁` and `{ρ₂ ≤ ‖z‖}` has capacity at most `2 * π / log (ρ₂ / ρ₁)`, the upper half of
  the classical annulus value ([Ahlfors2010], p. 53; [Dubinin2014], Exercise 1.2(6), p. 12, and
  the computation in the proof of Theorem 1.7, p. 5). The test functions are radial `C¹` ramps
  whose derivative is `∝ 1 / r` on a plateau `[a, b]`; their energies tend to the bound as the
  plateau fills the annulus.
* `Cslib.ForMathlib.Complex.ofReal_two_div_pi_mul_log_le_condenserCap_twoSlit` and
  `Cslib.ForMathlib.Complex.condenserCap_twoSlit_le`: the two bounds for the two-slit ring. The
  upper bound pulls the annulus back by the Möbius map
  `m_t(z) = (-(1 + t) z + 2 t) / ((1 + t) z - 2)`, which sends `[0, 4 t / (1 + t) ^ 2]` onto
  `[-t, t]`, `[1, ∞]` into `{|y| ≥ 1} ∪ {∞}` and `∞` to `-1`.

## Implementation notes

Both bounds are proved here. The semicircle bound is not stated in either text cited above; it is
an assembly of the rectangle and annulus values, the parallel law and comparison ([Ahlfors2010],
§4-2, pp. 52–53, (4-5), p. 56, and Theorem 4-1, p. 54). The radial ramps of the annulus bound are
built from `Cslib.smoothSwitch`. Polar coordinates come from Mathlib's
`Complex.lintegral_comp_polarCoord_symm`; Tau Ceti's circle-integral library was not needed.
-/

public section

open MeasureTheory Set Filter Topology Real
open scoped Polynomial
open scoped ENNReal

namespace Cslib.ForMathlib.Complex

open _root_.Complex

variable {v : ℂ → ℝ}

/-- **Fundamental theorem of calculus along an arc.** The change of a `C¹` function along an arc
of the circle of radius `r` is at most `r` times the integral of its gradient there. -/
private theorem abs_sub_le_mul_integral_norm_fderiv_arc (hv : ContDiff ℝ 1 v) (c : ℂ) {r : ℝ}
    (hr : 0 ≤ r) {α β : ℝ} (hαβ : α ≤ β) :
    |v (c + r * exp (β * I)) - v (c + r * exp (α * I))| ≤
      r * ∫ θ in α..β, ‖fderiv ℝ v (c + r * exp (θ * I))‖ := by
  change |v (circleMap c r β) - v (circleMap c r α)| ≤
    r * ∫ θ in α..β, ‖fderiv ℝ v (circleMap c r θ)‖
  set γ : ℝ → ℂ := circleMap c r
  set γ' : ℝ → ℂ := fun θ => circleMap 0 r θ * I
  have hγ : Continuous γ := continuous_circleMap c r
  have hγ' : Continuous γ' := (continuous_circleMap 0 r).mul continuous_const
  have hD : Continuous fun θ => fderiv ℝ v (γ θ) :=
    (hv.continuous_fderiv one_ne_zero).comp hγ
  have hderiv : ∀ θ, HasDerivAt (fun θ => v (γ θ)) (fderiv ℝ v (γ θ) (γ' θ)) θ := fun θ =>
    ((hv.differentiable one_ne_zero) (γ θ)).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_circleMap c r θ)
  have hcont : Continuous fun θ => fderiv ℝ v (γ θ) (γ' θ) := hD.clm_apply hγ'
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
    (hcont.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hαβ).trans ?_
  refine intervalIntegral.integral_mono_on hαβ (hcont.abs.intervalIntegrable _ _)
    ((continuous_const.mul hD.norm).intervalIntegrable _ _) fun θ _ => ?_
  rw [← Real.norm_eq_abs, mul_comm]
  refine ((fderiv ℝ v (γ θ)).le_opNorm _).trans_eq ?_
  simp [γ', γ, circleMap, norm_exp_ofReal_mul_I, abs_of_nonneg hr]

/-- On a circle about `c` through a point where `v = 0` and a point where `v = 1` at opposite
ends of a diameter, the gradient of `v` integrates to at least `2 / r`: each of the two
semicircles joins the two points. -/
private theorem two_div_le_integral_norm_fderiv_circle (hv : ContDiff ℝ 1 v) (c : ℂ) {r : ℝ}
    (hr : 0 < r) (h0 : v (c - r) = 0) (h1 : v (c + r) = 1) :
    2 / r ≤ ∫ θ in (-π)..π, ‖fderiv ℝ v (c + r * exp (θ * I))‖ := by
  have hD : Continuous fun θ : ℝ => ‖fderiv ℝ v (c + r * exp (θ * I))‖ :=
    ((hv.continuous_fderiv one_ne_zero).comp (by fun_prop)).norm
  have hup := abs_sub_le_mul_integral_norm_fderiv_arc hv c hr.le (α := 0) (β := π) pi_pos.le
  have hlo := abs_sub_le_mul_integral_norm_fderiv_arc hv c hr.le (α := -π) (β := 0)
    (by linarith [pi_pos])
  have e0 : exp ((0 : ℝ) * I) = 1 := by simp
  have e1 : exp ((π : ℝ) * I) = -1 := exp_pi_mul_I
  have e2 : exp (((-π : ℝ) : ℂ) * I) = -1 := by
    rw [ofReal_neg, neg_mul, exp_neg_pi_mul_I]
  rw [e0, e1, mul_one, mul_neg_one, ← sub_eq_add_neg, h0, h1] at hup
  rw [e0, e2, mul_one, mul_neg_one, ← sub_eq_add_neg, h0, h1] at hlo
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hD.intervalIntegrable _ _) (hD.intervalIntegrable _ _), div_le_iff₀ hr]
  norm_num at hup hlo
  linarith

/-- The squared gradient on such a circle integrates to at least `2 / (π * r ^ 2)`, by the
Cauchy–Schwarz inequality. -/
private theorem div_le_integral_norm_fderiv_sq_circle (hv : ContDiff ℝ 1 v) (c : ℂ) {r : ℝ}
    (hr : 0 < r) (h0 : v (c - r) = 0) (h1 : v (c + r) = 1) :
    2 / (π * r ^ 2) ≤ ∫ θ in (-π)..π, ‖fderiv ℝ v (c + r * exp (θ * I))‖ ^ 2 := by
  set N : ℝ → ℝ := fun θ => ‖fderiv ℝ v (c + r * exp (θ * I))‖
  have hN : Continuous N := ((hv.continuous_fderiv one_ne_zero).comp (by fun_prop)).norm
  have h1N := two_div_le_integral_norm_fderiv_circle hv c hr h0 h1
  set m : ℝ := 1 / (π * r)
  have hsq : 0 ≤ ∫ θ in (-π)..π, (N θ - m) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ _ => sq_nonneg _
  have hexp : ∫ θ in (-π)..π, (N θ - m) ^ 2 =
      (∫ θ in (-π)..π, N θ ^ 2) - 2 * m * (∫ θ in (-π)..π, N θ) + 2 * π * m ^ 2 := by
    have : (fun θ => (N θ - m) ^ 2) = fun θ => (N θ ^ 2 - 2 * m * N θ) + m ^ 2 := by
      ext θ; ring
    have hA : Continuous fun θ => N θ ^ 2 - 2 * m * N θ := (hN.pow 2).sub (continuous_const.mul hN)
    have hB : Continuous fun θ => 2 * m * N θ := continuous_const.mul hN
    rw [this, intervalIntegral.integral_add (hA.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub (f := fun θ => N θ ^ 2)
        ((hN.pow 2).intervalIntegrable _ _) (hB.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hpi := pi_pos
  have hm : 2 * m * (2 / r) - 2 * π * m ^ 2 = 2 / (π * r ^ 2) := by
    simp only [m]; field_simp; ring
  have hm0 : 0 ≤ m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1N (by positivity : (0 : ℝ) ≤ 2 * m)]

/-- **Tonelli on a coordinate rectangle.** For a set of radii `s`, the integral over
`s ×ˢ Ioo (-π) π` is the iterated integral, first over the angle. -/
private theorem setLIntegral_prod_Ioo_pi {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) (s : Set ℝ) :
    ∫⁻ p in s ×ˢ Ioo (-π) π, G p = ∫⁻ r in s, ∫⁻ θ in Ioo (-π) π, G (r, θ) := by
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hG.aemeasurable]

/-- Integrating over the circles about `c` with radii in `s ⊆ (0, ∞)` gives at most the integral
over the plane. -/
private theorem setLIntegral_lintegral_circle_le {G : ℂ → ℝ≥0∞} (hG : Measurable G) (c : ℂ)
    {s : Set ℝ} (hs0 : s ⊆ Ioi 0) :
    ∫⁻ r in s, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * G (c + r * exp (θ * I)) ≤ ∫⁻ z, G z := by
  rw [← setLIntegral_prod_Ioo_pi (G := fun p => ENNReal.ofReal p.1 * G (c + p.1 * exp (p.2 * I)))
    (ENNReal.measurable_ofReal.comp measurable_fst |>.mul
      (hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ => c + p.1 * exp (p.2 * I)).measurable)) s,
    ← lintegral_add_left_eq_self G c,
    ← Complex.lintegral_comp_polarCoord_symm]
  refine (lintegral_mono_set (prod_mono hs0 subset_rfl)).trans_eq ?_
  refine setLIntegral_congr_fun (Complex.polarCoord.open_target.measurableSet) fun p _ => ?_
  simp [Complex.polarCoord_symm_apply, exp_mul_I, ← ofReal_cos, ← ofReal_sin, smul_eq_mul]

/-- The square of the extended norm is the extended real of the square of the norm. -/
private theorem enorm_sq_eq_ofReal {E : Type*} [SeminormedAddGroup E] (x : E) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- **The circle lower bound for capacity.** If a `C¹` function `v` is `0` at `c - r` and `1` at
`c + r` for every `r ∈ (a, b)`, then its Dirichlet energy is at least `(2 / π) * log (b / a)`:
on each circle about `c` of radius `r ∈ (a, b)` its squared gradient integrates to at least
`2 / (π * r ^ 2)` (`div_le_integral_norm_fderiv_sq_circle`), and polar coordinates sum these. -/
theorem ofReal_two_div_pi_mul_log_le_lintegral (hv : ContDiff ℝ 1 v) (c : ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (h0 : ∀ r ∈ Ioo a b, v (c - r) = 0)
    (h1 : ∀ r ∈ Ioo a b, v (c + r) = 1) :
    ENNReal.ofReal (2 / π * Real.log (b / a)) ≤ ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 := by
  have hG : Measurable fun z => ‖fderiv ℝ v z‖ₑ ^ 2 :=
    (hv.continuous_fderiv one_ne_zero).eNorm.measurable.pow_const 2
  refine le_trans ?_ (setLIntegral_lintegral_circle_le hG c (s := Ioo a b)
    fun r hr => ha.trans hr.1)
  have hcont : ContinuousOn (fun r : ℝ => 2 / π * r⁻¹) (Icc a b) :=
    continuousOn_const.mul (continuousOn_inv₀.mono fun r hr => (ha.trans_le hr.1).ne')
  have hint : ∫ r in Ioo a b, 2 / π * r⁻¹ = 2 / π * Real.log (b / a) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le hab)]
  rw [← hint, ofReal_integral_eq_lintegral_ofReal
    ((hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr =>
      by have := ha.trans hr.1; positivity))]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 < r := ha.trans hr.1
  set N : ℝ → ℝ := fun θ => ‖fderiv ℝ v (c + r * exp (θ * I))‖
  have hN : Continuous N := ((hv.continuous_fderiv one_ne_zero).comp (by fun_prop)).norm
  have hcirc := div_le_integral_norm_fderiv_sq_circle hv c hr0 (h0 r hr) (h1 r hr)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [enorm_sq_eq_ofReal]
  have hN2 : Continuous fun θ : ℝ => ‖fderiv ℝ v (c + r * exp (θ * I))‖ ^ 2 := hN.pow 2
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hN2.integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self)
    (ae_of_all _ fun _ => sq_nonneg _), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos]), ← ENNReal.ofReal_mul hr0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 2 / π * r⁻¹ = r * (2 / (π * r ^ 2)) := by field_simp
    _ ≤ _ := by gcongr

/-! ### The annulus upper bound -/

namespace AnnulusRamp

variable (a₀ a b b₀ : ℝ)

/-- A continuous bump: `0` outside `(a₀, b₀)`, `1` on `[a, b]`, built from two smooth switches. -/
private noncomputable def ψ (r : ℝ) : ℝ :=
  Cslib.smoothSwitch a₀ a r * (1 - Cslib.smoothSwitch b b₀ r)

/-- The radial density `ψ r / r`, written with `max r a₀` so that it is continuous at `0`. -/
private noncomputable def χ (r : ℝ) : ℝ := ψ a₀ a b b₀ r / max r a₀

/-- The normalizing constant `∫ χ`. -/
private noncomputable def J : ℝ := ∫ r in a₀..b₀, χ a₀ a b b₀ r

/-- The `C¹` ramp in the radius: `g x = (∫ r in a₀..x, χ r) / J`. -/
private noncomputable def g (x : ℝ) : ℝ := (∫ r in a₀..x, χ a₀ a b b₀ r) / J a₀ a b b₀

/-- The radial test function `z ↦ g ‖z‖`. -/
private noncomputable def u (z : ℂ) : ℝ := g a₀ a b b₀ ‖z‖

variable {a₀ a b b₀} (h0 : 0 < a₀) (h1 : a₀ < a) (h2 : a < b) (h3 : b < b₀)
include h0 h1 h2 h3

omit h0 h1 h2 h3 in
private theorem continuous_ψ : Continuous (ψ a₀ a b b₀) := by
  unfold ψ
  have := Cslib.continuous_smoothSwitch
  fun_prop

omit h0 h1 h2 h3 in
private theorem ψ_nonneg (r : ℝ) : 0 ≤ ψ a₀ a b b₀ r :=
  mul_nonneg (Cslib.smoothSwitch_nonneg _ _ _) (sub_nonneg.mpr (Cslib.smoothSwitch_le_one _ _ _))

omit h0 h1 h2 h3 in
private theorem ψ_le_one (r : ℝ) : ψ a₀ a b b₀ r ≤ 1 := by
  have := Cslib.smoothSwitch_le_one a₀ a r
  have := Cslib.smoothSwitch_nonneg a₀ a r
  have := Cslib.smoothSwitch_le_one b b₀ r
  have := Cslib.smoothSwitch_nonneg b b₀ r
  unfold ψ
  nlinarith

omit h0 h2 in
private theorem ψ_eq_zero {r : ℝ} (hr : r ≤ a₀ ∨ b₀ ≤ r) : ψ a₀ a b b₀ r = 0 := by
  rcases hr with hr | hr
  · rw [ψ, Cslib.smoothSwitch_of_le h1 hr, zero_mul]
  · rw [ψ, Cslib.smoothSwitch_of_ge h3 hr, sub_self, mul_zero]

omit h0 h2 in
private theorem ψ_eq_one {r : ℝ} (hr : r ∈ Icc a b) : ψ a₀ a b b₀ r = 1 := by
  rw [ψ, Cslib.smoothSwitch_of_ge h1 hr.1, Cslib.smoothSwitch_of_le h3 hr.2, sub_zero, mul_one]

omit h1 h2 h3 in
private theorem continuous_χ : Continuous (χ a₀ a b b₀) :=
  (continuous_ψ).div (continuous_id.max continuous_const) fun r =>
    (h0.trans_le (le_max_right r a₀)).ne'

omit h1 h2 h3 in
private theorem χ_nonneg (r : ℝ) : 0 ≤ χ a₀ a b b₀ r :=
  div_nonneg (ψ_nonneg r) (h0.le.trans (le_max_right r a₀))

omit h0 h2 in
private theorem χ_eq_zero {r : ℝ} (hr : r ≤ a₀ ∨ b₀ ≤ r) : χ a₀ a b b₀ r = 0 := by
  rw [χ, ψ_eq_zero h1 h3 hr, zero_div]

omit h0 h2 in
private theorem χ_eq_inv {r : ℝ} (hr : r ∈ Icc a b) : χ a₀ a b b₀ r = r⁻¹ := by
  rw [χ, ψ_eq_one h1 h3 hr, max_eq_left (by linarith [hr.1]), one_div]

omit h1 h2 h3 in
private theorem mul_χ_le_one {r : ℝ} (hr : 0 ≤ r) : r * χ a₀ a b b₀ r ≤ 1 := by
  have hm : 0 < max r a₀ := h0.trans_le (le_max_right r a₀)
  rw [χ, mul_div_assoc', div_le_one hm]
  calc r * ψ a₀ a b b₀ r ≤ r * 1 := by gcongr; exact ψ_le_one r
    _ ≤ max r a₀ := by rw [mul_one]; exact le_max_left r a₀

private theorem log_le_J : Real.log (b / a) ≤ J a₀ a b b₀ := by
  have hχ : Continuous (χ a₀ a b b₀) := continuous_χ h0
  calc Real.log (b / a) = ∫ r in a..b, r⁻¹ := (integral_inv_of_pos (by linarith) (by linarith)).symm
    _ = ∫ r in a..b, χ a₀ a b b₀ r := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le h2.le] at hr
        exact (χ_eq_inv h1 h3 hr).symm
    _ ≤ J a₀ a b b₀ := intervalIntegral.integral_mono_interval h1.le h2.le h3.le
        (ae_of_all _ fun r => χ_nonneg h0 r) (hχ.intervalIntegrable _ _)

private theorem J_pos : 0 < J a₀ a b b₀ :=
  (Real.log_pos ((one_lt_div (by linarith)).mpr h2)).trans_le (log_le_J h0 h1 h2 h3)

omit h1 h2 h3 in
private theorem hasDerivAt_g (x : ℝ) :
    HasDerivAt (g a₀ a b b₀) (χ a₀ a b b₀ x / J a₀ a b b₀) x :=
  ((continuous_χ h0).integral_hasStrictDerivAt a₀ x).hasDerivAt.div_const _

omit h1 h2 h3 in
private theorem contDiff_g : ContDiff ℝ 1 (g a₀ a b b₀) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (hasDerivAt_g h0 x).differentiableAt, ?_⟩
  rw [show deriv (g a₀ a b b₀) = fun x => χ a₀ a b b₀ x / J a₀ a b b₀ from
    funext fun x => (hasDerivAt_g h0 x).deriv]
  exact (continuous_χ h0).div_const _

omit h0 h2 in
private theorem g_eq_zero {x : ℝ} (hx : x ≤ a₀) : g a₀ a b b₀ x = 0 := by
  rw [g, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_,
    intervalIntegral.integral_zero, zero_div]
  rw [uIcc_of_ge hx] at hr
  exact χ_eq_zero h1 h3 (Or.inl hr.2)

private theorem g_eq_one {x : ℝ} (hx : b₀ ≤ x) : g a₀ a b b₀ x = 1 := by
  have hχ : Continuous (χ a₀ a b b₀) := continuous_χ h0
  rw [g, ← intervalIntegral.integral_add_adjacent_intervals (b := b₀) (hχ.intervalIntegrable _ _)
    (hχ.intervalIntegrable _ _), intervalIntegral.integral_congr (a := b₀) (b := x)
    (g := fun _ => (0 : ℝ)) fun r hr => ?_, intervalIntegral.integral_zero, add_zero]
  · exact div_self (J_pos h0 h1 h2 h3).ne'
  rw [uIcc_of_le hx] at hr
  exact χ_eq_zero h1 h3 (Or.inr hr.1)

omit h0 h2 in
private theorem u_eventuallyEq_zero {z : ℂ} (hz : ‖z‖ < a₀) : u a₀ a b b₀ =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hz] with w hw
  exact g_eq_zero h1 h3 hw.le

omit h2 in
private theorem contDiff_u : ContDiff ℝ 1 (u a₀ a b b₀) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z = 0
  · subst hz
    exact contDiffAt_const.congr_of_eventuallyEq
      (u_eventuallyEq_zero h1 h3 (by simpa using h0))
  · exact (contDiff_g h0).contDiffAt.comp z (contDiffAt_norm ℝ hz)

private theorem norm_fderiv_u_le (z : ℂ) :
    ‖fderiv ℝ (u a₀ a b b₀) z‖ ≤ χ a₀ a b b₀ ‖z‖ / J a₀ a b b₀ := by
  have hJ := J_pos h0 h1 h2 h3
  by_cases hz : z = 0
  · subst hz
    rw [(u_eventuallyEq_zero h1 h3 (by simpa using h0)).fderiv_eq, fderiv_const_apply,
      norm_zero]
    exact div_nonneg (χ_nonneg h0 _) hJ.le
  have hn : HasFDerivAt (fun w : ℂ => ‖w‖) (fderiv ℝ (fun w : ℂ => ‖w‖) z) z :=
    ((contDiffAt_norm ℝ hz).differentiableAt one_ne_zero).hasFDerivAt
  have hu : HasFDerivAt (u a₀ a b b₀)
      ((χ a₀ a b b₀ ‖z‖ / J a₀ a b b₀) • fderiv ℝ (fun w : ℂ => ‖w‖) z) z :=
    (hasDerivAt_g h0 ‖z‖).comp_hasFDerivAt z hn
  rw [hu.fderiv, norm_smul, Real.norm_of_nonneg (div_nonneg (χ_nonneg h0 _) hJ.le)]
  calc _ ≤ χ a₀ a b b₀ ‖z‖ / J a₀ a b b₀ * 1 := by
        gcongr
        · exact div_nonneg (χ_nonneg h0 _) hJ.le
        · simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := z) lipschitzWith_one_norm
    _ = _ := mul_one _

/-- The radial ramp is a test function for the annulus condenser. -/
private theorem capAdmissible_u {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ < a₀) (hρ₂ : b₀ < ρ₂) :
    CapAdmissible (Metric.closedBall 0 ρ₁) {z | ρ₂ ≤ ‖z‖} (u a₀ a b b₀) := by
  refine ⟨contDiff_u h0 h1 h3, ?_, ?_⟩
  · filter_upwards [Metric.isOpen_ball.mem_nhdsSet.mpr (Metric.closedBall_subset_ball hρ₁)]
      with w hw
    rw [mem_ball_zero_iff] at hw
    exact g_eq_zero h1 h3 hw.le
  · have hopen : IsOpen {w : ℂ | b₀ < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hev : ∀ᶠ w in 𝓝ˢ {z : ℂ | ρ₂ ≤ ‖z‖} ⊔ cocompact ℂ, b₀ < ‖w‖ := by
      rw [eventually_sup]
      refine ⟨hopen.mem_nhdsSet.mpr fun z (hz : ρ₂ ≤ ‖z‖) => hρ₂.trans_le hz, ?_⟩
      refine mem_cocompact.mpr ⟨Metric.closedBall 0 b₀, isCompact_closedBall 0 b₀, fun w hw => ?_⟩
      simpa [mem_closedBall_zero_iff] using hw
    filter_upwards [hev] with w hw
    exact g_eq_one h0 h1 h2 h3 hw.le

omit h0 in
private theorem integral_χ : ∫ r, χ a₀ a b b₀ r = J a₀ a b b₀ := by
  rw [J, intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_).symm
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at hr
  rcases hr with hr | hr
  · exact χ_eq_zero h1 h3 (Or.inl hr)
  · exact χ_eq_zero h1 h3 (Or.inr hr.le)

/-- The Dirichlet energy of the radial test function is at most `2 * π / J`. -/
private theorem lintegral_u_le :
    ∫⁻ z, ‖fderiv ℝ (u a₀ a b b₀) z‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * π / J a₀ a b b₀) := by
  have hJ := J_pos h0 h1 h2 h3
  have hχ : Continuous (χ a₀ a b b₀) := continuous_χ h0
  have hcs : HasCompactSupport (χ a₀ a b b₀) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := a₀) (b := b₀)) fun r hr => ?_
    simp only [mem_Icc, not_and_or, not_le] at hr
    exact χ_eq_zero h1 h3 (hr.imp le_of_lt le_of_lt)
  have hmeas : Measurable fun r => ENNReal.ofReal (χ a₀ a b b₀ r / J a₀ a b b₀ ^ 2) :=
    ENNReal.measurable_ofReal.comp (hχ.div_const _).measurable
  calc ∫⁻ z, ‖fderiv ℝ (u a₀ a b b₀) z‖ₑ ^ 2
      ≤ ∫⁻ z, ENNReal.ofReal ((χ a₀ a b b₀ ‖z‖ / J a₀ a b b₀) ^ 2) := by
        refine lintegral_mono fun z => ?_
        rw [enorm_sq_eq_ofReal]
        exact ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_u_le h0 h1 h2 h3 z) 2)
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
          ENNReal.ofReal ((χ a₀ a b b₀ ‖Complex.polarCoord.symm p‖ / J a₀ a b b₀) ^ 2) :=
        (Complex.lintegral_comp_polarCoord_symm _).symm
    _ ≤ ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal (χ a₀ a b b₀ p.1 / J a₀ a b b₀ ^ 2) := by
        refine setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
        have hp1 : 0 < p.1 := hp.1
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp1, smul_eq_mul,
          ← ENNReal.ofReal_mul hp1.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hc : 0 ≤ χ a₀ a b b₀ p.1 := χ_nonneg h0 p.1
        have hm : p.1 * χ a₀ a b b₀ p.1 ≤ 1 := mul_χ_le_one h0 hp1.le
        rw [div_pow, ← mul_div_assoc]
        gcongr
        nlinarith
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (χ a₀ a b b₀ r / J a₀ a b b₀ ^ 2) *
          ENNReal.ofReal (2 * π) := by
        rw [setLIntegral_prod_Ioo_pi
          (G := fun p : ℝ × ℝ => ENNReal.ofReal (χ a₀ a b b₀ p.1 / J a₀ a b b₀ ^ 2))
          (hmeas.comp measurable_fst)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
        dsimp only
        rw [setLIntegral_const, Real.volume_Ioo]
        congr 2
        ring
    _ ≤ ∫⁻ r, ENNReal.ofReal (χ a₀ a b b₀ r / J a₀ a b b₀ ^ 2) * ENNReal.ofReal (2 * π) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 * π / J a₀ a b b₀) := by
        rw [lintegral_mul_const _ hmeas, ← ofReal_integral_eq_lintegral_ofReal
          ((hχ.integrable_of_hasCompactSupport hcs).div_const _)
          (ae_of_all _ fun r => div_nonneg (χ_nonneg h0 r) (sq_nonneg _)),
          integral_div, integral_χ h1 h2 h3, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

end AnnulusRamp

/-- **The annulus upper bound, with a plateau.** For `0 < ρ₁ < a < b < ρ₂`, the condenser with
plates the closed disc of radius `ρ₁` and the exterior of the circle of radius `ρ₂` has capacity at
most `2 * π / log (b / a)`: a radial `C¹` ramp that is `≈ log ‖z‖` on `a ≤ ‖z‖ ≤ b` is a test
function. -/
private theorem condenserCap_closedBall_le_of_lt {ρ₁ ρ₂ a b : ℝ} (h1 : 0 < ρ₁) (ha : ρ₁ < a)
    (hab : a < b) (hb : b < ρ₂) :
    condenserCap (Metric.closedBall 0 ρ₁) {z | ρ₂ ≤ ‖z‖} ≤
      ENNReal.ofReal (2 * π / Real.log (b / a)) := by
  have h0 : 0 < (ρ₁ + a) / 2 := by linarith
  have h1' : (ρ₁ + a) / 2 < a := by linarith
  have h3 : b < (b + ρ₂) / 2 := by linarith
  refine (condenserCap_le_lintegral (AnnulusRamp.capAdmissible_u h0 h1' hab h3
    (by linarith) (by linarith))).trans ((AnnulusRamp.lintegral_u_le h0 h1' hab h3).trans ?_)
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos ((one_lt_div (by linarith)).mpr hab)) (AnnulusRamp.log_le_J h0 h1' hab h3))

/-- **The annulus upper bound.** For `0 < ρ₁ < ρ₂`, the condenser with plates the closed disc of
radius `ρ₁` and the exterior `{ρ₂ ≤ ‖z‖}` has capacity at most `2 * π / log (ρ₂ / ρ₁)`. Only this
upper half of the classical value of the round annulus is proved ([Ahlfors2010], p. 53;
[Dubinin2014], Exercise 1.2(6), p. 12). The smoothing loss of the plateau ramps disappears in the
limit. -/
theorem condenserCap_closedBall_le {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h12 : ρ₁ < ρ₂) :
    condenserCap (Metric.closedBall 0 ρ₁) {z | ρ₂ ≤ ‖z‖} ≤
      ENNReal.ofReal (2 * π / Real.log (ρ₂ / ρ₁)) := by
  set K := ρ₂ / ρ₁
  have hK : 1 < K := (one_lt_div h1).mpr h12
  have hlogK : Real.log K ≠ 0 := (Real.log_pos hK).ne'
  have hcont : ContinuousAt (fun s : ℝ => ENNReal.ofReal (2 * π / Real.log (K / s ^ 2))) 1 := by
    refine ENNReal.continuous_ofReal.continuousAt.comp ?_
    refine continuousAt_const.div ((continuousAt_const.div (continuousAt_id.pow 2)
      (by norm_num)).log (by
        simp only [Pi.div_apply, Pi.pow_apply, id, one_pow, div_one]
        exact (zero_lt_one.trans hK).ne'))
      (by simpa using hlogK)
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
  simp only [one_pow, div_one] at hlim
  refine ge_of_tendsto hlim ?_
  have hev : ∀ᶠ s : ℝ in 𝓝 1, s ^ 2 < K :=
    (continuousAt_id.pow 2).eventually_lt continuousAt_const (by simpa using hK)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with s (hs : 1 < s) hsK
  have hs0 : 0 < s := by linarith
  have hab : ρ₁ * s < ρ₂ / s := by
    rw [lt_div_iff₀ hs0, mul_assoc, ← sq, ← lt_div_iff₀' h1]
    exact hsK
  have h := condenserCap_closedBall_le_of_lt h1 (by nlinarith) hab
    (div_lt_self (by linarith) hs)
  convert h using 4
  simp only [K]
  field_simp

/-! ### The two-slit ring -/

/-- **The semicircle lower bound for the two-slit ring.** For `0 ≤ s < 1`, the condenser with
plates `[0, s]` and `[1, ∞]` on the real axis has capacity at least
`(2 / π) * log ((1 + s) / (1 - s))`. The circles about the gap midpoint `(1 + s) / 2` with radii in
`((1 - s) / 2, (1 + s) / 2)` meet `[0, s]` and `[1, ∞)` at the two ends of a horizontal diameter.
With `s = κ ^ 2` this is the bound `semi(κ)` of #10482, milestone 6. -/
theorem ofReal_two_div_pi_mul_log_le_condenserCap_twoSlit {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ENNReal.ofReal (2 / π * Real.log ((1 + s) / (1 - s))) ≤
      condenserCap (((↑) : ℝ → ℂ) '' Icc 0 s) (((↑) : ℝ → ℂ) '' Ici 1) := by
  refine le_iInf₂ fun v hv => ?_
  set c : ℝ := (1 + s) / 2 with hc
  have h := ofReal_two_div_pi_mul_log_le_lintegral hv.contDiff (c : ℂ) (a := (1 - s) / 2)
    (b := (1 + s) / 2) (by linarith) (by linarith)
    (fun r hr => hv.eq_zero ⟨c - r, ⟨by rw [hc]; linarith [hr.2], by rw [hc]; linarith [hr.1]⟩,
      by push_cast; ring⟩)
    (fun r hr => hv.eq_one ⟨c + r, show 1 ≤ c + r by rw [hc]; linarith [hr.1], by push_cast; ring⟩)
  convert h using 4
  field_simp

/-- The numerator `-(1 + t) X + 2 t` of the Möbius map
`m_t(z) = (-(1 + t) z + 2 t) / ((1 + t) z - 2)`, which sends the two-slit ring with inner plate
`[0, 4 t / (1 + t) ^ 2]` into the annulus condenser with plates the closed disc of radius `t` and
`{1 ≤ ‖z‖}`. -/
noncomputable def mobiusNum (t : ℝ) : ℂ[X] := Polynomial.C (-(1 + t : ℂ)) * Polynomial.X +
  Polynomial.C (2 * t : ℂ)

/-- The denominator `(1 + t) X - 2` of the Möbius map `m_t`. -/
noncomputable def mobiusDen (t : ℝ) : ℂ[X] := Polynomial.C (1 + t : ℂ) * Polynomial.X +
  Polynomial.C (-2 : ℂ)

/-- The numerator of `m_t`, evaluated. -/
@[simp] theorem eval_mobiusNum (t : ℝ) (z : ℂ) :
    (mobiusNum t).eval z = -(1 + t) * z + 2 * t := by
  simp [mobiusNum]

/-- The denominator of `m_t`, evaluated. -/
@[simp] theorem eval_mobiusDen (t : ℝ) (z : ℂ) : (mobiusDen t).eval z = (1 + t) * z - 2 := by
  simp [mobiusDen, sub_eq_add_neg]

/-- The numerator of `m_t` has degree at most one. -/
theorem natDegree_mobiusNum_le (t : ℝ) : (mobiusNum t).natDegree ≤ 1 :=
  Polynomial.natDegree_linear_le

/-- The denominator of `m_t` has degree at most one. -/
theorem natDegree_mobiusDen_le (t : ℝ) : (mobiusDen t).natDegree ≤ 1 :=
  Polynomial.natDegree_linear_le

/-- For `t ≠ 1`, the numerator and denominator of `m_t` have no common zero: at the pole
`z = 2 / (1 + t)` the numerator is `2 t - 2`. -/
theorem eval_mobiusNum_ne_zero {t : ℝ} (ht : t ≠ 1) {z : ℂ} (hz : (mobiusDen t).eval z = 0) :
    (mobiusNum t).eval z ≠ 0 := by
  rw [eval_mobiusDen] at hz
  rw [eval_mobiusNum, show -(1 + (t : ℂ)) * z = -((1 + t) * z) by ring, sub_eq_zero.mp hz]
  exact_mod_cast (show -2 + 2 * t ≠ (0 : ℝ) from fun h => ht (by linarith))

/-- On the real axis, `m_t` is the real Möbius map `x ↦ (-(1 + t) x + 2 t) / ((1 + t) x - 2)`. -/
theorem eval_mobius_ofReal (t x : ℝ) :
    (mobiusNum t).eval (x : ℂ) / (mobiusDen t).eval (x : ℂ) =
      ((-(1 + t) * x + 2 * t) / ((1 + t) * x - 2) : ℝ) := by
  simp

/-- For `0 ≤ t < 1`, `m_t` maps `[0, 4 t / (1 + t) ^ 2]` into `[-t, t]`, with no pole there. -/
theorem abs_mobius_le {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hx0 : 0 ≤ x)
    (hx : x ≤ 4 * t / (1 + t) ^ 2) :
    (1 + t) * x - 2 < 0 ∧ |(-(1 + t) * x + 2 * t) / ((1 + t) * x - 2)| ≤ t := by
  have hx' : (1 + t) ^ 2 * x ≤ 4 * t := by rwa [le_div_iff₀ (by positivity), mul_comm] at hx
  have hden : (1 + t) * x - 2 < 0 := by nlinarith
  refine ⟨hden, ?_⟩
  rw [abs_div, abs_of_neg hden, div_le_iff₀ (by linarith), abs_le]
  have h1 : 0 ≤ (1 + t) * x * (1 - t) :=
    mul_nonneg (mul_nonneg (by linarith) hx0) (by linarith)
  constructor <;> nlinarith

/-- For `-1 ≤ t ≤ 1`, `m_t` maps `[1, ∞)` into `{|y| ≥ 1}`, apart from its pole: the squares of
the numerator and denominator differ by `4 (1 - t ^ 2) (x - 1)`. -/
theorem one_le_abs_mobius {t x : ℝ} (ht0 : -1 ≤ t) (ht1 : t ≤ 1) (hx : 1 ≤ x)
    (hden : (1 + t) * x - 2 ≠ 0) :
    1 ≤ |(-(1 + t) * x + 2 * t) / ((1 + t) * x - 2)| := by
  rw [abs_div, one_le_div (abs_pos.mpr hden), ← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs,
    sq_abs]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (neg_le_iff_add_nonneg.mp ht0))
    (sub_nonneg.mpr hx)]

/-- For `t ≠ -1`, `m_t z → -1` as `z → ∞`: `m_t(z) = -1 + (2 t - 2) / ((1 + t) z - 2)` and the
denominator, a polynomial of degree one, tends to `∞`. -/
theorem tendsto_mobius_cocompact {t : ℝ} (ht : t ≠ -1) :
    Tendsto (fun z => (mobiusNum t).eval z / (mobiusDen t).eval z) (cocompact ℂ) (𝓝 (-1)) := by
  have h1t : (1 + t : ℂ) ≠ 0 := by exact_mod_cast (show 1 + t ≠ 0 from fun h => ht (by linarith))
  have hdeg : 0 < (mobiusDen t).degree := by
    rw [mobiusDen, Polynomial.degree_linear h1t]; exact zero_lt_one
  have hden : Tendsto (fun z => ‖(mobiusDen t).eval z‖) (cocompact ℂ) atTop :=
    (mobiusDen t).tendsto_norm_atTop hdeg tendsto_norm_cocompact_atTop
  have hinv : Tendsto (fun z => ((mobiusDen t).eval z)⁻¹) (cocompact ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hden)
  have hlim := (hinv.const_mul ((2 * t - 2 : ℝ) : ℂ)).const_add (-1)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hden.eventually_gt_atTop 0] with z hz
  have hz0 : (mobiusDen t).eval z ≠ 0 := norm_pos_iff.mp hz
  field_simp
  simp only [eval_mobiusNum, eval_mobiusDen] at hz0 ⊢
  push_cast
  ring

/-- **The annulus upper bound for the two-slit ring.** For `0 < t < 1`, the condenser with plates
`[0, 4 t / (1 + t) ^ 2]` and `[1, ∞]` on the real axis has capacity at most `2 * π / log (1 / t)`.
The Möbius map `m_t(z) = (-(1 + t) z + 2 t) / ((1 + t) z - 2)` sends its plates into the closed
disc of radius `t` and the exterior of the unit circle
(`Cslib.ForMathlib.Complex.condenserCap_le_mul_of_rational` with `d = 1`), whose capacity is at
most `2 * π / log (1 / t)` (`Cslib.ForMathlib.Complex.condenserCap_closedBall_le`). With
`κ ^ 2 = 4 t / (1 + t) ^ 2`, i.e. `t = (1 - κ') / (1 + κ')`, this is the bound
`circ(κ) = 2 * π / log ((1 + κ') / (1 - κ'))` of #10482, milestone 6. -/
theorem condenserCap_twoSlit_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    condenserCap (((↑) : ℝ → ℂ) '' Icc 0 (4 * t / (1 + t) ^ 2)) (((↑) : ℝ → ℂ) '' Ici 1) ≤
      ENNReal.ofReal (2 * π / Real.log (1 / t)) := by
  calc _ ≤ ((1 : ℕ) : ℝ≥0∞) * condenserCap (Metric.closedBall 0 t) {z | 1 ≤ ‖z‖} := by
        refine condenserCap_le_mul_of_rational one_ne_zero (natDegree_mobiusNum_le t)
          (natDegree_mobiusDen_le t) (fun z hz => eval_mobiusNum_ne_zero ht1.ne hz) ?_ ?_ ?_
        · rintro _ ⟨x, ⟨hx0, hx⟩, rfl⟩
          obtain ⟨hd, hab⟩ := abs_mobius_le ht0.le ht1 hx0 hx
          refine ⟨?_, ?_⟩
          · rw [eval_mobiusDen]
            exact_mod_cast hd.ne
          · rw [eval_mobius_ofReal, Metric.mem_closedBall, dist_zero_right, norm_real,
              Real.norm_eq_abs]
            exact hab
        · rintro _ ⟨x, hx, rfl⟩
          by_cases hd : (1 + t) * x - 2 = 0
          · left
            rw [eval_mobiusDen]
            exact_mod_cast hd
          · right
            rw [eval_mobius_ofReal, mem_ofPred_eq, norm_real, Real.norm_eq_abs]
            exact one_le_abs_mobius (by linarith) ht1.le hx hd
        · refine ((tendsto_mobius_cocompact (by linarith)).mono_right ?_)
          exact (nhds_le_nhdsSet (show (-1 : ℂ) ∈ {z : ℂ | 1 ≤ ‖z‖} by simp)).trans le_sup_left
    _ ≤ ENNReal.ofReal (2 * π / Real.log (1 / t)) := by
        rw [Nat.cast_one, one_mul]
        exact condenserCap_closedBall_le ht0 ht1

end Cslib.ForMathlib.Complex
