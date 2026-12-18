/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy Coefficient Extraction, Exponential Growth, and Pringsheim's Theorem

This module develops complex-analytic foundations for coefficient asymptotics of generating
functions, following Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*
(Cambridge University Press, 2009), Chapter IV (exact theorem/page locators not verified against
a local copy of the printed text):

* **Cauchy's coefficient formula** (`Cslib.Combinatorics.Analytic.cauchy_coeff_formula`) and
  **Cauchy's coefficient inequality** (`Cslib.Combinatorics.Analytic.norm_coeff_le_div_pow`,
  `Cslib.Combinatorics.Analytic.isBigO_coeff_inv_pow`), linking Taylor coefficients
  `p.coeff n` of a holomorphic function to circle integrals `∮ z in C(0, r), f z / z ^ (n + 1)`
  and exponential upper bounds `O(r⁻¹ ^ n)`.
* **Exponential Growth Formula** (`Cslib.Combinatorics.Analytic.isBigO_coeff_inv_pow_of_lt_radius`,
  `Cslib.Combinatorics.Analytic.frequently_inv_pow_le_norm_coeff_of_radius_lt`,
  `Cslib.Combinatorics.Analytic.limsup_norm_coeff_rpow_eq_inv_radius`), giving the upper and
  frequently-attained lower exponential bounds and the real Cauchy–Hadamard `limsup` identity
  `limsup ‖p.coeff n‖ ^ (1 / n) = R⁻¹`.
* **Pringsheim's Theorem** (`Cslib.Combinatorics.Analytic.pringsheim_no_analytic_continuation`,
  `Cslib.Combinatorics.Analytic.pringsheim_not_analyticAt`): a power series with nonnegative real
  coefficients and finite positive radius of convergence `R` has no analytic continuation across
  the positive real point `R`.

## Main results

* `Cslib.Combinatorics.Analytic.coeff_eq_iteratedDeriv_div_factorial`: expresses `p.coeff n` as
  `iteratedDeriv n f c / n!` for `HasFPowerSeriesAt f p c`.
* `Cslib.Combinatorics.Analytic.cauchy_coeff_formula`: Cauchy's coefficient formula
  `p.coeff n = (2 * π * I)⁻¹ * ∮ z in C(0, r), f z / z ^ (n + 1)`.
* `Cslib.Combinatorics.Analytic.norm_coeff_le_div_pow`: Cauchy's coefficient bound
  `‖p.coeff n‖ ≤ M / r ^ n` from a boundary sup-norm bound on `Metric.sphere 0 r`.
* `Cslib.Combinatorics.Analytic.isBigO_coeff_inv_pow`: exponential decay `p.coeff n = O(r⁻¹ ^ n)`
  for any function continuous on `Metric.closedBall 0 r` and differentiable on `Metric.ball 0 r`.
* `Cslib.Combinatorics.Analytic.isBigO_coeff_inv_pow_of_lt_radius`: exponential upper bound
  `p.coeff n = O(r⁻¹ ^ n)` for `0 < r < p.radius`.
* `Cslib.Combinatorics.Analytic.frequently_inv_pow_le_norm_coeff_of_radius_lt`: exponential lower
  bound `∃ᶠ n, r⁻¹ ^ n ≤ ‖p.coeff n‖` for `p.radius < r`.
* `Cslib.Combinatorics.Analytic.limsup_norm_coeff_rpow_eq_inv_radius`: real-valued
  Cauchy–Hadamard formula `limsup ‖p.coeff n‖ ^ (1 / n) = R⁻¹` when `p.radius = ENNReal.ofReal R`.
* `Cslib.Combinatorics.Analytic.le_norm_changeOrigin_ofScalars`: termwise nonnegative lower
  bound on re-centered power series coefficients `p.changeOrigin x₀`.
* `Cslib.Combinatorics.Analytic.pringsheim_no_analytic_continuation`: Pringsheim's Theorem ruling
  out any analytic continuation across `z = R` for nonnegative power series of radius `R`.
* `Cslib.Combinatorics.Analytic.pringsheim_not_analyticAt`: specialization showing `f` itself is
  not analytic at `z = R`.

## References

* Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press,
  2009, Chapter IV (exact theorem/page locators not verified against the printed text).
-/

public section

open Complex Metric Set Filter Asymptotics
open scoped Topology NNReal ENNReal Real

namespace Cslib.Combinatorics.Analytic

section CauchyCoefficients

/-- The `n`-th Taylor coefficient of a complex analytic function at `c` equals
`iteratedDeriv n f c / n!`. -/
theorem coeff_eq_iteratedDeriv_div_factorial {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {c : ℂ} (hp : HasFPowerSeriesAt f p c) (n : ℕ) :
    p.coeff n = iteratedDeriv n f c / (n.factorial : ℂ) := by
  have hEq := hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  rw [hEq, FormalMultilinearSeries.coeff_ofScalars]

/-- **Cauchy's coefficient formula**: if `f : ℂ → ℂ` is continuous on the closed disk of radius
`r > 0` around `0`, differentiable on the open disk, and has power series `p` at `0`, then
`p.coeff n = (2 * π * I)⁻¹ * ∮ z in C(0, r), f z / z ^ (n + 1)`. -/
theorem cauchy_coeff_formula {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball 0 r)) (hp : HasFPowerSeriesAt f p 0) (n : ℕ) :
    p.coeff n = (2 * Real.pi * I)⁻¹ * ∮ z in C(0, r), f z / z ^ (n + 1) := by
  have hcauchy := hf.circleIntegral_one_div_sub_center_pow_smul hr n
  have hint :
      (∮ z in C(0, r), f z / z ^ (n + 1)) =
        ∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • f z := by
    congr 1
    ext z
    simp [div_eq_inv_mul]
  rw [hint, hcauchy, smul_eq_mul, coeff_eq_iteratedDeriv_div_factorial hp n]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hpi, hfac]

/-- **Cauchy's coefficient inequality**: under `DiffContOnCl ℂ f (ball 0 r)` with `0 < r` and
`‖f z‖ ≤ M` on `sphere 0 r`, the `n`-th Taylor coefficient at `0` satisfies
`‖p.coeff n‖ ≤ M / r ^ n`. -/
theorem norm_coeff_le_div_pow {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {r M : ℝ}
    (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball 0 r)) (hp : HasFPowerSeriesAt f p 0)
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M) (n : ℕ) :
    ‖p.coeff n‖ ≤ M / r ^ n := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hM
  rw [coeff_eq_iteratedDeriv_div_factorial hp n, norm_div, Complex.norm_natCast]
  calc
    ‖iteratedDeriv n f 0‖ / (n.factorial : ℝ)
        ≤ (n.factorial * M / r ^ n) / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right hder hfac_pos.le
    _ = M / r ^ n := by field_simp [hfac_pos.ne']

/-- **Exponential coefficient bound on a disk**: if `f` is continuous on `closedBall 0 r` and
differentiable on `ball 0 r` (`0 < r`) with Taylor series `p` at `0`, then
`p.coeff n = O(r⁻¹ ^ n)`. -/
theorem isBigO_coeff_inv_pow {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball 0 r)) (hp : HasFPowerSeriesAt f p 0) :
    (fun n : ℕ => p.coeff n) =O[atTop] fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
  have hcont : ContinuousOn (fun z => ‖f z‖) (sphere (0 : ℂ) r) :=
    (hf.continuousOn_ball.mono sphere_subset_closedBall).norm
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hcont
  refine IsBigO.of_bound (max M 0) (.of_forall fun n => ?_)
  have hbound : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ max M 0 := fun z hz =>
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz)).trans (le_max_left _ _)
  have hle := norm_coeff_le_div_pow hr hf hp hbound n
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [div_eq_mul_inv, inv_pow] using hle

end CauchyCoefficients

section ExponentialGrowth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- **Exponential Growth Formula (upper bound)**: for any `0 < r < p.radius`,
`p.coeff n = O(r⁻¹ ^ n)`. -/
theorem isBigO_coeff_inv_pow_of_lt_radius {p : FormalMultilinearSeries 𝕜 𝕜 E} {r : ℝ}
    (hr : 0 < r) (hlt : ENNReal.ofReal r < p.radius) :
    (fun n : ℕ => p.coeff n) =O[atTop] fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
  lift r to ℝ≥0 using hr.le
  rw [ENNReal.ofReal_coe_nnreal] at hlt
  obtain ⟨C, _, hC⟩ := p.norm_le_div_pow_of_pos_of_lt_radius (NNReal.coe_pos.mp hr) hlt
  refine IsBigO.of_bound C (.of_forall fun n => ?_)
  rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  simpa only [div_eq_mul_inv, inv_pow] using hC n

/-- **Exponential Growth Formula (lower bound)**: for any `r` exceeding `p.radius`,
`r⁻¹ ^ n ≤ ‖p.coeff n‖` holds for infinitely many `n`. -/
theorem frequently_inv_pow_le_norm_coeff_of_radius_lt {p : FormalMultilinearSeries 𝕜 𝕜 E} {r : ℝ}
    (hlt : p.radius < ENNReal.ofReal r) :
    ∃ᶠ n : ℕ in atTop, (r⁻¹ : ℝ) ^ n ≤ ‖p.coeff n‖ := by
  have hr : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt hlt)
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  lift r to ℝ≥0 using hr.le
  have hle : (r : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_eventually_le 1 (hnot.mono fun n hn => ?_)
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef]
    have hlt' : ‖p.coeff n‖ < (r : ℝ)⁻¹ ^ n := not_le.mp hn
    have hmul := mul_le_mul_of_nonneg_right hlt'.le (pow_nonneg hr.le n)
    rwa [inv_pow, inv_mul_cancel₀ (pow_ne_zero n hr.ne')] at hmul
  rw [ENNReal.ofReal_coe_nnreal] at hlt
  exact not_le_of_gt hlt hle

/-- **Real Cauchy–Hadamard / Exponential Growth Formula**: if `p` has finite positive radius of
convergence `p.radius = ENNReal.ofReal R` (`0 < R`), then
`limsup_{n → ∞} ‖p.coeff n‖ ^ (1 / n) = R⁻¹`. -/
theorem limsup_norm_coeff_rpow_eq_inv_radius {p : FormalMultilinearSeries 𝕜 𝕜 E} {R : ℝ}
    (hR : 0 < R) (hRad : p.radius = ENNReal.ofReal R) :
    limsup (fun n : ℕ => ‖p.coeff n‖ ^ (1 / (n : ℝ))) atTop = R⁻¹ := by
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => ‖p.coeff n‖ ^ (1 / (n : ℝ))) :=
    Filter.isCoboundedUnder_le_of_le atTop fun _ => by positivity
  have hupper : ∀ y : ℝ, R⁻¹ < y →
      ∀ᶠ n : ℕ in atTop, ‖p.coeff n‖ ^ (1 / (n : ℝ)) ≤ y := by
    intro y hy
    have hy_pos : 0 < y := (inv_pos.mpr hR).trans hy
    obtain ⟨r', hr'_gt, hr'_lt⟩ := exists_between (inv_lt_of_inv_lt₀ hR hy)
    have hr'_pos : 0 < r' := (inv_pos.mpr hy_pos).trans hr'_gt
    have hr'_rad : ENNReal.ofReal r' < p.radius := by
      rw [hRad]
      exact ENNReal.ofReal_lt_ofReal_iff hR |>.mpr hr'_lt
    lift r' to ℝ≥0 using hr'_pos.le
    rw [ENNReal.ofReal_coe_nnreal] at hr'_rad
    obtain ⟨C, hC_pos, hC⟩ := p.norm_le_div_pow_of_pos_of_lt_radius (NNReal.coe_pos.mp hr'_pos)
      hr'_rad
    have htend : Tendsto (fun n : ℕ => C ^ (1 / (n : ℝ)) * (r' : ℝ)⁻¹) atTop (𝓝 (r' : ℝ)⁻¹) := by
      have h1 : Tendsto (fun n : ℕ => C ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.rpow_zero] using
          (Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp
            tendsto_one_div_atTop_nhds_zero_nat
      simpa only [one_mul] using h1.mul_const (r' : ℝ)⁻¹
    have hlt_y : (r' : ℝ)⁻¹ < y := by
      simpa only [inv_inv] using inv_lt_inv₀ hr'_pos (inv_pos.mpr hy_pos) |>.mpr hr'_gt
    filter_upwards [htend.eventually (gt_mem_nhds hlt_y), eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hcoeff : ‖p.coeff n‖ ≤ C * ((r' : ℝ)⁻¹) ^ n := by
      rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
      simpa only [div_eq_mul_inv, inv_pow] using hC n
    calc
      ‖p.coeff n‖ ^ (1 / (n : ℝ))
          ≤ (C * ((r' : ℝ)⁻¹) ^ n) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow (norm_nonneg _) hcoeff (by positivity)
      _ = C ^ (1 / (n : ℝ)) * (r' : ℝ)⁻¹ := by
            rw [Real.mul_rpow hC_pos.le (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul (by positivity), mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      _ ≤ y := hn.le
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => ‖p.coeff n‖ ^ (1 / (n : ℝ))) :=
    ⟨R⁻¹ + 1, hupper (R⁻¹ + 1) (lt_add_one _)⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
    exact Filter.limsup_le_of_le hcobdd (hupper y hy)
  · refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
    rcases le_or_gt y 0 with hy0 | hy_pos
    · exact hy0.trans (Filter.le_limsup_of_frequently_le
        (Filter.Frequently.of_forall fun _ => by positivity) hbdd)
    · have hlt_rad : p.radius < ENNReal.ofReal y⁻¹ := by
        rw [hRad]
        exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hy_pos)).mpr (lt_inv_of_lt_inv₀ hy_pos hy)
      have hfreq := frequently_inv_pow_le_norm_coeff_of_radius_lt hlt_rad
      refine Filter.le_limsup_of_frequently_le ?_ hbdd
      refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ => ?_
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hpow : y ^ n ≤ ‖p.coeff n‖ := by simpa only [inv_inv] using hn
      calc
        y = (y ^ n) ^ (1 / (n : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le,
                mul_one_div_cancel hn_pos.ne', Real.rpow_one]
        _ ≤ ‖p.coeff n‖ ^ (1 / (n : ℝ)) :=
              Real.rpow_le_rpow (pow_nonneg hy_pos.le n) hpow (by positivity)

end ExponentialGrowth

section Pringsheim

/-- For a scalar power series `p` with nonnegative real coefficients `a n ≥ 0`, every term of the
re-centered series `p.changeOrigin x₀` at `0 ≤ x₀ < p.radius` dominates each individual binomial
contribution `C(k + l, l) * a (k + l) * x₀ ^ l`. -/
theorem le_norm_changeOrigin_ofScalars {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {x₀ : ℝ}
    (hx₀ : 0 ≤ x₀)
    (hx₀_lt : ENNReal.ofReal x₀ < (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius)
    (k l : ℕ) :
    ((k + l).choose l : ℝ) * a (k + l) * x₀ ^ l ≤
      ‖(FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).changeOrigin (x₀ : ℂ) k‖ := by
  set p := FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))
  have hx₀_rad : (‖(x₀ : ℂ)‖₊ : ℝ≥0∞) < (p.changeOriginSeries k).radius := by
    have hnorm : (‖(x₀ : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal x₀ := by
      simp [ENNReal.ofReal_eq_coe_nnreal hx₀, Real.nnNorm_of_nonneg hx₀]
    exact hnorm.symm ▸ hx₀_lt.trans_le (p.le_changeOriginSeries_radius k)
  have hsum := (p.changeOriginSeries k).hasSum (mem_eball_zero_iff.mpr hx₀_rad)
  have hterm : ∀ m : ℕ,
      (p.changeOriginSeries k m (fun _ => (x₀ : ℂ))) (fun _ => (1 : ℂ)) =
        ((((k + m).choose m : ℝ) * a (k + m) * x₀ ^ m : ℝ) : ℂ) := by
    intro m
    simp only [FormalMultilinearSeries.changeOriginSeries, sum_apply,
      FormalMultilinearSeries.changeOriginSeriesTerm_apply]
    have hsingle : ∀ s : { s : Finset (Fin (k + m)) // s.card = m },
        p (k + m) (s.val.piecewise (fun _ => (x₀ : ℂ)) (fun _ => (1 : ℂ))) =
          (a (k + m) : ℂ) * (x₀ : ℂ) ^ m := fun s => by
      simp [p, FormalMultilinearSeries.ofScalars, List.prod_ofFn, Finset.prod_piecewise, s.property]
    simp only [hsingle, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card { s : Finset (Fin (k + m)) // s.card = m } = (k + m).choose m := by
      rw [Fintype.card_subtype, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    push_cast
    ring
  have hsum_eval : HasSum (fun m : ℕ => ((((k + m).choose m : ℝ) * a (k + m) * x₀ ^ m : ℝ) : ℂ))
      ((p.changeOrigin (x₀ : ℂ) k) (fun _ => (1 : ℂ))) := by
    rw [FormalMultilinearSeries.changeOrigin]
    simpa only [hterm] using hasSum_apply hsum (fun _ => (1 : ℂ))
  have hsum_re := Complex.reCLM.hasSum hsum_eval
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hsum_re
  have hle_re : ((k + l).choose l : ℝ) * a (k + l) * x₀ ^ l ≤
      ((p.changeOrigin (x₀ : ℂ) k) (fun _ => (1 : ℂ))).re := by
    rw [← hsum_re.tsum_eq]
    exact hsum_re.summable.le_tsum l fun m _ => by positivity [ha (k + m)]
  exact hle_re.trans <| (Complex.re_le_norm _).trans <| by simp

/-- **Pringsheim's Theorem**: let `a : ℕ → ℝ` satisfy `a n ≥ 0` for all `n`, and let `f` be
represented on `Metric.ball 0 R` by `∑ a_n z^n` with finite positive radius of convergence
`R` (`p.radius = ENNReal.ofReal R`). Then `f` admits no analytic continuation to any open disk
`Metric.ball (R : ℂ) δ` (`δ > 0`). -/
theorem pringsheim_no_analytic_continuation {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {R : ℝ}
    (hRad : (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius = ENNReal.ofReal R)
    {f g : ℂ → ℂ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)) 0
      (ENNReal.ofReal R))
    {δ : ℝ} (hδ : 0 < δ) (hg : AnalyticOnNhd ℂ g (ball (R : ℂ) δ))
    (heq : EqOn g f (ball (0 : ℂ) R ∩ ball (R : ℂ) δ)) : False := by
  set p := FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))
  have hR : 0 < R := ENNReal.ofReal_pos.mp hf.r_pos
  set h : ℝ := min (R / 2) (δ / 3)
  have hh_pos : 0 < h := lt_min (half_pos hR) (div_pos hδ (by norm_num))
  have hh_R : h ≤ R / 2 := min_le_left _ _
  have hh_δ : h ≤ δ / 3 := min_le_right _ _
  set x₀ : ℝ := R - h
  have hx₀_pos : 0 < x₀ := by linarith
  have hx₀_lt : x₀ < R := by linarith
  let y : ℝ≥0 := ⟨3 * h / 2, by positivity⟩
  let r' : ℝ≥0 := ⟨7 * h / 4, by positivity⟩
  have hxR : dist (x₀ : ℂ) (R : ℂ) = h := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show x₀ - R = -h by ring, abs_neg, abs_of_pos hh_pos]
  have hsub : closedBall (x₀ : ℂ) (r' : ℝ) ⊆ ball (R : ℂ) δ := fun z hz =>
    mem_ball.mpr (by
      linarith [dist_triangle z (x₀ : ℂ) (R : ℂ), mem_closedBall.mp hz, hxR,
        show (r' : ℝ) = 7 * h / 4 from rfl])
  have hg_ps : HasFPowerSeriesOnBall g (cauchyPowerSeries g (x₀ : ℂ) r') (x₀ : ℂ) r' :=
    (hg.differentiableOn.mono hsub).hasFPowerSeriesOnBall
      (NNReal.coe_pos.mp (show (0 : ℝ) < 7 * h / 4 by positivity))
  have hx₀_eNorm : (‖(x₀ : ℂ)‖₊ : ℝ≥0∞) < ENNReal.ofReal R := by
    rw [ENNReal.ofReal_eq_coe_nnreal hR.le]
    exact ENNReal.coe_lt_coe.mpr (by simpa [Real.nnNorm_of_nonneg hx₀_pos.le] using hx₀_lt)
  have hf_ps := hf.changeOrigin hx₀_eNorm
  rw [zero_add] at hf_ps
  have hx₀_mem : (x₀ : ℂ) ∈ ball (0 : ℂ) R ∩ ball (R : ℂ) δ :=
    ⟨mem_ball_zero_iff.mpr (by simpa [abs_of_pos hx₀_pos] using hx₀_lt),
      mem_ball.mpr (by linarith [hxR])⟩
  have hq_eq : cauchyPowerSeries g (x₀ : ℂ) r' = p.changeOrigin (x₀ : ℂ) :=
    hg_ps.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hf_ps.hasFPowerSeriesAt
      (Filter.eventually_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds hx₀_mem) heq)
  have hy_lt : (y : ℝ≥0∞) < (p.changeOrigin (x₀ : ℂ)).radius :=
    hq_eq ▸ (ENNReal.coe_lt_coe.mpr (show y < r' by
      exact_mod_cast (by linarith : (3 * h / 2 : ℝ) < 7 * h / 4))).trans_le hg_ps.r_le
  have hsum_q := (p.changeOrigin (x₀ : ℂ)).summable_norm_mul_pow hy_lt
  have hbound : ∀ n : ℕ, ‖p n‖ * (x₀ + (y : ℝ)) ^ n ≤
      ∑' k : ℕ, ‖p.changeOrigin (x₀ : ℂ) k‖ * (y : ℝ) ^ k := fun n => by
    have hpn : ‖p n‖ = a n := by
      rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, FormalMultilinearSeries.coeff_ofScalars,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha n)]
    rw [hpn, add_comm x₀ (y : ℝ), add_pow, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk => ?_).trans
      (hsum_q.sum_le_tsum (Finset.range (n + 1)) fun k _ => by positivity)
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hterm := le_norm_changeOrigin_ofScalars ha hx₀_pos.le
      (hRad ▸ (ENNReal.ofReal_lt_ofReal_iff hR).mpr hx₀_lt) k (n - k)
    rw [Nat.add_sub_of_le hkn, Nat.choose_symm hkn] at hterm
    linarith [mul_le_mul_of_nonneg_right hterm (pow_nonneg y.coe_nonneg k)]
  have hrad_ge : ENNReal.ofReal (x₀ + (y : ℝ)) ≤ p.radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    exact p.le_radius_of_bound _ (r := ⟨x₀ + y, by positivity⟩) hbound
  have hle : x₀ + (y : ℝ) ≤ R := (ENNReal.ofReal_le_ofReal_iff hR.le).mp (hRad ▸ hrad_ge)
  linarith [show (y : ℝ) = 3 * h / 2 from rfl]

/-- **Pringsheim's Theorem (`AnalyticAt` form)**: a function represented on `Metric.ball 0 R` by a
nonnegative-coefficient power series of radius `R` is not analytic at `R`. -/
theorem pringsheim_not_analyticAt {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {R : ℝ}
    (hRad : (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)).radius = ENNReal.ofReal R)
    {f : ℂ → ℂ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ fun n => (a n : ℂ)) 0
      (ENNReal.ofReal R)) :
    ¬ AnalyticAt ℂ f (R : ℂ) := by
  intro han
  obtain ⟨δ, hδ, hg⟩ := han.exists_ball_analyticOnNhd
  exact pringsheim_no_analytic_continuation ha hRad hf hδ hg (fun _ _ => rfl)

end Pringsheim

/-! ### Boundary and non-vacuity checks -/

private example (n : ℕ) :
    ‖(FormalMultilinearSeries.ofScalars ℂ (fun _ : ℕ => (1 : ℂ))).coeff n‖ ≤
      2 / (1 / 2 : ℝ) ^ n := by
  have hp := Complex.one_div_one_sub_hasFPowerSeriesOnBall_zero
  have hf_diff : DifferentiableOn ℂ (fun z : ℂ => 1 / (1 - z)) (ball 0 1) :=
    (differentiableOn_const 1).div ((differentiableOn_const 1).sub differentiableOn_id)
      fun w hw => sub_ne_zero.mpr fun h => by
        have hlt := mem_ball_zero_iff.mp hw
        rw [← h, norm_one] at hlt
        linarith
  have hf : DiffContOnCl ℂ (fun z : ℂ => 1 / (1 - z)) (ball 0 (1 / 2)) :=
    hf_diff.diffContOnCl_ball (closedBall_subset_ball (by norm_num))
  refine norm_coeff_le_div_pow (f := fun z : ℂ => 1 / (1 - z)) (by norm_num) hf
    (by simpa [Pi.one_def] using hp.hasFPowerSeriesAt) (fun z hz => ?_) n
  have hnorm : ‖z‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hz
  have hsub : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, hnorm] at this
    linarith
  rw [one_div, norm_inv]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

private example : ¬ AnalyticAt ℂ (fun z : ℂ => 1 / (1 - z)) (1 : ℂ) := by
  have hp := Complex.one_div_one_sub_hasFPowerSeriesOnBall_zero
  have hrad : (FormalMultilinearSeries.ofScalars ℂ fun _ : ℕ => ((1 : ℝ) : ℂ)).radius =
      ENNReal.ofReal 1 := by
    simpa [ENNReal.ofReal_one] using
      FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto ℂ (fun _ => (1 : ℂ))
        (r := (1 : ℝ≥0)) one_ne_zero (by simp)
  exact pringsheim_not_analyticAt (a := fun _ => (1 : ℝ)) (fun _ => zero_le_one) hrad
    (by simpa [ENNReal.ofReal_one, Pi.one_def] using hp)

-- Negative check: without `∀ n, 0 ≤ a n`, `(1 + z)⁻¹` has radius `1` yet is analytic at `z = 1`.
private example : AnalyticAt ℂ (fun z : ℂ => 1 / (1 + z)) (1 : ℂ) := by
  exact analyticAt_const.div (analyticAt_const.add analyticAt_id) (by norm_num)

end Cslib.Combinatorics.Analytic
