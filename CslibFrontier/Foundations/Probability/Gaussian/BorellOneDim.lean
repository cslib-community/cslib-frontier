/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Borell
import CslibFrontier.Foundations.Probability.Gaussian.NoiseSemigroup
import CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Borell's Isoperimetric Theorem: the one-dimensional Two-Function Borell inequality

`CslibFrontier.Foundations.Probability.Gaussian.Borell` reduces the Two-Function Borell
inequality `E[Λ_ρ(f z, g z')] ≤ Λ_ρ(E f, E g)` in every finite dimension, and with it Borell's
Isoperimetric Theorem, to the case of one coordinate, which it takes as the hypothesis
`TwoFunctionBorellInequality ρ (Fin 1)`. This file proves that hypothesis for `0 ≤ ρ ≤ 1` by the
Ornstein–Uhlenbeck semigroup argument of Mossel and Neeman [MosselNeeman2015], so the reductions
become unconditional theorems.

Deviation from `[MosselNeeman2015]`: Mossel and Neeman treat `0 < ρ < 1` directly on `ℝⁿ`, whereas
here the semigroup proof handles dimension one (`0 < ρ < 1`), O'Donnell's Exercise 11.27
tensorization (`Borell.lean`) extends it to all finite `ι`, and `ρ = 0, 1` come from
`twoFunctionBorellInequality_zero` and `twoFunctionBorellInequality_one`.

The hypothesis `0 ≤ ρ` is needed: for `ρ = -1/2` and two opposite half-lines of Gaussian measure
`1/2`, the two-set probability is `1/3` while `Λ_ρ(1/2, 1/2) = 1/6`.

## Main results

* `ProbabilityTheory.twoFunctionBorellInequality_fin_one`: the Two-Function Borell inequality in
  dimension one, for `0 ≤ ρ ≤ 1`.
* `ProbabilityTheory.twoFunctionBorellInequality_of_nonneg`,
  `ProbabilityTheory.twoSetBorellInequality_of_nonneg`: the two-function and two-set inequalities
  in every finite dimension.
* `ProbabilityTheory.gaussianNoiseStability_le_gaussianQuadrant`,
  `ProbabilityTheory.gaussianNoiseStability_le_gaussianQuadrant_of_ae`: Borell's Isoperimetric
  Theorem `Stab_ρ[f] ≤ Λ_ρ(E f, E f)` for `[0, 1]`-valued `f` on `ℝ^n`.
* `ProbabilityTheory.gaussianNoiseStability_le_of_integral_eq_half`: the case `E f = 1/2`,
  `Stab_ρ[f] ≤ 1/2 - arccos ρ / (2π)`.

## Proof outline

Write `U_t h (x) = E[h(t x + √(1 - t²) z)]` for the one-dimensional Gaussian noise operator, and
let `(x, y)` be a `ρ`-correlated Gaussian pair with `0 < ρ < 1`.

* *Step A (regular functions).* For `h, k : ℝ → [ε, 1 - ε]` with bounded first and second
  derivatives, `R(t) = E[Λ_ρ(U_t h (x), U_t k (y))]` is continuous on `[0, 1]` with
  `R(1) = E[Λ_ρ(h x, k y)]` and `R(0) = Λ_ρ(E h, E k)`. On `(0, 1)` it is differentiable:
  `∂ₜ U_t h (x) = x U_t h' (x) - t U_t h'' (x)` by Stein's lemma, and a Gaussian integration by
  parts in each coordinate of `(x, y)` gives `R'(t) = t E[v ⬝ᵥ (H_ρ Λ_ρ) v]` with
  `v = (U_t h' (x), U_t k' (y))` and `H_ρ Λ_ρ` the `ρ`-Hessian at `(U_t h (x), U_t k (y))`. The
  quadratic form is nonpositive (`dotProduct_mulVec_rhoHessian_gaussianQuadrant_nonpos`), so `R`
  is antitone and `R(1) ≤ R(0)`.
* *Step B (measurable functions).* For measurable `f, g : ℝ → [ε, 1 - ε]`, the functions `U_r f`
  and `U_r g` with `0 < r < 1` are regular (differentiate the Gaussian density under the
  integral), have the same means as `f` and `g`, and converge to them in `L¹` as `r → 1⁻`
  (`tendsto_eLpNorm_gaussianNoiseOp_sub`); since `Λ_ρ` is `1`-Lipschitz in each argument, Step A
  passes to the limit. Finally `[0, 1]`-valued functions are approximated uniformly by
  `ε + (1 - 2ε) f`.

## References

* [E. Mossel and J. Neeman, *Robust optimality of Gaussian noise stability*][MosselNeeman2015]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

/-! ### The one-dimensional Ornstein–Uhlenbeck average -/

/-- `ouAvg t h x = E[h (t x + √(1 - t²) z)]` for a standard Gaussian `z`: the Gaussian noise
operator `gaussianNoiseOp t` in one dimension, written on `ℝ` so that it can be differentiated in
`x` and in `t` with `deriv`. -/
private noncomputable def ouAvg (t : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, h (t * x + √(1 - t ^ 2) * z) ∂gaussianReal 0 1

private theorem hasDerivAt_sqrt_one_sub_sq {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun τ : ℝ => √(1 - τ ^ 2)) (-(t / √(1 - t ^ 2))) t := by
  have hpos : 0 < 1 - t ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one t).2 ht)
  have hs : √(1 - t ^ 2) ≠ 0 := (sqrt_pos.2 hpos).ne'
  have h1 : HasDerivAt (fun τ : ℝ => 1 - τ ^ 2) (-(2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_sub 1)
  have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp t h1
  refine h2.congr_deriv ?_
  field_simp

private theorem measurable_comp_affine {h : ℝ → ℝ} (hm : Measurable h) (a b : ℝ) :
    Measurable fun z : ℝ => h (a + b * z) :=
  hm.comp (by fun_prop)

private theorem integrable_comp_affine {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) (a b : ℝ) :
    Integrable (fun z : ℝ => h (a + b * z)) (gaussianReal 0 1) :=
  Integrable.of_bound (measurable_comp_affine hm a b).aestronglyMeasurable C
    (ae_of_all _ fun z => by simpa using hC _)

private theorem integrable_abs_gaussianReal :
    Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) := by
  simpa using (integrable_eval_gaussianReal (μ := 0) (v := 1) Polynomial.X).abs

private theorem abs_ouAvg_le {h : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |h x| ≤ C) (t x : ℝ) :
    |ouAvg t h x| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
    (f := fun z => h (t * x + √(1 - t ^ 2) * z)) (C := C)
    (ae_of_all _ fun z => by simpa using hC _)
  simpa [ouAvg] using this

private theorem ouAvg_mem_Icc {h : ℝ → ℝ} (hm : Measurable h) {a b : ℝ}
    (hI : ∀ x, h x ∈ Icc a b) (t x : ℝ) : ouAvg t h x ∈ Icc a b := by
  have hC : ∀ y, |h y| ≤ max |a| |b| := fun y => abs_le_max_abs_abs (hI y).1 (hI y).2
  have hint := integrable_comp_affine hm hC (t * x) √(1 - t ^ 2)
  constructor
  · have := integral_mono (μ := gaussianReal 0 1) (integrable_const a) hint fun z => (hI _).1
    simpa [ouAvg] using this
  · have := integral_mono (μ := gaussianReal 0 1) hint (integrable_const b) fun z => (hI _).2
    simpa [ouAvg] using this

/-- Differentiating `ouAvg t h` in the space variable: `(U_t h)' = t U_t h'`. -/
private theorem hasDerivAt_ouAvg {h : ℝ → ℝ} {C : ℝ} (hd : Differentiable ℝ h)
    (hc : Continuous (deriv h)) (hb : ∀ x, |deriv h x| ≤ C) (hh : ∀ x, |h x| ≤ C) (t x : ℝ) :
    HasDerivAt (ouAvg t h) (t * ouAvg t (deriv h) x) x := by
  have hm : Measurable h := hd.continuous.measurable
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun y z => h (t * y + √(1 - t ^ 2) * z))
    (F' := fun y z => t * deriv h (t * y + √(1 - t ^ 2) * z)) (x₀ := x)
    (bound := fun _ => |t| * C) (s := univ) univ_mem
    (Eventually.of_forall fun y => (measurable_comp_affine hm _ _).aestronglyMeasurable)
    (integrable_comp_affine hm hh _ _)
    ((measurable_comp_affine hc.measurable _ _).const_mul t).aestronglyMeasurable
    (ae_of_all _ fun z y _ => by
      rw [norm_mul, norm_eq_abs, norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg t))
    (integrable_const _)
    (ae_of_all _ fun z y _ => by
      have h1 : HasDerivAt (fun y : ℝ => t * y + √(1 - t ^ 2) * z) t y := by
        simpa using ((hasDerivAt_id y).const_mul t).add_const (√(1 - t ^ 2) * z)
      exact ((hd _).hasDerivAt.comp y h1).congr_deriv (mul_comm _ _))).2
  have e1 : (fun y => ∫ z, h (t * y + √(1 - t ^ 2) * z) ∂gaussianReal 0 1) = ouAvg t h := rfl
  have e2 : ∫ z, t * deriv h (t * x + √(1 - t ^ 2) * z) ∂gaussianReal 0 1 =
      t * ouAvg t (deriv h) x := integral_const_mul _ _
  rw [← e1, ← e2]
  exact key

/-- Differentiating `ouAvg t h x` in the time variable: for `0 < t < 1`,
`∂ₜ (U_t h)(x) = x U_t h'(x) - t U_t h''(x)`, by Stein's lemma. -/
private theorem hasDerivAt_ouAvg_left {h : ℝ → ℝ} {C : ℝ} (hd : Differentiable ℝ h)
    (hd' : Differentiable ℝ (deriv h)) (hc : Continuous (deriv (deriv h)))
    (hb : ∀ x, |deriv h x| ≤ C) (hb' : ∀ x, |deriv (deriv h) x| ≤ C)
    (hh : ∀ x, |h x| ≤ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (x : ℝ) :
    HasDerivAt (fun τ => ouAvg τ h x)
      (x * ouAvg t (deriv h) x - t * ouAvg t (deriv (deriv h)) x) t := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hh 0)
  have hm : Measurable h := hd.continuous.measurable
  have hm' : Measurable (deriv h) := hd'.continuous.measurable
  set u : ℝ := (1 + t) / 2 with hu
  have hu1 : u < 1 := by rw [hu]; linarith
  have htu : t < u := by rw [hu]; linarith
  have hσu : 0 < √(1 - u ^ 2) := sqrt_pos.2 (by nlinarith)
  have hσt : 0 < √(1 - t ^ 2) := sqrt_pos.2 (by nlinarith)
  have hbound : ∀ z : ℝ, ∀ τ ∈ Ioo 0 u,
      ‖deriv h (τ * x + √(1 - τ ^ 2) * z) * (x - τ / √(1 - τ ^ 2) * z)‖ ≤
        C * (|x| + (√(1 - u ^ 2))⁻¹ * |z|) := by
    intro z τ hτ
    have hστ : √(1 - u ^ 2) ≤ √(1 - τ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [hτ.1, hτ.2])
    have hratio : |τ / √(1 - τ ^ 2)| ≤ (√(1 - u ^ 2))⁻¹ := by
      rw [abs_of_nonneg (div_nonneg hτ.1.le (Real.sqrt_nonneg _)), div_eq_mul_inv]
      calc τ * (√(1 - τ ^ 2))⁻¹ ≤ 1 * (√(1 - u ^ 2))⁻¹ :=
            mul_le_mul (by linarith [hτ.2]) (inv_anti₀ hσu hστ) (by positivity) zero_le_one
        _ = (√(1 - u ^ 2))⁻¹ := one_mul _
    rw [norm_mul, norm_eq_abs, norm_eq_abs]
    refine mul_le_mul (hb _) ?_ (abs_nonneg _) hC
    calc |x - τ / √(1 - τ ^ 2) * z| ≤ |x| + |τ / √(1 - τ ^ 2) * z| := abs_sub _ _
      _ = |x| + |τ / √(1 - τ ^ 2)| * |z| := by rw [abs_mul]
      _ ≤ |x| + (√(1 - u ^ 2))⁻¹ * |z| := by
          gcongr
  have hderiv : ∀ z : ℝ, ∀ τ ∈ Ioo 0 u,
      HasDerivAt (fun τ => h (τ * x + √(1 - τ ^ 2) * z))
        (deriv h (τ * x + √(1 - τ ^ 2) * z) * (x - τ / √(1 - τ ^ 2) * z)) τ := by
    intro z τ hτ
    have hτ1 : |τ| < 1 := abs_lt.2 ⟨by linarith [hτ.1], hτ.2.trans hu1⟩
    have h1 : HasDerivAt (fun τ : ℝ => τ * x + √(1 - τ ^ 2) * z)
        (1 * x + -(τ / √(1 - τ ^ 2)) * z) τ :=
      ((hasDerivAt_id τ).mul_const x).add ((hasDerivAt_sqrt_one_sub_sq hτ1).mul_const z)
    exact ((hd _).hasDerivAt.comp τ h1).congr_deriv (by ring)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun τ z => h (τ * x + √(1 - τ ^ 2) * z))
    (F' := fun τ z => deriv h (τ * x + √(1 - τ ^ 2) * z) * (x - τ / √(1 - τ ^ 2) * z))
    (x₀ := t) (bound := fun z => C * (|x| + (√(1 - u ^ 2))⁻¹ * |z|)) (s := Ioo 0 u)
    (Ioo_mem_nhds ht0 htu)
    (Eventually.of_forall fun τ => (measurable_comp_affine hm _ _).aestronglyMeasurable)
    (integrable_comp_affine hm hh _ _)
    ((measurable_comp_affine hm' _ _).mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ hbound)
    (((integrable_const |x|).add (integrable_abs_gaussianReal.const_mul _)).const_mul C)
    (ae_of_all _ hderiv)).2
  -- Stein's lemma turns the `z`-weighted average of `h'` into an average of `h''`.
  have hstein : ∫ z, z * deriv h (t * x + √(1 - t ^ 2) * z) ∂gaussianReal 0 1 =
      √(1 - t ^ 2) * ouAvg t (deriv (deriv h)) x := by
    have hzf : Integrable (fun z : ℝ => (z - 0) * deriv h (t * x + √(1 - t ^ 2) * z))
        (gaussianReal 0 1) := by
      refine (integrable_abs_gaussianReal.const_mul C).mono'
        ((by fun_prop : Measurable fun z : ℝ => z - 0).mul
          (measurable_comp_affine hm' _ _)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [norm_mul, norm_eq_abs, norm_eq_abs, sub_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg z)
    have := integral_sub_mul_gaussianReal (μ := 0) (v := 1)
      (f := fun z => deriv h (t * x + √(1 - t ^ 2) * z))
      (f' := fun z => √(1 - t ^ 2) * deriv (deriv h) (t * x + √(1 - t ^ 2) * z))
      (fun z => by
        have h1 : HasDerivAt (fun z : ℝ => t * x + √(1 - t ^ 2) * z) √(1 - t ^ 2) z := by
          simpa using ((hasDerivAt_id z).const_mul √(1 - t ^ 2)).const_add (t * x)
        exact ((hd' _).hasDerivAt.comp z h1).congr_deriv (mul_comm _ _))
      (integrable_comp_affine hm' hb _ _) hzf
      ((integrable_comp_affine hc.measurable hb' _ _).const_mul _)
    simp only [sub_zero, NNReal.coe_one, one_mul] at this
    rw [this, integral_const_mul]
    rfl
  have hval : ∫ z, deriv h (t * x + √(1 - t ^ 2) * z) * (x - t / √(1 - t ^ 2) * z)
      ∂gaussianReal 0 1 = x * ouAvg t (deriv h) x - t * ouAvg t (deriv (deriv h)) x := by
    have hi1 : Integrable (fun z : ℝ => x * deriv h (t * x + √(1 - t ^ 2) * z))
        (gaussianReal 0 1) := (integrable_comp_affine hm' hb _ _).const_mul _
    have hi2 : Integrable (fun z : ℝ => t / √(1 - t ^ 2) *
        (z * deriv h (t * x + √(1 - t ^ 2) * z))) (gaussianReal 0 1) := by
      refine Integrable.const_mul ?_ _
      refine (integrable_abs_gaussianReal.const_mul C).mono'
        (measurable_id.mul (measurable_comp_affine hm' _ _)).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      rw [norm_mul, norm_eq_abs, norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg z)
    have hsplit : (fun z : ℝ => deriv h (t * x + √(1 - t ^ 2) * z) *
        (x - t / √(1 - t ^ 2) * z)) = fun z => x * deriv h (t * x + √(1 - t ^ 2) * z) -
          t / √(1 - t ^ 2) * (z * deriv h (t * x + √(1 - t ^ 2) * z)) := by
      funext z; ring
    rw [hsplit, integral_sub hi1 hi2, integral_const_mul, integral_const_mul, hstein]
    have e : ∫ z, deriv h (t * x + √(1 - t ^ 2) * z) ∂gaussianReal 0 1 =
        ouAvg t (deriv h) x := rfl
    rw [e]
    field_simp
  rw [← hval]
  exact key

/-! ### Mean preservation, `L¹` convergence, and the transfer to `Fin 1` -/

/-- `ouAvg t f` is measurable for measurable `f`. -/
private theorem measurable_ouAvg {f : ℝ → ℝ} (hm : Measurable f) (t : ℝ) :
    Measurable (ouAvg t f) :=
  (hm.comp (by fun_prop : Measurable fun p : ℝ × ℝ => t * p.1 + √(1 - t ^ 2) * p.2)
    ).stronglyMeasurable.integral_prod_right'.measurable

/-- The Ornstein–Uhlenbeck average preserves the Gaussian mean. -/
private theorem integral_ouAvg {f : ℝ → ℝ} (hm : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M)
    {r : ℝ} (hr : |r| ≤ 1) :
    ∫ x, ouAvg r f x ∂gaussianReal 0 1 = ∫ x, f x ∂gaussianReal 0 1 := by
  have hT : Measurable fun g : ℝ × ℝ => (g.1, r * g.1 + √(1 - r ^ 2) * g.2) := by fun_prop
  have hint : Integrable (fun p : ℝ × ℝ => f (r * p.1 + √(1 - r ^ 2) * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound (hm.comp (by fun_prop)).aestronglyMeasurable M
      (ae_of_all _ fun p => by simpa using hb _)
  calc ∫ x, ouAvg r f x ∂gaussianReal 0 1
      = ∫ p, f (r * p.1 + √(1 - r ^ 2) * p.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) :=
        (integral_prod _ hint).symm
    _ = ∫ q, f q.2 ∂correlatedGaussian r := by
        rw [correlatedGaussian_def]
        exact (integral_map hT.aemeasurable (f := fun q : ℝ × ℝ => f q.2)
          (hm.comp measurable_snd).aestronglyMeasurable).symm
    _ = ∫ y, f y ∂(correlatedGaussian r).map Prod.snd :=
        (integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ x, f x ∂gaussianReal 0 1 := by rw [correlatedGaussian_map_snd hr]

/-- The identification `(Fin 1 → ℝ) ≃ᵐ ℝ` carries the one-dimensional standard Gaussian product
measure to the standard Gaussian on the line. -/
private theorem measurePreserving_funUnique_fin_one :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) (gaussianReal 0 1) := by
  convert measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)

/-- In one dimension the Gaussian noise operator is `ouAvg`. -/
private theorem gaussianNoiseOp_comp_funUnique (f : ℝ → ℝ) (r : ℝ) (z : Fin 1 → ℝ) :
    gaussianNoiseOp r (f ∘ MeasurableEquiv.funUnique (Fin 1) ℝ) z =
      ouAvg r f (MeasurableEquiv.funUnique (Fin 1) ℝ z) :=
  measurePreserving_funUnique_fin_one.integral_comp'
    fun y => f (r * MeasurableEquiv.funUnique (Fin 1) ℝ z + √(1 - r ^ 2) * y)

/-- `ouAvg r f → f` in `L¹(γ)` as `r → 1⁻`, for bounded measurable `f`. -/
private theorem tendsto_integral_abs_ouAvg_sub {f : ℝ → ℝ} (hm : Measurable f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) :
    Tendsto (fun r => ∫ x, |ouAvg r f x - f x| ∂gaussianReal 0 1) (𝓝[<] 1) (𝓝 0) := by
  have he := measurePreserving_funUnique_fin_one
  have hF : Integrable (f ∘ MeasurableEquiv.funUnique (Fin 1) ℝ)
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) :=
    Integrable.of_bound (hm.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable M
      (ae_of_all _ fun z => by simpa using hb _)
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_eLpNorm_gaussianNoiseOp_sub hF)
  rw [ENNReal.toReal_zero] at h0
  refine h0.congr fun r => ?_
  have hcomp : gaussianNoiseOp r (f ∘ MeasurableEquiv.funUnique (Fin 1) ℝ) -
      f ∘ MeasurableEquiv.funUnique (Fin 1) ℝ =
        (fun x => ouAvg r f x - f x) ∘ MeasurableEquiv.funUnique (Fin 1) ℝ := by
    funext z
    simp only [Pi.sub_apply, Function.comp_apply, gaussianNoiseOp_comp_funUnique]
  have hmeas : AEStronglyMeasurable (fun x => ouAvg r f x - f x) (gaussianReal 0 1) :=
    ((measurable_ouAvg hm r).sub hm).aestronglyMeasurable
  change (eLpNorm _ 1 _).toReal = ∫ x, ‖ouAvg r f x - f x‖ ∂gaussianReal 0 1
  have h1 := eLpNorm_comp_measurePreserving (p := 1) hmeas he
  rw [hcomp, h1, eLpNorm_one_eq_lintegral_eNorm hmeas]
  exact (integral_norm_eq_lintegral_eNorm hmeas).symm

/-- The Two-Function Borell inequality on the real line gives the predicate
`TwoFunctionBorellInequality ρ (Fin 1)`. -/
private theorem twoFunctionBorellInequality_fin_one_of_real {ρ : ℝ}
    (h : ∀ f g : ℝ → ℝ, Measurable f → Measurable g → (∀ x, f x ∈ Icc 0 1) →
      (∀ x, g x ∈ Icc 0 1) →
      ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤
        gaussianQuadrant ρ (∫ x, f x ∂gaussianReal 0 1) (∫ x, g x ∂gaussianReal 0 1)) :
    TwoFunctionBorellInequality ρ (Fin 1) := by
  rw [twoFunctionBorellInequality_iff]
  intro F G hF hG hF01 hG01
  have he := measurePreserving_funUnique_fin_one
  set e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmap : (correlatedGaussianPi (Fin 1) ρ).map (MeasurableEquiv.prodCongr e e) =
      correlatedGaussian ρ := correlatedGaussianPi_map_eval (ι := Fin 1) ρ 0
  have key := h (F ∘ e.symm) (G ∘ e.symm) (hF.comp e.symm.measurable)
    (hG.comp e.symm.measurable) (fun x => hF01 _) (fun x => hG01 _)
  have hL : ∫ p, gaussianQuadrant ρ ((F ∘ e.symm) p.1) ((G ∘ e.symm) p.2)
      ∂correlatedGaussian ρ =
        ∫ p, gaussianQuadrant ρ (F p.1) (G p.2) ∂correlatedGaussianPi (Fin 1) ρ := by
    rw [← hmap, integral_map_equiv]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change gaussianQuadrant ρ (F (e.symm (e p.1))) (G (e.symm (e p.2))) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]
  have hF' : ∫ x, (F ∘ e.symm) x ∂gaussianReal 0 1 =
      ∫ z, F z ∂Measure.pi fun _ : Fin 1 => gaussianReal 0 1 :=
    (he.symm e).integral_comp' F
  have hG' : ∫ x, (G ∘ e.symm) x ∂gaussianReal 0 1 =
      ∫ z, G z ∂Measure.pi fun _ : Fin 1 => gaussianReal 0 1 :=
    (he.symm e).integral_comp' G
  rw [hL, hF', hG'] at key
  exact key

/-! ### Polynomially weighted Gaussian averages and smoothness of `ouAvg` -/

/-- `polyAvg F p u = E[F (u + z) p(z)]` for a standard Gaussian `z`: a Gaussian average of a
translate of `F`, weighted by a polynomial. Differentiating in `u` only changes the weight
(`hasDerivAt_polyAvg`), which is what makes `ouAvg r f` smooth for merely measurable `f`. -/
private noncomputable def polyAvg (F : ℝ → ℝ) (p : Polynomial ℝ) (u : ℝ) : ℝ :=
  ∫ z, F (u + z) * p.eval z ∂gaussianReal 0 1

/-- `polyAvg` as a Lebesgue integral in which `u` only enters through the Gaussian weight. -/
private theorem polyAvg_eq_integral (F : ℝ → ℝ) (p : Polynomial ℝ) (u : ℝ) :
    polyAvg F p u = ∫ w, F w * (φ (w - u) * p.eval (w - u)) := by
  rw [polyAvg, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_sub_right_eq_self _ u]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [smul_eq_mul, add_sub_cancel]
  ring

/-- A polynomial times `exp (-v² / 4)` is bounded. -/
private theorem exists_abs_eval_mul_exp_le (p : Polynomial ℝ) :
    ∃ C, ∀ v : ℝ, |p.eval v| * rexp (-v ^ 2 / 4) ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C₁, h₁⟩ := hp
    obtain ⟨C₂, h₂⟩ := hq
    refine ⟨C₁ + C₂, fun v => ?_⟩
    rw [Polynomial.eval_add]
    calc |p.eval v + q.eval v| * rexp (-v ^ 2 / 4)
        ≤ (|p.eval v| + |q.eval v|) * rexp (-v ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) (exp_pos _).le
      _ = |p.eval v| * rexp (-v ^ 2 / 4) + |q.eval v| * rexp (-v ^ 2 / 4) := add_mul _ _ _
      _ ≤ C₁ + C₂ := add_le_add (h₁ v) (h₂ v)
  | monomial n a =>
    refine ⟨|a| * (n.factorial * rexp 1), fun v => ?_⟩
    have h1 : |v| ^ n ≤ n.factorial * rexp |v| := by
      have := Real.pow_div_factorial_le_exp |v| (abs_nonneg v) n
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    have h2 : rexp |v| * rexp (-v ^ 2 / 4) ≤ rexp 1 := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [sq_nonneg (|v| - 2), sq_abs v]
    rw [Polynomial.eval_monomial, abs_mul, abs_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
    calc |v| ^ n * rexp (-v ^ 2 / 4) ≤ n.factorial * rexp |v| * rexp (-v ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = n.factorial * (rexp |v| * rexp (-v ^ 2 / 4)) := mul_assoc _ _ _
      _ ≤ n.factorial * rexp 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- The integrand of `polyAvg_eq_integral` is dominated by a fixed Gaussian, uniformly for `u`
within distance `1` of `u₀`. -/
private theorem exists_abs_mul_gaussianPDFReal_mul_eval_le {F : ℝ → ℝ} {M : ℝ}
    (hb : ∀ x, |F x| ≤ M) (q : Polynomial ℝ) :
    ∃ C, ∀ u₀ u w : ℝ, |u - u₀| < 1 →
      |F w * (φ (w - u) * q.eval (w - u))| ≤ C * rexp (-(1 / 8) * (w - u₀) ^ 2) := by
  obtain ⟨C, hC⟩ := exists_abs_eval_mul_exp_le q
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  refine ⟨M * ((√(2 * π))⁻¹ * (C * rexp (1 / 4))), fun u₀ u w hu => ?_⟩
  have hφ : φ (w - u) =
      (√(2 * π))⁻¹ * (rexp (-(w - u) ^ 2 / 4) * rexp (-(w - u) ^ 2 / 4)) := by
    rw [← Real.exp_add]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  have hexp : rexp (-(w - u) ^ 2 / 4) ≤ rexp (1 / 4) * rexp (-(1 / 8) * (w - u₀) ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := abs_lt.1 hu
    nlinarith [sq_nonneg (w - u₀ - 2 * (u - u₀)),
      mul_pos (by linarith [h1.2] : 0 < 1 - (u - u₀)) (by linarith [h1.1] : 0 < 1 + (u - u₀))]
  have h3 : |q.eval (w - u)| * rexp (-(w - u) ^ 2 / 4) * rexp (-(w - u) ^ 2 / 4) ≤
      C * (rexp (1 / 4) * rexp (-(1 / 8) * (w - u₀) ^ 2)) :=
    mul_le_mul (hC _) hexp (exp_pos _).le hC0
  rw [abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _), hφ]
  calc |F w| * ((√(2 * π))⁻¹ * (rexp (-(w - u) ^ 2 / 4) * rexp (-(w - u) ^ 2 / 4)) *
        |q.eval (w - u)|)
      = |F w| * ((√(2 * π))⁻¹ *
          (|q.eval (w - u)| * rexp (-(w - u) ^ 2 / 4) * rexp (-(w - u) ^ 2 / 4))) := by ring
    _ ≤ M * ((√(2 * π))⁻¹ * (C * (rexp (1 / 4) * rexp (-(1 / 8) * (w - u₀) ^ 2)))) :=
        mul_le_mul (hb w) (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity) hM
    _ = M * ((√(2 * π))⁻¹ * (C * rexp (1 / 4))) * rexp (-(1 / 8) * (w - u₀) ^ 2) := by ring

/-- **Differentiating a polynomially weighted Gaussian average**: for bounded measurable `F`,
`d/du E[F (u + z) p(z)] = E[F (u + z) (z p(z) - p'(z))]`. -/
private theorem hasDerivAt_polyAvg {F : ℝ → ℝ} (hm : Measurable F) {M : ℝ}
    (hb : ∀ x, |F x| ≤ M) (p : Polynomial ℝ) (u : ℝ) :
    HasDerivAt (polyAvg F p) (polyAvg F (Polynomial.X * p - Polynomial.derivative p) u) u := by
  obtain ⟨C₁, hC₁⟩ := exists_abs_mul_gaussianPDFReal_mul_eval_le hb p
  obtain ⟨C₂, hC₂⟩ := exists_abs_mul_gaussianPDFReal_mul_eval_le hb
    (Polynomial.X * p - Polynomial.derivative p)
  have hint : ∀ C : ℝ, Integrable fun w : ℝ => C * rexp (-(1 / 8) * (w - u) ^ 2) := fun C =>
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).comp_sub_right u).const_mul C
  have hmeas : ∀ (q : Polynomial ℝ) (y : ℝ),
      Measurable fun w => F w * (φ (w - y) * q.eval (w - y)) := fun q y =>
    hm.mul (((measurable_gaussianPDFReal 0 1).comp (measurable_id.sub_const y)).mul
      (q.continuous.measurable.comp (measurable_id.sub_const y)))
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y w => F w * (φ (w - y) * p.eval (w - y)))
    (F' := fun y w => F w *
      (φ (w - y) * (Polynomial.X * p - Polynomial.derivative p).eval (w - y)))
    (x₀ := u) (bound := fun w => C₂ * rexp (-(1 / 8) * (w - u) ^ 2))
    (s := Ioo (u - 1) (u + 1)) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun y => (hmeas p y).aestronglyMeasurable)
    ((hint C₁).mono' (hmeas p u).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [norm_eq_abs]
      exact hC₁ u u w (by simp)))
    (hmeas _ u).aestronglyMeasurable
    (ae_of_all _ fun w y hy => by
      rw [norm_eq_abs]
      exact hC₂ u y w (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩))
    (hint C₂)
    (ae_of_all _ fun w y _ => by
      have h1 : HasDerivAt (fun y : ℝ => w - y) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub w
      have hφ : HasDerivAt φ (-(w - y) * φ (w - y)) (w - y) := by
        simpa using hasDerivAt_gaussianPDFReal 0 1 (w - y)
      refine (((hφ.comp y h1).mul ((Polynomial.hasDerivAt p (w - y)).comp y h1)).const_mul
        (F w)).congr_deriv ?_
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X]
      ring)).2
  have e : polyAvg F p = fun y => ∫ w, F w * (φ (w - y) * p.eval (w - y)) :=
    funext (polyAvg_eq_integral F p)
  rw [e, polyAvg_eq_integral]
  exact key

/-- The chain rule for `hasDerivAt_polyAvg` along `y ↦ c y`. -/
private theorem hasDerivAt_polyAvg_comp_mul {F : ℝ → ℝ} (hm : Measurable F) {M : ℝ}
    (hb : ∀ x, |F x| ≤ M) (p : Polynomial ℝ) (c x : ℝ) :
    HasDerivAt (fun y => polyAvg F p (c * y))
      (c * polyAvg F (Polynomial.X * p - Polynomial.derivative p) (c * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => c * y) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  exact ((hasDerivAt_polyAvg hm hb p (c * x)).comp x h1).congr_deriv (mul_comm _ _)

/-- A polynomially weighted Gaussian average of a bounded function is bounded. -/
private theorem abs_polyAvg_le {F : ℝ → ℝ} {M : ℝ} (hb : ∀ x, |F x| ≤ M) (p : Polynomial ℝ)
    (u : ℝ) : |polyAvg F p u| ≤ M * ∫ z, |p.eval z| ∂gaussianReal 0 1 :=
  calc |polyAvg F p u| = ‖∫ z, F (u + z) * p.eval z ∂gaussianReal 0 1‖ := rfl
    _ ≤ ∫ z, M * |p.eval z| ∂gaussianReal 0 1 :=
        norm_integral_le_of_norm_le ((integrable_eval_gaussianReal p).abs.const_mul M)
          (ae_of_all _ fun z => by
            rw [norm_mul, norm_eq_abs, norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _))
    _ = M * ∫ z, |p.eval z| ∂gaussianReal 0 1 := integral_const_mul _ _

/-- **Smoothing**: for bounded measurable `f` and `0 < r < 1`, the Ornstein–Uhlenbeck average
`ouAvg r f` is twice differentiable with a continuous second derivative, and its first two
derivatives are bounded. -/
private theorem nice_ouAvg {f : ℝ → ℝ} (hm : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C, Differentiable ℝ (ouAvg r f) ∧ Differentiable ℝ (deriv (ouAvg r f)) ∧
      Continuous (deriv (deriv (ouAvg r f))) ∧ (∀ x, |deriv (ouAvg r f) x| ≤ C) ∧
      ∀ x, |deriv (deriv (ouAvg r f)) x| ≤ C := by
  have hσ : 0 < √(1 - r ^ 2) := sqrt_pos.2 (by nlinarith)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  set σ := √(1 - r ^ 2)
  set c := r / σ with hc
  set F : ℝ → ℝ := fun w => f (σ * w)
  have hmF : Measurable F := hm.comp (measurable_const_mul σ)
  have hbF : ∀ x, |F x| ≤ M := fun x => hb _
  set p₁ : Polynomial ℝ := Polynomial.X * 1 - Polynomial.derivative 1
  set p₂ : Polynomial ℝ := Polynomial.X * p₁ - Polynomial.derivative p₁
  have h := hasDerivAt_polyAvg_comp_mul hmF hbF
  have hI : ∀ p : Polynomial ℝ, 0 ≤ M * ∫ z, |p.eval z| ∂gaussianReal 0 1 := fun p =>
    mul_nonneg hM (integral_nonneg fun z => abs_nonneg _)
  have e0 : ouAvg r f = fun x => polyAvg F 1 (c * x) := by
    funext x
    change ∫ z, f (r * x + σ * z) ∂gaussianReal 0 1 =
      ∫ z, F (c * x + z) * Polynomial.eval z 1 ∂gaussianReal 0 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change f (r * x + σ * z) = f (σ * (c * x + z)) * Polynomial.eval z 1
    rw [Polynomial.eval_one, mul_one]
    congr 1
    rw [hc]
    field_simp
  have e1 : deriv (ouAvg r f) = fun x => c * polyAvg F p₁ (c * x) := by
    rw [e0]
    exact funext fun x => (h 1 c x).deriv
  have e2 : deriv (deriv (ouAvg r f)) = fun x => c * (c * polyAvg F p₂ (c * x)) := by
    rw [e1]
    exact funext fun x => ((h p₁ c x).const_mul c).deriv
  refine ⟨|c| * (M * ∫ z, |p₁.eval z| ∂gaussianReal 0 1) +
    |c| * (|c| * (M * ∫ z, |p₂.eval z| ∂gaussianReal 0 1)), ?_, ?_, ?_, fun x => ?_, fun x => ?_⟩
  · rw [e0]
    exact fun x => (h 1 c x).differentiableAt
  · rw [e1]
    exact fun x => ((h p₁ c x).const_mul c).differentiableAt
  · rw [e2]
    exact continuous_iff_continuousAt.2 fun x =>
      (((h p₂ c x).const_mul c).const_mul c).continuousAt
  · rw [e1, abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_polyAvg_le hbF p₁ _) (abs_nonneg c)).trans
      (le_add_of_nonneg_right (mul_nonneg (abs_nonneg c) (mul_nonneg (abs_nonneg c) (hI p₂))))
  · rw [e2, abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_polyAvg_le hbF p₂ _)
      (abs_nonneg c)) (abs_nonneg c)).trans
      (le_add_of_nonneg_left (mul_nonneg (abs_nonneg c) (hI p₁)))

/-! ### Bounded measurable functions -/

/-- `BM f`: `f` is measurable and bounded. A bookkeeping predicate: sums and products of such
functions are integrable against every finite measure, with no explicit bound to track. -/
private def BM {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop :=
  Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C

private theorem BM.mul {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : BM f) (hg : BM g) :
    BM fun x => f x * g x := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  refine ⟨hfm.mul hgm, C * D, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

private theorem BM.add {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : BM f) (hg : BM g) :
    BM fun x => f x + g x := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  exact ⟨hfm.add hgm, C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

private theorem BM.sub {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : BM f) (hg : BM g) :
    BM fun x => f x - g x := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  exact ⟨hfm.sub hgm, C + D, fun x => (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

private theorem BM.abs {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : BM f) :
    BM fun x => |f x| :=
  ⟨continuous_abs.measurable.comp hf.1, hf.2.imp fun _ h x => by rw [abs_abs]; exact h x⟩

private theorem bm_of_mem_Icc {α : Type*} [MeasurableSpace α] {u : α → ℝ} (hu : Measurable u)
    {a b : ℝ} (h : ∀ x, u x ∈ Icc a b) : BM u :=
  ⟨hu, max |a| |b|, fun x => abs_le_max_abs_abs (h x).1 (h x).2⟩

private theorem BM.const {α : Type*} [MeasurableSpace α] (c : ℝ) : BM fun _ : α => c :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

private theorem BM.comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : β → ℝ}
    (hf : BM f) {g : α → β} (hg : Measurable g) : BM fun x => f (g x) :=
  ⟨hf.1.comp hg, hf.2.imp fun _ h _ => h _⟩

private theorem BM.integrable {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : BM f)
    (μ : Measure α) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨hfm, C, hC⟩ := hf
  exact Integrable.of_bound hfm.aestronglyMeasurable C (ae_of_all _ fun x => by simpa using hC x)

private theorem BM.mul_integrable {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : BM f)
    {μ : Measure α} (hg : Integrable g μ) : Integrable (fun x => f x * g x) μ := by
  obtain ⟨hfm, C, hC⟩ := hf
  refine (hg.norm.const_mul C).mono' (hfm.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_mul, norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

private theorem BM.integrable_mul {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : BM f)
    {μ : Measure α} (hg : Integrable g μ) : Integrable (fun x => g x * f x) μ := by
  simpa only [mul_comm] using hf.mul_integrable hg

/-! ### The first and second derivatives of `Λ_ρ` -/

/-- `∂Λ_ρ(α, β) / ∂α` on the open unit square (`deriv_gaussianQuadrant_left`). -/
private noncomputable def qD (ρ α β : ℝ) : ℝ :=
  Φ ((gaussianQuantile β - ρ * gaussianQuantile α) / √(1 - ρ ^ 2))

/-- `∂²Λ_ρ(α, β) / ∂α²` on the open unit square (`hasDerivAt_gaussianQuadrant_left_left`). -/
private noncomputable def qDD (ρ α β : ℝ) : ℝ :=
  -(ρ / √(1 - ρ ^ 2)) * (φ (gaussianQuantile α))⁻¹ *
    φ ((gaussianQuantile β - ρ * gaussianQuantile α) / √(1 - ρ ^ 2))

/-- `∂/∂β (∂Λ_ρ(α, β) / ∂α)` on the open unit square
(`hasDerivAt_gaussianQuadrant_left_right`). -/
private noncomputable def qDM (ρ α β : ℝ) : ℝ :=
  (√(1 - ρ ^ 2))⁻¹ * (φ (gaussianQuantile β))⁻¹ *
    φ ((gaussianQuantile β - ρ * gaussianQuantile α) / √(1 - ρ ^ 2))

private theorem qD_mem (ρ α β : ℝ) : qD ρ α β ∈ Icc (0 : ℝ) 1 :=
  ⟨cdf_nonneg _ _, cdf_le_one _ _⟩

private theorem hasFDerivAt_quadrant {ρ : ℝ} (hρ : |ρ| < 1) {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Ioo (0 : ℝ) 1) :
    HasFDerivAt (fun p : ℝ × ℝ => gaussianQuadrant ρ p.1 p.2)
      (qD ρ α β • ContinuousLinearMap.fst ℝ ℝ ℝ + qD ρ β α • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (α, β) :=
  hasFDerivAt_gaussianQuadrant hρ hα hβ

private theorem hasFDerivAt_qD {ρ : ℝ} (hρ : |ρ| < 1) {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Ioo (0 : ℝ) 1) :
    HasFDerivAt (fun p : ℝ × ℝ => qD ρ p.1 p.2)
      (qDD ρ α β • ContinuousLinearMap.fst ℝ ℝ ℝ + qDM ρ α β • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (α, β) := by
  refine (hasFDerivAt_deriv_gaussianQuadrant_left hρ hα hβ).congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds hα.1 hα.2) (Ioo_mem_nhds hβ.1 hβ.2)] with p hp
  exact (deriv_gaussianQuadrant_left hρ hp.1 hp.2).symm

private theorem continuousOn_qD (ρ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => qD ρ p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  rintro ⟨α, β⟩ ⟨hα, hβ⟩
  have := continuousAt_gaussianQuantile hα
  have := continuousAt_gaussianQuantile hβ
  have := continuous_cdf_gaussianReal 0 one_ne_zero
  unfold qD
  exact ContinuousAt.continuousWithinAt (by fun_prop)

private theorem continuousOn_qDD (ρ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => qDD ρ p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  rintro ⟨α, β⟩ ⟨hα, hβ⟩
  have := continuousAt_gaussianQuantile hα
  have := continuousAt_gaussianQuantile hβ
  unfold qDD
  exact ContinuousAt.continuousWithinAt
    (by fun_prop (disch := exact (gaussianPDFReal_pos _ _ _ one_ne_zero).ne'))

private theorem continuousOn_qDM (ρ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => qDM ρ p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  rintro ⟨α, β⟩ ⟨hα, hβ⟩
  have := continuousAt_gaussianQuantile hα
  have := continuousAt_gaussianQuantile hβ
  unfold qDM
  exact ContinuousAt.continuousWithinAt
    (by fun_prop (disch := exact (gaussianPDFReal_pos _ _ _ one_ne_zero).ne'))

/-- A function continuous on the open unit square, composed with continuous maps into a compact
subsquare, is bounded and measurable. -/
private theorem bm_comp_of_continuousOn {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Q : ℝ → ℝ → ℝ}
    (hQ : ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1)) {ε : ℝ} (hε : 0 < ε)
    {A B : X → ℝ} (hA : Continuous A) (hB : Continuous B) (hAm : ∀ x, A x ∈ Icc ε (1 - ε))
    (hBm : ∀ x, B x ∈ Icc ε (1 - ε)) : BM fun x => Q (A x) (B x) := by
  have hI : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨hε.trans_le hx.1, hx.2.trans_lt (by linarith)⟩
  have hsub : Icc ε (1 - ε) ×ˢ Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := prod_mono hI hI
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hQ.mono hsub)
  refine ⟨?_, C, fun x => ?_⟩
  · exact (hQ.comp_continuous (hA.prodMk hB) fun x => hsub ⟨hAm x, hBm x⟩).measurable
  · simpa using hC (A x, B x) ⟨hAm x, hBm x⟩

/-- `ρ`-concavity of `Λ_ρ` in coordinates: the quadratic form of the `ρ`-Hessian is nonpositive
(`dotProduct_mulVec_rhoHessian_gaussianQuadrant_nonpos`). -/
private theorem quad_nonpos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) (u v : ℝ) :
    qDD ρ α β * (u * u) + ρ * (qDM ρ α β * (u * v)) +
      (qDD ρ β α * (v * v) + ρ * (qDM ρ β α * (v * u))) ≤ 0 := by
  have h := dotProduct_mulVec_rhoHessian_gaussianQuadrant_nonpos hρ0 hρ1 hα hβ ![u, v]
  rw [rhoHessian_gaussianQuadrant (abs_lt.2 ⟨by linarith, hρ1⟩) hα hβ] at h
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  simp only [qDD, qDM]
  linarith

/-! ### Integrals against the correlated Gaussian -/

private theorem integrable_id_gaussianReal' : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := by
  simpa using integrable_eval_gaussianReal (μ := 0) (v := 1) Polynomial.X

private theorem integrable_fst_correlatedGaussian (ρ : ℝ) :
    Integrable (fun p : ℝ × ℝ => p.1) (correlatedGaussian ρ) := by
  have h : Integrable (fun x : ℝ => x) ((correlatedGaussian ρ).map Prod.fst) := by
    rw [correlatedGaussian_map_fst]
    exact integrable_id_gaussianReal'
  exact (integrable_map_measure h.aestronglyMeasurable measurable_fst.aemeasurable).1 h

private theorem integrable_snd_correlatedGaussian {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Integrable (fun p : ℝ × ℝ => p.2) (correlatedGaussian ρ) := by
  have h : Integrable (fun x : ℝ => x) ((correlatedGaussian ρ).map Prod.snd) := by
    rw [correlatedGaussian_map_snd hρ]
    exact integrable_id_gaussianReal'
  exact (integrable_map_measure h.aestronglyMeasurable measurable_snd.aemeasurable).1 h

private theorem integral_comp_swap_correlatedGaussian {ρ : ℝ} (hρ : |ρ| ≤ 1) {F : ℝ × ℝ → ℝ}
    (hF : Integrable F (correlatedGaussian ρ)) :
    ∫ p, F p.swap ∂correlatedGaussian ρ = ∫ p, F p ∂correlatedGaussian ρ := by
  have h : AEStronglyMeasurable F ((correlatedGaussian ρ).map Prod.swap) := by
    rw [correlatedGaussian_map_swap hρ]
    exact hF.aestronglyMeasurable
  conv_rhs => rw [← correlatedGaussian_map_swap hρ]
  rw [integral_map measurable_swap.aemeasurable h]

private theorem integrable_comp_swap_correlatedGaussian {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {F : ℝ × ℝ → ℝ} (hF : Integrable F (correlatedGaussian ρ)) :
    Integrable (fun p => F p.swap) (correlatedGaussian ρ) := by
  have h := hF
  rw [← correlatedGaussian_map_swap hρ] at h
  exact (integrable_map_measure h.aestronglyMeasurable measurable_swap.aemeasurable).1 h

/-- Disintegrating `correlatedGaussian ρ` along its defining parametrization
`(x, z) ↦ (x, ρ x + √(1 - ρ²) z)`. -/
private theorem integral_correlatedGaussian_eq {ρ : ℝ} {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (hint : Integrable F (correlatedGaussian ρ)) :
    ∫ p, F p ∂correlatedGaussian ρ =
      ∫ z, ∫ x, F (x, ρ * x + √(1 - ρ ^ 2) * z) ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
  have hT : Measurable fun g : ℝ × ℝ => (g.1, ρ * g.1 + √(1 - ρ ^ 2) * g.2) := by fun_prop
  rw [correlatedGaussian_def] at hint ⊢
  rw [integral_map hT.aemeasurable hF.aestronglyMeasurable]
  exact integral_prod_symm _
    ((integrable_map_measure hF.aestronglyMeasurable hT.aemeasurable).1 hint)

/-- **Gaussian integration by parts against `∂Λ_ρ/∂α`.** With `a = U_t h`, `a₁ = U_t h'`,
`a₂ = U_t h''` and `b = U_t k`, `b₁ = U_t k'`, Stein's lemma in the first coordinate of a
`ρ`-correlated pair turns the Ornstein–Uhlenbeck generator applied to `a` into the first row of
the `ρ`-Hessian of `Λ_ρ`. -/
private theorem integral_qD_mul_stein {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ε C t : ℝ}
    (hε : 0 < ε) {a a1 a2 b b1 : ℝ → ℝ} (ha : ∀ x, HasDerivAt a (t * a1 x) x)
    (ha1 : ∀ x, HasDerivAt a1 (t * a2 x) x) (hb : ∀ x, HasDerivAt b (t * b1 x) x)
    (hb1 : Continuous b1) (ha2 : Measurable a2) (ham : ∀ x, a x ∈ Icc ε (1 - ε))
    (hbm : ∀ x, b x ∈ Icc ε (1 - ε)) (hCa1 : ∀ x, |a1 x| ≤ C) (hCa2 : ∀ x, |a2 x| ≤ C)
    (hCb1 : ∀ x, |b1 x| ≤ C) :
    Integrable (fun p : ℝ × ℝ => qD ρ (a p.1) (b p.2) * (p.1 * a1 p.1 - t * a2 p.1))
        (correlatedGaussian ρ) ∧
      Integrable (fun p : ℝ × ℝ => t * (qDD ρ (a p.1) (b p.2) * (a1 p.1 * a1 p.1) +
        ρ * (qDM ρ (a p.1) (b p.2) * (a1 p.1 * b1 p.2)))) (correlatedGaussian ρ) ∧
      ∫ p, qD ρ (a p.1) (b p.2) * (p.1 * a1 p.1 - t * a2 p.1) ∂correlatedGaussian ρ =
        ∫ p, t * (qDD ρ (a p.1) (b p.2) * (a1 p.1 * a1 p.1) +
          ρ * (qDM ρ (a p.1) (b p.2) * (a1 p.1 * b1 p.2))) ∂correlatedGaussian ρ := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hac : Continuous a := continuous_iff_continuousAt.2 fun x => (ha x).continuousAt
  have ha1c : Continuous a1 := continuous_iff_continuousAt.2 fun x => (ha1 x).continuousAt
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun x => (hb x).continuousAt
  have hIoo : ∀ {x : ℝ}, x ∈ Icc ε (1 - ε) → x ∈ Ioo (0 : ℝ) 1 := fun hx =>
    ⟨hε.trans_le hx.1, hx.2.trans_lt (by linarith)⟩
  have A1' : BM a1 := ⟨ha1c.measurable, C, hCa1⟩
  have A2' : BM a2 := ⟨ha2, C, hCa2⟩
  have B1' : BM b1 := ⟨hb1.measurable, C, hCb1⟩
  have A1 : BM fun p : ℝ × ℝ => a1 p.1 := A1'.comp measurable_fst
  have A2 : BM fun p : ℝ × ℝ => a2 p.1 := A2'.comp measurable_fst
  have B1 : BM fun p : ℝ × ℝ => b1 p.2 := B1'.comp measurable_snd
  have Q0 : BM fun p : ℝ × ℝ => qD ρ (a p.1) (b p.2) :=
    bm_comp_of_continuousOn (continuousOn_qD ρ) hε (hac.comp continuous_fst)
      (hbc.comp continuous_snd) (fun _ => ham _) fun _ => hbm _
  have Q1 : BM fun p : ℝ × ℝ => qDD ρ (a p.1) (b p.2) :=
    bm_comp_of_continuousOn (continuousOn_qDD ρ) hε (hac.comp continuous_fst)
      (hbc.comp continuous_snd) (fun _ => ham _) fun _ => hbm _
  have Q2 : BM fun p : ℝ × ℝ => qDM ρ (a p.1) (b p.2) :=
    bm_comp_of_continuousOn (continuousOn_qDM ρ) hε (hac.comp continuous_fst)
      (hbc.comp continuous_snd) (fun _ => ham _) fun _ => hbm _
  have hLm : Measurable fun p : ℝ × ℝ => qD ρ (a p.1) (b p.2) * (p.1 * a1 p.1 - t * a2 p.1) :=
    Q0.1.mul ((measurable_fst.mul A1.1).sub (measurable_const.mul A2.1))
  have hLi : Integrable (fun p : ℝ × ℝ => qD ρ (a p.1) (b p.2) * (p.1 * a1 p.1 - t * a2 p.1))
      (correlatedGaussian ρ) :=
    Q0.mul_integrable ((A1.integrable_mul (integrable_fst_correlatedGaussian ρ)).sub
      (((BM.const t).mul A2).integrable _))
  have hR : BM fun p : ℝ × ℝ => t * (qDD ρ (a p.1) (b p.2) * (a1 p.1 * a1 p.1) +
      ρ * (qDM ρ (a p.1) (b p.2) * (a1 p.1 * b1 p.2))) :=
    (BM.const t).mul ((Q1.mul (A1.mul A1)).add ((BM.const ρ).mul (Q2.mul (A1.mul B1))))
  refine ⟨hLi, hR.integrable _, ?_⟩
  rw [integral_correlatedGaussian_eq hLm hLi, integral_correlatedGaussian_eq hR.1 (hR.integrable _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hg : Measurable fun x : ℝ => (x, ρ * x + √(1 - ρ ^ 2) * z) := by fun_prop
  set G : ℝ → ℝ := fun x => qD ρ (a x) (b (ρ * x + √(1 - ρ ^ 2) * z)) * a1 x with hGdef
  set K : ℝ → ℝ := fun x => qD ρ (a x) (b (ρ * x + √(1 - ρ ^ 2) * z)) * (t * a2 x) with hKdef
  set G' : ℝ → ℝ := fun x =>
    (qDD ρ (a x) (b (ρ * x + √(1 - ρ ^ 2) * z)) * (t * a1 x) +
      qDM ρ (a x) (b (ρ * x + √(1 - ρ ^ 2) * z)) *
        (ρ * (t * b1 (ρ * x + √(1 - ρ ^ 2) * z)))) * a1 x +
      qD ρ (a x) (b (ρ * x + √(1 - ρ ^ 2) * z)) * (t * a2 x) with hG'def
  have hG : ∀ x, HasDerivAt G (G' x) x := by
    intro x
    have hy : HasDerivAt (fun x : ℝ => ρ * x + √(1 - ρ ^ 2) * z) ρ x := by
      simpa using ((hasDerivAt_id x).const_mul ρ).add_const (√(1 - ρ ^ 2) * z)
    have hby : HasDerivAt (fun x => b (ρ * x + √(1 - ρ ^ 2) * z))
        (ρ * (t * b1 (ρ * x + √(1 - ρ ^ 2) * z))) x :=
      ((hb _).comp x hy).congr_deriv (by ring)
    have hq := (hasFDerivAt_qD hρ (hIoo (ham x)) (hIoo (hbm _))).comp_hasDerivAt x
      ((ha x).prodMk hby)
    refine (hq.mul (ha1 x)).congr_deriv ?_
    simp only [hG'def, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      Function.comp_apply]
  have hGbm : BM G := (Q0.comp hg).mul A1'
  have hKbm : BM K := (Q0.comp hg).mul ((BM.const t).mul A2')
  have hG'bm : BM G' :=
    ((((Q1.comp hg).mul ((BM.const t).mul A1')).add ((Q2.comp hg).mul
      ((BM.const ρ).mul ((BM.const t).mul (B1'.comp (by fun_prop)))))).mul A1').add
      ((Q0.comp hg).mul ((BM.const t).mul A2'))
  have hxGi : Integrable (fun x : ℝ => (x - 0) * G x) (gaussianReal 0 1) :=
    hGbm.integrable_mul (integrable_id_gaussianReal'.sub (integrable_const 0))
  have hstein := integral_sub_mul_gaussianReal (μ := 0) (v := 1) hG (hGbm.integrable _) hxGi
    (hG'bm.integrable _)
  calc ∫ x, qD ρ (a x) (b (ρ * x + √(1 - ρ ^ 2) * z)) * (x * a1 x - t * a2 x) ∂gaussianReal 0 1
      = ∫ x, ((x - 0) * G x - K x) ∂gaussianReal 0 1 :=
        integral_congr_ae (ae_of_all _ fun x => by simp only [hGdef, hKdef]; ring)
    _ = ∫ x, (G' x - K x) ∂gaussianReal 0 1 := by
        rw [integral_sub hxGi (hKbm.integrable _),
          integral_sub (hG'bm.integrable _) (hKbm.integrable _), hstein]
        simp
    _ = ∫ x, t * (qDD ρ (a x) (b (ρ * x + √(1 - ρ ^ 2) * z)) * (a1 x * a1 x) +
          ρ * (qDM ρ (a x) (b (ρ * x + √(1 - ρ ^ 2) * z)) *
            (a1 x * b1 (ρ * x + √(1 - ρ ^ 2) * z)))) ∂gaussianReal 0 1 :=
        integral_congr_ae (ae_of_all _ fun x => by simp only [hG'def, hKdef]; ring)

/-! ### Step A: the semigroup argument for regular functions -/

/-- Regularity package for the semigroup argument: `h` is twice differentiable with a continuous
second derivative, `h`, `h'` and `h''` are bounded by `C`, and `h` takes values in
`[ε, 1 - ε]`. -/
private structure Nice (h : ℝ → ℝ) (ε C : ℝ) : Prop where
  diff : Differentiable ℝ h
  diff' : Differentiable ℝ (deriv h)
  cont : Continuous (deriv (deriv h))
  bd : ∀ x, |h x| ≤ C
  bd' : ∀ x, |deriv h x| ≤ C
  bd'' : ∀ x, |deriv (deriv h) x| ≤ C
  mem : ∀ x, h x ∈ Icc ε (1 - ε)

/-- The `h`-part of the time derivative of `Λ_ρ(U_t h(x), U_t k(y))`: `∂Λ_ρ/∂α` times
`∂ₜ U_t h(x) = x U_t h'(x) - t U_t h''(x)`. -/
private noncomputable def genTerm (ρ t : ℝ) (h k : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  qD ρ (ouAvg t h p.1) (ouAvg t k p.2) *
    (p.1 * ouAvg t (deriv h) p.1 - t * ouAvg t (deriv (deriv h)) p.1)

/-- The first row of the `ρ`-Hessian quadratic form of `Λ_ρ` at `(U_t h(x), U_t k(y))`, evaluated
on `(U_t h'(x), U_t k'(y))` and scaled by `t`. -/
private noncomputable def hessTerm (ρ t : ℝ) (h k : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  t * (qDD ρ (ouAvg t h p.1) (ouAvg t k p.2) * (ouAvg t (deriv h) p.1 * ouAvg t (deriv h) p.1) +
    ρ * (qDM ρ (ouAvg t h p.1) (ouAvg t k p.2) *
      (ouAvg t (deriv h) p.1 * ouAvg t (deriv k) p.2)))

private theorem nice_stein {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ε C : ℝ} (hε : 0 < ε)
    {h k : ℝ → ℝ} (hh : Nice h ε C) (hk : Nice k ε C) (t : ℝ) :
    Integrable (genTerm ρ t h k) (correlatedGaussian ρ) ∧
      Integrable (hessTerm ρ t h k) (correlatedGaussian ρ) ∧
      ∫ p, genTerm ρ t h k p ∂correlatedGaussian ρ =
        ∫ p, hessTerm ρ t h k p ∂correlatedGaussian ρ :=
  integral_qD_mul_stein hρ0 hρ1 hε (C := C) (t := t) (a := ouAvg t h)
    (a1 := ouAvg t (deriv h)) (a2 := ouAvg t (deriv (deriv h))) (b := ouAvg t k)
    (b1 := ouAvg t (deriv k))
    (fun x => hasDerivAt_ouAvg hh.diff hh.diff'.continuous hh.bd' hh.bd t x)
    (fun x => hasDerivAt_ouAvg hh.diff' hh.cont hh.bd'' hh.bd' t x)
    (fun x => hasDerivAt_ouAvg hk.diff hk.diff'.continuous hk.bd' hk.bd t x)
    (continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_ouAvg hk.diff' hk.cont hk.bd'' hk.bd' t x).continuousAt)
    (measurable_ouAvg hh.cont.measurable t)
    (fun x => ouAvg_mem_Icc hh.diff.continuous.measurable hh.mem t x)
    (fun x => ouAvg_mem_Icc hk.diff.continuous.measurable hk.mem t x)
    (abs_ouAvg_le hh.bd' t) (abs_ouAvg_le hh.bd'' t) (abs_ouAvg_le hk.bd' t)

private theorem abs_qD_mul_le (ρ α β X : ℝ) : |qD ρ α β * X| ≤ |X| := by
  rw [abs_mul, abs_of_nonneg (qD_mem ρ α β).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (qD_mem ρ α β).2

private theorem abs_mul_sub_mul_le {C x u v τ : ℝ} (hu : |u| ≤ C) (hv : |v| ≤ C)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) : |x * u - τ * v| ≤ |x| * C + C := by
  have h1 : |x * u| ≤ |x| * C := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg x)
  have h2 : |τ * v| ≤ C := by
    rw [abs_mul, abs_of_pos hτ.1]
    calc τ * |v| ≤ 1 * C := mul_le_mul hτ.2.le hv (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private theorem bm_quadrant_comp {ρ : ℝ} (hρ : |ρ| ≤ 1) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) : BM fun p : ℝ × ℝ => gaussianQuadrant ρ (f p.1) (g p.2) :=
  ⟨(continuous_gaussianQuadrant hρ).measurable.comp
      ((hf.comp measurable_fst).prodMk (hg.comp measurable_snd)), 1, fun p => by
    rw [abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
    exact gaussianQuadrant_le_one _ _ _⟩

private theorem continuous_ouAvg_left {h : ℝ → ℝ} (hc : Continuous h) {C : ℝ}
    (hb : ∀ x, |h x| ≤ C) (x : ℝ) : Continuous fun t => ouAvg t h x := by
  change Continuous fun t => ∫ z, h (t * x + √(1 - t ^ 2) * z) ∂gaussianReal 0 1
  exact continuous_of_dominated (bound := fun _ => C)
    (fun t => (hc.comp (by fun_prop)).aestronglyMeasurable)
    (fun t => ae_of_all _ fun z => by simpa using hb _) (integrable_const _)
    (ae_of_all _ fun z => hc.comp (by fun_prop))

private theorem continuous_integral_quadrant_ouAvg {ρ : ℝ} (hρ : |ρ| ≤ 1) {h k : ℝ → ℝ}
    (hh : Continuous h) (hk : Continuous k) {C : ℝ} (hbh : ∀ x, |h x| ≤ C)
    (hbk : ∀ x, |k x| ≤ C) :
    Continuous fun t =>
      ∫ p, gaussianQuadrant ρ (ouAvg t h p.1) (ouAvg t k p.2) ∂correlatedGaussian ρ := by
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun t => (bm_quadrant_comp hρ (measurable_ouAvg hh.measurable t)
      (measurable_ouAvg hk.measurable t)).1.aestronglyMeasurable)
    (fun t => ae_of_all _ fun p => ?_) (integrable_const _) (ae_of_all _ fun p => ?_)
  · rw [norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
    exact gaussianQuadrant_le_one _ _ _
  · exact (continuous_gaussianQuadrant hρ).comp
      ((continuous_ouAvg_left hh hbh p.1).prodMk (continuous_ouAvg_left hk hbk p.2))

/-- **The Mossel–Neeman monotonicity.** For regular `h`, `k` and `0 < t < 1`, the function
`t ↦ E[Λ_ρ(U_t h(x), U_t k(y))]` over `ρ`-correlated `(x, y)` is differentiable with nonpositive
derivative: by Gaussian integration by parts the derivative is `t` times the expectation of the
`ρ`-Hessian quadratic form of `Λ_ρ`, which is nonpositive by `ρ`-concavity. -/
private theorem exists_hasDerivAt_nonpos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ε C : ℝ}
    (hε : 0 < ε) {h k : ℝ → ℝ} (hh : Nice h ε C) (hk : Nice k ε C) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ d, HasDerivAt (fun t =>
      ∫ p, gaussianQuadrant ρ (ouAvg t h p.1) (ouAvg t k p.2) ∂correlatedGaussian ρ) d t ∧
        d ≤ 0 := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hIoo : ∀ {x : ℝ}, x ∈ Icc ε (1 - ε) → x ∈ Ioo (0 : ℝ) 1 := fun hx =>
    ⟨hε.trans_le hx.1, hx.2.trans_lt (by linarith)⟩
  have hmh : Measurable h := hh.diff.continuous.measurable
  have hmk : Measurable k := hk.diff.continuous.measurable
  obtain ⟨hLi, hRi, hEq⟩ := nice_stein hρ0 hρ1 hε hh hk t
  obtain ⟨hLi', hRi', hEq'⟩ := nice_stein hρ0 hρ1 hε hk hh t
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := correlatedGaussian ρ)
    (F := fun τ p => gaussianQuadrant ρ (ouAvg τ h p.1) (ouAvg τ k p.2))
    (F' := fun τ p => genTerm ρ τ h k p + genTerm ρ τ k h p.swap) (x₀ := t)
    (bound := fun p => (|p.1| * C + C) + (|p.2| * C + C)) (s := Ioo 0 1)
    (Ioo_mem_nhds ht.1 ht.2)
    (Eventually.of_forall fun τ => (bm_quadrant_comp hρ.le (measurable_ouAvg hmh τ)
      (measurable_ouAvg hmk τ)).1.aestronglyMeasurable)
    ((bm_quadrant_comp hρ.le (measurable_ouAvg hmh t) (measurable_ouAvg hmk t)).integrable _)
    (hLi.aestronglyMeasurable.add
      (integrable_comp_swap_correlatedGaussian hρ.le hLi').aestronglyMeasurable)
    (ae_of_all _ fun p τ hτ => by
      rw [norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (abs_qD_mul_le _ _ _ _).trans (abs_mul_sub_mul_le (abs_ouAvg_le hh.bd' τ _)
          (abs_ouAvg_le hh.bd'' τ _) hτ)
      · exact (abs_qD_mul_le _ _ _ _).trans (abs_mul_sub_mul_le (abs_ouAvg_le hk.bd' τ _)
          (abs_ouAvg_le hk.bd'' τ _) hτ))
    ((((integrable_fst_correlatedGaussian ρ).abs.mul_const C).add (integrable_const C)).add
      (((integrable_snd_correlatedGaussian hρ.le).abs.mul_const C).add (integrable_const C)))
    (ae_of_all _ fun p τ hτ => by
      have h1 := hasDerivAt_ouAvg_left hh.diff hh.diff' hh.cont hh.bd' hh.bd'' hh.bd hτ.1 hτ.2
        p.1
      have h2 := hasDerivAt_ouAvg_left hk.diff hk.diff' hk.cont hk.bd' hk.bd'' hk.bd hτ.1 hτ.2
        p.2
      have hq := (hasFDerivAt_quadrant hρ (hIoo (ouAvg_mem_Icc hmh hh.mem τ p.1))
        (hIoo (ouAvg_mem_Icc hmk hk.mem τ p.2))).comp_hasDerivAt τ (h1.prodMk h2)
      refine hq.congr_deriv ?_
      simp only [genTerm, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.fst_swap, Prod.snd_swap])).2
  refine ⟨_, key, ?_⟩
  calc ∫ p, (genTerm ρ t h k p + genTerm ρ t k h p.swap) ∂correlatedGaussian ρ
      = ∫ p, genTerm ρ t h k p ∂correlatedGaussian ρ +
          ∫ p, genTerm ρ t k h p.swap ∂correlatedGaussian ρ :=
        integral_add hLi (integrable_comp_swap_correlatedGaussian hρ.le hLi')
    _ = ∫ p, hessTerm ρ t h k p ∂correlatedGaussian ρ +
          ∫ p, hessTerm ρ t k h p.swap ∂correlatedGaussian ρ := by
        rw [integral_comp_swap_correlatedGaussian hρ.le hLi',
          integral_comp_swap_correlatedGaussian hρ.le hRi', hEq, hEq']
    _ = ∫ p, (hessTerm ρ t h k p + hessTerm ρ t k h p.swap) ∂correlatedGaussian ρ :=
        (integral_add hRi (integrable_comp_swap_correlatedGaussian hρ.le hRi')).symm
    _ ≤ 0 := integral_nonpos fun p => by
        have hq := quad_nonpos hρ0 hρ1 (hIoo (ouAvg_mem_Icc hmh hh.mem t p.1))
          (hIoo (ouAvg_mem_Icc hmk hk.mem t p.2)) (ouAvg t (deriv h) p.1)
          (ouAvg t (deriv k) p.2)
        have ht0 := mul_nonpos_of_nonneg_of_nonpos ht.1.le hq
        change hessTerm ρ t h k p + hessTerm ρ t k h p.swap ≤ 0
        simp only [hessTerm, Prod.fst_swap, Prod.snd_swap]
        linarith

/-- **Step A.** The two-function inequality on the line for regular `h`, `k`: interpolate with
the Ornstein–Uhlenbeck semigroup between `t = 1` (the left side) and `t = 0` (the right side). -/
private theorem borell_of_nice {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ε C : ℝ} (hε : 0 < ε)
    {h k : ℝ → ℝ} (hh : Nice h ε C) (hk : Nice k ε C) :
    ∫ p, gaussianQuadrant ρ (h p.1) (k p.2) ∂correlatedGaussian ρ ≤
      gaussianQuadrant ρ (∫ x, h x ∂gaussianReal 0 1) (∫ x, k x ∂gaussianReal 0 1) := by
  have hρ : |ρ| ≤ 1 := (abs_lt.2 ⟨by linarith, hρ1⟩).le
  set R : ℝ → ℝ := fun t =>
    ∫ p, gaussianQuadrant ρ (ouAvg t h p.1) (ouAvg t k p.2) ∂correlatedGaussian ρ with hR
  have hcont : Continuous R :=
    continuous_integral_quadrant_ouAvg hρ hh.diff.continuous hk.diff.continuous hh.bd hk.bd
  have hanti : AntitoneOn R (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont.continuousOn ?_ ?_
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d, hd, -⟩ := exists_hasDerivAt_nonpos hρ0 hρ1 hε hh hk ht
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d, hd, hd0⟩ := exists_hasDerivAt_nonpos hρ0 hρ1 hε hh hk ht
      rw [hd.deriv]
      exact hd0
  have h01 := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have e1 : R 1 = ∫ p, gaussianQuadrant ρ (h p.1) (k p.2) ∂correlatedGaussian ρ := by
    simp [hR, ouAvg]
  have e0 : R 0 =
      gaussianQuadrant ρ (∫ x, h x ∂gaussianReal 0 1) (∫ x, k x ∂gaussianReal 0 1) := by
    simp [hR, ouAvg]
  rwa [e1, e0] at h01

/-! ### Step B: approximation of bounded measurable functions -/

private theorem abs_integral_quadrant_sub_le {ρ : ℝ} (hρ : |ρ| ≤ 1) {f f' g g' : ℝ → ℝ}
    (hf : BM f) (hf' : BM f') (hg : BM g) (hg' : BM g') :
    |∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ -
        ∫ p, gaussianQuadrant ρ (f' p.1) (g' p.2) ∂correlatedGaussian ρ| ≤
      ∫ x, |f x - f' x| ∂gaussianReal 0 1 + ∫ x, |g x - g' x| ∂gaussianReal 0 1 := by
  have hi := (bm_quadrant_comp hρ hf.1 hg.1).integrable (correlatedGaussian ρ)
  have hi' := (bm_quadrant_comp hρ hf'.1 hg'.1).integrable (correlatedGaussian ρ)
  have hF : BM fun x => |f x - f' x| := (hf.sub hf').abs
  have hG : BM fun x => |g x - g' x| := (hg.sub hg').abs
  have e1 : ∫ p, |f p.1 - f' p.1| ∂correlatedGaussian ρ =
      ∫ x, |f x - f' x| ∂gaussianReal 0 1 := by
    rw [← correlatedGaussian_map_fst ρ,
      integral_map measurable_fst.aemeasurable hF.1.aestronglyMeasurable]
  have e2 : ∫ p, |g p.2 - g' p.2| ∂correlatedGaussian ρ =
      ∫ x, |g x - g' x| ∂gaussianReal 0 1 := by
    rw [← correlatedGaussian_map_snd hρ,
      integral_map measurable_snd.aemeasurable hG.1.aestronglyMeasurable]
  have hFi := (hF.comp measurable_fst).integrable (correlatedGaussian ρ)
  have hGi := (hG.comp measurable_snd).integrable (correlatedGaussian ρ)
  rw [← integral_sub hi hi', ← e1, ← e2, ← integral_add hFi hGi]
  exact abs_integral_le_integral_abs.trans (integral_mono (hi.sub hi').abs (hFi.add hGi)
    fun p => abs_gaussianQuadrant_sub_le hρ _ _ _ _)

/-- **Step B1.** The two-function inequality on the line for measurable functions with values in
`[ε, 1 - ε]`: smooth with `U_r`, apply Step A, and let `r → 1⁻`. -/
private theorem borell_of_mem_Icc {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ε : ℝ} (hε : 0 < ε)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hfm : ∀ x, f x ∈ Icc ε (1 - ε))
    (hgm : ∀ x, g x ∈ Icc ε (1 - ε)) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤
      gaussianQuadrant ρ (∫ x, f x ∂gaussianReal 0 1) (∫ x, g x ∂gaussianReal 0 1) := by
  have hρ : |ρ| ≤ 1 := (abs_lt.2 ⟨by linarith, hρ1⟩).le
  have hbf : ∀ x, |f x| ≤ 1 := fun x =>
    abs_le.2 ⟨by linarith [(hfm x).1], by linarith [(hfm x).2]⟩
  have hbg : ∀ x, |g x| ≤ 1 := fun x =>
    abs_le.2 ⟨by linarith [(hgm x).1], by linarith [(hgm x).2]⟩
  have hlim : Tendsto (fun r =>
      gaussianQuadrant ρ (∫ x, f x ∂gaussianReal 0 1) (∫ x, g x ∂gaussianReal 0 1) +
        (∫ x, |ouAvg r f x - f x| ∂gaussianReal 0 1 +
          ∫ x, |ouAvg r g x - g x| ∂gaussianReal 0 1)) (𝓝[<] 1)
      (𝓝 (gaussianQuadrant ρ (∫ x, f x ∂gaussianReal 0 1) (∫ x, g x ∂gaussianReal 0 1))) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_integral_abs_ouAvg_sub hf hbf).add (tendsto_integral_abs_ouAvg_sub hg hbg))
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hr1 : |r| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], hr.2.le⟩
  obtain ⟨C₁, d1, d1', c1, b1, b1'⟩ := nice_ouAvg hf hbf hr.1 hr.2
  obtain ⟨C₂, d2, d2', c2, b2, b2'⟩ := nice_ouAvg hg hbg hr.1 hr.2
  have hN1 : Nice (ouAvg r f) ε (max (max C₁ C₂) 1) :=
    ⟨d1, d1', c1, fun x => (abs_ouAvg_le hbf r x).trans (le_max_right _ _),
      fun x => (b1 x).trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun x => (b1' x).trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun x => ouAvg_mem_Icc hf hfm r x⟩
  have hN2 : Nice (ouAvg r g) ε (max (max C₁ C₂) 1) :=
    ⟨d2, d2', c2, fun x => (abs_ouAvg_le hbg r x).trans (le_max_right _ _),
      fun x => (b2 x).trans ((le_max_right _ _).trans (le_max_left _ _)),
      fun x => (b2' x).trans ((le_max_right _ _).trans (le_max_left _ _)),
      fun x => ouAvg_mem_Icc hg hgm r x⟩
  have hA := borell_of_nice hρ0 hρ1 hε hN1 hN2
  rw [integral_ouAvg hf hbf hr1, integral_ouAvg hg hbg hr1] at hA
  have hL := abs_integral_quadrant_sub_le hρ (f := ouAvg r f) (f' := f) (g := ouAvg r g)
    (g' := g) ⟨measurable_ouAvg hf r, 1, abs_ouAvg_le hbf r⟩ ⟨hf, 1, hbf⟩
    ⟨measurable_ouAvg hg r, 1, abs_ouAvg_le hbg r⟩ ⟨hg, 1, hbg⟩
  linarith [(abs_le.1 hL).1]

private theorem shrink_facts {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {u : ℝ → ℝ}
    (hu : Measurable u) (hu01 : ∀ x, u x ∈ Icc (0 : ℝ) 1) :
    Measurable (fun x => ε + (1 - 2 * ε) * u x) ∧
      (∀ x, ε + (1 - 2 * ε) * u x ∈ Icc ε (1 - ε)) ∧
      ∫ x, |ε + (1 - 2 * ε) * u x - u x| ∂gaussianReal 0 1 ≤ ε ∧
      |∫ x, (ε + (1 - 2 * ε) * u x) ∂gaussianReal 0 1 - ∫ x, u x ∂gaussianReal 0 1| ≤ ε := by
  have hpt : ∀ x, |ε + (1 - 2 * ε) * u x - u x| ≤ ε := fun x => abs_le.2
    ⟨by nlinarith [mul_nonneg hε.le (sub_nonneg.2 (hu01 x).2)],
      by nlinarith [mul_nonneg hε.le (hu01 x).1]⟩
  have hbu : BM u := bm_of_mem_Icc hu hu01
  have hbe : BM fun x => ε + (1 - 2 * ε) * u x := (BM.const ε).add ((BM.const _).mul hbu)
  have h1 : ∫ x, |ε + (1 - 2 * ε) * u x - u x| ∂gaussianReal 0 1 ≤ ε :=
    (integral_mono ((hbe.sub hbu).abs.integrable _) (integrable_const ε) hpt).trans_eq
      (by simp)
  refine ⟨(hu.const_mul _).const_add _, fun x => ⟨?_, ?_⟩, h1, ?_⟩
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * ε) (hu01 x).1]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * ε) (sub_nonneg.2 (hu01 x).2)]
  · rw [← integral_sub (hbe.integrable _) (hbu.integrable _)]
    exact abs_integral_le_integral_abs.trans h1

/-- **The Two-Function Borell inequality on the line** for `0 < ρ < 1`: for measurable
`f, g : ℝ → [0, 1]` and a `ρ`-correlated Gaussian pair `(x, y)`,
`E[Λ_ρ(f x, g y)] ≤ Λ_ρ(E f, E g)`. -/
private theorem borell_real {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤
      gaussianQuadrant ρ (∫ x, f x ∂gaussianReal 0 1) (∫ x, g x ∂gaussianReal 0 1) := by
  have hρ : |ρ| ≤ 1 := (abs_lt.2 ⟨by linarith, hρ1⟩).le
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hε2, hε4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 4 * ε ≤ δ :=
    ⟨min (δ / 4) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _, by
      have := min_le_left (δ / 4) (1 / 2 : ℝ)
      linarith⟩
  obtain ⟨hfm, hfI, hfd, hfe⟩ := shrink_facts hε hε2 hf hf01
  obtain ⟨hgm, hgI, hgd, hge⟩ := shrink_facts hε hε2 hg hg01
  have hB := borell_of_mem_Icc hρ0 hρ1 hε hfm hgm hfI hgI
  have hL := abs_integral_quadrant_sub_le hρ (bm_of_mem_Icc hfm hfI) (bm_of_mem_Icc hf hf01)
    (bm_of_mem_Icc hgm hgI) (bm_of_mem_Icc hg hg01)
  have hΛ := abs_gaussianQuadrant_sub_le hρ (∫ x, (ε + (1 - 2 * ε) * f x) ∂gaussianReal 0 1)
    (∫ x, (ε + (1 - 2 * ε) * g x) ∂gaussianReal 0 1) (∫ x, f x ∂gaussianReal 0 1)
    (∫ x, g x ∂gaussianReal 0 1)
  linarith [(abs_le.1 hL).1, (abs_le.1 hΛ).2]

/-! ### The unconditional theorems -/

/-- **The Two-Function Borell inequality in dimension one** (Mossel–Neeman
[MosselNeeman2015]): for `0 ≤ ρ ≤ 1`, measurable `f, g : ℝ → [0, 1]` and a `ρ`-correlated
Gaussian pair `(z, z')`, `E[Λ_ρ(f z, g z')] ≤ Λ_ρ(E f, E g)`. This is the hypothesis that the
reductions of `Borell.lean` take as an assumption. -/
theorem twoFunctionBorellInequality_fin_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    TwoFunctionBorellInequality ρ (Fin 1) := by
  rcases hρ0.eq_or_lt with rfl | hρ0'
  · exact twoFunctionBorellInequality_zero _
  rcases hρ1.eq_or_lt with rfl | hρ1'
  · exact twoFunctionBorellInequality_one _
  exact twoFunctionBorellInequality_fin_one_of_real fun _ _ hf hg hf01 hg01 =>
    borell_real hρ0' hρ1' hf hg hf01 hg01

variable {ι : Type*} [Fintype ι]

/-- **The Two-Function Borell Isoperimetric Theorem** [MosselNeeman2015] in every finite
dimension: for `0 ≤ ρ ≤ 1`, measurable `f, g : ℝ^n → [0, 1]` and `ρ`-correlated `n`-dimensional
Gaussians `(z, z')`, `E[Λ_ρ(f z, g z')] ≤ Λ_ρ(E f, E g)`. -/
theorem twoFunctionBorellInequality_of_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (ι : Type*) [Fintype ι] : TwoFunctionBorellInequality ρ ι :=
  (twoFunctionBorellInequality_fin_one hρ0 hρ1).of_fin_one (abs_le.2 ⟨by linarith, hρ1⟩) ι

/-- **The Two-Set Borell inequality** in every finite dimension: for `0 ≤ ρ ≤ 1`, measurable
`A, B ⊆ ℝ^n` and `ρ`-correlated Gaussians `(z, z')`,
`P[z ∈ A, z' ∈ B] ≤ Λ_ρ(vol_γ A, vol_γ B)`. -/
theorem twoSetBorellInequality_of_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ι : Type*)
    [Fintype ι] : TwoSetBorellInequality ρ ι :=
  (twoFunctionBorellInequality_of_nonneg hρ0 hρ1 ι).twoSetBorellInequality
    (abs_le.2 ⟨by linarith, hρ1⟩)

/-- **Borell's Isoperimetric Theorem**, by the proof of [MosselNeeman2015]: for `0 ≤ ρ ≤ 1` and
measurable `f : ℝ^n → [0, 1]`, `Stab_ρ[f] ≤ Λ_ρ(E f, E f)`. The right side is the Gaussian noise
stability of a halfspace of Gaussian volume `E f`, so halfspaces maximize noise stability among
functions of a given mean. -/
theorem gaussianNoiseStability_le_gaussianQuadrant {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hf01 : ∀ z, f z ∈ Icc 0 1) :
    gaussianNoiseStability ρ f ≤
      gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
        (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (twoFunctionBorellInequality_of_nonneg hρ0 hρ1 ι).gaussianNoiseStability_le hρ0 hρ1 hf hf01

/-- **Borell's Isoperimetric Theorem** for almost everywhere `[0, 1]`-valued,
almost everywhere strongly measurable `f`. -/
theorem gaussianNoiseStability_le_gaussianQuadrant_of_ae {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (ι → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (Measure.pi fun _ : ι => gaussianReal 0 1))
    (hf01 : ∀ᵐ z ∂(Measure.pi fun _ : ι => gaussianReal 0 1), f z ∈ Icc 0 1) :
    gaussianNoiseStability ρ f ≤
      gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
        (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (twoFunctionBorellInequality_of_nonneg hρ0 hρ1 ι).gaussianNoiseStability_le_of_ae hρ0 hρ1 hf
    hf01

/-- **Borell's Isoperimetric Theorem at mean `1/2`** (Sheppard's formula on the right): for
`0 ≤ ρ ≤ 1` and measurable `f : ℝ^n → [0, 1]` with `E f = 1/2`,
`Stab_ρ[f] ≤ 1/2 - arccos ρ / (2π)`. -/
theorem gaussianNoiseStability_le_of_integral_eq_half {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hf01 : ∀ z, f z ∈ Icc 0 1)
    (hmean : ∫ z, f z ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 1 / 2) :
    gaussianNoiseStability ρ f ≤ 1 / 2 - arccos ρ / (2 * π) :=
  (twoFunctionBorellInequality_of_nonneg hρ0 hρ1 ι).gaussianNoiseStability_le_of_integral_eq_half
    hρ0 hρ1 hf hf01 hmean

end ProbabilityTheory
