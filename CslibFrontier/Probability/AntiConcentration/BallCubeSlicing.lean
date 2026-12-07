/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Davide Paglieri
-/
module

-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Interval.Set.Defs
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.AntiConcentration.BallSincIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Keith Ball (1986) Cube-Slicing & Uniform-Sum Anti-Concentration

This module proves Keith Ball's cube-slicing / uniform-sum density and slab
anti-concentration inequalities [Ball1986] (Proc. Amer. Math. Soc. 97(3):465–473; exact
theorem/page locator unverified against the journal PDF), wired unconditionally to
`Cslib.Probability.AntiConcentration.BallSincIntegral.integral_abs_sinc_mul_rpow_le`.

Geometrically, for any nonzero normal `a : Fin n → ℝ` with Euclidean norm `σ = √(∑ i, a i ^ 2)`,
the marginal density of `u ↦ ∑ i, a i * u i` on the unit cube `[-1/2, 1/2]^n` at `t` equals
`σ⁻¹` times the `(n - 1)`-dimensional volume of the hyperplane section
`{u ∈ [-1/2, 1/2]^n | ⟨a / σ, u⟩ = t / σ}`. Thus `ball_density_le` (marginal density `≤ √2 / σ`
on every interval `[c, d]`) is the integrated form of Ball's sharp `√2` section-volume bound on
the unit cube; equality characterization (central sections perpendicular to
`(±1/√2, ±1/√2, 0, …, 0)`) is not formalized here.

## Main definitions

- `uniformHalf`: canonical uniform probability measure `volume.restrict (Set.Icc (-1 / 2) (1 / 2))`.

## Main results

- `charFun_uniformHalf`: `charFun uniformHalf t = (Real.sinc (t / 2) : ℂ)`.
- `charFun_uniformHalf_sum`: characteristic function of weighted sums of i.i.d. `uniformHalf`
  coordinates equals `∏ i, (Real.sinc (a i * t / 2) : ℂ)`.
- `measureReal_Icc_le_of_integrable_charFun`: Gaussian-mollified Fourier density bound
  `μ.real (Set.Icc a b) ≤ ((1 / (2 * π)) * ∫ t, ‖charFun μ t‖) * (b - a)`.
- `ball_density_le`: unconditional sharp `√2 / σ` cube-slicing density theorem [Ball1986].
- `ball_cube_slicing_le`: unconditional sharp `2 * √2 * Δ / σ` cube-slicing slab theorem [Ball1986].

## References

- [K. Ball, *Cube slicing in $\mathbb{R}^n$*][Ball1986]
-/

set_option autoImplicit false

namespace Cslib.Probability.AntiConcentration.BallCubeSlicing

open MeasureTheory ProbabilityTheory Complex

/-! ### Part 1: Canonical uniform measure on `[-1/2, 1/2]` and its characteristic function -/

/-- Canonical uniform probability measure on `[-1/2, 1/2] ⊆ ℝ`. -/
@[expose] public noncomputable def uniformHalf : Measure ℝ :=
  volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))

/-- The canonical uniform measure on `[-1/2, 1/2]` is a probability measure. -/
public instance isProbabilityMeasure_uniformHalf : IsProbabilityMeasure uniformHalf := by
  constructor
  rw [uniformHalf, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Characteristic function of `uniformHalf` is `t ↦ Real.sinc (t / 2)`. -/
public theorem charFun_uniformHalf (t : ℝ) :
    charFun uniformHalf t = (Real.sinc (t / 2) : ℂ) := by
  by_cases ht : t = 0
  · subst ht
    simp [charFun_zero, Real.sinc_zero]
  · have htc : (t : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
    rw [charFun_apply_real, uniformHalf, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    let F : ℝ → ℂ := fun x =>
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) / ((t : ℂ) * Complex.I)
    have hderiv : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt F (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun y : ℝ => (t : ℂ) * (y : ℂ) * Complex.I)
          ((t : ℂ) * Complex.I) x := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using (h1.const_mul (t : ℂ)).mul_const Complex.I
      have h3 : HasDerivAt (fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I))
          (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * ((t : ℂ) * Complex.I)) x :=
        (Complex.hasDerivAt_exp _).comp x h2
      have h4 := h3.div_const ((t : ℂ) * Complex.I)
      simpa [F, mul_div_cancel_right₀ _ htc] using h4
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
        volume (-1 / 2) (1 / 2) := by
      refine Continuous.intervalIntegrable ?_ _ _
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have ht2 : t / 2 ≠ 0 := div_ne_zero ht two_ne_zero
    rw [Real.sinc, ite_eq_right_iff.mpr (fun h => absurd h ht2),
      Complex.ofReal_div, Complex.ofReal_sin]
    simp only [F, ← sub_div]
    let z : ℂ := ((t / 2 : ℝ) : ℂ)
    have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr ht2
    have h_arg1 : (t : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I = z * Complex.I := by
      simp only [z]; push_cast; ring
    have h_arg2 : (t : ℂ) * ((-1 / 2 : ℝ) : ℂ) * Complex.I = -(z * Complex.I) := by
      simp only [z]; push_cast; ring
    have ht_eq : (t : ℂ) = 2 * z := by
      simp only [z]; push_cast; ring
    change (Complex.exp ((t : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp ((t : ℂ) * ((-1 / 2 : ℝ) : ℂ) * Complex.I)) / ((t : ℂ) * Complex.I) =
      Complex.sin z / z
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hsin : Complex.sin z =
        (Complex.exp (z * Complex.I) - Complex.exp (-(z * Complex.I))) / (2 * Complex.I) := by
      rw [Complex.sin, neg_mul, eq_div_iff (mul_ne_zero h2 hI), div_mul_eq_mul_div, div_eq_iff h2]
      linear_combination
        (Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)) * 2 * Complex.I_sq
    rw [h_arg1, h_arg2, ht_eq, hsin]
    field_simp [h2, hz, hI]

/-- Characteristic function of a weighted sum `∑ i, a i * U_i` of i.i.d. `uniformHalf` variables. -/
public theorem charFun_uniformHalf_sum {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    charFun (Measure.map (fun u : Fin n → ℝ => ∑ i, a i * u i)
      (Measure.pi fun _ : Fin n => uniformHalf)) t =
      ∏ i : Fin n, (Real.sinc (a i * t / 2) : ℂ) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => uniformHalf
  let scale : (Fin n → ℝ) → (Fin n → ℝ) := fun u i => a i * u i
  let sumFn : (Fin n → ℝ) → ℝ := fun v => ∑ i : Fin n, v i
  have hmeas_scale : Measurable scale := by
    unfold scale
    exact measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply i : Measurable fun u : Fin n → ℝ => u i).const_mul (a i)
  have hmeas_sum : Measurable sumFn :=
    Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
  have hcomp : (fun u : Fin n → ℝ => ∑ i, a i * u i) = sumFn ∘ scale := rfl
  have : ∀ i : Fin n, IsProbabilityMeasure (Measure.map (fun x : ℝ => a i * x) uniformHalf) :=
    fun i => ⟨by
      have hmul : Measurable (fun x : ℝ => a i * x) := measurable_id.const_mul (a i)
      rw [Measure.map_apply hmul MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmap_pi : Measure.map scale μ =
      Measure.pi (fun i : Fin n => Measure.map (fun x : ℝ => a i * x) uniformHalf) :=
    Measure.pi_map_pi (fun i => (measurable_const.mul measurable_id).aemeasurable)
  rw [hcomp, ← Measure.map_map hmeas_sum hmeas_scale, hmap_pi]
  have hprod := congrFun
    (ProbabilityTheory.charFun_map_sum_pi_eq_prod
      (fun i : Fin n => Measure.map (fun x : ℝ => a i * x) uniformHalf)) t
  rw [hprod, Finset.prod_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [charFun_map_mul, charFun_uniformHalf]

/-! ### Part 2: Generalized multi-factor Hölder inequality -/

/-- Multi-factor Hölder inequality for `∫⁻`, derived from Mathlib's
`ENNReal.lintegral_prod_norm_pow_le`. -/
private theorem lintegral_prod_le_prod_lintegral_rpow {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ENNReal) (p : ι → ℝ)
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) (hp : ∀ i ∈ s, 0 < p i)
    (hsum : ∑ i ∈ s, (p i)⁻¹ = 1) :
    ∫⁻ x, ∏ i ∈ s, f i x ∂μ ≤ ∏ i ∈ s, (∫⁻ x, f i x ^ p i ∂μ) ^ (p i)⁻¹ := by
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := μ) s
    (f := fun i x => f i x ^ p i) (fun i hi => (hf i hi).pow_const (p i))
    hsum (fun i hi => inv_nonneg.mpr (hp i hi).le)
  refine (lintegral_congr fun x => Finset.prod_congr rfl fun i hi => ?_).trans_le h
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (hp i hi).ne', ENNReal.rpow_one]

/-- Derive `AEStronglyMeasurable f μ` from nonnegativity and `L^p` integrability (`p > 0`) via
`f x = (f x ^ p) ^ p⁻¹`. -/
private theorem aestronglyMeasurable_of_integrable_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {p : ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable (fun x => f x ^ p) μ) (hp : 0 < p) :
    AEStronglyMeasurable f μ := by
  have hcomp : AEStronglyMeasurable (fun x => (f x ^ p) ^ p⁻¹) μ :=
    (Real.continuous_rpow_const (inv_nonneg.mpr hp.le)).comp_aestronglyMeasurable
      hf_int.aestronglyMeasurable
  refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Real.rpow_mul (hf_nn x), mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- Integrability of a finite product of nonnegative functions from `L^{p_i}` integrability. -/
private theorem integrable_prod_of_integrable_rpow {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℝ) (p : ι → ℝ)
    (hf_nn : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hf_int : ∀ i ∈ s, Integrable (fun x => f i x ^ p i) μ)
    (hp : ∀ i ∈ s, 0 < p i)
    (hsum : ∑ i ∈ s, (p i)⁻¹ = 1) :
    Integrable (fun x => ∏ i ∈ s, f i x) μ := by
  have hf_meas : ∀ i ∈ s, AEStronglyMeasurable (f i) μ := fun i hi =>
    aestronglyMeasurable_of_integrable_rpow (hf_nn i hi) (hf_int i hi) (hp i hi)
  have hmeas_prod : AEStronglyMeasurable (fun x => ∏ i ∈ s, f i x) μ :=
    Finset.aestronglyMeasurable_fun_prod s hf_meas
  refine ⟨hmeas_prod, ?_⟩
  rw [HasFiniteIntegral]
  have h_eq : (∫⁻ x, ‖∏ i ∈ s, f i x‖ₑ ∂μ) = ∫⁻ x, ∏ i ∈ s, ENNReal.ofReal (f i x) ∂μ := by
    refine lintegral_congr fun x => ?_
    have hnn : 0 ≤ ∏ i ∈ s, f i x := Finset.prod_nonneg fun i hi => hf_nn i hi x
    rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_prod_of_nonneg (fun i hi => hf_nn i hi x)]
  rw [h_eq]
  have h_holder := lintegral_prod_le_prod_lintegral_rpow s
    (fun i x => ENNReal.ofReal (f i x)) p
    (fun i hi => (hf_meas i hi).aemeasurable.ennreal_ofReal) hp hsum
  refine lt_of_le_of_lt h_holder ?_
  refine ENNReal.prod_lt_top fun i hi => ?_
  have h_rpow_eq : ∫⁻ x, ENNReal.ofReal (f i x) ^ p i ∂μ =
      ∫⁻ x, ENNReal.ofReal (f i x ^ p i) ∂μ :=
    lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (hf_nn i hi x) (hp i hi).le
  rw [h_rpow_eq]
  have hlt : ∫⁻ x, ENNReal.ofReal (f i x ^ p i) ∂μ < ⊤ := by
    have hfin := (hf_int i hi).hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hfin
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (hf_nn i hi x) _)]
  exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr (hp i hi).le) hlt.ne

/-- Generalized multi-factor Hölder inequality for Bochner integrals of nonnegative functions. -/
private theorem integral_prod_le_prod_integral_rpow {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℝ) (p : ι → ℝ)
    (hf_nn : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hf_int : ∀ i ∈ s, Integrable (fun x => f i x ^ p i) μ)
    (hp : ∀ i ∈ s, 0 < p i)
    (hsum : ∑ i ∈ s, (p i)⁻¹ = 1) :
    ∫ x, ∏ i ∈ s, f i x ∂μ ≤ ∏ i ∈ s, (∫ x, f i x ^ p i ∂μ) ^ (p i)⁻¹ := by
  have hf_meas : ∀ i ∈ s, AEStronglyMeasurable (f i) μ := fun i hi =>
    aestronglyMeasurable_of_integrable_rpow (hf_nn i hi) (hf_int i hi) (hp i hi)
  have hint_prod := integrable_prod_of_integrable_rpow s f p hf_nn hf_int hp hsum
  have h_holder := lintegral_prod_le_prod_lintegral_rpow s
    (fun i x => ENNReal.ofReal (f i x)) p
    (fun i hi => (hf_meas i hi).aemeasurable.ennreal_ofReal) hp hsum
  have h_lhs : ENNReal.ofReal (∫ x, ∏ i ∈ s, f i x ∂μ) =
      ∫⁻ x, ∏ i ∈ s, ENNReal.ofReal (f i x) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_prod
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i hi => hf_nn i hi x)]
    exact lintegral_congr fun x => ENNReal.ofReal_prod_of_nonneg fun i hi => hf_nn i hi x
  have h_rhs : ∏ i ∈ s, (∫⁻ x, ENNReal.ofReal (f i x) ^ p i ∂μ) ^ (p i)⁻¹ =
      ENNReal.ofReal (∏ i ∈ s, (∫ x, f i x ^ p i ∂μ) ^ (p i)⁻¹) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i hi =>
      Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hf_nn i hi x) _) _)]
    refine Finset.prod_congr rfl fun i hi => ?_
    have h_int_nn : 0 ≤ ∫ x, f i x ^ p i ∂μ :=
      integral_nonneg fun x => Real.rpow_nonneg (hf_nn i hi x) _
    rw [← ENNReal.ofReal_rpow_of_nonneg h_int_nn (inv_nonneg.mpr (hp i hi).le),
      ofReal_integral_eq_lintegral_ofReal (hf_int i hi)
        (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hf_nn i hi x) _)]
    congr 1
    exact lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (hf_nn i hi x) (hp i hi).le
  rw [← h_lhs, h_rhs] at h_holder
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i hi =>
    Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hf_nn i hi x) _) _)).mp h_holder

/-! ### Part 3: Single-coordinate conditioning / Fubini bound -/

/-- Conditioning on all coordinates except one nonzero coordinate `i₀` bounds the probability
that `∑ i, a i * u i ∈ [c, d]` by `(d - c) / |a i₀|`. -/
private theorem uniformHalf_sum_Icc_le_of_ne_zero {n : ℕ} (a : Fin n → ℝ) (i₀ : Fin n)
    (ha : a i₀ ≠ 0) {c d : ℝ} (hcd : c ≤ d) :
    (Measure.pi fun _ : Fin n => uniformHalf).real {u | ∑ i, a i * u i ∈ Set.Icc c d} ≤
      (d - c) / |a i₀| := by
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    let μ : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) => uniformHalf
    let ν : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => uniformHalf
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀
    let E : Set (ℝ × (Fin m → ℝ)) :=
      {p | a i₀ * Prod.fst p + ∑ j : Fin m, a (i₀.succAbove j) * Prod.snd p j ∈ Set.Icc c d}
    have hE_meas : MeasurableSet E := by
      refine isClosed_Icc.measurableSet.preimage ?_
      refine (measurable_const.mul measurable_fst).add ?_
      exact Finset.measurable_sum Finset.univ fun j _ =>
        measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)
    have hpre : e ⁻¹' E = {u | ∑ i, a i * u i ∈ Set.Icc c d} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, e]
      rw [Fin.sum_univ_succAbove (fun i => a i * u i) i₀]
      rfl
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => uniformHalf) i₀
    have hmeas_eq : μ {u | ∑ i, a i * u i ∈ Set.Icc c d} = (uniformHalf.prod ν) E := by
      rw [← hpre, ← hmp.map_eq, Measure.map_apply e.measurable hE_meas]
    have hslice : ∀ v : Fin m → ℝ,
        uniformHalf ((fun x => (x, v)) ⁻¹' E) ≤ ENNReal.ofReal ((d - c) / |a i₀|) := by
      intro v
      let s_v : ℝ := ∑ j : Fin m, a (i₀.succAbove j) * v j
      have hsub : ((fun x => (x, v)) ⁻¹' E) =
          if 0 < a i₀ then Set.Icc ((c - s_v) / a i₀) ((d - s_v) / a i₀)
          else Set.Icc ((d - s_v) / a i₀) ((c - s_v) / a i₀) := by
        split_ifs with hpos
        · ext x
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, E, s_v]
          constructor <;> intro ⟨h1, h2⟩
          · exact ⟨(div_le_iff₀ hpos).mpr (by linarith), (le_div_iff₀ hpos).mpr (by linarith)⟩
          · have h1' := (div_le_iff₀ hpos).mp h1
            have h2' := (le_div_iff₀ hpos).mp h2
            exact ⟨by linarith, by linarith⟩
        · have hneg : a i₀ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha
          ext x
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, E, s_v]
          constructor <;> intro ⟨h1, h2⟩
          · exact ⟨(div_le_iff_of_neg hneg).mpr (by linarith),
              (le_div_iff_of_neg hneg).mpr (by linarith)⟩
          · have h1' := (div_le_iff_of_neg hneg).mp h1
            have h2' := (le_div_iff_of_neg hneg).mp h2
            exact ⟨by linarith, by linarith⟩
      calc uniformHalf ((fun x => (x, v)) ⁻¹' E)
          ≤ volume ((fun x => (x, v)) ⁻¹' E) := Measure.restrict_apply_le _ _
        _ = ENNReal.ofReal ((d - c) / |a i₀|) := by
            rw [hsub]
            split_ifs with hpos
            · rw [Real.volume_Icc, abs_of_pos hpos]
              congr 1; ring
            · have hneg : a i₀ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha
              rw [Real.volume_Icc, abs_of_neg hneg]
              congr 1; ring
    have hbound : μ {u | ∑ i, a i * u i ∈ Set.Icc c d} ≤ ENNReal.ofReal ((d - c) / |a i₀|) := by
      rw [hmeas_eq, Measure.prod_apply_symm hE_meas]
      calc ∫⁻ v, uniformHalf ((fun x => (x, v)) ⁻¹' E) ∂ν
          ≤ ∫⁻ _, ENNReal.ofReal ((d - c) / |a i₀|) ∂ν := lintegral_mono hslice
        _ = ENNReal.ofReal ((d - c) / |a i₀|) := by simp
    have hnn : 0 ≤ (d - c) / |a i₀| := div_nonneg (sub_nonneg.mpr hcd) (abs_nonneg _)
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hnn hbound

/-! ### Part 4: Elementary Fourier density bound via Gaussian mollification -/

/-- Fourier representation of the centered Gaussian density `gaussianPDFReal 0 v y` for `v ≠ 0`:
`gaussianPDFReal 0 v y = (1 / (2 * π)) * ∫ t, exp (-v * t ^ 2 / 2) * exp (-i * y * t)`. -/
private theorem gaussianPDFReal_eq_fourier_integral {v : NNReal} (hv : v ≠ 0) (y : ℝ) :
    ((gaussianPDFReal 0 v y : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) * Complex.exp (-(↑(y * t) * Complex.I)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hv_inv_ne : v⁻¹ ≠ 0 := inv_ne_zero hv
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := v⁻¹) (-y)
  rw [charFun_apply_real, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv_inv_ne,
    integral_withDensity_eq_integral_toReal_smul
      (ProbabilityTheory.measurable_gaussianPDF 0 v⁻¹)
      (Filter.Eventually.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)] at hcf
  simp only [ProbabilityTheory.toReal_gaussianPDF, ProbabilityTheory.gaussianPDFReal_def,
    sub_zero, NNReal.coe_inv] at hcf
  have h_lhs_simp : (∫ t : ℝ, ((√(2 * Real.pi * (v : ℝ)⁻¹))⁻¹ *
      Real.exp (-t ^ 2 / (2 * (v : ℝ)⁻¹))) • Complex.exp (↑(-y) * ↑t * Complex.I)) =
      (((√(2 * Real.pi * (v : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) *
        ∫ t : ℝ, (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) *
          Complex.exp (-(↑(y * t) * Complex.I)) := by
    have h_fn : ∀ t : ℝ,
        ((√(2 * Real.pi * (v : ℝ)⁻¹))⁻¹ * Real.exp (-t ^ 2 / (2 * (v : ℝ)⁻¹))) •
          Complex.exp (↑(-y) * ↑t * Complex.I) =
        (((√(2 * Real.pi * (v : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) *
          ((Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) *
            Complex.exp (-(↑(y * t) * Complex.I))) := by
      intro t
      rw [Complex.real_smul, Complex.ofReal_mul]
      have hexp : -t ^ 2 / (2 * (v : ℝ)⁻¹) = -(v : ℝ) * t ^ 2 / 2 := by
        field_simp [hv_pos.ne']
      have harg : (↑(-y) : ℂ) * ↑t * Complex.I = -(↑(y * t) * Complex.I) := by
        push_cast; ring
      rw [hexp, harg, mul_assoc]
    simp_rw [h_fn]
    exact integral_const_mul _ _
  have h_rhs_simp : Complex.exp (↑(-y) * ↑(0 : ℝ) * Complex.I - ↑((v : ℝ)⁻¹) * ↑(-y) ^ 2 / 2) =
      (Real.exp (-y ^ 2 / (2 * (v : ℝ))) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp [hv_pos.ne']
    ring
  rw [h_lhs_simp, h_rhs_simp] at hcf
  rw [ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  rw [sub_zero, Complex.ofReal_mul, ← hcf]
  have hsqrt_prod : √(2 * Real.pi * (v : ℝ)) * √(2 * Real.pi * (v : ℝ)⁻¹) = 2 * Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : 2 * Real.pi * (v : ℝ) * (2 * Real.pi * (v : ℝ)⁻¹) = (2 * Real.pi) ^ 2 := by
      field_simp [hv_pos.ne']
    rw [hmul, Real.sqrt_sq (by positivity)]
  have hcoef : (√(2 * Real.pi * (v : ℝ)))⁻¹ * (√(2 * Real.pi * (v : ℝ)⁻¹))⁻¹ =
      1 / (2 * Real.pi) := by
    rw [← mul_inv, hsqrt_prod, one_div]
  rw [← mul_assoc, ← Complex.ofReal_mul, hcoef]

/-- Fourier bounded-density theorem: if a probability measure `μ` on `ℝ` has integrable
characteristic function, then every closed interval `[a, b]` has measure at most
`((1 / (2 * π)) * ∫ t, ‖charFun μ t‖) * (b - a)`. -/
public theorem measureReal_Icc_le_of_integrable_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hInt : Integrable (charFun μ) volume) {a b : ℝ} (hab : a ≤ b) :
    μ.real (Set.Icc a b) ≤ ((1 / (2 * Real.pi)) * ∫ t : ℝ, ‖charFun μ t‖) * (b - a) := by
  let M : ℝ := (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖charFun μ t‖
  have hM_nn : 0 ≤ M :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hint_y : ∀ (v : NNReal) (x : ℝ), Integrable (fun y : ℝ => gaussianPDFReal 0 v (x - y)) μ :=
    fun v x => Integrable.of_bound
      ((continuous_gaussianPDFReal 0 v).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      (√(2 * Real.pi * (v : ℝ)))⁻¹
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 v (x - y))]
        exact gaussianPDFReal_le 0 v (x - y))
  have hp_bound : ∀ (v : NNReal) (hv : v ≠ 0) (x : ℝ),
      ∫ y : ℝ, gaussianPDFReal 0 v (x - y) ∂μ ≤ M := by
    intro v hv x
    have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    let K : ℝ → ℝ → ℂ := fun y t =>
      (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) * Complex.exp (-(↑((x - y) * t) * Complex.I))
    have hK_norm : ∀ y t : ℝ, ‖K y t‖ = Real.exp (-(v : ℝ) * t ^ 2 / 2) := by
      intro y t
      simp only [K, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have harg : -(↑((x - y) * t) * Complex.I) = ↑(-((x - y) * t)) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h_exp_int : Integrable (fun t : ℝ => Real.exp (-(v : ℝ) * t ^ 2 / 2)) volume := by
      have : (fun t : ℝ => Real.exp (-(v : ℝ) * t ^ 2 / 2)) =
          fun t => Real.exp (-((v : ℝ) / 2) * t ^ 2) := by
        ext t; congr 1; ring
      rw [this]
      exact integrable_exp_neg_mul_sq (half_pos hv_pos)
    have hK_int : Integrable (Function.uncurry K) (μ.prod volume) := by
      refine Integrable.mono'
        (g := fun p : ℝ × ℝ => Real.exp (-(v : ℝ) * Prod.snd p ^ 2 / 2)) ?_ ?_ ?_
      · exact (integrable_const (1 : ℝ)).mul_prod h_exp_int |>.congr
          (Filter.Eventually.of_forall fun p => by simp)
      · refine Continuous.aestronglyMeasurable ?_
        unfold Function.uncurry K
        fun_prop
      · exact Filter.Eventually.of_forall fun p => le_of_eq (hK_norm (Prod.fst p) (Prod.snd p))
    have h_cast : ((∫ y : ℝ, gaussianPDFReal 0 v (x - y) ∂μ : ℝ) : ℂ) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ, (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) *
            Complex.exp (-(↑(x * t) * Complex.I)) * charFun μ t := by
      rw [show ((∫ y : ℝ, gaussianPDFReal 0 v (x - y) ∂μ : ℝ) : ℂ) =
          ∫ y : ℝ, ((gaussianPDFReal 0 v (x - y) : ℝ) : ℂ) ∂μ from
        (Complex.ofRealCLM.integral_comp_comm (hint_y v x)).symm]
      simp_rw [gaussianPDFReal_eq_fourier_integral hv]
      rw [integral_const_mul]
      congr 1
      rw [integral_integral_swap hK_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      have hfactor : ∀ y : ℝ, K y t =
          ((Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) * Complex.exp (-(↑(x * t) * Complex.I))) *
            Complex.exp (↑(t * y) * Complex.I) := by
        intro y
        simp only [K, mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast; ring
      simp_rw [hfactor, integral_const_mul]
      congr 1
    have hp_nn : 0 ≤ ∫ y : ℝ, gaussianPDFReal 0 v (x - y) ∂μ :=
      integral_nonneg fun y => gaussianPDFReal_nonneg 0 v (x - y)
    have h_norm_eq : ∫ y : ℝ, gaussianPDFReal 0 v (x - y) ∂μ =
        ‖((∫ y : ℝ, gaussianPDFReal 0 v (x - y) ∂μ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hp_nn]
    rw [h_norm_eq, h_cast, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ 1 / (2 * Real.pi) by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∫ t : ℝ, (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) *
            Complex.exp (-(↑(x * t) * Complex.I)) * charFun μ t‖
        ≤ ∫ t : ℝ, ‖(Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) *
            Complex.exp (-(↑(x * t) * Complex.I)) * charFun μ t‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, ‖charFun μ t‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            hInt.norm (Filter.Eventually.of_forall fun t => ?_)
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          have harg : -(↑(x * t) * Complex.I) = ↑(-(x * t)) * Complex.I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
          have hexp_le : Real.exp (-(v : ℝ) * t ^ 2 / 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
          exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
  have h_mollify : ∀ (δ : ℝ), 0 < δ → ∀ (v : NNReal), v ≠ 0 →
      (1 - (v : ℝ) / δ ^ 2) * μ.real (Set.Icc a b) ≤ M * (b - a + 2 * δ) := by
    intro δ hδ v hv
    let Iδ : Set ℝ := Set.Icc (a - δ) (b + δ)
    let g : ℝ → ℝ → ENNReal := fun x y => ENNReal.ofReal (gaussianPDFReal 0 v (x - y))
    have hg_meas : AEMeasurable (Function.uncurry g) ((volume.restrict Iδ).prod μ) := by
      refine Continuous.aemeasurable ?_
      unfold Function.uncurry g
      exact ENNReal.continuous_ofReal.comp
        ((continuous_gaussianPDFReal 0 v).comp (continuous_fst.sub continuous_snd))
    have h_tonelli := lintegral_lintegral_swap hg_meas
    have h_upper : ∫⁻ x in Iδ, (∫⁻ y, g x y ∂μ) ≤ ENNReal.ofReal (M * (b - a + 2 * δ)) := by
      have h_inner_le : ∀ x : ℝ, ∫⁻ y, g x y ∂μ ≤ ENNReal.ofReal M := by
        intro x
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_y v x)
          (Filter.Eventually.of_forall fun y => gaussianPDFReal_nonneg 0 v (x - y))]
        exact ENNReal.ofReal_le_ofReal (hp_bound v hv x)
      calc ∫⁻ x in Iδ, (∫⁻ y, g x y ∂μ)
          ≤ ∫⁻ _ in Iδ, ENNReal.ofReal M := lintegral_mono h_inner_le
        _ = ENNReal.ofReal M * volume Iδ := by simp
        _ = ENNReal.ofReal (M * (b - a + 2 * δ)) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul hM_nn]
            congr 1; ring
    have h_tail : ENNReal.ofReal (1 - (v : ℝ) / δ ^ 2) ≤
        ∫⁻ u in Set.Icc (-δ) δ, ENNReal.ofReal (gaussianPDFReal 0 v u) := by
      have hcompl : (Set.Icc (-δ) δ)ᶜ ⊆ {x : ℝ | δ ≤ |x - 0|} := fun x hx => by
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
        simp only [Set.mem_ofPred_eq, sub_zero]
        rcases hx with hlt | hgt
        · exact le_trans (by linarith) (neg_le_abs x)
        · exact le_trans hgt.le (le_abs_self x)
      have htail_le : gaussianReal 0 v (Set.Icc (-δ) δ)ᶜ ≤ ENNReal.ofReal ((v : ℝ) / δ ^ 2) :=
        (measure_mono hcompl).trans (ProbabilityTheory.gaussianReal_meas_ge_le 0 v hδ)
      have hadd : gaussianReal 0 v (Set.Icc (-δ) δ) + gaussianReal 0 v (Set.Icc (-δ) δ)ᶜ = 1 := by
        rw [measure_add_measure_compl measurableSet_Icc, measure_univ]
      rw [ProbabilityTheory.gaussianReal_apply 0 hv] at hadd
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, tsub_le_iff_right]
      calc (1 : ENNReal)
          = (∫⁻ u in Set.Icc (-δ) δ, ENNReal.ofReal (gaussianPDFReal 0 v u)) +
              gaussianReal 0 v (Set.Icc (-δ) δ)ᶜ := hadd.symm
        _ ≤ (∫⁻ u in Set.Icc (-δ) δ, ENNReal.ofReal (gaussianPDFReal 0 v u)) +
              ENNReal.ofReal ((v : ℝ) / δ ^ 2) := add_le_add_right htail_le _
    have h_lower : ENNReal.ofReal (1 - (v : ℝ) / δ ^ 2) * μ (Set.Icc a b) ≤
        ∫⁻ y, (∫⁻ x in Iδ, g x y) ∂μ := by
      calc ENNReal.ofReal (1 - (v : ℝ) / δ ^ 2) * μ (Set.Icc a b)
          = ∫⁻ _ in Set.Icc a b, ENNReal.ofReal (1 - (v : ℝ) / δ ^ 2) ∂μ := by simp
        _ ≤ ∫⁻ y in Set.Icc a b, (∫⁻ x in Iδ, g x y) ∂μ := by
            refine setLIntegral_mono' measurableSet_Icc fun y ⟨hya, hyb⟩ => ?_
            have hsub : Set.Icc (y - δ) (y + δ) ⊆ Iδ := by
              intro x ⟨hx1, hx2⟩
              exact ⟨by linarith, by linarith⟩
            have h_shift : ∫⁻ x in Set.Icc (y - δ) (y + δ), g x y =
                ∫⁻ u in Set.Icc (-δ) δ, ENNReal.ofReal (gaussianPDFReal 0 v u) := by
              have h_trans := lintegral_add_right_eq_self (μ := volume)
                (fun u => Set.indicator (Set.Icc (-δ) δ)
                  (fun w => ENNReal.ofReal (gaussianPDFReal 0 v w)) u) (-y)
              rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
              rw [← h_trans]
              refine lintegral_congr fun x => ?_
              by_cases hx : x ∈ Set.Icc (y - δ) (y + δ)
              · rcases hx with ⟨hx1, hx2⟩
                have hx' : x + -y ∈ Set.Icc (-δ) δ := ⟨by linarith, by linarith⟩
                rw [Set.indicator_of_mem (show x ∈ Set.Icc (y - δ) (y + δ) from ⟨hx1, hx2⟩),
                  Set.indicator_of_mem hx']
                simp only [g, sub_eq_add_neg]
              · have hx' : x + -y ∉ Set.Icc (-δ) δ := fun ⟨h1, h2⟩ =>
                  hx ⟨by linarith, by linarith⟩
                simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
            calc ENNReal.ofReal (1 - (v : ℝ) / δ ^ 2)
                ≤ ∫⁻ u in Set.Icc (-δ) δ, ENNReal.ofReal (gaussianPDFReal 0 v u) := h_tail
              _ = ∫⁻ x in Set.Icc (y - δ) (y + δ), g x y := h_shift.symm
              _ ≤ ∫⁻ x in Iδ, g x y := lintegral_mono_set hsub
        _ ≤ ∫⁻ y, (∫⁻ x in Iδ, g x y) ∂μ := setLIntegral_le_lintegral _ _
    have h_comb : ENNReal.ofReal (1 - (v : ℝ) / δ ^ 2) * μ (Set.Icc a b) ≤
        ENNReal.ofReal (M * (b - a + 2 * δ)) :=
      h_lower.trans (h_tonelli.symm ▸ h_upper)
    by_cases hpos : 0 ≤ 1 - (v : ℝ) / δ ^ 2
    · have h_toReal := ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg hM_nn (by linarith)) h_comb
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos, ← measureReal_def] at h_toReal
      exact h_toReal
    · have hneg : 1 - (v : ℝ) / δ ^ 2 < 0 := lt_of_not_ge hpos
      exact (mul_nonpos_of_nonpos_of_nonneg hneg.le measureReal_nonneg).trans
        (mul_nonneg hM_nn (by linarith))
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  let δ : ℝ := ε / (4 * (M + 1))
  have hδ : 0 < δ := by positivity
  let v : NNReal := ⟨δ ^ 2 * (ε / 2), by positivity⟩
  have hv : v ≠ 0 := by
    intro h0
    have hval : (v : ℝ) = δ ^ 2 * (ε / 2) := rfl
    have hzero : (v : ℝ) = 0 := congrArg NNReal.toReal h0
    have hpos : (0 : ℝ) < δ ^ 2 * (ε / 2) := by positivity
    linarith
  have hm := h_mollify δ hδ v hv
  have hv_div : (v : ℝ) / δ ^ 2 = ε / 2 := by
    change (δ ^ 2 * (ε / 2)) / δ ^ 2 = ε / 2
    field_simp [hδ.ne']
  have hμ_le_one : μ.real (Set.Icc a b) ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    refine ENNReal.toReal_mono ENNReal.one_ne_top ?_
    calc μ (Set.Icc a b) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have h2Mδ : 2 * M * δ < ε / 2 := by
    have hden : 0 < 4 * (M + 1) := by positivity
    rw [show 2 * M * δ = (2 * M * ε) / (4 * (M + 1)) by simp only [δ]; ring]
    rw [div_lt_div_iff₀ hden two_pos]
    nlinarith
  rw [hv_div] at hm
  nlinarith

/-! ### Part 5: Ball's Cube-Slicing Theorems -/

/-- Unconditional Keith Ball sharp cube-slicing bounded-density theorem [Ball1986] (Proc. Amer.
Math. Soc. 97(3):465–473; exact theorem/page locator unverified against the journal PDF):
for any `a : Fin n → ℝ` with `σ = √(∑ i, a i ^ 2) > 0` and `c ≤ d`,
`(Measure.pi fun _ => uniformHalf).real {u | ∑ i, a i * u i ∈ Set.Icc c d} ≤ (√2 / σ) * (d - c)`.
For unit normal `a / σ`, this is the integrated form of Ball's `√2` upper bound on the
`(n - 1)`-dimensional volume of hyperplane sections of the unit cube `[-1/2, 1/2]^n`. -/
public theorem ball_density_le {n : ℕ} (a : Fin n → ℝ)
    (hσ : 0 < Real.sqrt (∑ i, a i ^ 2)) {c d : ℝ} (hcd : c ≤ d) :
    (Measure.pi fun _ : Fin n => uniformHalf).real {u | ∑ i, a i * u i ∈ Set.Icc c d} ≤
      (Real.sqrt 2 / Real.sqrt (∑ i, a i ^ 2)) * (d - c) := by
  let σ := Real.sqrt (∑ i, a i ^ 2)
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  by_cases hbig : ∃ i₀ : Fin n, 1 / Real.sqrt 2 ≤ |a i₀| / σ
  · rcases hbig with ⟨i₀, hi₀⟩
    have hai_pos : 0 < |a i₀| :=
      (div_pos_iff_of_pos_right hσ).mp (lt_of_lt_of_le (div_pos one_pos hsqrt2) hi₀)
    have h1 := uniformHalf_sum_Icc_le_of_ne_zero a i₀ (abs_pos.mp hai_pos) hcd
    have h2 : σ / Real.sqrt 2 ≤ |a i₀| := by
      calc σ / Real.sqrt 2 = (1 / Real.sqrt 2) * σ := by ring
        _ ≤ (|a i₀| / σ) * σ := mul_le_mul_of_nonneg_right hi₀ hσ.le
        _ = |a i₀| := div_mul_cancel₀ _ hσ.ne'
    have h3 : (d - c) / |a i₀| ≤ (Real.sqrt 2 / σ) * (d - c) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hai_pos hσ]
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hsqrt2.le (sub_nonneg.mpr hcd))
      have hcalc : Real.sqrt 2 * (d - c) * (σ / Real.sqrt 2) = (d - c) * σ := by
        field_simp [hsqrt2.ne']
      linarith
    exact h1.trans h3
  · push Not at hbig
    let μ_pi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => uniformHalf
    let sumFn : (Fin n → ℝ) → ℝ := fun u => ∑ i, a i * u i
    have hmeas_sum : Measurable sumFn :=
      Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul (measurable_pi_apply i)
    let μ_sum : Measure ℝ := Measure.map sumFn μ_pi
    have : IsProbabilityMeasure μ_sum := ⟨by
      rw [Measure.map_apply hmeas_sum MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have h_map_eq : μ_pi.real {u | ∑ i, a i * u i ∈ Set.Icc c d} = μ_sum.real (Set.Icc c d) := by
      rw [measureReal_def, measureReal_def, Measure.map_apply hmeas_sum measurableSet_Icc]
      rfl
    rw [h_map_eq]
    let S : Finset (Fin n) := Finset.univ.filter fun i => a i ≠ 0
    have hσ_sq : ∑ i : Fin n, a i ^ 2 = σ ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)).symm
    have hS_sum : ∑ i ∈ S, a i ^ 2 = σ ^ 2 := by
      rw [← hσ_sq]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    let p : Fin n → ℝ := fun i => σ ^ 2 / a i ^ 2
    have hp_ge2 : ∀ i ∈ S, 2 ≤ p i := by
      intro i hi
      have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).right
      have hai_sq : 0 < a i ^ 2 := sq_pos_of_ne_zero hai
      have hlt : |a i| / σ < 1 / Real.sqrt 2 := hbig i
      have hsq_lt : a i ^ 2 / σ ^ 2 < 1 / 2 := by
        have h1 : (|a i| / σ) ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
          sq_lt_sq' (by linarith [div_nonneg (abs_nonneg (a i)) hσ.le, div_pos one_pos hsqrt2]) hlt
        simpa [div_pow, sq_abs, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)] using h1
      have h2 : 2 * a i ^ 2 < σ ^ 2 := by
        have := (div_lt_div_iff₀ (sq_pos_of_pos hσ) two_pos).mp hsq_lt
        linarith
      exact le_of_lt ((lt_div_iff₀ hai_sq).mpr h2)
    have hp_pos : ∀ i ∈ S, 0 < p i := fun i hi => lt_of_lt_of_le two_pos (hp_ge2 i hi)
    have hp_sum : ∑ i ∈ S, (p i)⁻¹ = 1 := by
      calc ∑ i ∈ S, (p i)⁻¹
          = ∑ i ∈ S, a i ^ 2 / σ ^ 2 := Finset.sum_congr rfl fun i _ => inv_div _ _
        _ = (∑ i ∈ S, a i ^ 2) / σ ^ 2 := (Finset.sum_div _ _ _).symm
        _ = 1 := by rw [hS_sum, div_self (sq_pos_of_pos hσ).ne']
    let f : Fin n → ℝ → ℝ := fun i t => |Real.sinc (a i * t / 2)|
    have hnorm_cf : ∀ t : ℝ, ‖charFun μ_sum t‖ = ∏ i ∈ S, f i t := by
      intro t
      rw [charFun_uniformHalf_sum, norm_prod]
      have hterm : ∀ i : Fin n, ‖(Real.sinc (a i * t / 2) : ℂ)‖ = f i t := fun i => by
        simp [f, Complex.norm_real]
      simp_rw [hterm]
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [f, hi, Real.sinc_zero]
    have hf_nn : ∀ i ∈ S, ∀ t : ℝ, 0 ≤ f i t := fun _ _ _ => abs_nonneg _
    have hf_int : ∀ i ∈ S, Integrable (fun t : ℝ => f i t ^ p i) volume := by
      intro i hi
      have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).right
      have hbase := Cslib.Probability.AntiConcentration.BallSincIntegral.integrable_abs_sinc_rpow
        (p := p i) (by linarith [hp_ge2 i hi])
      refine (hbase.comp_mul_left' (div_ne_zero hai two_ne_zero)).congr
        (Filter.Eventually.of_forall fun t => ?_)
      simp [f, mul_div_assoc, mul_comm]
    have hcf_int : Integrable (charFun μ_sum) volume := by
      have hprod_int :=
        integrable_prod_of_integrable_rpow S f p hf_nn hf_int hp_pos hp_sum
      have hcf_meas : AEStronglyMeasurable (charFun μ_sum) volume := by
        have hcf_eq : charFun μ_sum = fun t : ℝ => ∏ i : Fin n, (Real.sinc (a i * t / 2) : ℂ) :=
          funext (charFun_uniformHalf_sum a)
        rw [hcf_eq]
        exact Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ =>
          (Complex.continuous_ofReal.comp
            (Real.continuous_sinc.comp (by fun_prop))).aestronglyMeasurable
      exact Integrable.mono' hprod_int hcf_meas
        (Filter.Eventually.of_forall fun t => le_of_eq (hnorm_cf t))
    have h_density := measureReal_Icc_le_of_integrable_charFun μ_sum hcf_int hcd
    refine h_density.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hcd))
    have h_holder :=
      integral_prod_le_prod_integral_rpow S f p hf_nn hf_int hp_pos hp_sum
    have h_each : ∀ i ∈ S, ∫ t : ℝ, f i t ^ p i ≤ 2 * Real.pi * Real.sqrt 2 / σ := by
      intro i hi
      have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).right
      have hai_pos : 0 < |a i| := abs_pos.mpr hai
      have hfn : (fun t : ℝ => f i t ^ p i) = fun t => |Real.sinc ((a i / 2) * t)| ^ p i := by
        ext t; simp [f, div_mul_eq_mul_div]
      rw [hfn]
      have hball := BallSincIntegral.integral_abs_sinc_mul_rpow_le
        (div_ne_zero hai two_ne_zero) (hp_ge2 i hi)
      refine hball.trans_eq ?_
      have hsqrt_p : Real.sqrt (p i) = σ / |a i| := by
        simp only [p]
        rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le, Real.sqrt_sq_eq_abs]
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), hsqrt_p, abs_div,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
      field_simp [hai_pos.ne', hσ.ne']
    have h_int_bound : ∫ t : ℝ, ‖charFun μ_sum t‖ ≤ 2 * Real.pi * Real.sqrt 2 / σ := by
      simp_rw [hnorm_cf]
      have h_prod_mono : ∏ i ∈ S, (∫ t : ℝ, f i t ^ p i) ^ (p i)⁻¹ ≤
          ∏ i ∈ S, (2 * Real.pi * Real.sqrt 2 / σ) ^ (p i)⁻¹ := by
        refine Finset.prod_le_prod₀
          (fun i _ => Real.rpow_nonneg
            (integral_nonneg fun t => Real.rpow_nonneg (abs_nonneg _) _) _)
          (fun i hi => Real.rpow_le_rpow
            (integral_nonneg fun t => Real.rpow_nonneg (abs_nonneg _) _)
            (h_each i hi) (inv_nonneg.mpr (hp_pos i hi).le))
      calc ∫ t : ℝ, ∏ i ∈ S, f i t
          ≤ ∏ i ∈ S, (∫ t : ℝ, f i t ^ p i) ^ (p i)⁻¹ := h_holder
        _ ≤ ∏ i ∈ S, (2 * Real.pi * Real.sqrt 2 / σ) ^ (p i)⁻¹ := h_prod_mono
        _ = (2 * Real.pi * Real.sqrt 2 / σ) ^ (∑ i ∈ S, (p i)⁻¹) := by
            rw [Real.rpow_sum_of_pos (by positivity)]
        _ = 2 * Real.pi * Real.sqrt 2 / σ := by rw [hp_sum, Real.rpow_one]
    calc (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖charFun μ_sum t‖
        ≤ (1 / (2 * Real.pi)) * (2 * Real.pi * Real.sqrt 2 / σ) :=
          mul_le_mul_of_nonneg_left h_int_bound (by positivity)
      _ = Real.sqrt 2 / σ := by field_simp [Real.pi_pos.ne']

/-- Unconditional Keith Ball sharp cube-slicing slab anti-concentration theorem [Ball1986] (Proc.
Amer. Math. Soc. 97(3):465–473; exact theorem/page locator unverified against the journal PDF):
for any `a : Fin n → ℝ` with `σ = √(∑ i, a i ^ 2) > 0`, `θ : ℝ`, and `0 ≤ Δ`,
`(Measure.pi fun _ => uniformHalf).real {u | |∑ i, a i * u i - θ| ≤ Δ} ≤ 2 * √2 * Δ / σ`.
Obtained by instantiating `ball_density_le` on the symmetric slab `[θ - Δ, θ + Δ]`. -/
public theorem ball_cube_slicing_le {n : ℕ} (a : Fin n → ℝ)
    (hσ : 0 < Real.sqrt (∑ i, a i ^ 2)) (θ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (Measure.pi fun _ : Fin n => uniformHalf).real {u | |∑ i, a i * u i - θ| ≤ Δ} ≤
      2 * Real.sqrt 2 * Δ / Real.sqrt (∑ i, a i ^ 2) := by
  have hset : {u : Fin n → ℝ | |∑ i, a i * u i - θ| ≤ Δ} =
      {u | ∑ i, a i * u i ∈ Set.Icc (θ - Δ) (θ + Δ)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_sub_le_iff]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hset]
  have h := ball_density_le a hσ (by linarith : θ - Δ ≤ θ + Δ)
  calc (Measure.pi fun _ : Fin n => uniformHalf).real
        {u | ∑ i, a i * u i ∈ Set.Icc (θ - Δ) (θ + Δ)}
      ≤ (Real.sqrt 2 / Real.sqrt (∑ i, a i ^ 2)) * (θ + Δ - (θ - Δ)) := h
    _ = 2 * Real.sqrt 2 * Δ / Real.sqrt (∑ i, a i ^ 2) := by ring

end Cslib.Probability.AntiConcentration.BallCubeSlicing
