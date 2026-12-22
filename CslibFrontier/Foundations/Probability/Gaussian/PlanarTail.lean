/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file in `Mathlib/Probability/Distributions/Gaussian/`)

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Moments.CovarianceBilin
import CslibFrontier.Foundations.Probability.Gaussian.Polar
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tails of planar Gaussian vectors

A centered Gaussian vector `Z` of the complex plane has a covariance with two principal axes. If
the variance of every projection `⟪u, Z⟫` onto a unit vector `u` is at most `Λ`, then
`P(|Z| > t) ≤ exp (-t² / (2 Λ))` for `t ≥ 0` (`measure_lt_norm_le_of_variance_inner_le`): in the
principal frame the two coordinates are independent centered Gaussians of variances at most `Λ`,
and the squared radius is at most `Λ` times a sum of two squared standard Gaussians, whose tail is
`exp (-s / 2)` (`prod_gaussianReal_lt_sq_add_sq`). For a circularly-symmetric vector (independent
real and imaginary parts of variance `v / 2`, so that `E |Z|² = v`) every projection has variance
`v / 2` (`variance_inner_of_indepFun_re_im`), and the bound is the exact tail `exp (-t² / v)`. A
non-circular vector, such as a real Gaussian of variance `v` seen in the plane, has `Λ = v`.

A linear combination `∑ bᵢ Zᵢ` of independent centered Gaussian vectors with projected variances
at most `Λᵢ` is again a centered Gaussian vector, with projected variances at most
`∑ |bᵢ|² Λᵢ`, so (`measure_lt_norm_sum_mul_le`)

  `P(|∑ bᵢ Zᵢ| > t) ≤ exp (-t² / (2 ∑ |bᵢ|² Λᵢ))`.

This is the tail of the total error of a measurement whose error is, to first order, a linear
combination of independent noises: one Gaussian for the total, instead of a union bound over
per-term coverage events.

## Main results

All in `Cslib.ForMathlib.ProbabilityTheory`:

* `prod_gaussianReal_lt_sq_add_sq`: the planar standard Gaussian tail.
* `measure_lt_norm_le_of_variance_inner_le`: the tail of a centered Gaussian measure on `ℂ` from a
  bound on its projected variances.
* `measure_lt_norm_sum_mul_le`: the tail of a linear combination of independent centered planar
  Gaussians.
* `variance_inner_of_indepFun_re_im`: a circularly-symmetric Gaussian has the same variance in
  every direction.

The proofs do not follow a source.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open Complex (I)
open scoped ENNReal NNReal RealInnerProductSpace ComplexConjugate

namespace Cslib.ForMathlib.ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### The planar standard Gaussian tail -/

/-- **Planar standard Gaussian tail.** For two independent standard Gaussians,
`P(x² + y² > s) = exp (-s / 2)` for `s ≥ 0`. -/
theorem prod_gaussianReal_lt_sq_add_sq {s : ℝ} (hs : 0 ≤ s) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | s < p.1 ^ 2 + p.2 ^ 2} =
      ENNReal.ofReal (exp (-s / 2)) := by
  have hA : MeasurableSet {p : ℝ × ℝ | s < p.1 ^ 2 + p.2 ^ 2} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [← ofReal_measureReal, measureReal_prod_gaussianReal_polar hA]
  congr 1
  have hin : ∀ r ∈ Ioi (0 : ℝ), planarGaussianRadialWeight r *
      ∫ φ in Ioo (-π) π, {p : ℝ × ℝ | s < p.1 ^ 2 + p.2 ^ 2}.indicator (fun _ => (1 : ℝ))
        (r * cos φ, r * sin φ) =
      (Ioi (√s)).indicator (fun r => 2 * π * planarGaussianRadialWeight r) r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have hsq : ∀ φ : ℝ, (r * cos φ) ^ 2 + (r * sin φ) ^ 2 = r ^ 2 := fun φ => by
      nlinarith [sin_sq_add_cos_sq φ]
    have hiff : s < r ^ 2 ↔ √s < r := (Real.sqrt_lt' hr0).symm
    by_cases h : √s < r
    · have : ∀ φ : ℝ, {p : ℝ × ℝ | s < p.1 ^ 2 + p.2 ^ 2}.indicator (fun _ => (1 : ℝ))
          (r * cos φ, r * sin φ) = 1 := fun φ => by
        rw [indicator_of_mem]; change s < (r * cos φ) ^ 2 + (r * sin φ) ^ 2; rw [hsq]
        exact hiff.2 h
      simp only [this, integral_const, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
        volume_real_Ioo_of_le (by linarith [pi_pos] : -π ≤ π), smul_eq_mul, mul_one,
        indicator_of_mem (show r ∈ Ioi √s from h)]
      ring
    · have : ∀ φ : ℝ, {p : ℝ × ℝ | s < p.1 ^ 2 + p.2 ^ 2}.indicator (fun _ => (1 : ℝ))
          (r * cos φ, r * sin φ) = 0 := fun φ => by
        rw [indicator_of_notMem]; change ¬ s < (r * cos φ) ^ 2 + (r * sin φ) ^ 2; rw [hsq]
        exact fun h' => h (hiff.1 h')
      simp only [this, integral_zero, mul_zero, indicator_of_notMem (show r ∉ Ioi √s from h)]
  rw [setIntegral_congr_fun measurableSet_Ioi hin, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.2 (Ioi_subset_Ioi (sqrt_nonneg s)), integral_const_mul,
    integral_Ioi_planarGaussianRadialWeight, sq_sqrt hs]
  field_simp

/-- Two independent centered Gaussians of variances `a, b ≤ Λ` have
`P(x² + y² > t²) ≤ exp (-t² / (2 Λ))`. -/
private theorem prod_gaussianReal_lt_sq_add_sq_le {a b : ℝ≥0} {Λ t : ℝ} (ha : (a : ℝ) ≤ Λ)
    (hb : (b : ℝ) ≤ Λ) :
    ((gaussianReal 0 a).prod (gaussianReal 0 b)) {p : ℝ × ℝ | t ^ 2 < p.1 ^ 2 + p.2 ^ 2} ≤
      ENNReal.ofReal (exp (-t ^ 2 / (2 * Λ))) := by
  rcases (a.coe_nonneg.trans ha).eq_or_lt with hΛ | hΛ
  · rw [← hΛ, mul_zero, div_zero, exp_zero, ENNReal.ofReal_one]
    exact prob_le_one
  have hg (c : ℝ≥0) : (gaussianReal 0 1).map ((√(c : ℝ)) * ·) = gaussianReal 0 c := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp
  have hA : MeasurableSet {p : ℝ × ℝ | t ^ 2 < p.1 ^ 2 + p.2 ^ 2} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [show -t ^ 2 / (2 * Λ) = -(t ^ 2 / Λ) / 2 by ring,
    ← prod_gaussianReal_lt_sq_add_sq (s := t ^ 2 / Λ) (by positivity), ← hg a, ← hg b,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_apply (by fun_prop) hA]
  refine measure_mono fun p hp => ?_
  simp only [mem_preimage, Prod.map, mem_ofPred_eq] at hp ⊢
  rw [div_lt_iff₀ hΛ]
  rw [mul_pow, mul_pow, sq_sqrt a.coe_nonneg, sq_sqrt b.coe_nonneg] at hp
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-! ### Planar Gaussian measures -/

/-- The projection onto `I u` of `z` is the imaginary part of `z conj u`, and the projection onto
`u` is its real part; for a unit `u`, `|z|² = ⟪u, z⟫² + ⟪I u, z⟫²`. -/
private theorem sq_norm_eq_inner_sq_add {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    ‖z‖ ^ 2 = ⟪u, z⟫ ^ 2 + ⟪I * u, z⟫ ^ 2 := by
  have h1 : ⟪u, z⟫ = (z * conj u).re := Complex.inner u z
  have h2 : ⟪I * u, z⟫ = (z * conj u).im := by
    rw [Complex.inner]; simp [Complex.mul_re, Complex.mul_im]; ring
  have h3 : ‖z‖ ^ 2 = ‖z * conj u‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, hu, mul_one]
  rw [h1, h2, h3, Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- **Tail of a planar Gaussian from its projected variances.** If `μ` is a centered Gaussian
measure on `ℂ` and every projection `⟪u, ·⟫` onto a unit vector has variance at most `Λ`, then
`μ {z | t < |z|} ≤ exp (-t² / (2 Λ))` for `t ≥ 0`. -/
theorem measure_lt_norm_le_of_variance_inner_le {μ : Measure ℂ} [IsGaussian μ]
    (hmean : ∫ z, z ∂μ = 0) {Λ : ℝ} (hΛ : ∀ u : ℂ, ‖u‖ = 1 → Var[fun z => ⟪u, z⟫; μ] ≤ Λ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {z | t < ‖z‖} ≤ ENNReal.ofReal (exp (-t ^ 2 / (2 * Λ))) := by
  have hL2 : MemLp id 2 μ := IsGaussian.memLp_two_id
  -- the covariance between the projections onto `e^{iθ}` and `I e^{iθ}`
  set g : ℝ → ℝ := fun θ =>
    covarianceBilin μ (Complex.exp (θ * I)) (I * Complex.exp (θ * I)) with hgdef
  have hgc : Continuous g := by
    have h1 : Continuous fun θ : ℝ => Complex.exp ((θ : ℂ) * I) := by fun_prop
    exact (covarianceBilin μ).continuous₂.comp₂ h1 (continuous_const.mul h1)
  have hg0 : g (π / 2) = -g 0 := by
    have he : Complex.exp (((π / 2 : ℝ) : ℂ) * I) = I := by
      rw [show ((π / 2 : ℝ) : ℂ) * I = (π / 2 : ℂ) * I by push_cast; ring]
      exact Complex.exp_pi_div_two_mul_I
    simp only [hgdef, he, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      Complex.I_mul_I]
    rw [covarianceBilin_comm]
    simp
  -- a principal frame: a rotation that decorrelates the two projections
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ Icc 0 (π / 2), g θ = 0 := by
    have hπ : (0 : ℝ) ≤ π / 2 := by positivity
    rcases le_total 0 (g 0) with h | h
    · exact intermediate_value_Icc' hπ hgc.continuousOn ⟨by rw [hg0]; linarith, h⟩
    · exact intermediate_value_Icc hπ hgc.continuousOn ⟨h, by rw [hg0]; linarith⟩
  set u : ℂ := Complex.exp (θ * I)
  have hu : ‖u‖ = 1 := by simp only [u]; exact Complex.norm_exp_ofReal_mul_I θ
  have hv : ‖I * u‖ = 1 := by rw [norm_mul, Complex.norm_I, one_mul, hu]
  -- the two projections are jointly Gaussian, uncorrelated, hence independent
  have hjoint : HasGaussianLaw (fun z => (⟪u, z⟫, ⟪I * u, z⟫)) μ :=
    IsGaussian.hasGaussianLaw_id.map_fun ((innerSL ℝ u).prod (innerSL ℝ (I * u)))
  have hind : IndepFun (fun z => ⟪u, z⟫) (fun z => ⟪I * u, z⟫) μ :=
    hjoint.indepFun_of_covariance_eq_zero (by rw [← covarianceBilin_apply_eq_cov hL2]; exact hθ)
  have hlaw (w : ℂ) :
      μ.map (fun z => ⟪w, z⟫) = gaussianReal 0 (Var[fun z => ⟪w, z⟫; μ]).toNNReal := by
    have h := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (innerSL ℝ w)
    simp only [innerSL_apply_apply, id] at h
    rw [h.map_eq_gaussianReal]
    congr 1
    have hi := integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id (μ := μ)) w
    simp only [id] at hi
    rw [hi, hmean, inner_zero_right]
  have hvar (w : ℂ) (hw : ‖w‖ = 1) : ((Var[fun z => ⟪w, z⟫; μ]).toNNReal : ℝ) ≤ Λ := by
    rw [Real.coe_toNNReal _ (variance_nonneg _ _)]; exact hΛ w hw
  have hpair : μ.map (fun z => (⟪u, z⟫, ⟪I * u, z⟫)) =
      (gaussianReal 0 (Var[fun z => ⟪u, z⟫; μ]).toNNReal).prod
        (gaussianReal 0 (Var[fun z => ⟪I * u, z⟫; μ]).toNNReal) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hind, hlaw, hlaw]
  have hA : MeasurableSet {p : ℝ × ℝ | t ^ 2 < p.1 ^ 2 + p.2 ^ 2} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hset : {z : ℂ | t < ‖z‖} =
      (fun z => (⟪u, z⟫, ⟪I * u, z⟫)) ⁻¹' {p : ℝ × ℝ | t ^ 2 < p.1 ^ 2 + p.2 ^ 2} := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage]
    rw [← sq_norm_eq_inner_sq_add hu z, sq_lt_sq₀ ht (norm_nonneg z)]
  rw [hset, ← Measure.map_apply (by fun_prop) hA, hpair]
  exact prod_gaussianReal_lt_sq_add_sq_le (hvar u hu) (hvar _ hv)

/-! ### Linear combinations of independent planar Gaussians -/

/-- `⟪u, b z⟫ = ⟪conj b u, z⟫`. -/
private theorem inner_mul_right_eq (u b z : ℂ) : ⟪u, b * z⟫ = ⟪conj b * u, z⟫ := by
  simp only [Complex.inner, map_mul, Complex.conj_conj, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.mul_im]
  ring

/-- Projected variances scale: if every unit projection of `Z` has variance at most `Λ`, every
unit projection of `b Z` has variance at most `|b|² Λ`. -/
private theorem variance_inner_mul_le {Z : Ω → ℂ} {Λ : ℝ}
    (hΛ : ∀ u : ℂ, ‖u‖ = 1 → Var[fun ω => ⟪u, Z ω⟫; P] ≤ Λ) (b : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    Var[fun ω => ⟪u, b * Z ω⟫; P] ≤ ‖b‖ ^ 2 * Λ := by
  simp_rw [inner_mul_right_eq]
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [map_zero, zero_mul, inner_zero_left, norm_zero]
    rw [show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, variance_zero]
    simp
  have hn : (0 : ℝ) < ‖b‖ := norm_pos_iff.2 hb
  set w : ℂ := (‖b‖⁻¹ : ℂ) * (conj b * u)
  have hw : ‖w‖ = 1 := by
    rw [norm_mul, norm_mul, Complex.norm_conj, hu, mul_one, norm_inv, Complex.norm_real,
      norm_norm, inv_mul_cancel₀ hn.ne']
  have he : (fun ω => ⟪conj b * u, Z ω⟫) = fun ω => ‖b‖ * ⟪w, Z ω⟫ := by
    funext ω
    rw [show conj b * u = ((‖b‖ : ℝ) : ℂ) * w by
      simp only [w, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_mul]]
    simp only [Complex.inner, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im]
    ring
  rw [he, variance_const_mul]
  exact mul_le_mul_of_nonneg_left (hΛ w hw) (sq_nonneg _)

/-- **Tail of a linear combination of independent planar Gaussians.** Let `Zᵢ` be independent
centered Gaussian random vectors of `ℂ` such that every projection of `Zᵢ` onto a unit vector
has variance at most `Λᵢ`. Then for every `b` and `t ≥ 0`,
`P(|∑ bᵢ Zᵢ| > t) ≤ exp (-t² / (2 ∑ |bᵢ|² Λᵢ))`. -/
theorem measure_lt_norm_sum_mul_le {ι : Type*} [Fintype ι] {Z : ι → Ω → ℂ}
    (hind : iIndepFun Z P) (hZ : ∀ i, HasGaussianLaw (Z i) P) (hmean : ∀ i, P[Z i] = 0)
    {Λ : ι → ℝ} (hΛ : ∀ i (u : ℂ), ‖u‖ = 1 → Var[fun ω => ⟪u, Z i ω⟫; P] ≤ Λ i) (b : ι → ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t < ‖∑ i, b i * Z i ω‖} ≤
      ENNReal.ofReal (exp (-t ^ 2 / (2 * ∑ i, ‖b i‖ ^ 2 * Λ i))) := by
  set S : Ω → ℂ := fun ω => ∑ i, b i * Z i ω with hS
  -- `S` is a linear image of the jointly Gaussian vector `(Zᵢ)ᵢ`
  have hjoint : HasGaussianLaw (fun ω => (Z · ω)) P := hind.hasGaussianLaw hZ
  set L : (ι → ℂ) →L[ℝ] ℂ := ∑ i, (b i • ContinuousLinearMap.proj (R := ℂ) i).restrictScalars ℝ
  have hL (x : ι → ℂ) : L x = ∑ i, b i * x i := by simp [L]
  have hSG : HasGaussianLaw S P := by
    have := hjoint.map_fun L
    simpa only [hL] using this
  have hint (i : ι) : Integrable (Z i) P := (hZ i).integrable
  have hmeanS : ∫ z, z ∂(P.map S) = 0 := by
    rw [integral_map (f := fun z : ℂ => z) hSG.aemeasurable aestronglyMeasurable_id, hS]
    rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
    simp [integral_const_mul, hmean]
  -- every unit projection of `S` is a sum of independent projections of the `Zᵢ`
  have hvarS (u : ℂ) (hu : ‖u‖ = 1) :
      Var[fun z => ⟪u, z⟫; P.map S] ≤ ∑ i, ‖b i‖ ^ 2 * Λ i := by
    rw [variance_map (by fun_prop) hSG.aemeasurable]
    have hsum : ((fun z => ⟪u, z⟫) ∘ S) = ∑ i, fun ω => ⟪u, b i * Z i ω⟫ := by
      funext ω
      simp only [Function.comp_apply, hS, Finset.sum_apply]
      exact inner_sum _ _ _
    have hL2 (i : ι) : MemLp (fun ω => ⟪u, b i * Z i ω⟫) 2 P := by
      have := ((hZ i).map_fun ((innerSL ℝ u).comp
        ((b i • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))).memLp_two
      simpa using this
    have hpair : Set.Pairwise (↑(Finset.univ : Finset ι))
        fun i j => (fun ω => ⟪u, b i * Z i ω⟫) ⟂ᵢ[P] (fun ω => ⟪u, b j * Z j ω⟫) :=
      fun i _ j _ hij => (hind.indepFun hij).comp (φ := fun z => ⟪u, b i * z⟫)
        (ψ := fun z => ⟪u, b j * z⟫) (by fun_prop) (by fun_prop)
    rw [hsum, IndepFun.variance_sum (fun i _ => hL2 i) hpair]
    exact Finset.sum_le_sum fun i _ => variance_inner_mul_le (hΛ i) (b i) hu
  have := hSG.isGaussian_map
  have hmeas : MeasurableSet {z : ℂ | t < ‖z‖} := measurableSet_lt measurable_const (by fun_prop)
  calc P {ω | t < ‖∑ i, b i * Z i ω‖} = P.map S {z | t < ‖z‖} := by
        rw [Measure.map_apply_of_aemeasurable hSG.aemeasurable hmeas]; rfl
    _ ≤ _ := measure_lt_norm_le_of_variance_inner_le hmeanS hvarS ht

/-! ### Circular planar Gaussians -/

/-- **Circularly-symmetric Gaussians.** If the real and imaginary parts of `Z` are independent
centered Gaussians of variance `v / 2` (so `E |Z|² = v`), then `Z` is a centered Gaussian vector
and its projection onto every unit vector has variance `v / 2`. -/
theorem variance_inner_of_indepFun_re_im {Z : Ω → ℂ} {v : ℝ≥0}
    (hind : IndepFun (fun ω => (Z ω).re) (fun ω => (Z ω).im) P)
    (hre : HasLaw (fun ω => (Z ω).re) (gaussianReal 0 (v / 2)) P)
    (him : HasLaw (fun ω => (Z ω).im) (gaussianReal 0 (v / 2)) P) :
    HasGaussianLaw Z P ∧ P[Z] = 0 ∧
      ∀ u : ℂ, ‖u‖ = 1 → Var[fun ω => ⟪u, Z ω⟫; P] = v / 2 := by
  have hpair : HasGaussianLaw (fun ω => ((Z ω).re, (Z ω).im)) P :=
    hind.hasGaussianLaw hre.hasGaussianLaw him.hasGaussianLaw
  have hZ : HasGaussianLaw Z P := by
    convert hpair.map_fun Complex.equivRealProdCLM.symm.toContinuousLinearMap using 1
    funext ω
    apply Complex.ext <;> simp
  have hre0 : P[fun ω => (Z ω).re] = 0 := by
    rw [← integral_map (f := fun x : ℝ => x) hre.aemeasurable aestronglyMeasurable_id,
      hre.map_eq, integral_id_gaussianReal]
  have him0 : P[fun ω => (Z ω).im] = 0 := by
    rw [← integral_map (f := fun x : ℝ => x) him.aemeasurable aestronglyMeasurable_id,
      him.map_eq, integral_id_gaussianReal]
  refine ⟨hZ, ?_, fun u hu => ?_⟩
  · apply Complex.ext
    · have h := integral_re hZ.integrable
      simp only [RCLike.re_to_complex] at h
      rw [Complex.zero_re, ← h]; exact hre0
    · have h := integral_im hZ.integrable
      simp only [RCLike.im_to_complex] at h
      rw [Complex.zero_im, ← h]; exact him0
  · have hvre : Var[fun ω => (Z ω).re; P] = v / 2 := by
      rw [hre.variance_eq, variance_id_gaussianReal]; simp
    have hvim : Var[fun ω => (Z ω).im; P] = v / 2 := by
      rw [him.variance_eq, variance_id_gaussianReal]; simp
    have he : (fun ω => ⟪u, Z ω⟫) =
        (fun ω => u.re * (Z ω).re) + fun ω => u.im * (Z ω).im := by
      funext ω; simp [Complex.inner, Complex.mul_re]; ring
    have h2 (c : ℝ) (X : Ω → ℝ) (hX : HasLaw X (gaussianReal 0 (v / 2)) P) :
        MemLp (fun ω => c * X ω) 2 P := hX.hasGaussianLaw.memLp_two.const_mul c
    rw [he, IndepFun.variance_add (h2 _ _ hre) (h2 _ _ him)
      (hind.comp (φ := (u.re * ·)) (ψ := (u.im * ·)) (by fun_prop) (by fun_prop)),
      variance_const_mul, variance_const_mul, hvre, hvim, ← add_mul]
    have : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [this, hu, one_pow, one_mul]

/-! ### Client

Synthetic values, not taken from a measurement. -/

/-- Three independent circular complex Gaussians with `E |Zᵢ|² = 1`: their combination
`Z₀ + 2 Z₁ - i Z₂` has projected variance `(1 + 4 + 1) / 2 = 3`, so it exceeds `3` in modulus with
probability at most `exp (-3/2)` (a union bound over the three terms at the same total radius would
not give a probability below `1`). -/
private example [IsProbabilityMeasure P] {Z : Fin 3 → Ω → ℂ} (hind : iIndepFun Z P)
    (hc : ∀ i, IndepFun (fun ω => (Z i ω).re) (fun ω => (Z i ω).im) P ∧
      HasLaw (fun ω => (Z i ω).re) (gaussianReal 0 (1 / 2)) P ∧
      HasLaw (fun ω => (Z i ω).im) (gaussianReal 0 (1 / 2)) P) :
    P {ω | 3 < ‖∑ i, ![1, 2, -I] i * Z i ω‖} ≤ ENNReal.ofReal (exp (-(3 / 2))) := by
  have h (i : Fin 3) := variance_inner_of_indepFun_re_im (v := 1) (hc i).1
    (by simpa using (hc i).2.1) (by simpa using (hc i).2.2)
  refine (measure_lt_norm_sum_mul_le hind (fun i => (h i).1) (fun i => (h i).2.1)
    (Λ := fun _ => 1 / 2) (fun i u hu => ((h i).2.2 u hu).le.trans (by norm_num)) _
    (by norm_num)).trans (le_of_eq ?_)
  simp [Fin.sum_univ_three]
  norm_num

end Cslib.ForMathlib.ProbabilityTheory
