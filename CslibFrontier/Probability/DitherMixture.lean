/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.ShiftMixture
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiWithDensity
import CslibFrontier.Probability.Divergence.HellingerDensity
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian traces with a discrete additive dither

A trace is a vector of `d` samples. Under secret `b`, trace `j` is the mean trace `m_b j`, plus a
dither vector `D t` whose index `t` is drawn from a declared law `μ` on a finite set `T`, plus
Gaussian noise of variance `v` in every sample. The dither has the same law under both secrets
and is independent of the secret and of the noise; the noise is independent across samples; dither
and noise are drawn afresh for every trace. The law of one trace is the random-shift mixture of
`Probability/ShiftMixture`, `Cslib.Probability.gaussianMixture μ (fun t k => m_b j k + D t k) v`,
and the law of `N` traces is the product of these. This is the `discrete_mixture` noise model of
milestone 4b of #10769: it credits the dither's exact discrete law, with no Gaussian approximation.

**Why Hellinger and not Kullback–Leibler.** For a coupling `π` of `μ` with itself (a law on
`T × T` whose two marginals are `μ`), the two trace laws are mixtures over `π` of Gaussians with
means `m₀ + D t` and `m₁ + D t'`. Joint convexity of the KL divergence then bounds the divergence
by `E_π ‖m₀ + D t - m₁ - D t'‖² / (2 v)`, and since both marginals of `π` have the same mean
this is at least `‖m₀ - m₁‖² / (2 v)` (the second moment is at least the squared mean). So the
coupling bound for KL never improves on the Gaussian floor of `Probability/Distinguishing`; this
says nothing about the true divergence between the mixtures, only about this route.
The Hellinger affinity `B = ∫ √p √q` does better, because it is jointly concave and the Gaussian
affinity `exp (-‖Δ‖² / (8 v))` is bounded below by `0` rather than growing without bound:
* per trace, `B ≥ ∑ π t t' · exp (-‖m₀ + D t - m₁ - D t'‖² / (8 v))` for every coupling `π`
  (pointwise Cauchy–Schwarz on the mixture densities, then
  `Cslib.Probability.integral_sqrt_prod_gaussianPDFReal_mul_sqrt`);
* affinities multiply over the independent traces
  (`Cslib.Probability.integral_sqrt_prod_mul_sqrt_prod`);
* Le Cam's inequality turns the affinity of the records into an advantage bound
  `|P₀ A - P₁ A| ≤ √(1 - B²)` (`Cslib.Probability.abs_measureReal_withDensity_sub_le`).

The result (`Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le`): if under every trace
`∑ π t t' · (1 - exp (-‖m₀ + D t - m₁ - D t'‖² / (8 σ²))) ≤ h ≤ 1`, every measurable test on `N`
traces has advantage at most `√(1 - (1 - h)^(2N))`, and so at most `√(2 N h)`
(`Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le_sqrt`, which also relaxes
`1 - exp (-x)` to `min 1 x`). With rational weights, coupling, means, dither and `σ²`, the
hypotheses of the relaxed form are finitely many rational checks
(`Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le_of_rat`).

**Never weaker than the floor.** The diagonal coupling `π t t = μ {t}` gives
`√(1 - exp (-N a² / (4 σ²)))` when the mean traces differ by at most `a` in Euclidean norm
(`Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le_of_diag`), which is at most the
`gaussian_floor` bound `√(N a² / (4 σ²))` (`Cslib.Probability.sqrt_one_sub_exp_neg_le_sqrt`).

**Where the dither helps, and where it does not.** A coupling that pairs `t` with a `t'` such that
`D t' = D t + m₀ - m₁` pays nothing on those pairs: for an `L`-level uniform dither with step equal
to the leakage `a`, the cyclic coupling costs only its one wrap-around pair, of mass `1/L`, so the
per-trace term is at most `1/L` instead of about `a² / (8 σ²)`
(`CslibFrontierTests/Probability/DitherMixture` has the instance). When the leakage is small
compared with the dither step, as after strong attenuation, this bound gains nothing over the
diagonal coupling: for a one-sample dither on a grid of step `δ` and leakage `|a| ≤ δ / 2`, every
pair has `|a + d - d'| ≥ |a|` (diagonal pairs exactly `|a|`, the others at least `δ - |a|`), and the
cost `1 - exp (-x² / (8 σ²))` of a pair increases with `|x|`, so no coupling does better than the
diagonal one, whose bound is the floor's up to `1 - exp (-x) ≤ x`. Gaining there needs the Fisher
information of the smoothed law `μ ∗ 𝓝(0, σ²)` (the stretch goal of milestone 3 of #10769), which is
not done here.

The tests are deterministic, non-adaptive tests on the whole record, as in
`Probability/Distinguishing`; the mean traces are fixed in advance.

## Main results

* `Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le`: the coupling bound.
* `Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le_sqrt`: its relaxed form `√(2 N h)`.
* `Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le_of_rat`: the checkable rational form,
  with the decidable coupling check `Cslib.Probability.IsRatCoupling`.
* `Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le_of_diag`,
  `Cslib.Probability.sqrt_one_sub_exp_neg_le_sqrt`: the diagonal coupling and the comparison with
  the Gaussian floor.

## References

* [A. B. Tsybakov, *Introduction to Nonparametric Estimation*][Tsybakov2009], §2.4: the product
  rule for the Hellinger affinity, property (iv), p. 83; Le Cam's inequality, Lemma 2.3,
  Eq. (2.17), p. 86.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {T : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] {d N : ℕ}

/-! ### Densities -/

/-- The density of `𝓝(c, v • 1)` on `Fin d → ℝ`: a product of Gaussian densities. -/
private noncomputable def gaussProd (c : Fin d → ℝ) (v : ℝ≥0) (x : Fin d → ℝ) : ℝ :=
  ∏ k, gaussianPDFReal (c k) v (x k)

private theorem gaussProd_nonneg (c : Fin d → ℝ) (v : ℝ≥0) (x : Fin d → ℝ) :
    0 ≤ gaussProd c v x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

private theorem measurable_gaussProd (c : Fin d → ℝ) (v : ℝ≥0) : Measurable (gaussProd c v) :=
  Finset.measurable_prod _ fun k _ => (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply k)

private theorem integrable_gaussProd (c : Fin d → ℝ) (v : ℝ≥0) : Integrable (gaussProd c v) := by
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun k => gaussianPDFReal (c k) v)
    fun _ => integrable_gaussianPDFReal _ _

/-- The density of `gaussianMixture μ c v` with respect to Lebesgue measure. -/
private noncomputable def mixtureDensity (μ : Measure T) (c : T → Fin d → ℝ) (v : ℝ≥0)
    (x : Fin d → ℝ) : ℝ :=
  ∑ t, μ.real {t} * gaussProd (c t) v x

omit [MeasurableSingletonClass T] in
private theorem mixtureDensity_nonneg (μ : Measure T) (c : T → Fin d → ℝ) (v : ℝ≥0)
    (x : Fin d → ℝ) : 0 ≤ mixtureDensity μ c v x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg (gaussProd_nonneg _ _ _)

omit [MeasurableSingletonClass T] in
private theorem measurable_mixtureDensity (μ : Measure T) (c : T → Fin d → ℝ) (v : ℝ≥0) :
    Measurable (mixtureDensity μ c v) :=
  Finset.measurable_sum _ fun t _ => (measurable_gaussProd (c t) v).const_mul _

omit [MeasurableSingletonClass T] in
private theorem integrable_mixtureDensity (μ : Measure T) (c : T → Fin d → ℝ) (v : ℝ≥0) :
    Integrable (mixtureDensity μ c v) :=
  integrable_finsetSum _ fun t _ => (integrable_gaussProd (c t) v).const_mul _

private theorem integral_mixtureDensity (μ : Measure T) [IsProbabilityMeasure μ]
    (c : T → Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) : ∫ x, mixtureDensity μ c v x = 1 := by
  unfold mixtureDensity
  rw [integral_finsetSum _ fun t _ => (integrable_gaussProd (c t) v).const_mul _]
  simp only [gaussProd, integral_const_mul, integral_fintype_prod_volume_eq_prod,
    integral_gaussianPDFReal_eq_one _ hv, Finset.prod_const_one, mul_one,
    sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- A product of Gaussians has the product density. -/
private theorem pi_gaussianReal_eq_withDensity (c : Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun k => gaussianReal (c k) v) =
      volume.withDensity fun x => ENNReal.ofReal (gaussProd c v x) := by
  have : ∀ k, SigmaFinite (volume.withDensity (gaussianPDF (c k) v)) := fun k => by
    rw [← gaussianReal_of_var_ne_zero _ hv]; infer_instance
  simp only [gaussianReal_of_var_ne_zero _ hv]
  rw [Measure.pi_withDensity fun k => measurable_gaussianPDF _ _, ← volume_pi]
  congr 1
  funext x
  rw [gaussProd, ENNReal.ofReal_prod_of_nonneg fun k _ => gaussianPDFReal_nonneg _ _ _]
  rfl

/-- The law of a dithered trace has the density `mixtureDensity`. -/
private theorem gaussianMixture_eq_withDensity (μ : Measure T) [IsFiniteMeasure μ]
    (c : T → Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianMixture μ c v =
      volume.withDensity fun x => ENNReal.ofReal (mixtureDensity μ c v x) := by
  rw [gaussianMixture_eq_sum]
  ext A hA
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, pi_gaussianReal_eq_withDensity _ hv,
    withDensity_apply _ hA, smul_eq_mul]
  have hm (t : T) := (measurable_gaussProd (c t) v).ennreal_ofReal
  rw [Finset.sum_congr rfl fun t _ => (lintegral_const_mul _ (hm t)).symm,
    ← lintegral_finsetSum _ fun t _ => (hm t).const_mul _]
  refine lintegral_congr fun x => ?_
  rw [mixtureDensity, ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg measureReal_nonneg
    (gaussProd_nonneg _ _ _)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The law of `N` independent dithered traces has the product density. -/
private theorem pi_gaussianMixture_eq_withDensity (μ : Measure T) [IsProbabilityMeasure μ]
    (c : Fin N → T → Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun j => gaussianMixture μ (c j) v) =
      volume.withDensity fun y => ENNReal.ofReal (∏ j, mixtureDensity μ (c j) v (y j)) := by
  have : ∀ j, SigmaFinite (volume.withDensity fun x =>
      ENNReal.ofReal (mixtureDensity μ (c j) v x)) := fun j => by
    rw [← gaussianMixture_eq_withDensity _ _ hv]; infer_instance
  simp only [gaussianMixture_eq_withDensity _ _ hv]
  rw [Measure.pi_withDensity fun j => (measurable_mixtureDensity μ (c j) v).ennreal_ofReal,
    ← volume_pi]
  congr 1
  funext y
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ => mixtureDensity_nonneg _ _ _ _]

/-! ### The affinity of one trace -/

omit [MeasurableSingletonClass T] in
/-- **Joint concavity of the affinity.** For every coupling `π` of `μ` with itself, the affinity
of the two dithered trace densities is at least the `π`-average of the Gaussian affinities. -/
private theorem sum_coupling_le_integral (μ : Measure T) (c₀ c₁ : T → Fin d → ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) {π : T → T → ℝ} (hπ0 : ∀ t t', 0 ≤ π t t')
    (hπ₁ : ∀ t, ∑ t', π t t' = μ.real {t}) (hπ₂ : ∀ t', ∑ t, π t t' = μ.real {t'}) :
    ∑ t, ∑ t', π t t' * Real.exp (-(∑ k, (c₀ t k - c₁ t' k) ^ 2) / (8 * v)) ≤
      ∫ x, √(mixtureDensity μ c₀ v x) * √(mixtureDensity μ c₁ v x) := by
  have hint (t t' : T) : Integrable fun x => √(gaussProd (c₀ t) v x) * √(gaussProd (c₁ t') v x) :=
    integrable_sqrt_mul_sqrt (gaussProd_nonneg _ _) (gaussProd_nonneg _ _)
      (integrable_gaussProd _ v) (integrable_gaussProd _ v)
  have hsum : Integrable fun x => ∑ t, ∑ t', π t t' *
      (√(gaussProd (c₀ t) v x) * √(gaussProd (c₁ t') v x)) :=
    integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun t' _ => (hint t t').const_mul _
  calc ∑ t, ∑ t', π t t' * Real.exp (-(∑ k, (c₀ t k - c₁ t' k) ^ 2) / (8 * v))
      = ∫ x, ∑ t, ∑ t', π t t' * (√(gaussProd (c₀ t) v x) * √(gaussProd (c₁ t') v x)) := by
        rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun t' _ =>
          (hint t t').const_mul _]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [integral_finsetSum _ fun t' _ => (hint t t').const_mul _]
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [integral_const_mul]
        exact congrArg _ (integral_sqrt_prod_gaussianPDFReal_mul_sqrt _ _ hv).symm
    _ ≤ ∫ x, √(mixtureDensity μ c₀ v x) * √(mixtureDensity μ c₁ v x) := by
      refine integral_mono hsum (integrable_sqrt_mul_sqrt (mixtureDensity_nonneg μ c₀ v)
        (mixtureDensity_nonneg μ c₁ v) (integrable_mixtureDensity μ c₀ v)
        (integrable_mixtureDensity μ c₁ v)) fun x => ?_
      have key (t t' : T) : π t t' * (√(gaussProd (c₀ t) v x) * √(gaussProd (c₁ t') v x)) =
          √(π t t' * gaussProd (c₀ t) v x) * √(π t t' * gaussProd (c₁ t') v x) := by
        rw [Real.sqrt_mul (hπ0 t t'), Real.sqrt_mul (hπ0 t t')]
        linear_combination (-(√(gaussProd (c₀ t) v x) * √(gaussProd (c₁ t') v x))) *
          Real.mul_self_sqrt (hπ0 t t')
      have h₀ : ∑ p : T × T, π p.1 p.2 * gaussProd (c₀ p.1) v x = mixtureDensity μ c₀ v x := by
        rw [Fintype.sum_prod_type, mixtureDensity]
        exact Finset.sum_congr rfl fun t _ => by dsimp only; rw [← Finset.sum_mul, hπ₁]
      have h₁ : ∑ p : T × T, π p.1 p.2 * gaussProd (c₁ p.2) v x = mixtureDensity μ c₁ v x := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, mixtureDensity]
        exact Finset.sum_congr rfl fun t' _ => by dsimp only; rw [← Finset.sum_mul, hπ₂]
      simp only [key]
      rw [← h₀, ← h₁, ← Fintype.sum_prod_type (f := fun p : T × T =>
        √(π p.1 p.2 * gaussProd (c₀ p.1) v x) * √(π p.1 p.2 * gaussProd (c₁ p.2) v x))]
      exact Real.sum_sqrt_mul_sqrt_le _ (fun p => mul_nonneg (hπ0 _ _) (gaussProd_nonneg _ _ _))
        fun p => mul_nonneg (hπ0 _ _) (gaussProd_nonneg _ _ _)

/-! ### Every test: the coupling bound -/

/-- **The `discrete_mixture` bound.** Let `N` independent traces be the mean trace `m_b j`, plus
a dither `D t` with `t` of law `μ`, plus Gaussian noise of variance `v ≥ σsq > 0` in every
sample. Let `π` be a coupling of `μ` with itself: `π ≥ 0` with both marginals `μ`. If under every
trace `∑ π t t' · (1 - exp (-‖m₀ j + D t - m₁ j - D t'‖² / (8 σsq))) ≤ h ≤ 1`, every measurable
test on the record distinguishes the secrets with advantage at most `√(1 - (1 - h)^(2N))`. -/
theorem abs_measureReal_pi_ditherMixture_sub_le (μ : Measure T) [IsProbabilityMeasure μ]
    (D : T → Fin d → ℝ) {m₀ m₁ : Fin N → Fin d → ℝ} {σsq h : ℝ} {v : ℝ≥0} (hσ : 0 < σsq)
    (hv : σsq ≤ v) {π : T → T → ℝ} (hπ0 : ∀ t t', 0 ≤ π t t')
    (hπ₁ : ∀ t, ∑ t', π t t' = μ.real {t}) (hπ₂ : ∀ t', ∑ t, π t t' = μ.real {t'})
    (hh : ∀ j, ∑ t, ∑ t', π t t' *
      (1 - Real.exp (-(∑ k, (m₀ j k + D t k - (m₁ j k + D t' k)) ^ 2) / (8 * σsq))) ≤ h)
    (hh1 : h ≤ 1) {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun j => gaussianMixture μ (fun t k => m₀ j k + D t k) v).real A -
        (Measure.pi fun j => gaussianMixture μ (fun t k => m₁ j k + D t k) v).real A| ≤
      √(1 - (1 - h) ^ (2 * N)) := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp only [NNReal.coe_zero] at hv
    linarith
  set F₀ : Fin N → (Fin d → ℝ) → ℝ := fun j => mixtureDensity μ (fun t k => m₀ j k + D t k) v
  set F₁ : Fin N → (Fin d → ℝ) → ℝ := fun j => mixtureDensity μ (fun t k => m₁ j k + D t k) v
  have hF0 (F : Fin N → (Fin d → ℝ) → ℝ) (c : Fin N → T → Fin d → ℝ)
      (hF : F = fun j => mixtureDensity μ (c j) v) :
      (0 ≤ fun y : Fin N → Fin d → ℝ => ∏ j, F j (y j)) ∧
      Integrable (fun y : Fin N → Fin d → ℝ => ∏ j, F j (y j)) ∧
      ∫ y : Fin N → Fin d → ℝ, ∏ j, F j (y j) = 1 := by
    subst hF
    refine ⟨fun y => Finset.prod_nonneg fun j _ => mixtureDensity_nonneg _ _ _ _, ?_, ?_⟩
    · rw [volume_pi]
      exact Integrable.fintype_prod (f := fun j => mixtureDensity μ (c j) v)
        fun j => integrable_mixtureDensity _ _ _
    · rw [integral_fintype_prod_volume_eq_prod]
      simp only [integral_mixtureDensity _ _ hv0, Finset.prod_const_one]
  obtain ⟨h0₀, hi₀, h1₀⟩ := hF0 F₀ (fun j t k => m₀ j k + D t k) rfl
  obtain ⟨h0₁, hi₁, h1₁⟩ := hF0 F₁ (fun j t k => m₁ j k + D t k) rfl
  rw [pi_gaussianMixture_eq_withDensity μ (fun j t k => m₀ j k + D t k) hv0,
    pi_gaussianMixture_eq_withDensity μ (fun j t k => m₁ j k + D t k) hv0]
  refine (abs_measureReal_withDensity_sub_le h0₀ h0₁ hi₀ hi₁ h1₀ h1₁ hA).trans
    (Real.sqrt_le_sqrt ?_)
  rw [volume_pi, integral_sqrt_prod_mul_sqrt_prod (f := F₀) (g := F₁)
    (fun j _ => mixtureDensity_nonneg _ _ _ _) fun j _ => mixtureDensity_nonneg _ _ _ _]
  -- per trace, the affinity is at least `1 - h`
  have hπ1 : ∑ t, ∑ t', π t t' = 1 := by
    simp only [hπ₁, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hB (j : Fin N) : 1 - h ≤ ∫ x, √(F₀ j x) * √(F₁ j x) := by
    refine le_trans ?_ (sum_coupling_le_integral μ _ _ hv0 hπ0 hπ₁ hπ₂)
    have hj := hh j
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hπ1] at hj
    refine (by linarith : 1 - h ≤ _).trans (Finset.sum_le_sum fun t _ =>
      Finset.sum_le_sum fun t' _ => mul_le_mul_of_nonneg_left ?_ (hπ0 t t'))
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      (by linarith)
  have h0 : 0 ≤ 1 - h := by linarith
  have hprod : (1 - h) ^ N ≤ ∏ j, ∫ x, √(F₀ j x) * √(F₁ j x) := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => h0) fun j _ => hB j
  have := pow_le_pow_left₀ (pow_nonneg h0 N) hprod 2
  rw [pow_mul']
  linarith

/-- `1 - exp (-x / c) ≤ min 1 (x / c)`. -/
private theorem one_sub_exp_neg_div_le_min (x c : ℝ) :
    1 - Real.exp (-x / c) ≤ min 1 (x / c) := by
  rw [neg_div]
  exact le_min (by linarith [Real.exp_pos (-(x / c))])
    (by linarith [Real.add_one_le_exp (-(x / c))])

/-- **The `discrete_mixture` bound, relaxed.** In the setting of
`Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le`, if under every trace
`∑ π t t' · min 1 (‖m₀ j + D t - m₁ j - D t'‖² / (8 σsq)) ≤ h`, every measurable test on the
record has advantage at most `√(2 N h)`. -/
theorem abs_measureReal_pi_ditherMixture_sub_le_sqrt (μ : Measure T) [IsProbabilityMeasure μ]
    (D : T → Fin d → ℝ) {m₀ m₁ : Fin N → Fin d → ℝ} {σsq h : ℝ} {v : ℝ≥0} (hσ : 0 < σsq)
    (hv : σsq ≤ v) {π : T → T → ℝ} (hπ0 : ∀ t t', 0 ≤ π t t')
    (hπ₁ : ∀ t, ∑ t', π t t' = μ.real {t}) (hπ₂ : ∀ t', ∑ t, π t t' = μ.real {t'})
    (hh : ∀ j, ∑ t, ∑ t', π t t' *
      min 1 ((∑ k, (m₀ j k + D t k - (m₁ j k + D t' k)) ^ 2) / (8 * σsq)) ≤ h)
    {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun j => gaussianMixture μ (fun t k => m₀ j k + D t k) v).real A -
        (Measure.pi fun j => gaussianMixture μ (fun t k => m₁ j k + D t k) v).real A| ≤
      √(2 * N * h) := by
  have hπ1 : ∑ t, ∑ t', π t t' = 1 := by
    simp only [hπ₁, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hle (j : Fin N) : ∑ t, ∑ t', π t t' *
      (1 - Real.exp (-(∑ k, (m₀ j k + D t k - (m₁ j k + D t' k)) ^ 2) / (8 * σsq))) ≤
      min h 1 := by
    have hterm (t t' : T) := one_sub_exp_neg_div_le_min
      (∑ k, (m₀ j k + D t k - (m₁ j k + D t' k)) ^ 2) (8 * σsq)
    refine le_min ((Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ =>
      mul_le_mul_of_nonneg_left (hterm t t') (hπ0 t t')).trans (hh j)) ?_
    refine (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ =>
      mul_le_mul_of_nonneg_left ((hterm t t').trans (min_le_left _ _)) (hπ0 t t')).trans ?_
    simp only [mul_one, hπ1, le_refl]
  refine (abs_measureReal_pi_ditherMixture_sub_le μ D hσ hv hπ0 hπ₁ hπ₂ hle (min_le_right _ _)
    hA).trans (Real.sqrt_le_sqrt ?_)
  have hb := one_add_mul_le_pow (a := -min h 1) (by linarith [min_le_right h 1]) (2 * N)
  rw [← sub_eq_add_neg] at hb
  push_cast at hb
  have : (2 * N : ℝ) * min h 1 ≤ 2 * N * h :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  linarith

/-- The coupling check over `ℚ`: `π ≥ 0`, and both marginals of `π` are the weights `w`. With a
finite index type it is decidable. -/
def IsRatCoupling (w : T → ℚ) (π : T → T → ℚ) : Prop :=
  (∀ t t', 0 ≤ π t t') ∧ (∀ t, ∑ t', π t t' = w t) ∧ ∀ t', ∑ t, π t t' = w t'

instance (w : T → ℚ) (π : T → T → ℚ) : Decidable (IsRatCoupling w π) :=
  inferInstanceAs (Decidable ((∀ t t', 0 ≤ π t t') ∧ (∀ t, ∑ t', π t t' = w t) ∧
    ∀ t', ∑ t, π t t' = w t'))

/-- **The checkable form.** With rational dither weights `w = μ {·}`, a rational coupling `π`
(`Cslib.Probability.IsRatCoupling`), and rational dither, means, `σsq` and `h`, the hypotheses
of `Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le_sqrt` are rational checks, all
decidable: every measurable test has advantage at most `√(2 N h)`. -/
theorem abs_measureReal_pi_ditherMixture_sub_le_of_rat (μ : Measure T) [IsProbabilityMeasure μ]
    {w : T → ℚ} (hμ : ∀ t, μ.real {t} = w t) {π : T → T → ℚ} (hπ : IsRatCoupling w π)
    (D : T → Fin d → ℚ) {m₀ m₁ : Fin N → Fin d → ℚ} {σsq h : ℚ} {v : ℝ≥0} (hσ : 0 < σsq)
    (hv : (σsq : ℝ) ≤ v)
    (hh : ∀ j, ∑ t, ∑ t', π t t' *
      min 1 ((∑ k, (m₀ j k + D t k - (m₁ j k + D t' k)) ^ 2) / (8 * σsq)) ≤ h)
    {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun j => gaussianMixture μ (fun t k => (m₀ j k : ℝ) + D t k) v).real A -
        (Measure.pi fun j => gaussianMixture μ (fun t k => (m₁ j k : ℝ) + D t k) v).real A| ≤
      √(2 * N * (h : ℝ)) := by
  obtain ⟨h0, h1, h2⟩ := hπ
  exact abs_measureReal_pi_ditherMixture_sub_le_sqrt μ (fun t k => (D t k : ℝ))
    (m₀ := fun j k => (m₀ j k : ℝ)) (m₁ := fun j k => (m₁ j k : ℝ))
    (π := fun t t' => (π t t' : ℝ)) (by exact_mod_cast hσ) hv
    (fun t t' => by exact_mod_cast h0 t t') (fun t => by rw [hμ]; exact_mod_cast h1 t)
    (fun t' => by rw [hμ]; exact_mod_cast h2 t') (fun j => by exact_mod_cast hh j) hA

/-! ### The diagonal coupling and the Gaussian floor -/

/-- **The diagonal coupling.** In the setting of
`Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le`, if the mean traces differ by at
most `|a|` in Euclidean norm, every measurable test has advantage at most
`√(1 - exp (-(N a² / (4 σsq))))`, whatever the dither law. This is never weaker than the Gaussian
floor `√(N a² / (4 σsq))` (`Cslib.Probability.sqrt_one_sub_exp_neg_le_sqrt`). -/
theorem abs_measureReal_pi_ditherMixture_sub_le_of_diag (μ : Measure T) [IsProbabilityMeasure μ]
    (D : T → Fin d → ℝ) {m₀ m₁ : Fin N → Fin d → ℝ} {a σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq)
    (hv : σsq ≤ v) (hs : ∀ j, ∑ k, (m₀ j k - m₁ j k) ^ 2 ≤ a ^ 2)
    {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun j => gaussianMixture μ (fun t k => m₀ j k + D t k) v).real A -
        (Measure.pi fun j => gaussianMixture μ (fun t k => m₁ j k + D t k) v).real A| ≤
      √(1 - Real.exp (-(N * a ^ 2 / (4 * σsq)))) := by
  classical
  refine (abs_measureReal_pi_ditherMixture_sub_le μ D hσ hv
    (π := fun t t' => if t = t' then μ.real {t} else 0)
    (h := 1 - Real.exp (-a ^ 2 / (8 * σsq)))
    (fun t t' => by split_ifs <;> simp [measureReal_nonneg])
    (fun t => by simp) (fun t' => by simp) (fun j => ?_)
    (by linarith [Real.exp_pos (-a ^ 2 / (8 * σsq))]) hA).trans_eq ?_
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      add_sub_add_right_eq_sub, ← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ,
      probReal_univ, one_mul]
    rw [sub_le_sub_iff_left, Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (hs j) (by positivity)
  · rw [sub_sub_cancel, ← Real.exp_natCast_mul]
    congr 3
    push_cast
    field_simp
    ring

/-- The diagonal-coupling bound is at most the Gaussian-floor bound:
`√(1 - exp (-x)) ≤ √x`, since `1 - exp (-x) ≤ x`. -/
theorem sqrt_one_sub_exp_neg_le_sqrt (x : ℝ) : √(1 - Real.exp (-x)) ≤ √x :=
  Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (-x)])

end Cslib.Probability
