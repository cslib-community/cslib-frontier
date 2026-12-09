/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Layercake
import CslibFrontier.Probability.Distinguishing
import CslibFrontier.Probability.Divergence.Product

/-!
# Extra independent noise never helps the attacker

Let the law of an observation under each secret be `P₀` or `P₁`, and let the attacker see it only
after further noise that does not depend on the secret: added independent noise of any law `ρ`
(the law becomes the convolution `P_b ∗ ρ`), an observation `g (X, Z)` with `Z ~ ρ` independent of
`X`, or in general `X` pushed through a Markov kernel `κ`. Then every bound on how well events
separate `P₀` from `P₁` still holds after the noise. This is milestone 4b's "only a certified
Gaussian component counts" for analog noise sources: a certified Gaussian floor of variance at
least `σ²` at the port gives the bounds of `CslibFrontier.Probability.Distinguishing` with `σ²`
alone, whatever else is added (avalanche bursts, `1/f` noise, quantization, a dither), even when
that extra noise is not Gaussian or is correlated across samples and traces.

* **Events** (`Cslib.Probability.comp_apply_le_mul_add`,
  `Cslib.Probability.map_prod_apply_le_mul_add`, `Cslib.Probability.conv_apply_le_mul_add`): if
  `P₀ B ≤ r · P₁ B + δ` for every measurable `B`, the same holds for the noisy laws. The noisy
  probability of `A` is `∫ f dP_b` with `f x = κ x A ∈ [0, 1]`, and by the layer-cake formula
  `∫ f dP_b = ∫₀¹ P_b {f > t} dt`, so the bound on each event `{f > t}` integrates to the same
  bound for `f` (`Cslib.Probability.lintegral_le_mul_lintegral_add_of_measure_le`). With `r = 1`
  in both directions this is the advantage bound
  (`Cslib.Probability.abs_measureReal_comp_sub_le`,
  `Cslib.Probability.abs_measureReal_conv_sub_le`); with `r = exp ε` it is the post-processing
  property of `(ε, δ)`-closeness.
* **Kullback–Leibler** (`Cslib.Probability.klDiv_map_prod_le`,
  `Cslib.Probability.klDiv_conv_le`): `klDiv (P₀ ∗ ρ) (P₁ ∗ ρ) ≤ klDiv P₀ P₁`, from Mathlib's data
  processing inequality `InformationTheory.klDiv_map_le` and the tensorization
  `Cslib.Probability.klDiv_prod`. For a Markov kernel it is Mathlib's
  `InformationTheory.klDiv_comp_right_le`.
* **The Gaussian floor**
  (`Cslib.Probability.abs_measureReal_pi_gaussianReal_conv_sub_le`,
  `Cslib.Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_conv_sub`): with
  trace laws `(Measure.pi fun j => Measure.pi fun k => gaussianReal (s_b j k) v) ∗ ρ` for any
  probability law `ρ` of the extra noise on the whole record, every test has advantage at most
  `√(N a² / (4 σ²))`, so advantage `δ` needs `4 δ² σ² ≤ N a²`, as without `ρ`.

The Hellinger and Rényi routes of the repository are stated for probability mass functions, where
data processing is already proved (`Cslib.Probability.hellingerSq_bind_le`,
`Cslib.Probability.renyiDiv_bind_le`); for measures every such route ends in an advantage bound,
which the event bound above carries through the noise.

## Main results

* `Cslib.Probability.lintegral_le_mul_lintegral_add_of_measure_le`: event bounds extend to
  functions with values in `[0, 1]`.
* `Cslib.Probability.comp_apply_le_mul_add`, `Cslib.Probability.map_prod_apply_le_mul_add`,
  `Cslib.Probability.conv_apply_le_mul_add`: event bounds survive a Markov kernel, independent
  noise through a measurable map, and convolution.
* `Cslib.Probability.abs_measureReal_comp_sub_le`, `Cslib.Probability.abs_measureReal_conv_sub_le`:
  the advantage form.
* `Cslib.Probability.klDiv_map_prod_le`, `Cslib.Probability.klDiv_conv_le`: the divergence form.
* `Cslib.Probability.abs_measureReal_pi_gaussianReal_conv_sub_le`,
  `Cslib.Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_conv_sub`: the
  Gaussian-floor bounds with any further independent noise.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

variable {Ω Ω' Z : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {mZ : MeasurableSpace Z} {μ ν : Measure Ω} {r δ : ℝ≥0∞}

/-- **Event bounds extend to `[0, 1]`-valued functions.** If `μ B ≤ r · ν B + δ` for every
measurable `B`, then `∫⁻ f dμ ≤ r · ∫⁻ f dν + δ` for every measurable `f ≤ 1`. By the layer-cake
formula both integrals are `∫₀¹` of the measures of the level sets `{f > t}`. -/
theorem lintegral_le_mul_lintegral_add_of_measure_le
    (h : ∀ B, MeasurableSet B → μ B ≤ r * ν B + δ) {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (hf1 : ∀ x, f x ≤ 1) :
    ∫⁻ x, f x ∂μ ≤ r * ∫⁻ x, f x ∂ν + δ := by
  set g : Ω → ℝ := fun x => (f x).toReal
  have hfg : f = fun x => ENNReal.ofReal (g x) :=
    funext fun x => (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hf1 x))).symm
  have hg : Measurable g := hf.ennreal_toReal
  have hg1 (x : Ω) : g x ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hf1 x)
  have hg0 : 0 ≤ᵐ[μ] g := ae_of_all _ fun _ => ENNReal.toReal_nonneg
  rw [hfg, lintegral_eq_lintegral_meas_lt μ hg0 hg.aemeasurable,
    lintegral_eq_lintegral_meas_lt ν (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hg.aemeasurable]
  have hν : Measurable fun t : ℝ => ν {x | t < g x} :=
    Antitone.measurable fun s t hst => measure_mono fun x (hx : t < g x) => hst.trans_lt hx
  calc ∫⁻ t in Ioi 0, μ {x | t < g x}
      ≤ ∫⁻ t in Ioi 0, (r * ν {x | t < g x} + (Iio (1 : ℝ)).indicator (fun _ => δ) t) := by
        refine lintegral_mono fun t => ?_
        by_cases ht : t < 1
        · rw [indicator_of_mem (mem_Iio.2 ht)]
          exact h _ (measurableSet_lt measurable_const hg)
        · have hempty : {x | t < g x} = ∅ :=
            eq_empty_of_forall_notMem fun x hx => ht (lt_of_lt_of_le hx (hg1 x))
          rw [hempty, measure_empty]
          exact bot_le
    _ = r * (∫⁻ t in Ioi 0, ν {x | t < g x}) + δ := by
        rw [lintegral_add_left (hν.const_mul r), lintegral_const_mul r hν,
          lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
          Iio_inter_Ioi, Real.volume_Ioo]
        simp

/-- **Event bounds survive a Markov kernel.** If `μ B ≤ r · ν B + δ` for every measurable `B`,
then `(κ ∘ₘ μ) A ≤ r · (κ ∘ₘ ν) A + δ` for every Markov kernel `κ` and measurable `A`. -/
theorem comp_apply_le_mul_add (κ : Kernel Ω Ω') [IsMarkovKernel κ]
    (h : ∀ B, MeasurableSet B → μ B ≤ r * ν B + δ) {A : Set Ω'} (hA : MeasurableSet A) :
    (κ ∘ₘ μ) A ≤ r * (κ ∘ₘ ν) A + δ := by
  rw [Measure.bind_apply hA κ.measurable.aemeasurable,
    Measure.bind_apply hA κ.measurable.aemeasurable]
  exact lintegral_le_mul_lintegral_add_of_measure_le h (κ.measurable_coe hA) fun _ => prob_le_one

/-- **Event bounds survive independent noise.** If `μ B ≤ r · ν B + δ` for every measurable `B`,
and the observation is `g (X, Z)` with `Z ~ ρ` independent of `X`, then the same bound holds for
the laws of the observation: `(μ.prod ρ).map g A ≤ r · (ν.prod ρ).map g A + δ`. -/
theorem map_prod_apply_le_mul_add (ρ : Measure Z) [IsProbabilityMeasure ρ] {g : Ω × Z → Ω'}
    (hg : Measurable g) (h : ∀ B, MeasurableSet B → μ B ≤ r * ν B + δ) {A : Set Ω'}
    (hA : MeasurableSet A) :
    (μ.prod ρ).map g A ≤ r * (ν.prod ρ).map g A + δ := by
  rw [Measure.map_apply hg hA, Measure.map_apply hg hA, Measure.prod_apply (hg hA),
    Measure.prod_apply (hg hA)]
  exact lintegral_le_mul_lintegral_add_of_measure_le h (measurable_measure_prodMk_left (hg hA))
    fun _ => prob_le_one

/-- **Event bounds survive added independent noise.** If `μ B ≤ r · ν B + δ` for every measurable
`B`, then `(μ ∗ ρ) A ≤ r · (ν ∗ ρ) A + δ` for every probability law `ρ` of the added noise. -/
theorem conv_apply_le_mul_add [AddMonoid Ω] [MeasurableAdd₂ Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (h : ∀ B, MeasurableSet B → μ B ≤ r * ν B + δ) {A : Set Ω}
    (hA : MeasurableSet A) :
    (μ ∗ ρ) A ≤ r * (ν ∗ ρ) A + δ :=
  map_prod_apply_le_mul_add ρ measurable_add h hA

/-- An advantage bound on every event, as two one-sided bounds on measures. -/
private theorem measure_le_add_of_abs_measureReal_sub_le {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {c : ℝ} (h : ∀ B, MeasurableSet B → |μ.real B - ν.real B| ≤ c)
    {B : Set Ω} (hB : MeasurableSet B) : μ B ≤ 1 * ν B + ENNReal.ofReal c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h B hB)
  rw [one_mul, ← ofReal_measureReal, ← ofReal_measureReal,
    ← ENNReal.ofReal_add measureReal_nonneg hc]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (h B hB)).2])

/-- Two one-sided bounds on the measures of an event, as an advantage bound. -/
private theorem abs_measureReal_sub_le_of_le_add {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {c : ℝ} (hc : 0 ≤ c) {A : Set Ω} (h₁ : μ A ≤ 1 * ν A + ENNReal.ofReal c)
    (h₂ : ν A ≤ 1 * μ A + ENNReal.ofReal c) : |μ.real A - ν.real A| ≤ c := by
  rw [one_mul] at h₁ h₂
  have key {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (h : μ A ≤ ν A + ENNReal.ofReal c) : μ.real A ≤ ν.real A + c := by
    have := ENNReal.toReal_mono (by finiteness) h
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc] at this
  exact abs_sub_le_iff.2 ⟨by linarith [key h₁], by linarith [key h₂]⟩

/-- **Advantage survives a Markov kernel.** If every measurable event separates the probability
measures `μ` and `ν` by at most `c`, then every measurable event separates `κ ∘ₘ μ` and `κ ∘ₘ ν` by
at most `c`, for every Markov kernel `κ`. -/
theorem abs_measureReal_comp_sub_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel Ω Ω') [IsMarkovKernel κ] {c : ℝ}
    (h : ∀ B, MeasurableSet B → |μ.real B - ν.real B| ≤ c) {A : Set Ω'} (hA : MeasurableSet A) :
    |(κ ∘ₘ μ).real A - (κ ∘ₘ ν).real A| ≤ c :=
  abs_measureReal_sub_le_of_le_add ((abs_nonneg _).trans (h ∅ .empty))
    (comp_apply_le_mul_add κ (fun _ hB => measure_le_add_of_abs_measureReal_sub_le h hB) hA)
    (comp_apply_le_mul_add κ (fun _ hB => measure_le_add_of_abs_measureReal_sub_le
      (fun B hB => abs_sub_comm (μ.real B) (ν.real B) ▸ h B hB) hB) hA)

/-- **Advantage survives added independent noise.** If every measurable event separates the
probability measures `μ` and `ν` by at most `c`, then every measurable event separates `μ ∗ ρ` and
`ν ∗ ρ` by at most `c`, for every probability law `ρ` of the added noise. -/
theorem abs_measureReal_conv_sub_le [AddMonoid Ω] [MeasurableAdd₂ Ω] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (ρ : Measure Ω) [IsProbabilityMeasure ρ] {c : ℝ}
    (h : ∀ B, MeasurableSet B → |μ.real B - ν.real B| ≤ c) {A : Set Ω} (hA : MeasurableSet A) :
    |(μ ∗ ρ).real A - (ν ∗ ρ).real A| ≤ c :=
  abs_measureReal_sub_le_of_le_add ((abs_nonneg _).trans (h ∅ .empty))
    (conv_apply_le_mul_add ρ (fun _ hB => measure_le_add_of_abs_measureReal_sub_le h hB) hA)
    (conv_apply_le_mul_add ρ (fun _ hB => measure_le_add_of_abs_measureReal_sub_le
      (fun B hB => abs_sub_comm (μ.real B) (ν.real B) ▸ h B hB) hB) hA)

/-- **Independent noise does not increase the divergence.** For an observation `g (X, Z)` with
`Z ~ ρ` independent of `X`, `klDiv ((μ.prod ρ).map g) ((ν.prod ρ).map g) ≤ klDiv μ ν`. -/
theorem klDiv_map_prod_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ρ : Measure Z)
    [IsProbabilityMeasure ρ] {g : Ω × Z → Ω'} (hg : Measurable g) :
    klDiv ((μ.prod ρ).map g) ((ν.prod ρ).map g) ≤ klDiv μ ν :=
  (klDiv_map_le _ _ hg).trans_eq (by rw [klDiv_prod, klDiv_self, add_zero])

/-- **Added independent noise does not increase the divergence:**
`klDiv (μ ∗ ρ) (ν ∗ ρ) ≤ klDiv μ ν`. -/
theorem klDiv_conv_le [AddMonoid Ω] [MeasurableAdd₂ Ω] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
    klDiv (μ ∗ ρ) (ν ∗ ρ) ≤ klDiv μ ν :=
  klDiv_map_prod_le ρ measurable_add

variable {N d : ℕ} {s₀ s₁ : Fin N → Fin d → ℝ} {a σsq : ℝ} {v : ℝ≥0}
  {A : Set (Fin N → Fin d → ℝ)}

/-- **The Gaussian floor bounds the advantage whatever else is added.** Let `N` traces of `d`
samples be the signal `s_b j k` plus Gaussian noise of variance `v ≥ σsq > 0`, independent across
samples and traces, plus further noise of any law `ρ` on the whole record, independent of the
Gaussian part and of the secret (not necessarily Gaussian, possibly correlated across samples and
traces). If the signals differ by at most `a` per trace in Euclidean norm, every measurable test
has advantage at most `√(N a² / (4 σsq))`. -/
theorem abs_measureReal_pi_gaussianReal_conv_sub_le (ρ : Measure (Fin N → Fin d → ℝ))
    [IsProbabilityMeasure ρ] (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2) (hA : MeasurableSet A) :
    |((Measure.pi fun j => Measure.pi fun k => gaussianReal (s₀ j k) v) ∗ ρ).real A -
        ((Measure.pi fun j => Measure.pi fun k => gaussianReal (s₁ j k) v) ∗ ρ).real A| ≤
      √(N * a ^ 2 / (4 * σsq)) :=
  abs_measureReal_conv_sub_le ρ (fun _ hB => abs_measureReal_pi_gaussianReal_sub_le hσ hv hs hB)
    hA

/-- **Trace-count lower bound with a Gaussian floor and any further independent noise.** In the
setting of `abs_measureReal_pi_gaussianReal_conv_sub_le`, a test with advantage at least `δ ≥ 0`
needs `4 δ² σsq ≤ N a²`. -/
theorem four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_conv_sub
    (ρ : Measure (Fin N → Fin d → ℝ)) [IsProbabilityMeasure ρ] (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2) (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hadv : δ ≤
      |((Measure.pi fun j => Measure.pi fun k => gaussianReal (s₀ j k) v) ∗ ρ).real A -
        ((Measure.pi fun j => Measure.pi fun k => gaussianReal (s₁ j k) v) ∗ ρ).real A|) :
    4 * δ ^ 2 * σsq ≤ N * a ^ 2 := by
  have h := hadv.trans (abs_measureReal_pi_gaussianReal_conv_sub_le ρ hσ hv hs hA)
  have h2 : δ ^ 2 ≤ N * a ^ 2 / (4 * σsq) :=
    calc δ ^ 2 ≤ √(N * a ^ 2 / (4 * σsq)) ^ 2 := pow_le_pow_left₀ hδ h 2
      _ = N * a ^ 2 / (4 * σsq) := Real.sq_sqrt (div_nonneg (by positivity) (by linarith))
  rw [le_div_iff₀ (by linarith)] at h2
  linarith

end Cslib.Probability
