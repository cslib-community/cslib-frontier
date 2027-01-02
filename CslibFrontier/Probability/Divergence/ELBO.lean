/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Divergence.LogRatio
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.StrongLaw
import CslibFrontier.Probability.DonskerVaradhan
import CslibFrontier.Probability.Divergence.Gaussian
import CslibFrontier.Probability.Divergence.Product

/-!
# Monte Carlo estimation of the evidence lower bound

For one observation the joint density slice defines a finite measure whose total mass
is the evidence. Normalization gives the posterior. The signed integral in (4.16)
is defined even when the separate expectations in the first objective are not.

For sampling, let `f` be the log likelihood given the latent variable, `Q` the prior,
and `R` the recognition law. Subtracting the log density ratio of recognition law to prior
from `f` gives the log of the joint-to-recognition density ratio in
[PolyanskiyWu2025, Example 4.2, (4.17)–(4.18)]. The evidence lower bound is its expectation.

We maximize over recognition laws at each fixed decoder. This leaves the outer likelihood
optimization unchanged. For fixed parameters the empirical mean converges almost surely,
without any claim that a stochastic gradient algorithm converges.

The expected sum over recognition samples falls short of the corresponding multiple of
the log evidence by the same multiple of the divergence to the posterior. Independence
is unnecessary for this identity. For a diagonal Gaussian encoder, affine transformation
of standard normal coordinates realizes the recognition law and the KL penalty against
the standard normal prior can be evaluated without sampling.
-/

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped NNReal ENNReal

namespace Cslib.Probability

variable {X : Type*} [MeasurableSpace X]

private lemma shift_parts (x : EReal) (c : ℝ) :
    (x + c).toENNReal + (-x).toENNReal + ENNReal.ofReal (-c) =
      (-(x + c)).toENNReal + x.toENNReal + ENNReal.ofReal c := by
  cases x with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg]
    simp only [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_ofReal']
    grind

private lemma score_shift {a b d : ℝ≥0∞} {c : ℝ} (ha : a ≠ ⊤)
    (h : a + d + ENNReal.ofReal (-c) = b + ENNReal.ofReal c) :
    (a : EReal) - b = c - (d : EReal) := by
  by_cases hd : d = ⊤
  · have hb : b = ⊤ := by
      by_contra hn
      exact (ENNReal.add_ne_top.mpr ⟨hn, ENNReal.ofReal_ne_top⟩)
        (by rw [← h, hd, add_top, top_add])
    simp [hb, hd]
  have hb := ne_top_of_le_ne_top (show b + ENNReal.ofReal c ≠ ⊤ by rw [← h]; finiteness)
    le_self_add
  have he := congrArg ENNReal.toReal h
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at he
  simp only [ENNReal.toReal_ofReal'] at he
  rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb,
    ← EReal.coe_ennreal_toReal hd, ← EReal.coe_sub, ← EReal.coe_sub]
  congr 1
  grind

/-- Expected log ratio of the unnormalized joint slice to a recognition law, in nats.
Use a reference `μ` dominating the recognition law, with Lebesgue decompositions of that law
and the positive finite slice `M` relative to `μ`. -/
public noncomputable def evidenceLowerBound (M R μ : Measure X) : EReal :=
  ((∫⁻ x, logRatioPos M R μ x ∂R) : EReal) - (∫⁻ x, logRatioPos R M μ x ∂R)

/-- The second objective in [PolyanskiyWu2025, (4.16)], evaluated without separating
the log likelihood and the entropy penalty. The unnormalized joint slice `M` has
positive finite mass, the evidence. Its normalization is the posterior. Any recognition
law `R` is allowed by taking `μ = R`. Only the negative part can have infinite integral. -/
public theorem evidenceLowerBound_eq {M R μ : Measure X} [IsFiniteMeasure M]
    [IsProbabilityMeasure R] [M.HaveLebesgueDecomposition μ] [R.HaveLebesgueDecomposition μ]
    (hr : R ≪ μ)
    (hz : M Set.univ ≠ 0) :
    (∫⁻ x, logRatioPos M R μ x ∂R) ≠ ⊤ ∧
      evidenceLowerBound M R μ =
        ENNReal.log (M Set.univ) - klDiv R ((M Set.univ)⁻¹ • M) := by
  let z := M Set.univ
  let c := Real.log z.toReal
  have ht : z ≠ ⊤ := measure_ne_top _ _
  let P := z⁻¹ • M
  have : IsProbabilityMeasure P := ⟨by
    rw [show P = z⁻¹ • M from rfl, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hz ht⟩
  have hs : z • P = M := by
    rw [show P = z⁻¹ • M from rfl, smul_smul, ENNReal.mul_inv_cancel hz ht, one_smul]
  have hshift : ∀ᵐ x ∂R, extendedLogRatio (M.rnDeriv μ x) (R.rnDeriv μ x) =
      extendedLogRatio (P.rnDeriv μ x) (R.rnDeriv μ x) + c := by
    filter_upwards [Measure.rnDeriv_pos hr,
      hr.ae_le (Measure.rnDeriv_smul_left_of_ne_top P μ ht)] with x hx he
    rw [hs, Pi.smul_apply, smul_eq_mul, mul_comm] at he
    rw [he, extendedLogRatio_mul_left (a := P.rnDeriv μ x) (b := R.rnDeriv μ x)
      (by simp [hx.ne']) hz ht, ENNReal.log_pos_real hz ht, EReal.sub_add_cancel]
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_logRatioPos_reverse_le_exp_neg_one hr P)
  have ha : (∫⁻ x, logRatioPos M R μ x ∂R) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := ∫⁻ x, logRatioPos P R μ x + ENNReal.ofReal c ∂R)
    · rw [lintegral_add_right _ measurable_const]
      simp [hf]
    apply lintegral_mono_ae
    filter_upwards [hshift] with x hx
    simp only [logRatioPos_eq_toENNReal]
    rw [hx]
    simpa only [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe] using
      (EReal.toENNReal_add_le (x := extendedLogRatio (P.rnDeriv μ x) (R.rnDeriv μ x)) (y := c))
  refine ⟨ha, ?_⟩
  rw [ENNReal.log_pos_real hz ht]
  unfold evidenceLowerBound
  apply score_shift ha
  have he : (fun x => logRatioPos M R μ x + logRatioPos R P μ x + ENNReal.ofReal (-c)) =ᵐ[R]
      fun x => logRatioPos R M μ x + logRatioPos P R μ x + ENNReal.ofReal c := by
    filter_upwards [hshift, hr.ae_le (Measure.rnDeriv_ne_top R μ)] with x hx ht'
    simp only [logRatioPos_eq_toENNReal]
    rw [extendedLogRatio_swap (a := M.rnDeriv μ x) (.inr ht'),
      extendedLogRatio_swap (a := P.rnDeriv μ x) (.inr ht'), hx]
    exact shift_parts _ _
  have h := lintegral_congr_ae he
  simp only [lintegral_add_right _ measurable_const, lintegral_add_left
    (measurable_logRatioPos _ _ _), lintegral_const, measure_univ, mul_one,
    lintegral_logRatioPos_eq (Q := P) hr] at h
  apply (ENNReal.add_left_inj hf).mp
  convert h using 1 <;> ac_rfl

private theorem integral_sub_llr_eq {α : Type*} [MeasurableSpace α]
    {Q R : Measure α} [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hk : klDiv R Q ≠ ⊤) {f : α → ℝ}
    (hf : Integrable f R) (he : Integrable (fun x => exp (f x)) Q) :
    (∫ x, (f - llr R Q) x ∂R) = log (∫ x, exp (f x) ∂Q) - (klDiv R (Q.tilted f)).toReal := by
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp hk
  rw [integral_sub' hf hi, toReal_klDiv_tilted_right hk hf he,
    toReal_klDiv_of_measure_eq hac (by simp)]
  ring

/-- For a fixed decoder, the maximum in [PolyanskiyWu2025, Example 4.2, (4.17)] over
all recognition laws equals the sample log likelihood. The measures `M i` are the
unnormalized joint slices at the observations. Only their masses must be positive
and finite. Each candidate serves as its own base measure, including
singular recognition laws. The pointwise maximum leaves any outer optimization
over decoders unchanged. -/
public theorem isGreatest_sum_evidenceLowerBound {ι : Type*} [Fintype ι]
    (M : ι → Measure X) [∀ i, IsFiniteMeasure (M i)] (hz : ∀ i, M i Set.univ ≠ 0) :
    IsGreatest {v : EReal | ∃ R : ι → Measure X, (∀ i, IsProbabilityMeasure (R i)) ∧
      v = ∑ i, evidenceLowerBound (M i) (R i) (R i)}
      (∑ i, ENNReal.log (M i Set.univ)) := by
  have h (i : ι) (R : Measure X) [IsProbabilityMeasure R] :=
    (evidenceLowerBound_eq (M := M i) (R := R) (μ := R) .rfl (hz i)).2
  constructor
  · let P := fun i => (M i Set.univ)⁻¹ • M i
    have hp : ∀ i, IsProbabilityMeasure (P i) := fun i => ⟨by
      simp only [P, smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (hz i) (measure_ne_top _ _)⟩
    refine ⟨P, hp, Finset.sum_congr rfl fun i _ => ?_⟩
    rw [h i (P i), show (M i Set.univ)⁻¹ • M i = P i from rfl, klDiv_self]
    simp
  · rintro _ ⟨R, hp, rfl⟩
    refine Finset.sum_le_sum fun i _ => ?_
    rw [h i (R i), sub_eq_add_neg]
    apply add_le_of_nonpos_right
    simpa using EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_nonneg
      (klDiv (R i) ((M i Set.univ)⁻¹ • M i)))

/-- The outer maximum in Example 4.2 need not exist. For a single observation
`y`, a constant Gaussian decoder centered at `y` can realize every real log
likelihood by varying its positive variance. Taking the prior itself as the
recognition law gives the same value for the evidence lower bound. -/
public theorem exists_gaussian_evidenceLowerBound_eq (Q : Measure X) [IsProbabilityMeasure Q]
    (y r : ℝ) :
    ∃ v : ℝ≥0, 0 < v ∧ log (gaussianPDFReal y v y) = r ∧
      evidenceLowerBound (ENNReal.ofReal (gaussianPDFReal y v y) • Q) Q Q = r := by
  let v : ℝ≥0 := ⟨exp (-r) ^ 2 / (2 * π), by positivity⟩
  have hv : 0 < v := by
    change 0 < exp (-r) ^ 2 / (2 * π)
    positivity
  have hp : gaussianPDFReal y v y = exp r := by
    have he : 2 * π * v = exp (-r) ^ 2 :=
      mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)
    rw [gaussianPDFReal_def, he, sqrt_sq (exp_pos _).le]
    simp [exp_neg]
  refine ⟨v, hv, ?_, ?_⟩
  · rw [hp, log_exp]
  rw [hp]
  let c := ENNReal.ofReal (exp r)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos r)).ne'
  have ht : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : (c • Q) Set.univ = c := by simp
  have : IsFiniteMeasure (c • Q) := ⟨hm.trans_lt ht.lt_top⟩
  have ee := evidenceLowerBound_eq (M := c • Q) (R := Q) (μ := Q) .rfl (hm.trans_ne hc)
  rw [ee.2,
    hm, smul_smul, ENNReal.inv_mul_cancel hc ht, one_smul, klDiv_self,
    ENNReal.log_pos_real hc ht]
  simp [c, ENNReal.toReal_ofReal (exp_pos _).le]

/-- Expected Monte Carlo objective in [PolyanskiyWu2025, Example 4.2, (4.18)].
Index by observation and simulation replicate together. Each posterior is the prior
tilted by that observation's log likelihood. -/
public theorem integral_sum_logLikelihood_sub_llr {α Ω ι : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] [Fintype ι] {Q : Measure α} [IsProbabilityMeasure Q]
    {R : ι → Measure α} [∀ i, IsProbabilityMeasure (R i)] {P : Measure Ω} {X : ι → Ω → α}
    (hX : ∀ i, HasLaw (X i) (R i) P) (hk : ∀ i, klDiv (R i) Q ≠ ⊤) {f : ι → α → ℝ}
    (hf : ∀ i, Integrable (f i) (R i)) (he : ∀ i, Integrable (fun x => exp (f i x)) Q) :
    (∫ ω, ∑ i, (f i (X i ω) - llr (R i) Q (X i ω)) ∂P) =
      ∑ i, (log (∫ x, exp (f i x) ∂Q) - (klDiv (R i) (Q.tilted (f i))).toReal) := by
  have h (i : ι) := (hf i).sub (klDiv_ne_top_iff.mp (hk i)).2
  rw [integral_finsetSum (f := fun i ω => f i (X i ω) - llr (R i) Q (X i ω)) _
    (fun i _ => (hX i).integrable_comp (h i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∫ ω, ((f i - llr (R i) Q) ∘ X i) ω ∂P) = _
  rw [(hX i).integral_comp (h i).1, integral_sub_llr_eq (hk i) (hf i) (he i)]

open Filter Topology

/-- For fixed parameters and an observation, the normalized Monte Carlo objective
converges almost surely to the ELBO. This is a sampling guarantee only. -/
public theorem tendsto_sum_logLikelihood_sub_llr {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {Q R : Measure α} [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {P : Measure Ω} {X : ℕ → Ω → α} (hX : ∀ i, HasLaw (X i) R P)
    (hind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hk : klDiv R Q ≠ ⊤) {f : α → ℝ}
    (hf : Integrable f R) (he : Integrable (fun x => exp (f x)) Q) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, (f (X i ω) - llr R Q (X i ω))) / n) atTop
      (𝓝 (log (∫ x, exp (f x) ∂Q) - (klDiv R (Q.tilted f)).toReal)) := by
  have hi := hf.sub (klDiv_ne_top_iff.mp hk).2
  have hg (i : ℕ) : AEMeasurable (f - llr R Q) (P.map (X i)) := by
    rw [(hX i).map_eq]
    exact hi.aemeasurable
  rw [← integral_sub_llr_eq hk hf he, ← (hX 0).integral_comp hi.1]
  exact strong_law_ae_real (fun i => (f - llr R Q) ∘ X i) ((hX 0).integrable_comp hi)
    (fun i j hij => (hind hij).comp₀ (hX i).aemeasurable (hX j).aemeasurable (hg i) (hg j))
    (fun i => ((hX i).identDistrib (hX 0)).comp_of_aemeasurable (hg i))

/-- Reparameterization of the diagonal Gaussian recognition model by standard normal noise.
The scale on each coordinate is its standard deviation. -/
public theorem hasLaw_diagonalGaussian {n : ℕ} (m : Fin n → ℝ) (s : Fin n → ℝ≥0) :
    HasLaw (fun z i => m i + s i * z i)
      (Measure.pi fun i => gaussianReal (m i) (s i ^ 2))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  refine ⟨(Measurable.of_eval fun i => by fun_prop).aemeasurable, ?_⟩
  rw [Measure.pi_map_pi (f := fun i x => m i + s i * x) (fun _ => by fun_prop)]
  congr 1
  funext i
  rw [← Function.comp_def (g := fun x : ℝ => (s i : ℝ) * x) (f := fun x => m i + x),
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp only [mul_zero, zero_add, mul_one]
  congr 1

/-- With positive scales, the diagonal Gaussian ELBO is a standard-noise expectation
minus an explicit penalty. Only the log likelihood needs Monte Carlo estimation, as in
[PolyanskiyWu2025, Example 4.2, p. 77]. -/
public theorem integral_sub_llr_diagonalGaussian {n : ℕ} (m : Fin n → ℝ) (s : Fin n → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {f : (Fin n → ℝ) → ℝ}
    (hf : Integrable f (Measure.pi fun i => gaussianReal (m i) (s i ^ 2))) :
    let Q := Measure.pi fun _ : Fin n => gaussianReal 0 1
    let R := Measure.pi fun i => gaussianReal (m i) (s i ^ 2)
    (∫ x, f x - llr R Q x ∂R) =
      (∫ z, f (fun i => m i + s i * z i) ∂Q) -
        ∑ i, ((s i : ℝ) ^ 2 + m i ^ 2 - 1 - log ((s i : ℝ) ^ 2)) / 2 := by
  intro Q R
  have hk : klDiv R Q = ∑ i, ENNReal.ofReal
      (((s i : ℝ) ^ 2 + m i ^ 2 - 1 - log ((s i : ℝ) ^ 2)) / 2) := by
    rw [klDiv_pi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [klDiv_gaussianReal _ _ (pow_ne_zero _ (hs i)) one_ne_zero]
    simp only [NNReal.coe_one, NNReal.coe_pow, one_div, log_inv, div_one, sub_zero]
    congr 1
    ring
  have ht : klDiv R Q ≠ ⊤ := by
    rw [hk]
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp ht
  rw [integral_sub hf hi, ← toReal_klDiv_of_measure_eq hac (by simp), hk,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  congr 1
  · exact ((hasLaw_diagonalGaussian m s).integral_comp hf.1).symm
  refine Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal ?_
  have hp : (0 : ℝ) < s i := by exact_mod_cast pos_iff_ne_zero.mpr (hs i)
  linarith [log_le_sub_one_of_pos (sq_pos_of_pos hp), sq_nonneg (m i)]

end Cslib.Probability
