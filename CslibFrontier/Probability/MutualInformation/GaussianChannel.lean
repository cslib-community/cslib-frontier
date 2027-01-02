/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import CslibFrontier.Probability.Coding.GaussianNoise
public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.Divergence.Gaussian
import CslibFrontier.Probability.MutualInformation.Projection

/-!
# Information through a Gaussian channel

Average the divergence from each translated noise law to the output law.
For Gaussian input the quadratic contribution cancels the variance ratio.
The input need not be centered or have positive variance.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, pp. 47–48, Examples 3.2–3.3,
  and pp. 100–101, Theorem 5.11(1–2).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Real
open Cslib.ForMathlib.ProbabilityTheory
open scoped ENNReal NNReal

private lemma gaussian_projection {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (m : ℝ) (s : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0)
    (hi : Integrable (fun x => (x - m) ^ 2) μ) :
    measureMutualInfo (μ ⊗ₘ gaussianNoise v) +
        klDiv (gaussianNoise v ∘ₘ μ) (gaussianReal m (s + v)) =
      ENNReal.ofReal ((log (1 + (s : ℝ) / v) +
        ((∫ x, (x - m) ^ 2 ∂μ) - s) / (s + (v : ℝ))) / 2) := by
  let w := s + v
  have hw : s + v ≠ 0 := by positivity
  rw [← lintegral_klDiv_eq_measureMutualInfo_add]
  simp only [gaussianNoise_apply, klDiv_gaussianReal _ _ hv hw]
  have hj : Integrable (fun x => (v + (x - m) ^ 2) / (w : ℝ)) μ :=
    ((integrable_const (v : ℝ)).add hi).div_const (w : ℝ)
  have hk : Integrable (fun x => log (w / v) + (v + (x - m) ^ 2) / w) μ :=
    (integrable_const (log (w / v))).add hj
  have ha : Integrable (fun x => (log (w / v) + (v + (x - m) ^ 2) / w - 1) / 2)
      μ := (hk.sub (integrable_const 1)).div_const 2
  rw [← ofReal_integral_eq_lintegral_ofReal ha
    (Filter.Eventually.of_forall fun x => gaussianKL_nonneg (x - m) hv hw)]
  rw [integral_div, integral_sub hk (integrable_const _), integral_add (integrable_const _) hj,
    integral_div, integral_add (integrable_const _) hi]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, w, NNReal.coe_add]
  rw [add_div, div_self (by positivity), add_comm _ (1 : ℝ)]
  congr 1
  field_simp
  ring

/-- Information in nats from a Gaussian input through independent additive
Gaussian noise, as half the logarithm of one plus the signal-to-noise ratio. -/
theorem measureMutualInfo_gaussianNoise (m : ℝ) (s : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0) :
    measureMutualInfo (gaussianReal m s ⊗ₘ gaussianNoise v) =
      ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2) := by
  have h := gaussian_projection (μ := gaussianReal m s) m s hv
    (((memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const m)).integrable_sq)
  simpa only [gaussianNoise_comp_gaussianReal, klDiv_self, add_zero,
    integral_sub_mean_sq_gaussianReal, sub_self, zero_div] using h

/-- Theorem 5.11(2). Gaussian input maximizes information at a given variance
budget. The printed equality case needs the centering convention of the proof:
without centering, every translate of the Gaussian is optimal. -/
theorem gaussianNoise_optimal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s v : ℝ≥0} (hv : v ≠ 0) (hi : MemLp id 2 μ) (hs : Var[id; μ] ≤ s) :
    measureMutualInfo (μ ⊗ₘ gaussianNoise v) ≤ ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2) ∧
    (measureMutualInfo (μ ⊗ₘ gaussianNoise v) = ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2) ↔
      μ = gaussianReal (∫ x, x ∂μ) s) := by
  let m := ∫ x, x ∂μ
  have h := gaussian_projection (μ := μ) m s hv ((hi.sub (memLp_const m)).integrable_sq)
  rw [variance_eq_integral measurable_id.aemeasurable] at hs
  have hnon : ((∫ x, (x - m) ^ 2 ∂μ) - s) / (s + (v : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (by positivity)
  have hb := h.le.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (add_le_of_nonpos_right hnon) zero_le_two))
  refine ⟨le_self_add.trans hb, ?_, fun hμ => ?_⟩
  · intro he
    rw [he] at hb
    have hk := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
      (hb.trans_eq (add_zero _).symm)
    apply gaussianNoise_comp_injective v
    rw [gaussianNoise_comp_gaussianReal]
    exact klDiv_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hk)
  · rw [hμ, measureMutualInfo_gaussianNoise _ _ hv]

-- A unit shift disproves the equality criterion in (5.22) without centering.
private example (s : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0) :
    Var[id; gaussianReal 1 s] = s ∧ gaussianReal 1 s ≠ gaussianReal 0 s ∧
      measureMutualInfo (gaussianReal 1 s ⊗ₘ gaussianNoise v) =
        measureMutualInfo (gaussianReal 0 s ⊗ₘ gaussianNoise v) := by
  simp [variance_id_gaussianReal, gaussianReal_ext_iff, measureMutualInfo_gaussianNoise _ _ hv]

/-- At zero noise the information is infinite for every nonconstant Gaussian input.
This is the extended-value endpoint of the capacity formula in Theorem 5.11(1). -/
theorem measureMutualInfo_gaussianNoise_zero (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0) :
    measureMutualInfo (gaussianReal m s ⊗ₘ gaussianNoise 0) = ⊤ := by
  have : NullSingletonClass (gaussianReal m s) := nullSingletonClass_gaussianReal hs
  rw [gaussianNoise_zero, Measure.compProd_id]
  exact (measureMutualInfo_diagonal _ fun s hs => by
    simp [prob_compl_eq_one_sub hs.measurableSet, hs.measure_zero]).2

-- At zero noise, positive input variance need not exhaust the budget for equality.
private example :
    Var[id; gaussianReal 0 1] < (2 : ℝ) ∧
      measureMutualInfo (gaussianReal 0 1 ⊗ₘ gaussianNoise 0) =
        measureMutualInfo (gaussianReal 0 2 ⊗ₘ gaussianNoise 0) := by
  rw [measureMutualInfo_gaussianNoise_zero _ one_ne_zero,
    measureMutualInfo_gaussianNoise_zero _ (by norm_num), variance_id_gaussianReal]
  norm_num

/-- A zero input variance forces zero information at every noise level,
including when the channel is noiseless. -/
theorem measureMutualInfo_gaussianNoise_of_variance_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hi : MemLp id 2 μ) (hs : Var[id; μ] = 0) (v : ℝ≥0) :
    measureMutualInfo (μ ⊗ₘ gaussianNoise v) = 0 := by
  apply measureMutualInfo_eq_zero_of_fst_eq_dirac _ (x := μ[id])
  rw [Measure.fst_compProd]
  have h : id =ᵐ[μ] fun _ => μ[id] := ae_eq_integral_of_variance_eq_zero hi hs
  simpa using Measure.map_congr h

private theorem regression_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ}
    (a : ℝ) (ha : a ≠ 0) (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hc : cov[X, Y; P] = a * Var[X; P]) :
    measureMutualInfo (P.map fun ω => (X ω, Y ω)) =
      measureMutualInfo (gaussianReal (P[fun ω => a * X ω]) (a ^ 2 * Var[X; P]).toNNReal ⊗ₘ
        gaussianNoise (Var[Y - fun ω => a * X ω; P]).toNNReal) := by
  have := h.isProbabilityMeasure
  let U := fun ω => a * X ω
  let Z := Y - U
  have hg : HasGaussianLaw (fun ω => (X ω, Z ω)) P :=
    h.map_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ - a • ContinuousLinearMap.fst ℝ ℝ ℝ))
  have gu : HasGaussianLaw U P := h.fst.fun_smul a
  have hi : IndepFun X Z P := hg.indepFun_of_covariance_eq_zero (by
    rw [show Z = Y - U from rfl,
      covariance_sub_right h.fst.memLp_two h.snd.memLp_two gu.memLp_two]
    unfold U
    rw [covariance_const_mul_right, covariance_self h.fst.aemeasurable, hc, sub_self])
  let b := P[Z]
  let F := fun x : ℝ => a * x
  let G := fun y : ℝ => y - b
  have hf : MeasurableEmbedding F :=
    (show Measurable F by unfold F; fun_prop).measurableEmbedding (mul_right_injective₀ ha)
  have hg' : MeasurableEmbedding G :=
    (show Measurable G by unfold G; fun_prop).measurableEmbedding sub_left_injective
  have hind : IndepFun U (G ∘ Z) P := hi.comp hf.measurable hg'.measurable
  have hz := hg.snd.aemeasurable
  have hj := hind.map_prod_eq_prod_map_map gu.aemeasurable (hg'.measurable.comp_aemeasurable hz)
  rw [← AEMeasurable.map_map_of_aemeasurable hg'.measurable.aemeasurable hz,
    hg.snd.map_eq_gaussianReal, gu.map_eq_gaussianReal,
    show Var[U; P] = a ^ 2 * Var[X; P] from variance_const_mul a X P] at hj
  unfold G at hj
  rw [gaussianReal_map_sub_const, show P[Z] - b = 0 from sub_self _] at hj
  let T := fun p : ℝ × ℝ => (p.1, p.1 + p.2)
  have ht : Measurable T := by unfold T; fun_prop
  rw [← measureMutualInfo_map _ hf hg',
    AEMeasurable.map_map_of_aemeasurable (hf.prodMap hg').measurable.aemeasurable h.aemeasurable]
  congr 1
  rw [show Prod.map F G ∘ (fun ω => (X ω, Y ω)) =
      T ∘ (fun ω => (U ω, (G ∘ Z) ω)) by
        ext ω <;> simp only [Prod.map, Function.comp_apply, F, G, T, Z, U, Pi.sub_apply]
        ring,
    ← AEMeasurable.map_map_of_aemeasurable ht.aemeasurable
      (gu.aemeasurable.prodMk (hg'.measurable.comp_aemeasurable hz)), hj]
  refine Measure.ext_of_lintegral _ fun f hfm => ?_
  rw [lintegral_map hfm ht, lintegral_prod (fun z => f (T z)) (hfm.comp ht).aemeasurable,
    Measure.lintegral_compProd hfm]
  refine lintegral_congr fun x => ?_
  rw [gaussianNoise_apply, ← zero_add x, ← gaussianReal_map_const_add,
    lintegral_map (by fun_prop) (by fun_prop)]
  simp [T, Z, U]

/-- For jointly Gaussian variables of positive variance, information in nats is
half the log reciprocal of one minus the squared correlation. Perfect correlation
of either sign gives infinite information. -/
theorem measureMutualInfo_jointlyGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ}
    (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (vx : 0 < Var[X; P]) (vy : 0 < Var[Y; P]) :
    measureMutualInfo (P.map fun ω => (X ω, Y ω)) =
      if cov[X, Y; P] ^ 2 = Var[X; P] * Var[Y; P] then ⊤
      else ENNReal.ofReal (log (1 / (1 - cov[X, Y; P] ^ 2 / (Var[X; P] * Var[Y; P]))) / 2) := by
  have := h.isProbabilityMeasure
  have hx := h.fst.aemeasurable
  have hy := h.snd.aemeasurable
  by_cases hc : cov[X, Y; P] = 0
  · have hi := h.indepFun_of_covariance_eq_zero hc
    have he := hi.map_prod_eq_prod_map_map hx hy
    have hz : measureMutualInfo (P.map fun ω => (X ω, Y ω)) = 0 := by
      rw [measureMutualInfo_eq_zero_iff, Measure.fst_map_prodMk₀ hx hy,
        Measure.snd_map_prodMk₀ hx hy]
      exact he
    simp [hz, hc, vx.ne', vy.ne']
  let a := cov[X, Y; P] / Var[X; P]
  have ha : a ≠ 0 := div_ne_zero hc vx.ne'
  have he : cov[X, Y; P] = a * Var[X; P] := (div_mul_cancel₀ _ vx.ne').symm
  rw [regression_joint a ha h he]
  have hs : 0 < a ^ 2 * Var[X; P] := by positivity
  have hv : Var[Y - fun ω => a * X ω; P] = Var[Y; P] - a ^ 2 * Var[X; P] := by
    have hu : HasGaussianLaw (fun ω => a * X ω) P := h.fst.fun_smul a
    rw [variance_sub h.snd.memLp_two hu.memLp_two, variance_const_mul,
      covariance_const_mul_right, covariance_comm Y X, he]
    ring
  rw [hv]
  have hnneg := hv ▸ variance_nonneg (Y - fun ω => a * X ω) P
  have hi : cov[X, Y; P] ^ 2 = Var[X; P] * Var[Y; P] ↔ Var[Y; P] - a ^ 2 * Var[X; P] = 0 := by
    rw [he, ← mul_right_inj' vx.ne' (b := Var[Y; P] - a ^ 2 * Var[X; P]) (c := 0)]
    constructor <;> intro e <;> linarith
  simp only [hi]
  split
  next hzero =>
    rw [hzero, Real.toNNReal_zero]
    exact measureMutualInfo_gaussianNoise_zero _ (by positivity)
  next hn =>
    have hp := lt_of_le_of_ne hnneg (Ne.symm hn)
    rw [measureMutualInfo_gaussianNoise _ _ (Real.toNNReal_pos.mpr hp).ne',
      Real.coe_toNNReal _ hs.le, Real.coe_toNNReal _ hnneg]
    congr 3
    rw [he, show (a * Var[X; P]) ^ 2 / (Var[X; P] * Var[Y; P]) =
      a ^ 2 * Var[X; P] / Var[Y; P] by field_simp, show 1 - a ^ 2 * Var[X; P] / Var[Y; P] =
        (Var[Y; P] - a ^ 2 * Var[X; P]) / Var[Y; P] by rw [sub_div, div_self vy.ne']]
    field_simp
    ring

end Cslib.Probability
