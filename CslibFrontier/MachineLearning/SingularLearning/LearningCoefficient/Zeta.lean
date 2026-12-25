/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Integrability
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The first pole of the zeta integral on a fixed ball

## Main results

For a measurable loss bounded above almost everywhere on a ball of finite volume,
`analyticAt_integral_cpow` gives analyticity of the integral of the complex power on
`-l < z.re` for any positive lower bound `l` on the volume exponent of that ball.
Finiteness of `negPowerIntegral K w r t` for `t > 0` forces `K > 0` almost everywhere.

If the moment diverges at `l`, even agreement on the real line just to the right of
`-l` rules out continuity there (`not_continuousAt_of_negPowerIntegral_eq_top`).
Thus a function that agrees with the integral to the right of `-l` and is meromorphic at
`-l` has a pole there, and it is analytic on the half-plane to the right
(`zeta_rightmost_of_negPowerIntegral_eq_top`). This is a statement about one ball.
Its exponent can differ from the local learning coefficient at the center.
-/

public section

open MeasureTheory Metric Finset Set Filter
open scoped Topology ENNReal
namespace Cslib.MachineLearning
variable {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
  {K : E → ℝ} {w : E} {r l : ℝ} {F : ℂ → ℂ}

private theorem finite_moment (hvol : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r)))
    (he : (l : EReal) ≤ volumeExponent K w r) {t : ℝ} (ht : 0 < t) (htl : t < l) :
    (∀ᵐ x ∂volume.restrict (ball w r), 0 < K x) ∧
    IntegrableOn (fun x => K x ^ (-t)) (ball w r) ∧
    ENNReal.ofReal (∫ x in ball w r, K x ^ (-t)) = negPowerIntegral K w r t := by
  have hfin := negPowerIntegral_ne_top_of_lt_volumeExponent (K := K) hvol ht.le
    ((EReal.coe_lt_coe_iff.mpr htl).trans_le he)
  rw [negPowerIntegral_eq] at hfin ⊢
  have hp : ∀ᵐ x ∂volume.restrict (ball w r), 0 < K x := by
    filter_upwards [ae_lt_top' (hK.ennreal_ofReal.pow_const (-t)) hfin] with x hx
    by_contra! hn
    simp [ENNReal.ofReal_eq_zero.mpr hn, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr ht)] at hx
  have hnn : 0 ≤ᵐ[volume.restrict (ball w r)] fun x => K x ^ (-t) :=
    hp.mono fun x hx => Real.rpow_nonneg hx.le _
  have heq := lintegral_congr_ae (hp.mono fun x hx =>
    ENNReal.ofReal_rpow_of_pos (p := -t) hx)
  rw [heq] at hfin ⊢
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (hK.pow_const (-t)).aestronglyMeasurable hnn).mp hfin
  exact ⟨hp, hi, ofReal_integral_eq_lintegral_ofReal hi hnn⟩

/-- Divergence at the endpoint prevents continuity even if agreement with the integral
is required only along the real axis immediately to the right of the endpoint. -/
theorem not_continuousAt_of_negPowerIntegral_eq_top
    (hvol : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r)))
    (hl : 0 < l) (he : (l : EReal) ≤ volumeExponent K w r)
    (hd : negPowerIntegral K w r l = ⊤)
    (hag : ∀ᶠ t : ℝ in 𝓝[<] l,
      F (-(t : ℂ)) = ∫ x in ball w r, (K x : ℂ) ^ (-(t : ℂ))) :
    ¬ ContinuousAt F (-(l : ℂ)) := by
  intro hc
  have hp := (finite_moment hvol hK he (half_pos hl) (half_lt_self hl)).1
  have ht : Tendsto (fun t : ℝ => -(t : ℂ)) (𝓝[<] l) (𝓝 (-(l : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.neg).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (negPowerIntegral K w r) (𝓝[<] l)
      (𝓝 (ENNReal.ofReal (F (-(l : ℂ))).re)) := by
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp (hc.tendsto.comp ht))).congr'
    filter_upwards [hag, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl), self_mem_nhdsWithin]
      with t h ht0 htl
    have eq : F (-(t : ℂ)) = ↑(∫ x in ball w r, K x ^ (-t)) := by
      rw [h, ← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [hp] with x hx
      rw [Complex.ofReal_cpow hx.le, Complex.ofReal_neg]
    simpa only [Function.comp_apply, eq, Complex.ofReal_re] using
      (finite_moment hvol hK he ht0 htl).2.2
  have hle : negPowerIntegral K w r l ≤ liminf (fun s => negPowerIntegral K w r s) (𝓝[<] l) := by
    simp only [negPowerIntegral_eq]
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le'
      (u := 𝓝[<] l) fun t : ℝ => hK.ennreal_ofReal.pow_const (-t))
    filter_upwards [hp] with x hx
    simp only [ENNReal.ofReal_rpow_of_pos hx]
    exact (Tendsto.liminf_eq (((ENNReal.continuous_ofReal.comp
      ((Real.continuous_const_rpow hx.ne').comp continuous_neg)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds)).ge
  rw [hd, hlim.liminf_eq] at hle
  exact ENNReal.ofReal_ne_top (top_unique hle)

private theorem zeta_deriv_bound {x t δ : ℝ} {z : ℂ}
    (hx : 0 < x) (hx' : x ≤ 1) (hδ : 0 < δ) (hz : -t + δ ≤ z.re) :
    ‖(x : ℂ) ^ z * Complex.log (x : ℂ)‖ ≤ x ^ (-t) / δ := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← Complex.ofReal_log hx.le,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hx.le hx'),
    le_div_iff₀ hδ, mul_assoc]
  have h : -Real.log x * δ ≤ x ^ (-δ) := by
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-δ))
    rw [Real.log_rpow hx] at hlog
    linarith
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le _)).trans ?_
  rw [← Real.rpow_add hx]
  exact Real.rpow_le_rpow_of_exponent_ge hx hx' (by linarith)

private theorem large_cpow {x B a : ℝ} {z : ℂ}
    (hx : 1 ≤ x) (hB : x ≤ B) (ha : 0 ≤ a) (hz : z.re ≤ a) :
    ‖(x : ℂ) ^ z‖ ≤ B ^ a := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx)]
  exact (Real.rpow_le_rpow_of_exponent_le hx hz).trans
    (Real.rpow_le_rpow (zero_le_one.trans hx) hB ha)

private theorem cpow_bounds {x t δ B a : ℝ} {z : ℂ}
    (hx : 0 < x) (hB : x ≤ B) (hδ : 0 < δ) (ha : 0 ≤ a)
    (hz : -t + δ ≤ z.re) (hz' : z.re ≤ a) :
    ‖(x : ℂ) ^ z‖ ≤ x ^ (-t) + B ^ a ∧
    ‖(x : ℂ) ^ z * Complex.log (x : ℂ)‖ ≤ x ^ (-t) / δ + B ^ a * |Real.log B| := by
  have h0 := hx.trans_le hB
  rcases le_total x 1 with h | h
  · refine ⟨?_, (zeta_deriv_bound hx h hδ hz).trans (le_add_of_nonneg_right (by positivity))⟩
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    exact (Real.rpow_le_rpow_of_exponent_ge hx h (by linarith : -t ≤ z.re)).trans
      (le_add_of_nonneg_right (by positivity))
  have hb := large_cpow h hB ha hz'
  refine ⟨hb.trans (le_add_of_nonneg_left (by positivity)), ?_⟩
  rw [norm_mul, ← Complex.ofReal_log hx.le, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg h)]
  exact (mul_le_mul hb ((Real.log_le_log hx hB).trans (le_abs_self _))
    (Real.log_nonneg h) (by positivity)).trans (le_add_of_nonneg_left (by positivity))

/-- The integral of the complex power of an essentially bounded loss is analytic
on the half-plane to the right of the negative of a positive lower bound on the
volume exponent of the ball. -/
theorem analyticAt_integral_cpow
    (hvol : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r)))
    (hb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (ball w r), K x ≤ M)
    (hl : 0 < l) (he : (l : EReal) ≤ volumeExponent K w r) :
    ∀ z : ℂ, -l < z.re →
      AnalyticAt ℂ (fun y : ℂ => ∫ x in ball w r, (K x : ℂ) ^ y) z := by
  let μ := volume.restrict (ball w r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hvol
  obtain ⟨B, hb⟩ := hb
  let f (y : ℂ) (x : E) := (K x : ℂ) ^ y
  let g (y : ℂ) (x : E) := f y x * Complex.log (K x : ℂ)
  have hc : AEMeasurable (fun x => (K x : ℂ)) μ :=
    Complex.continuous_ofReal.measurable.comp_aemeasurable hK
  have hf (y : ℂ) : AEMeasurable (f y) μ := hc.pow_const y
  have hd : DifferentiableOn ℂ (fun y => ∫ x, f y x ∂μ) {z : ℂ | -l < z.re} := by
    intro z hz
    change -l < z.re at hz
    obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hl (neg_lt.mp hz))
    obtain ⟨hp, hi, -⟩ := finite_moment hvol hK he (lt_of_le_of_lt (le_max_left _ _) ht) ht'
    have ht0 : -t < z.re := neg_lt.mp (lt_of_le_of_lt (le_max_right _ _) ht)
    obtain ⟨δ, hδ, hδ'⟩ := exists_between (sub_pos.mpr ht0)
    let a := max 0 (z.re + 1)
    let U := {y : ℂ | -t + δ < y.re ∧ y.re < a}
    have hs : U ∈ 𝓝 z :=
      Complex.continuous_re.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (show -t + δ < z.re by linarith)
          (show z.re < a from lt_max_of_lt_right (by linarith)))
    have hfi : Integrable (f z) μ := by
      have hi' : Integrable (fun x => K x ^ (-t) + B ^ a) μ :=
        hi.integrable.add (integrable_const _)
      apply hi'.mono' (hf z).aestronglyMeasurable
      filter_upwards [hp, hb] with x hx hx'
      have hz' : z ∈ U := mem_of_mem_nhds hs
      exact (cpow_bounds hx hx' hδ (le_max_left _ _) hz'.1.le hz'.2.le).1
    have hgi := ((hf z).mul hc.clog).aestronglyMeasurable
    have hder : ∀ᵐ x ∂μ, ∀ y ∈ U, HasDerivAt (f · x) (g y x) y := by
      filter_upwards [hp] with x hx
      intro y _
      simpa only [f, g, id_eq, mul_one] using (hasDerivAt_id y).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    have hbound : ∀ᵐ x ∂μ, ∀ y ∈ U,
        ‖g y x‖ ≤ K x ^ (-t) / δ + B ^ a * |Real.log B| :=
      (hp.and hb).mono fun x hx _ hy =>
        (cpow_bounds hx.1 hx.2 hδ (le_max_left _ _) hy.1.le hy.2.le).2
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Eventually.of_forall fun y => (hf y).aestronglyMeasurable) hfi hgi hbound
      ((hi.integrable.div_const δ).add (integrable_const _)) hder).2.differentiableAt
      |>.differentiableWithinAt
  exact fun z hz => hd.analyticAt (Complex.continuous_re.continuousAt.preimage_mem_nhds
    (lt_mem_nhds hz))

/-- If the endpoint moment diverges, a continuation meromorphic at the endpoint
has a pole there and is analytic to its right. Meromorphy is assumed only at the endpoint. -/
theorem zeta_rightmost_of_negPowerIntegral_eq_top
    (hvol : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r)))
    (hb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (ball w r), K x ≤ M)
    (hl : 0 < l) (he : (l : EReal) ≤ volumeExponent K w r)
    (hd : negPowerIntegral K w r l = ⊤)
    (hm : MeromorphicAt F (-(l : ℂ)))
    (hag : ∀ z : ℂ, -l < z.re → F z = ∫ x in ball w r, (K x : ℂ) ^ z) :
    meromorphicOrderAt F (-(l : ℂ)) < 0 ∧
      ∀ z : ℂ, -l < z.re → AnalyticAt ℂ F z := by
  constructor
  · by_contra! hn
    obtain ⟨g, hg, hfg⟩ := hm.meromorphicOrderAt_nonneg_iff.mp hn
    apply not_continuousAt_of_negPowerIntegral_eq_top hvol hK hl he hd _ hg.continuousAt
    have ht : Tendsto (fun t : ℝ => -(t : ℂ)) (𝓝[<] l) (𝓝[≠] (-(l : ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact Complex.continuous_ofReal.continuousAt.tendsto.neg.mono_left nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < l)
      simpa using ht.ne
    filter_upwards [ht.eventually hfg, self_mem_nhdsWithin] with t ht (htl : t < l)
    exact ht.symm.trans (hag _ (by simpa using htl))
  · intro z hz
    have hloc := analyticAt_integral_cpow hvol hK hb hl he z hz
    apply hloc.congr
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds hz)] with y hy
    exact (hag y hy).symm

end Cslib.MachineLearning
