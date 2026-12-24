/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.VolumeOrder
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Moments.ComplexMGF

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

For sublevel volume comparable to `ε ^ l * (-log ε) ^ p` at a positive exponent `l`,
`VolumeBounds.zeta_order` gives pole order `p + 1` without any upper bound on the loss.
On all sufficiently small balls, `HasVolumeOrder.zeta_rightmost` identifies the pole
location and order with the negative learning coefficient and logarithmic multiplicity.

## Proof of the order formula

The layer cake integral for the positive part of `-log K` differs from the negative
moment by at most the volume of the ball. Two-sided bounds on its tail reduce the
comparison to the gamma integral. As `t` tends to `l` from below, multiplying the
moment by `(l - t) ^ (p + 1)` keeps it bounded above and away from zero. Meromorphy
then gives order zero for the product.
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

private theorem moment_of_real {t : ℝ}
    (hp : ∀ᵐ x ∂volume.restrict (ball w r), 0 < K x)
    (h : F (-(t : ℂ)) = ∫ x in ball w r, (K x : ℂ) ^ (-(t : ℂ))) :
    F (-(t : ℂ)) = ↑(∫ x in ball w r, K x ^ (-t)) := by
  rw [h, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [Complex.ofReal_cpow hx.le, Complex.ofReal_neg]

private theorem tendsto_neg_real (l : ℝ) :
    Tendsto (fun t : ℝ => -(t : ℂ)) (𝓝[<] l) (𝓝[≠] (-(l : ℂ))) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact Complex.continuous_ofReal.continuousAt.tendsto.neg.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < l)
  simpa using ht.ne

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
    have eq := moment_of_real hp h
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
  intro z hz
  let μ := volume.restrict (ball w r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hvol
  let X := Real.log ∘ K
  obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hl (neg_lt.mp hz))
  obtain ⟨hp, hi, -⟩ := finite_moment hvol hK he (lt_of_le_of_lt (le_max_left _ _) ht) ht'
  have ht0 : -t < z.re := neg_lt.mp (lt_of_le_of_lt (le_max_right _ _) ht)
  have hneg : Integrable (fun x => Real.exp (-t * X x)) μ := by
    apply hi.integrable.congr
    filter_upwards [hp] with x hx
    rw [Real.rpow_def_of_pos hx, mul_comm]
    rfl
  obtain ⟨B, hb⟩ := hb
  let a := max 0 (z.re + 1)
  have ha : z.re < a := lt_max_of_lt_right (by linarith)
  have hpos : Integrable (fun x => Real.exp (a * X x)) μ := by
    have hm : AEMeasurable X μ := hK.log
    apply (integrable_const (Real.exp (a * Real.log B))).mono'
      (hm.const_mul a).exp.aestronglyMeasurable
    filter_upwards [hp, hb] with x hx hx'
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log hx hx')
      (le_max_left _ _))
  have hmgf : (fun y : ℂ => ∫ x in ball w r, (K x : ℂ) ^ y) =
      ProbabilityTheory.complexMGF X μ := by
    funext y
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le, mul_comm]
    rfl
  rw [hmgf]
  apply ProbabilityTheory.analyticAt_complexMGF
  apply mem_interior_iff_mem_nhds.mpr
  exact mem_of_superset (Ioo_mem_nhds ht0 ha) fun _ hy =>
    ProbabilityTheory.integrable_exp_mul_of_le_of_le hneg hpos hy.1.le hy.2.le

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
    have ht := tendsto_neg_real l
    filter_upwards [ht.eventually hfg, self_mem_nhdsWithin] with t ht (htl : t < l)
    exact ht.symm.trans (hag _ (by simpa using htl))
  · intro z hz
    have hloc := analyticAt_integral_cpow hvol hK hb hl he z hz
    apply hloc.congr
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds hz)] with y hy
    exact (hag y hy).symm

open Real

private theorem layer_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {Y : α → ℝ} (hy : AEMeasurable Y μ) (hn : ∀ x, 0 ≤ Y x) {t : ℝ} (ht : 0 < t)
    (hi : Integrable (fun x => exp (t * Y x) - 1) μ) :
    let L := fun u => μ.real {x | u ≤ Y x} * (exp (t * u) * t)
    IntegrableOn L (Ioi 0) ∧
      (∫ x, exp (t * Y x) - 1 ∂μ) = ∫ u in Ioi 0, L u := by
  intro L
  let g := fun u => exp (t * u) * t
  have h (a : ℝ) : (∫ u in 0..a, g u) = exp (t * a) - 1 := by
    have hd (u : ℝ) : HasDerivAt (fun v => exp (t * v)) (g u) u := by
      simpa [g] using ((hasDerivAt_id' u).const_mul t).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((show Continuous g by unfold g; fun_prop).intervalIntegrable _ _)]
    simp
  have hnn : 0 ≤ᵐ[μ] fun x => exp (t * Y x) - 1 :=
    Eventually.of_forall fun x => sub_nonneg.mpr (one_le_exp (mul_nonneg ht.le (hn x)))
  have e := lintegral_comp_eq_lintegral_meas_le_mul (g := g) μ
    (Eventually.of_forall hn) hy
    (fun a _ => (show Continuous g by unfold g; fun_prop).intervalIntegrable _ _)
    (Eventually.of_forall fun _ => mul_nonneg (exp_pos _).le ht.le)
  simp_rw [h] at e
  have hm : Antitone fun u => μ.real {x | u ≤ Y x} := fun _ _ huv =>
    measureReal_mono fun _ hx => huv.trans hx
  have hL : AEStronglyMeasurable L (volume.restrict (Ioi 0)) :=
    (hm.measurable.mul (show Measurable g by unfold g; fun_prop)).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi 0)] L :=
    Eventually.of_forall fun u => mul_nonneg measureReal_nonneg (mul_nonneg (exp_pos _).le ht.le)
  have eq : ENNReal.ofReal (∫ x, exp (t * Y x) - 1 ∂μ) =
      ∫⁻ u in Ioi 0, ENNReal.ofReal (L u) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hnn, e]
    apply lintegral_congr
    intro u
    unfold L
    rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
  have hl := (lintegral_ofReal_ne_top_iff_integrable hL h0).mp (eq ▸ ENNReal.ofReal_ne_top)
  exact ⟨hl, ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn)
    (integral_nonneg_of_ae h0) |>.mp (eq.trans (ofReal_integral_eq_lintegral_ofReal hl h0).symm)⟩

-- Truncating the negative logarithm at zero changes the moment by at most the total mass.
private theorem truncated_moment {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {K : α → ℝ}
    (hK : AEMeasurable K μ) (hp : ∀ᵐ x ∂μ, 0 < K x) {t : ℝ} (ht : 0 < t)
    (hi : Integrable (fun x => K x ^ (-t)) μ) :
    let Y := fun x => max 0 (-log (K x))
    let L := fun u => μ.real {x | u ≤ Y x} * (exp (t * u) * t)
    IntegrableOn L (Ioi 0) ∧
    (∫ u in Ioi 0, L u) ≤ (∫ x, K x ^ (-t) ∂μ) ∧
    (∫ x, K x ^ (-t) ∂μ) ≤ (∫ u in Ioi 0, L u) + μ.real univ := by
  intro Y L
  have hy : AEMeasurable Y μ := aemeasurable_const.max hK.log.neg
  let g := fun x => exp (t * Y x) - 1
  have h : ∀ᵐ x ∂μ, g x ≤ K x ^ (-t) ∧ K x ^ (-t) ≤ g x + 1 := by
    filter_upwards [hp] with x hx
    have e : K x ^ (-t) = exp (t * -log (K x)) := by
      rw [rpow_def_of_pos hx]
      ring_nf
    rw [e]
    unfold g Y
    rcases le_total 0 (-log (K x)) with h | h
    · rw [max_eq_right h]
      constructor <;> linarith
    rw [max_eq_left h, mul_zero, exp_zero, sub_self, zero_add]
    exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le h)⟩
  have hi' : Integrable g μ := by
    apply hi.mono' (by unfold g; fun_prop)
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (one_le_exp
      (mul_nonneg ht.le (show 0 ≤ Y x from le_max_left _ _))))]
    exact hx.1
  obtain ⟨hl, he⟩ := layer_integral hy (fun _ => le_max_left _ _) ht hi'
  refine ⟨hl, ?_⟩
  change (∫ x, g x ∂μ) = ∫ u in Ioi 0, L u at he
  rw [← he]
  refine ⟨integral_mono_ae hi' hi (h.mono fun _ hx => hx.1), ?_⟩
  have hle := integral_mono_ae hi (hi'.add (integrable_const (1 : ℝ)))
    (h.mono fun _ hx => hx.2)
  simpa only [Pi.add_apply, integral_add hi' (integrable_const _), integral_const,
    smul_eq_mul, mul_one] using hle

private theorem volume_tail {p : ℕ} (h : VolumeBounds K w r l p)
    (hvol : volume (ball w r) ≠ ⊤) (hK : AEMeasurable K (volume.restrict (ball w r)))
    (hp : ∀ᵐ x ∂volume.restrict (ball w r), 0 < K x) :
    let V := fun u => (volume.restrict (ball w r)).real {x | u ≤ max 0 (-log (K x))}
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ u : ℝ in atTop,
      c * exp (-l * u) * u ^ p ≤ V u ∧ V u ≤ C * exp (-l * u) * u ^ p := by
  intro V
  obtain ⟨c, C, hc, hcC, hv⟩ := h
  refine ⟨c, C, hc, hcC, ?_⟩
  have ht : Tendsto (fun u : ℝ => exp (-u)) atTop (𝓝[>] 0) :=
    tendsto_exp_atBot_nhdsGT.comp tendsto_neg_atTop_atBot
  filter_upwards [ht.eventually hv, eventually_gt_atTop 0] with u hu hu'
  let μ := volume.restrict (ball w r)
  have hset : {x | u ≤ max 0 (-log (K x))} =ᵐ[μ] {x | K x ≤ exp (-u)} := by
    filter_upwards [hp] with x hx
    simp only [le_max_iff, not_le.mpr hu', false_or]
    rw [le_neg, ← log_le_log_iff hx (exp_pos _), log_exp]
  have he : V u = (sublevelVolume K w r (exp (-u))).toReal := by
    have hm : NullMeasurableSet {x | K x ≤ exp (-u)} μ :=
      nullMeasurableSet_le hK aemeasurable_const
    unfold V Measure.real
    rw [measure_congr hset, Measure.restrict_apply₀ hm, inter_comm]
    rfl
  have hfin : sublevelVolume K w r (exp (-u)) ≠ ⊤ :=
    ne_top_of_le_ne_top hvol (measure_mono inter_subset_left)
  have he' : exp (-u) ^ l = exp (-l * u) := by rw [rpow_def_of_pos (exp_pos _), log_exp]; ring_nf
  change ENNReal.ofReal (c * exp (-u) ^ l * (-log (exp (-u))) ^ p) ≤ _ ∧ _ ≤
    ENNReal.ofReal (C * exp (-u) ^ l * (-log (exp (-u))) ^ p) at hu
  rw [log_exp, neg_neg, he'] at hu
  rw [he]
  have hC := hc.trans_le hcC
  exact ⟨by simpa only [ENNReal.toReal_ofReal (by positivity :
    0 ≤ c * exp (-l * u) * u ^ p)] using ENNReal.toReal_mono hfin hu.1,
    by simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ C * exp (-l * u) * u ^ p)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hu.2⟩

private theorem gamma_kernel (p : ℕ) {b : ℝ} (hb : 0 < b) :
    let f := fun u : ℝ => u ^ p * exp (-b * u)
    IntegrableOn f (Ioi 0) ∧ (∫ u in Ioi 0, f u) = Gamma (p + 1 : ℝ) / b ^ (p + 1) := by
  intro f
  have he : (∫ u in Ioi 0, f u) = Gamma (p + 1 : ℝ) / b ^ (p + 1) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (p : ℝ)) zero_lt_one
      (by linarith [(Nat.cast_nonneg (α := ℝ) p)]) hb
    simp only [Real.rpow_one, Real.rpow_natCast, div_one, mul_one] at h
    rw [Real.rpow_neg hb.le, Real.rpow_add hb, Real.rpow_natCast, Real.rpow_one] at h
    rw [pow_succ, div_eq_mul_inv, mul_comm (Gamma _)]
    exact h
  refine ⟨Integrable.of_integral_ne_zero ?_, he⟩
  rw [he]
  exact ne_of_gt (div_pos (Gamma_pos_of_pos (by positivity)) (by positivity))

private theorem weighted_tail {u t c C v : ℝ} {p : ℕ}
    (ht : 0 < t) (h : c * exp (-l * u) * u ^ p ≤ v ∧
      v ≤ C * exp (-l * u) * u ^ p) :
    c * t * (u ^ p * exp (-(l - t) * u)) ≤ v * (exp (t * u) * t) ∧
    v * (exp (t * u) * t) ≤ C * t * (u ^ p * exp (-(l - t) * u)) := by
  have e (a : ℝ) : a * t * (u ^ p * exp (-(l - t) * u)) =
      a * exp (-l * u) * u ^ p * (exp (t * u) * t) := by
    rw [show -(l - t) * u = -l * u + t * u by ring, exp_add]
    ring
  rw [e, e]
  exact ⟨mul_le_mul_of_nonneg_right h.1 (by positivity),
    mul_le_mul_of_nonneg_right h.2 (by positivity)⟩

-- Below the cutoff R the same integrable error D exp(-u) works for all 0 < t < l.
private theorem tail_error {V : ℝ → ℝ} {p : ℕ} {c C M : ℝ} (hl : 0 < l)
    (hc : 0 < c) (hcC : c ≤ C) (hM : 0 ≤ M) (hV : ∀ u, 0 ≤ V u ∧ V u ≤ M)
    (hv : ∀ᶠ u : ℝ in atTop, c * exp (-l * u) * u ^ p ≤ V u ∧
      V u ≤ C * exp (-l * u) * u ^ p) :
    ∃ D : ℝ, ∀ t : ℝ, 0 < t → t < l → ∀ u : ℝ, 0 < u →
      c * t * (u ^ p * exp (-(l - t) * u)) ≤ V u * (exp (t * u) * t) + D * exp (-u) ∧
      V u * (exp (t * u) * t) ≤ C * t * (u ^ p * exp (-(l - t) * u)) + D * exp (-u) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hv.and (eventually_ge_atTop 0))
  have hr := (hR R le_rfl).2
  let B := max (c * l * R ^ p) (M * (exp (l * R) * l))
  have hB : 0 ≤ B := le_max_of_le_left (by positivity)
  refine ⟨B * exp R, fun t ht htl u hu => ?_⟩
  rcases le_total R u with h | h
  · have hw := weighted_tail ht (hR u h).1
    exact ⟨hw.1.trans (le_add_of_nonneg_right (by positivity)),
      hw.2.trans (le_add_of_nonneg_right (by positivity))⟩
  have hx : B ≤ B * exp R * exp (-u) := by
    rw [mul_assoc, ← exp_add]
    exact le_mul_of_one_le_right hB (one_le_exp (by linarith))
  have hv0 := (hV u).1
  have hC := hc.trans_le hcC
  constructor
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ V u * (exp (t * u) * t)))
    refine le_trans ?_ ((le_max_left _ _).trans hx)
    have h1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr htl.le)) hu.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left htl.le hc.le)
      ((mul_le_of_le_one_right (by positivity) h1).trans (pow_le_pow_left₀ hu.le h p))
      (by positivity) (by positivity)
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity :
      0 ≤ C * t * (u ^ p * exp (-(l - t) * u))))
    refine le_trans ?_ ((le_max_right _ _).trans hx)
    have he := exp_le_exp.mpr (mul_le_mul htl.le h hu.le hl.le)
    exact mul_le_mul (hV u).2 (mul_le_mul he htl.le ht.le (exp_pos _).le)
      (by positivity) hM

private theorem compare_integrals {μ : Measure ℝ} {g f e : ℝ → ℝ}
    (hg : Integrable g μ) (hf : Integrable f μ) (he : Integrable e μ)
    {a b : ℝ} (h : ∀ᵐ x ∂μ, a * f x ≤ g x + e x ∧ g x ≤ b * f x + e x) :
    a * (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ) + (∫ x, e x ∂μ) ∧
    (∫ x, g x ∂μ) ≤ b * (∫ x, f x ∂μ) + (∫ x, e x ∂μ) := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hg he,
    ← integral_add (hf.const_mul b) he]
  exact ⟨integral_mono_ae (hf.const_mul a) (hg.add he) (h.mono fun _ hx => hx.1),
    integral_mono_ae hg ((hf.const_mul b).add he) (h.mono fun _ hx => hx.2)⟩

private theorem scaled_moment {p : ℕ} (h : VolumeBounds K w r l p)
    (hvol : volume (ball w r) ≠ ⊤) (hK : AEMeasurable K (volume.restrict (ball w r)))
    (hl : 0 < l) :
    ∃ a b D : ℝ, 0 < a ∧ ∀ᶠ t : ℝ in 𝓝[<] l,
      let m := (l - t) ^ (p + 1)
      let I := ∫ x in ball w r, K x ^ (-t)
      a * t - D * m ≤ m * I ∧ m * I ≤ b * t + D * m := by
  let μ := volume.restrict (ball w r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hvol
  have he := h.volumeExponent_eq.ge
  have hp := (finite_moment hvol hK he (half_pos hl) (half_lt_self hl)).1
  let V := fun u => μ.real {x | u ≤ max 0 (-log (K x))}
  have hV (u : ℝ) : 0 ≤ V u ∧ V u ≤ μ.real univ :=
    ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩
  obtain ⟨c, C, hc, hcC, hv⟩ := volume_tail h hvol hK hp
  obtain ⟨D, hD⟩ := tail_error hl hc hcC measureReal_nonneg hV hv
  let G := Gamma (p + 1 : ℝ)
  have hG : 0 < G := Gamma_pos_of_pos (by positivity)
  refine ⟨c * G, C * G, D + μ.real univ, by positivity, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl), self_mem_nhdsWithin]
    with t ht (htl : t < l)
  have hb := sub_pos.mpr htl
  obtain ⟨hf, hf'⟩ := gamma_kernel p hb
  obtain ⟨hg, hg', hg''⟩ := truncated_moment hK hp ht (finite_moment hvol hK he ht htl).2.1
  have hE := (integrableOn_exp_neg_Ioi 0).integrable.const_mul D
  have hcomp := compare_integrals hg hf hE
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => hD t ht htl u hu)
  rw [hf', integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at hcomp
  have h1 := hcomp.1.trans (add_le_add_left hg' _)
  have h2 := hg''.trans (add_le_add_left hcomp.2 _)
  have hm : 0 < (l - t) ^ (p + 1) := by positivity
  have hu : 0 ≤ μ.real univ := measureReal_nonneg
  dsimp only [G]
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ hm] at h1
    nlinarith [mul_nonneg hu hm.le]
  · rw [← mul_div_assoc, add_assoc, ← sub_le_iff_le_add, le_div_iff₀ hm] at h2
    linarith

-- Along the real ray the normalized function tends neither to zero nor to infinity.
private theorem order_of_bounds {n : ℕ} (hm : MeromorphicAt F (-(l : ℂ)))
    {a b : ℝ → ℝ} {A B : ℝ} (ha : Tendsto a (𝓝[<] l) (𝓝 A))
    (hb : Tendsto b (𝓝[<] l) (𝓝 B)) (hA : 0 < A)
    (h : ∀ᶠ t : ℝ in 𝓝[<] l,
      a t ≤ (l - t) ^ n * ‖F (-(t : ℂ))‖ ∧ (l - t) ^ n * ‖F (-(t : ℂ))‖ ≤ b t) :
    meromorphicOrderAt F (-(l : ℂ)) = ↑(-(n : ℤ)) := by
  let z := -(l : ℂ)
  let P : ℂ → ℂ := (· - z) ^ n
  have ht := tendsto_neg_real l
  have he : ∀ᶠ t : ℝ in 𝓝[<] l, a t ≤ ‖(P * F) (-(t : ℂ))‖ ∧
      ‖(P * F) (-(t : ℂ))‖ ≤ b t := by
    filter_upwards [self_mem_nhdsWithin, h] with t (ht : t < l) h
    have hsub : -(t : ℂ) - z = ((l - t : ℝ) : ℂ) := by rw [Complex.ofReal_sub]; unfold z; ring
    simpa only [Pi.mul_apply, norm_mul, P, Pi.pow_apply, norm_pow, hsub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht)] using h
  have ho : meromorphicOrderAt (P * F) z = 0 := by
    rcases lt_trichotomy (meromorphicOrderAt (P * F) z) 0 with hn | h0 | hp
    · have htop := (tendsto_norm_atTop_iff_cobounded.mpr
        (tendsto_cobounded_of_meromorphicOrderAt_neg hn)).comp ht
      obtain ⟨t, h1, h2, h3⟩ := ((htop.eventually (eventually_gt_atTop (B + 1))).and
        (he.and (hb.eventually_lt_const (lt_add_one B)))).exists
      exact (h1.not_ge (h2.2.trans h3.le)).elim
    · exact h0
    · have hs := ((tendsto_zero_of_meromorphicOrderAt_pos hp).comp ht).norm
      have hle := le_of_tendsto_of_tendsto ha hs (he.mono fun _ h => h.1)
      exact (hA.not_ge (by simpa using hle)).elim
  rw [meromorphicOrderAt_mul (show MeromorphicAt P z by unfold P; fun_prop) hm,
    show meromorphicOrderAt P z = n from meromorphicOrderAt_pow_id_sub_const] at ho
  cases hx : meromorphicOrderAt F z with
  | top => simp [hx] at ho
  | coe k =>
    rw [hx, ← WithTop.coe_natCast, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_eq_coe] at ho
    exact congrArg (fun j : ℤ => (j : WithTop ℤ)) (show k = -(n : ℤ) by omega)

/-- Two-sided power-log bounds determine the pole order. Agreement with the integral
along the real axis suffices, and no upper bound on the loss is needed. -/
theorem VolumeBounds.zeta_order {p : ℕ} (h : VolumeBounds K w r l p)
    (hvol : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r))) (hl : 0 < l)
    {F : ℂ → ℂ} (hm : MeromorphicAt F (-(l : ℂ)))
    (hag : ∀ᶠ t : ℝ in 𝓝[<] l, F (-(t : ℂ)) =
      ∫ x in ball w r, (K x : ℂ) ^ (-(t : ℂ))) :
    meromorphicOrderAt F (-(l : ℂ)) = ↑(-((p + 1 : ℕ) : ℤ)) := by
  obtain ⟨a, b, D, ha, ht⟩ := scaled_moment h hvol hK hl
  have hid : Tendsto id (𝓝[<] l) (𝓝 l) := nhdsWithin_le_nhds
  have hD : Tendsto (fun t : ℝ => D * (l - t) ^ (p + 1)) (𝓝[<] l) (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := l)).sub hid).pow (p + 1)).const_mul D
  refine order_of_bounds hm (n := p + 1) ((hid.const_mul a).sub hD)
    ((hid.const_mul b).add hD) (by simpa using mul_pos ha hl) ?_
  have hp := (finite_moment hvol hK h.volumeExponent_eq.ge (half_pos hl) (half_lt_self hl)).1
  filter_upwards [hag, ht] with t he hs
  have eq := moment_of_real hp he
  rw [eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (integral_nonneg_of_ae (hp.mono fun x hx => Real.rpow_nonneg hx.le (-t)))]
  exact hs

/-- On sufficiently small balls of finite volume, a function that is meromorphic at the
negative learning coefficient and agrees to its right with the integral of the complex power
of an essentially bounded measurable loss has a pole there whose order is the logarithmic
multiplicity, and is analytic to the right. The order alone needs neither the bound nor
agreement off the real axis. See `VolumeBounds.zeta_order`. -/
theorem HasVolumeOrder.zeta_rightmost {m : ℕ} (h : HasVolumeOrder K w l m)
    (hl : 0 < l) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, volume (ball w r) ≠ ⊤ →
      AEMeasurable K (volume.restrict (ball w r)) →
      (∃ M : ℝ, ∀ᵐ x ∂volume.restrict (ball w r), K x ≤ M) →
      ∀ F : ℂ → ℂ, MeromorphicAt F (-(l : ℂ)) →
      (∀ z : ℂ, -l < z.re → F z = ∫ x in ball w r, (K x : ℂ) ^ z) →
      meromorphicOrderAt F (-(l : ℂ)) = ↑(-(m : ℤ)) ∧
      ∀ z : ℂ, -l < z.re → AnalyticAt ℂ F z := by
  filter_upwards [h.2.2] with r hv
  intro hvol hK hb F hm hag
  refine ⟨?_, (zeta_rightmost_of_negPowerIntegral_eq_top hvol hK hb hl
    hv.volumeExponent_eq.ge (hv.negPowerIntegral_eq_top hK hl) hm hag).2⟩
  have h' := hv.zeta_order hvol hK hl hm (by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < l)
    exact hag _ (by simpa using ht))
  rwa [Nat.sub_add_cancel h.2.1] at h'

end Cslib.MachineLearning
