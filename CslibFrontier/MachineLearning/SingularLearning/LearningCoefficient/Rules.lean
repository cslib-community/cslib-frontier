/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Integrability
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# The learning coefficient of products and sums in separate variables

For `K` on `E` and `L` on `F`, the product `E × F` carries the product distance, for which a
ball is a product of balls, and the product volume.

## Main results

* `learningCoeff_mul_separate`: if `K` is nonnegative almost everywhere near `w`, the
  coefficient of `K x * L y` at `(w, v)` is the smaller of the coefficients of `K` at `w` and
  `L` at `v`. The negative moments of the product factor over a product ball, and the
  threshold characterization `lt_learningCoeff_iff_negPowerIntegral_of_local` is applied to
  each side.
* `add_le_volumeExponent_add_separate`, `add_le_learningCoeff_add_separate`: for `K` and `L`
  nonnegative near the points, the exponent of `K x + L y` is at least the sum of the two.
* `volumeExponent_add_separate`, `learningCoeff_add_separate`: equality when the ratio
  `log (sublevelVolume K w r ε) / log ε` converges as `ε → 0` (on all sufficiently
  small balls for the local equality).

## Hypotheses

The volume exponent is a lower limit, and the inclusion of the sublevel set of a sum in a
product of sublevel sets gives one inequality only. Without a convergence hypothesis only the
inequality is proved.

The product rule and sum equalities use finite ball volumes (local finiteness for the local
results) and require `SFinite` for the second volume because the product measure is zero
without it. The product rule also requires positive volume on all balls of positive radius
about the two points. Its proof uses local almost everywhere measurability of both factors
through Tonelli's theorem. Necessity of measurability is open here.
-/

public section

namespace Cslib.MachineLearning

open Filter MeasureTheory
open scoped ENNReal Topology

variable {E F : Type*} [PseudoMetricSpace E] [MeasureSpace E] [PseudoMetricSpace F] [MeasureSpace F]
  {K : E → ℝ} {L : F → ℝ} {w : E} {v : F} {r : ℝ}

private theorem restrict_prod_ball [SFinite (volume : Measure F)]
    (hw : volume (Metric.ball w r) ≠ ⊤) (hv : volume (Metric.ball v r) ≠ ⊤) :
    volume.restrict (Metric.ball (w, v) r) =
      (volume.restrict (Metric.ball w r)).prod (volume.restrict (Metric.ball v r)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball w r)) := ⟨by simpa using hw.lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Metric.ball v r)) := ⟨by simpa using hv.lt_top⟩
  rw [← ball_prod_same, Measure.volume_eq_prod E F]
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.restrict_apply (hs.prod ht), Set.prod_inter_prod, Measure.prod_prod,
    Measure.restrict_apply hs, Measure.restrict_apply ht]

private theorem product_moment [SFinite (volume : Measure F)]
    (hw : volume (Metric.ball w r) ≠ ⊤) (hv : volume (Metric.ball v r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (Metric.ball w r)))
    (hL : AEMeasurable L (volume.restrict (Metric.ball v r)))
    (hp : ∀ᵐ x ∂volume.restrict (Metric.ball w r), 0 ≤ K x) (s : ℝ) :
    negPowerIntegral (fun p : E × F => K p.1 * L p.2) (w, v) r s =
      negPowerIntegral K w r s * negPowerIntegral L v r s := by
  rw [negPowerIntegral_eq, negPowerIntegral_eq, negPowerIntegral_eq,
    restrict_prod_ball hw hv, ← lintegral_prod_mul (hK.ennreal_ofReal.pow_const (-s))
      (hL.ennreal_ofReal.pow_const (-s))]
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with p h
  rw [ENNReal.ofReal_mul h,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]

private theorem moment_ne_zero {s : ℝ} (hs : 0 ≤ s)
    (hw : 0 < volume (Metric.ball w r))
    (hK : AEMeasurable K (volume.restrict (Metric.ball w r))) :
    negPowerIntegral K w r s ≠ 0 := by
  have : (ae (volume.restrict (Metric.ball w r))).NeBot := ae_neBot.2 (by
    intro h
    apply hw.ne'
    rw [← Measure.restrict_apply_univ, h]
    simp)
  rw [negPowerIntegral_eq, Ne, lintegral_eq_zero_iff' (hK.ennreal_ofReal.pow_const (-s))]
  intro he
  obtain ⟨x, hx⟩ := he.exists
  change ENNReal.ofReal (K x) ^ (-s) = 0 at hx
  rw [ENNReal.rpow_neg, ENNReal.inv_eq_zero] at hx
  exact ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofReal_ne_top hx

private theorem finite_small_balls [IsLocallyFiniteMeasure (volume : Measure E)] (w : E) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), volume (Metric.ball w t) ≠ ⊤ := by
  obtain ⟨ρ, hρ, hf⟩ := (volume.finiteAt_nhds w).exists_mem_basis Metric.nhds_basis_ball
  filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds hρ)] with t ht
  exact ((measure_mono (Metric.ball_subset_ball ht)).trans_lt hf).ne

private theorem moment_at_order [IsLocallyFiniteMeasure (volume : Measure E)]
    {s : ℝ} (hlt : (s : EReal) < learningCoeff K w) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), negPowerIntegral K w t (max s 0) ≠ ⊤ := by
  rw [← not_le, learningCoeff_le_iff] at hlt
  push Not at hlt
  obtain ⟨ρ, hρ, he⟩ := hlt
  filter_upwards [finite_small_balls w, nhdsWithin_le_nhds (Iic_mem_nhds hρ)] with t hf ht
  rcases le_total 0 s with h | h
  · rw [max_eq_left h]
    exact negPowerIntegral_ne_top_of_lt_volumeExponent hf h
      (he.trans_le (volumeExponent_anti K w ht))
  · simpa [max_eq_right h, negPowerIntegral_eq] using hf

private theorem le_coeff_of_moment [IsLocallyFiniteMeasure (volume : Measure E)]
    (hr : 0 < r) (hK : AEMeasurable K (volume.restrict (Metric.ball w r))) {s t : ℝ}
    (ht : 0 < t) (h : negPowerIntegral K w t (max s 0) ≠ ⊤) :
    (s : EReal) ≤ learningCoeff K w := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun b hb => ?_
  exact ((lt_learningCoeff_iff_negPowerIntegral_of_local hr hK).2
    ⟨_, (EReal.coe_lt_coe_iff.1 hb).trans_le (le_max_left _ _), t, ht, h⟩).le

/-- The coefficient of a product in separate variables is the smaller of the two coefficients,
when the first factor is almost everywhere nonnegative near its point. The second factor may
change sign. -/
theorem learningCoeff_mul_separate
    [IsLocallyFiniteMeasure (volume : Measure E)] [IsLocallyFiniteMeasure (volume : Measure F)]
    [SFinite (volume : Measure F)]
    (hw : ∀ δ > 0, 0 < volume (Metric.ball w δ))
    (hv : ∀ δ > 0, 0 < volume (Metric.ball v δ))
    (hr : 0 < r)
    (hK : AEMeasurable K (volume.restrict (Metric.ball w r)))
    (hL : AEMeasurable L (volume.restrict (Metric.ball v r)))
    (hp : ∀ᵐ x ∂volume.restrict (Metric.ball w r), 0 ≤ K x) :
    learningCoeff (fun p : E × F => K p.1 * L p.2) (w, v) =
      min (learningCoeff K w) (learningCoeff L v) := by
  have hf (s : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      AEMeasurable (fun p : E × F => K p.1 * L p.2) (volume.restrict (Metric.ball (w, v) t)) ∧
      (negPowerIntegral (fun p : E × F => K p.1 * L p.2) (w, v) t (max s 0) ≠ ⊤ ↔
        negPowerIntegral K w t (max s 0) ≠ ⊤ ∧ negPowerIntegral L v t (max s 0) ≠ ⊤) := by
    filter_upwards [self_mem_nhdsWithin, finite_small_balls w, finite_small_balls v,
      nhdsWithin_le_nhds (Iic_mem_nhds hr)] with t ht hfw hfv htr
    have hk := hK.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball htr) le_rfl)
    have hl := hL.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball htr) le_rfl)
    constructor
    · rw [restrict_prod_ball hfw hfv]
      exact hk.comp_fst.mul hl.comp_snd
    · rw [product_moment hfw hfv hk hl
        (ae_mono (Measure.restrict_mono (Metric.ball_subset_ball htr) le_rfl) hp)]
      simp only [Ne, ENNReal.mul_eq_top, moment_ne_zero (le_max_right s 0) (hw t ht) hk,
        moment_ne_zero (le_max_right s 0) (hv t ht) hl, not_false_eq_true, true_and,
        not_or, and_comm]
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  apply le_antisymm
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun s hs => ?_
    obtain ⟨t, ht, ⟨_, h⟩, hm⟩ :=
      (hpos.and ((hf s).and (moment_at_order hs))).exists
    exact le_min (le_coeff_of_moment hr hK ht (h.mp hm).1)
      (le_coeff_of_moment hr hL ht (h.mp hm).2)
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun s hs => ?_
    obtain ⟨hk, hl⟩ := lt_min_iff.mp hs
    obtain ⟨t, ht, ⟨hm, h⟩, hk', hl'⟩ :=
      (hpos.and ((hf s).and ((moment_at_order hk).and (moment_at_order hl)))).exists
    exact le_coeff_of_moment ht hm ht (h.mpr ⟨hk', hl'⟩)

private theorem log_mul_div {x y : ℝ≥0∞} {d : ℝ} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hd : d < 0) :
    (x * y).log / (d : EReal) = x.log / (d : EReal) + y.log / (d : EReal) := by
  have h : (d : EReal) < 0 := by exact_mod_cast hd
  have hx' := mt ENNReal.log_eq_top_iff.mp hx
  have hy' := mt ENNReal.log_eq_top_iff.mp hy
  rw [ENNReal.log_mul_add]
  generalize x.log = a at *
  generalize y.log = b at *
  induction a <;> induction b <;>
    simp_all only [EReal.add_bot, EReal.bot_add, EReal.bot_div_of_neg_ne_bot h (EReal.coe_ne_bot _),
      ← EReal.coe_div, EReal.top_add_top, EReal.top_add_coe, EReal.coe_add_top,
      ← EReal.coe_add, add_div, ne_eq, not_true_eq_false]

private theorem sublevel_ne_top (hw : volume (Metric.ball w r) ≠ ⊤) (K : E → ℝ) (ε : ℝ) :
    sublevelVolume K w r ε ≠ ⊤ :=
  ne_top_of_le_ne_top hw (measure_mono Set.inter_subset_left)

private theorem exponent_ne_bot (hw : volume (Metric.ball w r) ≠ ⊤) (K : E → ℝ) :
    volumeExponent K w r ≠ ⊥ := by
  apply ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-1))
  apply le_volumeExponent_of_eventually_le
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually
    (eventually_ge_atTop (volume (Metric.ball w r)).toReal)] with ε h
  rw [Real.rpow_neg_one]
  exact (measure_mono Set.inter_subset_left).trans
    (by simpa [ENNReal.ofReal_toReal hw] using ENNReal.ofReal_le_ofReal h)

/-- On a product of balls, the volume exponent of a sum of nonnegative functions in separate
variables is at least the sum of their volume exponents. -/
theorem add_le_volumeExponent_add_separate
    (hp : ∀ x ∈ Metric.ball w r, 0 ≤ K x) (hq : ∀ y ∈ Metric.ball v r, 0 ≤ L y) :
    volumeExponent K w r + volumeExponent L v r ≤
      volumeExponent (fun p : E × F => K p.1 + L p.2) (w, v) r := by
  rw [volumeExponent_eq, volumeExponent_eq, volumeExponent_eq]
  refine EReal.le_liminf_add.trans (liminf_le_liminf ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with ε he h1
  have hd := Real.log_neg he h1
  rw [Pi.add_apply]
  have hneg := EReal.top_div_of_neg_ne_bot (show (Real.log ε : EReal) < 0 by exact_mod_cast hd)
    (EReal.coe_ne_bot _)
  by_cases hk : sublevelVolume K w r ε = ⊤
  · rw [hk, ENNReal.log_top, hneg, EReal.bot_add]
    exact bot_le
  by_cases hl : sublevelVolume L v r ε = ⊤
  · rw [hl, ENNReal.log_top, hneg, EReal.add_bot]
    exact bot_le
  rw [← log_mul_div hk hl hd]
  apply EReal.div_le_div_right_of_nonpos (by exact_mod_cast hd.le)
  apply ENNReal.log_monotone
  rw [sublevelVolume, ← ball_prod_same, Measure.volume_eq_prod E F]
  by_cases hf : SFinite (volume : Measure F)
  · rw [sublevelVolume, sublevelVolume, ← Measure.prod_prod]
    apply measure_mono
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, h⟩
    exact ⟨⟨hx, (le_add_of_nonneg_right (hq _ hy)).trans h⟩,
      ⟨hy, (le_add_of_nonneg_left (hp _ hx)).trans h⟩⟩
  · rw [Measure.prod_eq_zero_of_not_sfinite hf, FunLike.coe_zero, Pi.zero_apply]
    exact zero_le

/-- Equality in `add_le_volumeExponent_add_separate` when the logarithmic volume ratio of the
first function converges. -/
theorem volumeExponent_add_separate [SFinite (volume : Measure F)]
    (hw : volume (Metric.ball w r) ≠ ⊤) (hv : volume (Metric.ball v r) ≠ ⊤)
    (hp : ∀ x ∈ Metric.ball w r, 0 ≤ K x) (hq : ∀ y ∈ Metric.ball v r, 0 ≤ L y)
    (ht : Tendsto (fun ε : ℝ => (sublevelVolume K w r ε).log / (Real.log ε : EReal))
      (𝓝[>] 0) (𝓝 (volumeExponent K w r))) :
    volumeExponent (fun p : E × F => K p.1 + L p.2) (w, v) r =
      volumeExponent K w r + volumeExponent L v r := by
  refine le_antisymm ?_ (add_le_volumeExponent_add_separate hp hq)
  let M := fun p : E × F => (K p.1 + L p.2) / 2
  have hle : volumeExponent (fun p : E × F => K p.1 + L p.2) (w, v) r ≤
      volumeExponent M (w, v) r := by
    apply volumeExponent_le_of_subset (show (0 : ℝ) < 2 by norm_num)
    refine Eventually.of_forall fun ε p h => ⟨h.1, ?_⟩
    have h' : (K p.1 + L p.2) / 2 ≤ ε := h.2
    change K p.1 + L p.2 ≤ 2 * ε
    linarith
  refine hle.trans ?_
  have hk := exponent_ne_bot hw K
  have hl := exponent_ne_bot hv L
  rw [volumeExponent_eq] at hl
  rw [volumeExponent_eq, ← ht.limsup_eq, volumeExponent_eq L]
  refine le_trans (liminf_le_liminf ?_) (EReal.liminf_add_le (.inl (ht.limsup_eq.symm ▸ hk))
    (.inr hl))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with ε he h1
  have hd := Real.log_neg he h1
  rw [Pi.add_apply, ← log_mul_div (sublevel_ne_top hw K ε) (sublevel_ne_top hv L ε) hd]
  apply EReal.div_le_div_right_of_nonpos (by exact_mod_cast hd.le)
  apply ENNReal.log_monotone
  rw [sublevelVolume, sublevelVolume, sublevelVolume, ← ball_prod_same,
    Measure.volume_eq_prod E F, ← Measure.prod_prod]
  apply measure_mono
  rintro ⟨x, y⟩ ⟨⟨hx, hk⟩, ⟨hy, hl⟩⟩
  exact ⟨⟨hx, hy⟩, (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((add_le_add (show K x ≤ ε from hk) (show L y ≤ ε from hl)).trans_eq (mul_two ε).symm)⟩

omit [MeasureSpace E] in
private theorem nonneg_small_balls (hp : ∀ᶠ x in 𝓝 w, 0 ≤ K x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball w t, 0 ≤ K x := by
  obtain ⟨t, ht, h⟩ := Metric.eventually_nhds_iff_ball.1 hp
  filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds ht)] with u hu x hx
  exact h x (Metric.ball_subset_ball hu hx)

/-- The coefficient of a sum of functions in separate variables, each nonnegative near its point,
is at least the sum of the coefficients. -/
theorem add_le_learningCoeff_add_separate
    (hp : ∀ᶠ x in 𝓝 w, 0 ≤ K x) (hq : ∀ᶠ y in 𝓝 v, 0 ≤ L y) :
    learningCoeff K w + learningCoeff L v ≤
      learningCoeff (fun p : E × F => K p.1 + L p.2) (w, v) := by
  rw [← (tendsto_volumeExponent K w).liminf_eq, ← (tendsto_volumeExponent L v).liminf_eq,
    ← (tendsto_volumeExponent _ (w, v)).liminf_eq]
  refine EReal.le_liminf_add.trans (liminf_le_liminf ?_)
  filter_upwards [nonneg_small_balls hp, nonneg_small_balls hq] with t hk hl
  exact add_le_volumeExponent_add_separate hk hl

variable [IsLocallyFiniteMeasure (volume : Measure E)]
  [IsLocallyFiniteMeasure (volume : Measure F)]

/-- Equality in `add_le_learningCoeff_add_separate` when the logarithmic volume ratio of the first
function converges on every sufficiently small ball. -/
theorem learningCoeff_add_separate [SFinite (volume : Measure F)]
    (hp : ∀ᶠ x in 𝓝 w, 0 ≤ K x) (hq : ∀ᶠ y in 𝓝 v, 0 ≤ L y)
    (ht : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Tendsto (fun ε : ℝ => (sublevelVolume K w δ ε).log / (Real.log ε : EReal))
        (𝓝[>] 0) (𝓝 (volumeExponent K w δ))) :
    learningCoeff (fun p : E × F => K p.1 + L p.2) (w, v) =
      learningCoeff K w + learningCoeff L v := by
  refine le_antisymm (learningCoeff_le_iff.mpr fun r hr => ?_)
    (add_le_learningCoeff_add_separate hp hq)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ r ∧
      volumeExponent (fun p : E × F => K p.1 + L p.2) (w, v) t =
        volumeExponent K w t + volumeExponent L v t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hr),
      finite_small_balls w, finite_small_balls v, nonneg_small_balls hp, nonneg_small_balls hq,
      ht] with t ht0 htr hw hv hk hl h
    exact ⟨ht0, htr, volumeExponent_add_separate hw hv hk hl h⟩
  obtain ⟨t, ht0, htr, heq⟩ := he.exists
  exact (volumeExponent_anti _ _ htr).trans (heq.le.trans
    (add_le_add (volumeExponent_le_learningCoeff K w ht0)
      (volumeExponent_le_learningCoeff L v ht0)))

end Cslib.MachineLearning
