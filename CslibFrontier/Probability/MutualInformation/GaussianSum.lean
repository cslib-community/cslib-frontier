/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.GaussianMMSE
public import Mathlib.Analysis.Convex.Function
import CslibFrontier.Probability.MeanSquareEstimation.Posterior
import CslibFrontier.Probability.MutualInformation.GaussianShift
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Gaussian estimation for weighted sums

Two separate noisy observations are at least as informative as their weighted sum.
The resulting lower bound on mean squared error compares Gaussian information
derivatives for independent inputs.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace Cslib.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P Q : Measure E} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {a b s : ℝ}

/-- A row of an orthogonal mixing matrix preserves independent standard Gaussian noise. -/
public theorem map_sum_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hab : a ^ 2 + b ^ 2 = 1) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p => a • p.1 + b • p.2) =
      stdGaussian E := by
  let Z := stdGaussian E
  have he : (Z.prod Z).map (fun p => a • p.1 + b • p.2) =
      Z.map (a • ·) ∗ Z.map (b • ·) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [he]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_map_smul, charFun_map_smul]
  simp only [Z, charFun_stdGaussian, norm_smul, Real.norm_eq_abs, ← Complex.exp_add]
  congr 1
  push_cast
  have hc : (↑|a| : ℂ) ^ 2 + (↑|b| : ℂ) ^ 2 = 1 := by
    exact_mod_cast (by simpa only [sq_abs] using hab : |a| ^ 2 + |b| ^ 2 = 1)
  linear_combination -(‖t‖ : ℂ) ^ 2 / 2 * hc

private theorem prod_mix (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hab : a ^ 2 + b ^ 2 = 1) :
    let Z := stdGaussian E
    let F := fun p : E × E => a • p.1 + b • p.2
    ((P.prod Z).prod (Q.prod Z)).map (fun p =>
      (F (p.1.1, p.2.1), F (p.1.2, p.2.2))) = ((P.prod Q).map F).prod Z := by
  intro Z F
  have hm : Measurable F := by unfold F; fun_prop
  have hz : (Z.prod Z).map F = Z := map_sum_stdGaussian E hab
  conv_rhs => rhs; rw [← hz]
  rw [Measure.map_prod_map _ _ hm hm]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (by fun_prop), lintegral_map hf (by fun_prop),
    lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop),
    lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  simp only [Prod.map_apply]
  apply lintegral_congr
  intro x
  have hl (u : E) := lintegral_prod (μ := Q) (ν := Z)
    (fun z => f (F (x, z.1), F (u, z.2))) (by fun_prop)
  have hr (u : E) := lintegral_prod (μ := Z) (ν := Z)
    (fun z => f (F (x, u), F (z.1, z.2))) (by fun_prop)
  simp_rw [hl, hr]
  exact lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)

private noncomputable def est (P : Measure E) [IsProbabilityMeasure P] (s : ℝ) (y : E) : E :=
  ∫ u, u ∂gaussianPosterior P s y

private theorem est_meas (P : Measure E) [IsProbabilityMeasure P] (s : ℝ) :
    Measurable (est P s) :=
  (measurable_snd.stronglyMeasurable.integral_kernel_prod_right'
    (κ := gaussianPosterior P s)).measurable

private noncomputable def mmse (P : Measure E) [IsProbabilityMeasure P] (s : ℝ) : ℝ :=
  ∫ y, meanSquareDeviation (gaussianPosterior P s y) ∂(gaussianShift (s / √(2 * π)) ∘ₘ P)

private theorem risk_int (hp : MemLp id 2 P) (hs : 0 < s) :
    Integrable (fun y => meanSquareDeviation (gaussianPosterior P s y))
      (gaussianShift (s / √(2 * π)) ∘ₘ P) := by
  apply integrable_meanSquareDeviation
  rw [← Measure.snd_compProd, gaussianShift_comp P hs, compProd_gaussianPosterior P hs,
    Measure.snd_map_swap, Measure.fst_compProd]
  exact hp

private theorem obs_split (hp : MemLp id 2 P) (hs : 0 < s) (c : ℝ)
    {v : E → E} (hv : Measurable v)
    (hi : Integrable (fun p => ‖c • p.1 + v (p.1 + (s / √(2 * π)) • p.2)‖ ^ 2)
      (P.prod (stdGaussian E))) :
    let σ := s / √(2 * π)
    let g := fun y => ‖c • est P s y + v y‖ ^ 2
    Integrable g (gaussianShift σ ∘ₘ P) ∧
      (∫ p, ‖c • p.1 + v (p.1 + σ • p.2)‖ ^ 2 ∂P.prod (stdGaussian E)) =
        c ^ 2 * mmse P s + ∫ y, g y ∂(gaussianShift σ ∘ₘ P) := by
  intro σ g
  obtain ⟨hj, he⟩ := integral_gaussianShift_posterior hs
    (f := fun p => ‖c • p.2 + v p.1‖ ^ 2) (by fun_prop) hi
  simp_rw [fun y => integral_norm_smul_add_sq (memLp_gaussianPosterior P hp s y) c (v y)] at hj he
  have hr := (risk_int hp hs).const_mul (c ^ 2)
  have hg : Integrable g (gaussianShift σ ∘ₘ P) := by
    exact (hj.sub hr).congr (Filter.Eventually.of_forall fun y => add_sub_cancel_left _ _)
  erw [he, integral_add hr hg, integral_const_mul]
  exact ⟨hg, rfl⟩

private theorem est_loss (hp : MemLp id 2 P) (hs : 0 < s) :
    let σ := s / √(2 * π)
    let F := fun p : E × E => ‖p.1 - est P s (p.1 + σ • p.2)‖ ^ 2
    Integrable F (P.prod (stdGaussian E)) ∧
      (∫ p, F p ∂P.prod (stdGaussian E)) = mmse P s := by
  intro σ F
  have hf : MemLp Prod.fst 2 (P.prod (stdGaussian E)) :=
    hp.comp_measurePreserving measurePreserving_fst
  have hm := est_meas P s
  have h0 := (obs_split hp hs 1 (v := fun _ => 0) (by fun_prop)
    (by simpa using hf.norm.integrable_sq)).1
  simp only [one_smul, add_zero] at h0
  have he : MemLp (est P s) 2 (gaussianShift σ ∘ₘ P) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr h0
  have hy : MeasurePreserving (fun p => p.1 + σ • p.2) (P.prod (stdGaussian E))
      (gaussianShift σ ∘ₘ P) := ⟨by fun_prop, (gaussianShift_comp_eq_map P σ).symm⟩
  have hi : Integrable F (P.prod (stdGaussian E)) :=
    (hf.sub (he.comp_measurePreserving hy)).norm.integrable_sq
  refine ⟨hi, ?_⟩
  exact (integral_gaussianShift_posterior hs
    (f := fun p => ‖p.2 - est P s p.1‖ ^ 2) (by fun_prop) hi).2

private theorem joint_loss (hp : MemLp id 2 P) (hq : MemLp id 2 Q) (hs : 0 < s)
    {v : E → E → E} (hv : Measurable (Function.uncurry v)) (a b : ℝ) :
    let Y := fun p : E × E => p.1 + (s / √(2 * π)) • p.2
    let L := fun p q : E × E => ‖a • p.1 + (b • q.1 + v (Y p) (Y q))‖ ^ 2
    let U := P.prod (stdGaussian E)
    let V := Q.prod (stdGaussian E)
    Integrable (Function.uncurry L) (U.prod V) →
      a ^ 2 * mmse P s + b ^ 2 * mmse Q s ≤ ∫ r, L r.1 r.2 ∂U.prod V := by
  intro Y L U V hi
  let A := gaussianShift (s / √(2 * π)) ∘ₘ P
  let G := fun y (q : E × E) => ‖a • est P s y + (b • q.1 + v y (Y q))‖ ^ 2
  have hy : Measurable Y := by unfold Y; fun_prop
  have hq' : ∀ᵐ q ∂V, Integrable (fun y => G y q) A ∧
      (∫ p, L p q ∂U) = a ^ 2 * mmse P s + ∫ y, G y q ∂A := by
    filter_upwards [hi.prod_left_ae] with q hq'
    exact obs_split hp hs a (v := fun y => b • q.1 + v y (Y q))
      (measurable_const.add (hv.comp measurable_prodMk_right)) hq'
  have hg : Integrable (Function.uncurry G) (A.prod V) := by
    have hm := est_meas P s
    have hm' : Measurable (fun r : E × E × E => v r.1 (Y r.2)) :=
      hv.comp (measurable_fst.prodMk (hy.comp measurable_snd))
    refine (integrable_prod_iff' (by unfold Function.uncurry G; fun_prop)).mpr
      ⟨hq'.mono fun _ h => h.1, ?_⟩
    refine (hi.integral_prod_right.sub (integrable_const (a ^ 2 * mmse P s))).congr ?_
    filter_upwards [hq'] with q h
    change (∫ p, L p q ∂U) - _ = ∫ y, ‖G y q‖ ∂A
    rw [h.2, add_sub_cancel_left]
    simp [G, Real.norm_of_nonneg (sq_nonneg _)]
  have hlow : ∀ᵐ y ∂A, b ^ 2 * mmse Q s ≤ ∫ q, G y q ∂V := by
    filter_upwards [hg.prod_right_ae] with y h
    let w := fun z => a • est P s y + v y z
    have hw : Measurable w := measurable_const.add (hv.comp measurable_prodMk_left)
    have he (q : E × E) : G y q = ‖b • q.1 + w (Y q)‖ ^ 2 := by
      unfold G w
      rw [add_left_comm]
    simp_rw [he]
    have hj := (obs_split hq hs b hw (h.congr (Filter.Eventually.of_forall he))).2
    exact hj.symm ▸ le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  have hle := integral_mono_ae (integrable_const _) hg.integral_prod_left hlow
  rw [integral_const, probReal_univ, one_smul] at hle
  have he : (∫ r, L r.1 r.2 ∂U.prod V) =
      ∫ q, a ^ 2 * mmse P s + ∫ y, G y q ∂A ∂V := by
    refine (integral_prod_symm _ hi).trans (integral_congr_ae ?_)
    exact hq'.mono fun _ h => h.2
  erw [he, integral_add (integrable_const _) hg.integral_prod_right,
    integral_const, probReal_univ, one_smul, ← integral_prod_symm _ hg, integral_prod _ hg]
  exact add_le_add_right hle _

private theorem mix_memLp (hp : MemLp id 2 P) (hq : MemLp id 2 Q) (a b : ℝ) :
    MemLp id 2 ((P.prod Q).map (fun p => a • p.1 + b • p.2)) := by
  have hx : MemLp Prod.fst 2 (P.prod Q) := hp.comp_measurePreserving measurePreserving_fst
  have hy : MemLp Prod.snd 2 (P.prod Q) := hq.comp_measurePreserving measurePreserving_snd
  exact (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr
    ((hx.const_smul a).add (hy.const_smul b))

private theorem mmse_mix (hp : MemLp id 2 P) (hq : MemLp id 2 Q) (hs : 0 < s)
    (hab : a ^ 2 + b ^ 2 = 1) :
    let R := (P.prod Q).map (fun p => a • p.1 + b • p.2)
    ∀ [IsProbabilityMeasure R], a ^ 2 * mmse P s + b ^ 2 * mmse Q s ≤ mmse R s := by
  intro R hR
  let Z := stdGaussian E
  let σ := s / √(2 * π)
  let M := (P.prod Z).prod (Q.prod Z)
  let F := fun p : (E × E) × E × E => (a • p.1.1 + b • p.2.1, a • p.1.2 + b • p.2.2)
  have hF : MeasurePreserving F M (R.prod Z) :=
    ⟨by unfold F; fun_prop, prod_mix P Q hab⟩
  let L := fun p : E × E => ‖p.1 - est R s (p.1 + σ • p.2)‖ ^ 2
  have hm := est_meas R s
  have hL : StronglyMeasurable L := by unfold L; fun_prop
  obtain ⟨hi, he⟩ := est_loss (P := R) (mix_memLp hp hq a b) hs
  let v := fun x y : E => -est R s (a • x + b • y)
  have hv : Measurable (Function.uncurry v) := by unfold Function.uncurry v; fun_prop
  let Y := fun p : E × E => p.1 + σ • p.2
  have h (p : (E × E) × E × E) :
      L (F p) = ‖a • p.1.1 + (b • p.2.1 + v (Y p.1) (Y p.2))‖ ^ 2 := by
    unfold L F v Y
    simp only [smul_add, smul_comm σ a, smul_comm σ b, sub_eq_add_neg, ← add_assoc]
    rw [add_right_comm (a • p.1.1) (b • p.2.1) (a • σ • p.1.2)]
  have he' : (∫ p, L (F p) ∂M) = mmse R s := by
    rw [← integral_map hF.measurable.aemeasurable hL.aestronglyMeasurable, hF.map_eq]
    exact he
  rw [← he']
  simp_rw [h]
  have hk : Integrable L (M.map F) := by rw [hF.map_eq]; exact hi
  exact joint_loss hp hq hs hv a b
    ((hk.comp_measurable hF.measurable).congr (Filter.Eventually.of_forall h))

private theorem info_deriv (hp : MemLp id 2 P) {t : ℝ} (ht : 0 < t) :
    deriv (gaussianChannelInfo P) t =
        1 / 2 * mmse P (√(2 * π) / √t) := by
  rw [(hasDerivAt_measureMutualInfo_sqrt_smul_add hp ht).deriv, mmse,
    show √(2 * π) / √t / √(2 * π) = (√t)⁻¹ by
      have hw : 0 < √(2 * π) := by positivity
      field_simp]
  rfl

/-- For independent square-integrable inputs, mixing before observation increases the
information derivative relative to the weighted average of the two derivatives.
This is the I-MMSE comparison used in the proof of [PolyanskiyWu2025, Theorem 3.16]. -/
public theorem le_deriv_measureMutualInfo_gaussian_mix (hp : MemLp id 2 P) (hq : MemLp id 2 Q)
    (hab : a ^ 2 + b ^ 2 = 1) {t : ℝ} (ht : 0 < t) :
    a ^ 2 * deriv (gaussianChannelInfo P) t + b ^ 2 * deriv (gaussianChannelInfo Q) t ≤
      deriv (gaussianChannelInfo ((P.prod Q).map (fun p => a • p.1 + b • p.2))) t := by
  let R := (P.prod Q).map (fun p => a • p.1 + b • p.2)
  have hR : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [info_deriv hp ht, info_deriv hq ht, info_deriv (P := R) (mix_memLp hp hq a b) ht]
  have hs : 0 < √(2 * π) / √t := by positivity
  linarith [show a ^ 2 * mmse P _ + b ^ 2 * mmse Q _ ≤ mmse R _ from mmse_mix hp hq hs hab]

/-- The I-MMSE derivative is dominated by half the second moment, uniformly in
the positive signal-to-noise parameter. The comparison estimator is zero. -/
public theorem norm_deriv_gaussianChannelInfo_le (hp : MemLp id 2 P) {t : ℝ} (ht : 0 < t) :
    ‖deriv (gaussianChannelInfo P) t‖ ≤ (∫ x, ‖x‖ ^ 2 ∂P) / 2 := by
  let s := √(2 * π) / √t
  have hs : 0 < s := by unfold s; positivity
  have hf : MemLp Prod.fst 2 (P.prod (stdGaussian E)) :=
    hp.comp_measurePreserving measurePreserving_fst
  have h := (obs_split hp hs 1 (v := fun _ => 0) (by fun_prop)
    (by simpa using hf.norm.integrable_sq)).2
  simp only [one_smul, add_zero, one_pow, one_mul] at h
  erw [integral_prod _ hf.norm.integrable_sq] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  have hn : 0 ≤ mmse P s := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  rw [info_deriv hp ht, Real.norm_of_nonneg (mul_nonneg (by norm_num) hn)]
  have hb : mmse P s ≤ ∫ x, ‖x‖ ^ 2 ∂P :=
    h.symm ▸ le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  linarith

private theorem mmse_le_of_le (hp : MemLp id 2 P) {u : ℝ} (hs : 0 < s) (hu : s ≤ u) :
    mmse P s ≤ mmse P u := by
  have hu' := hs.trans_le hu
  let c := s / u
  let d := √(1 - c ^ 2)
  have hc : c ≤ 1 := (div_le_one hu').mpr hu
  have hc' : 0 < c := div_pos hs hu'
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    rw [show d ^ 2 = 1 - c ^ 2 from sq_sqrt (by nlinarith)]
    ring
  let Z := stdGaussian E
  let M := (P.prod Z).prod Z
  let F := fun p : (E × E) × E => (p.1.1, c • p.1.2 + d • p.2)
  have hF : Measurable F := by unfold F; fun_prop
  have he : M.map F = P.prod Z := by
    have h := Measure.map_prod_map P (Z.prod Z) measurable_id
      (show Measurable (fun p : E × E => c • p.1 + d • p.2) by fun_prop)
    unfold Z at h
    rw [Measure.map_id, map_sum_stdGaussian E hcd, ← Measure.prodAssoc_prod,
      Measure.map_map (by fun_prop) (by fun_prop)] at h
    exact h.symm
  let W := √(2 * π)
  let L := fun p : E × E => ‖p.1 - est P u (p.1 + (u / W) • p.2)‖ ^ 2
  have hm := est_meas P u
  have hL : StronglyMeasurable L := by unfold L; fun_prop
  obtain ⟨hi, hv⟩ := est_loss hp hu'
  have hk : Integrable L (M.map F) := by rw [he]; exact hi
  have hi' := hk.comp_measurable hF
  have hv' : (∫ p, L (F p) ∂M) = mmse P u := by
    rw [← integral_map hF.aemeasurable hL.aestronglyMeasurable, he]
    exact hv
  have hle : ∀ᵐ z ∂Z, mmse P s ≤ ∫ p, L (F (p, z)) ∂P.prod Z := by
    filter_upwards [hi'.prod_left_ae] with z hz
    let v := fun y => -est P u (y + (u / W * d) • z)
    have hm' : Measurable v := by unfold v; fun_prop
    have h (p : E × E) : L (F (p, z)) = ‖(1 : ℝ) • p.1 + v (p.1 + (s / W) • p.2)‖ ^ 2 := by
      unfold F L v
      simp only [one_smul, smul_add, smul_smul, sub_eq_add_neg,
        show u / W * c = s / W by unfold c; field_simp, add_assoc]
    simp_rw [h]
    have hh := (obs_split hp hs 1 hm' (hz.congr (Filter.Eventually.of_forall h))).2
    rw [hh, one_pow, one_mul]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  have hh := integral_mono_ae (integrable_const _) hi'.integral_prod_right hle
  erw [integral_const, probReal_univ, one_smul, ← integral_prod_symm _ hi'] at hh
  exact hh.trans_eq hv'

/-- Gaussian channel information is concave in the signal-to-noise parameter.
Only the first I-MMSE derivative is needed. The observation with larger noise
is simulated by adding independent Gaussian noise to the more accurate one. -/
public theorem concaveOn_gaussianChannelInfo (hp : MemLp id 2 P) :
    ConcaveOn ℝ (Set.Ioi 0) (gaussianChannelInfo P) := by
  have hd (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ (gaussianChannelInfo P) r :=
    (hasDerivAt_measureMutualInfo_sqrt_smul_add hp hr).differentiableAt
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi _)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt) ?_ ?_
  all_goals rw [isOpen_Ioi.interior_eq]
  · exact fun r hr => (hd r hr).differentiableWithinAt
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  rw [info_deriv hp hx, info_deriv hp hy]
  exact mul_le_mul_of_nonneg_left (mmse_le_of_le hp (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (sqrt_le_sqrt hxy)))
    (by norm_num)

end Cslib.Probability
