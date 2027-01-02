/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.Basic

import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.ExactGaussianSmallYAntitone
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric Rearrangement Reduction to Zero Phase Shift

Proves `periodicGaussian1D_weighted_lp_le_center` via an `ENNReal` layer-cake (bathtub)
rearrangement argument: for every variance `y > 0`, exponent `0 < p < 1`, and arbitrary shift
`ξ ∈ ℝ`, the `|θ| ^ (p - 1)`-weighted `L^p` integral of the shifted periodized Gaussian is bounded
above by the centered (`ξ = 0`) integral.

## Main results

* `Cslib.Analysis.Fourier.WeightedLpGaussian.periodicGaussian1D_weighted_lp_le_center`:
  centering inequality reducing arbitrary `ξ ∈ ℝ` to `ξ = 0` for all `y > 0` and `0 < p < 1`.

## References

Original `ENNReal` layer-cake rearrangement proof using `periodicGaussian1D_antitone_Icc` and
Mathlib's `MeasureTheory.lintegral_eq_lintegral_meas_le`.
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace Cslib.Analysis.Fourier.WeightedLpGaussian

/-- Centered fractional representative of `θ - ξ` in `[-1 / 2, 1 / 2]`. -/
private noncomputable def sawtooth (ξ θ : ℝ) : ℝ :=
  θ - ξ - (⌊θ - ξ + 1 / 2⌋ : ℝ)

private lemma abs_sawtooth_le_half (ξ θ : ℝ) : |sawtooth ξ θ| ≤ (1 / 2 : ℝ) := by
  unfold sawtooth
  rw [abs_le]
  exact ⟨by linarith [Int.floor_le (θ - ξ + 1 / 2)],
    by linarith [Int.lt_floor_add_one (θ - ξ + 1 / 2)]⟩

private lemma measurable_sawtooth (ξ : ℝ) : Measurable (sawtooth ξ) := by
  unfold sawtooth
  measurability

private lemma periodicGaussian1D_eq_zero_sawtooth (y ξ θ : ℝ) :
    periodicGaussian1D y ξ θ = periodicGaussian1D y 0 (sawtooth ξ θ) := by
  rw [periodicGaussian1D_eq_zero_sub,
    ← periodicGaussian1D_periodic y 0 (θ - ξ) (-⌊θ - ξ + 1 / 2⌋)]
  congr 1
  unfold sawtooth
  push_cast
  ring

private lemma periodicGaussian1D_zero_abs (y t : ℝ) :
    periodicGaussian1D y 0 |t| = periodicGaussian1D y 0 t := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, periodicGaussian1D_zero_even]

private lemma volume_sawtooth_sublevel_eq {ξ R : ℝ} :
    volume {θ ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) | |sawtooth ξ θ| ≤ R} =
      volume (Set.Ico (-(1 / 2 : ℝ)) (1 / 2) ∩ Set.Icc (-R) R) := by
  let S : Set ℝ := {x : ℝ | |x - (⌊x + 1 / 2⌋ : ℝ)| ≤ R}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (continuous_abs.measurable.comp (by measurability)) measurable_const
  have hS_per : ∀ (x : ℝ) (k : ℤ), x + (k : ℝ) ∈ S ↔ x ∈ S := fun x k => by
    simp only [S, Set.mem_ofPred_eq,
      show x + (k : ℝ) + 1 / 2 = (x + 1 / 2) + (k : ℝ) by ring,
      Int.floor_add_intCast, Int.cast_add]
    ring_nf
  have hshift_int : ∀ (a b : ℝ) (k : ℤ),
      volume (Set.Ico a b ∩ S) = volume (Set.Ico (a + (k : ℝ)) (b + (k : ℝ)) ∩ S) := by
    intro a b k
    rw [← MeasureTheory.measure_preimage_add_right volume (-(k : ℝ))]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico]
    have hper : x + -(k : ℝ) ∈ S ↔ x ∈ S := by
      simpa [Int.cast_neg] using hS_per x (-k)
    exact ⟨fun ⟨⟨h1, h2⟩, hS⟩ => ⟨⟨by linarith, by linarith⟩, hper.mp hS⟩,
      fun ⟨⟨h1, h2⟩, hS⟩ => ⟨⟨by linarith, by linarith⟩, hper.mpr hS⟩⟩
  have hstart : volume {θ ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) | |sawtooth ξ θ| ≤ R} =
      volume (Set.Ico (-(1 / 2 : ℝ) - ξ) (1 / 2 - ξ) ∩ S) := by
    have hpre : {θ ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) | |sawtooth ξ θ| ≤ R} =
        (fun θ => θ + (-ξ)) ⁻¹' (Set.Ico (-(1 / 2 : ℝ) - ξ) (1 / 2 - ξ) ∩ S) := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico, S, sawtooth]
      exact ⟨fun ⟨⟨h1, h2⟩, hS⟩ => ⟨⟨by linarith, by linarith⟩, by simpa [sub_eq_add_neg] using hS⟩,
        fun ⟨⟨h1, h2⟩, hS⟩ => ⟨⟨by linarith, by linarith⟩, by simpa [sub_eq_add_neg] using hS⟩⟩
    rw [hpre, MeasureTheory.measure_preimage_add_right]
  let a : ℝ := -(1 / 2 : ℝ) - ξ
  let k : ℤ := ⌊a + 1 / 2⌋
  let b : ℝ := a - (k : ℝ)
  have hb_low : -(1 / 2 : ℝ) ≤ b := by dsimp [b, k]; linarith [Int.floor_le (a + 1 / 2)]
  have hb_high : b < 1 / 2 := by dsimp [b, k]; linarith [Int.lt_floor_add_one (a + 1 / 2)]
  have hstep1 : volume (Set.Ico a (a + 1) ∩ S) = volume (Set.Ico b (b + 1) ∩ S) := by
    have h := hshift_int a (a + 1) (-k)
    rw [show a + ((-k : ℤ) : ℝ) = b by dsimp [b]; push_cast; ring,
      show a + 1 + ((-k : ℤ) : ℝ) = b + 1 by dsimp [b]; push_cast; ring] at h
    exact h
  have hsplit : Set.Ico b (b + 1) ∩ S =
      (Set.Ico b (1 / 2) ∩ S) ∪ (Set.Ico (1 / 2) (b + 1) ∩ S) := by
    rw [← Set.union_inter_distrib_right, Set.Ico_union_Ico_eq_Ico hb_high.le (by linarith)]
  have hdisj1 : Disjoint (Set.Ico b (1 / 2) ∩ S) (Set.Ico (1 / 2) (b + 1) ∩ S) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1.1 h1.1.2
  have hshift2 : volume (Set.Ico (1 / 2) (b + 1) ∩ S) =
      volume (Set.Ico (-(1 / 2 : ℝ)) b ∩ S) := by
    have h := hshift_int (1 / 2) (b + 1) (-1)
    rw [show (1 / 2 : ℝ) + ((-1 : ℤ) : ℝ) = -(1 / 2) by norm_num,
      show b + 1 + ((-1 : ℤ) : ℝ) = b by push_cast; ring] at h
    exact h
  have hdisj2 : Disjoint (Set.Ico (-(1 / 2 : ℝ)) b ∩ S) (Set.Ico b (1 / 2) ∩ S) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1.1 h1.1.2
  have hrejoin : (Set.Ico (-(1 / 2 : ℝ)) b ∩ S) ∪ (Set.Ico b (1 / 2) ∩ S) =
      Set.Ico (-(1 / 2 : ℝ)) (1 / 2) ∩ S := by
    rw [← Set.union_inter_distrib_right, Set.Ico_union_Ico_eq_Ico hb_low hb_high.le]
  have hIS : Set.Ico (-(1 / 2 : ℝ)) (1 / 2) ∩ S =
      Set.Ico (-(1 / 2 : ℝ)) (1 / 2) ∩ Set.Icc (-R) R := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc, S, Set.mem_ofPred_eq]
    refine and_congr_right fun hx => ?_
    have hfl : ⌊x + 1 / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
    rw [hfl, Int.cast_zero, sub_zero, abs_le]
  rw [hstart, show (1 / 2 : ℝ) - ξ = a + 1 by dsimp [a]; ring, hstep1, hsplit,
    MeasureTheory.measure_union hdisj1 (measurableSet_Ico.inter hS_meas),
    hshift2, add_comm,
    ← MeasureTheory.measure_union hdisj2 (measurableSet_Ico.inter hS_meas),
    hrejoin, hIS]

private lemma exists_threshold_of_continuousOn_antitoneOn {F : ℝ → ℝ} {a b u : ℝ}
    (hF_cont : ContinuousOn F (Set.Icc a b))
    (hF_anti : AntitoneOn F (Set.Icc a b)) :
    (∀ r ∈ Set.Icc a b, F r < u) ∨
      ∃ R ∈ Set.Icc a b, ∀ r ∈ Set.Icc a b, (u ≤ F r ↔ r ≤ R) := by
  by_cases hex : ∃ r ∈ Set.Icc a b, u ≤ F r
  · right
    let S : Set ℝ := {r ∈ Set.Icc a b | u ≤ F r}
    have hS_nonempty : S.Nonempty := by rcases hex with ⟨r, hr, hle⟩; exact ⟨r, hr, hle⟩
    have hS_bdd : BddAbove S := ⟨b, fun _ hr => hr.1.2⟩
    have hS_closed : IsClosed S := by
      have hsub : S = Set.Icc a b ∩ F ⁻¹' Set.Ici u := by ext r; simp [S, and_assoc]
      rw [hsub]
      exact hF_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hR_mem : sSup S ∈ S := hS_closed.csSup_mem hS_nonempty hS_bdd
    exact ⟨sSup S, hR_mem.1, fun r hr =>
      ⟨fun hle => le_csSup hS_bdd ⟨hr, hle⟩,
        fun hleR => le_trans hR_mem.2 (hF_anti hr hR_mem.1 hleR)⟩⟩
  · exact Or.inl fun r hr => lt_of_not_ge fun hle => hex ⟨r, hr, hle⟩

private lemma lintegral_sawtooth_weighted_le
    {F : ℝ → ℝ} (hF_meas : Measurable F)
    (hF_cont : ContinuousOn F (Set.Icc 0 (1 / 2)))
    (hF_nonneg : ∀ r, 0 ≤ F r)
    (hF_anti : AntitoneOn F (Set.Icc 0 (1 / 2)))
    {p : ℝ} (hp1 : p < 1) (ξ : ℝ) :
    ∫⁻ θ in Set.Ico (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (F |sawtooth ξ θ| * |θ| ^ (p - 1)) ≤
    ∫⁻ θ in Set.Ico (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (F |θ| * |θ| ^ (p - 1)) := by
  let I : Set ℝ := Set.Ico (-(1 / 2 : ℝ)) (1 / 2)
  let w : ℝ → ENNReal := fun t => ENNReal.ofReal (|t| ^ (p - 1))
  change ∫⁻ θ in I, ENNReal.ofReal (F |sawtooth ξ θ| * |θ| ^ (p - 1)) ≤
    ∫⁻ θ in I, ENNReal.ofReal (F |θ| * |θ| ^ (p - 1))
  rw [lintegral_mul_abs_rpow_eq_layercake (μ := volume.restrict I)
      (g := fun θ => F |sawtooth ξ θ|)
      (hF_meas.comp (continuous_abs.measurable.comp (measurable_sawtooth ξ)))
      (fun _ => hF_nonneg _),
    lintegral_mul_abs_rpow_eq_layercake (μ := volume.restrict I)
      (g := fun t => F |t|)
      (hF_meas.comp continuous_abs.measurable) (fun _ => hF_nonneg _)]
  refine MeasureTheory.lintegral_mono_ae (Filter.Eventually.of_forall fun u => ?_)
  have hmeasL : MeasurableSet {θ : ℝ | u ≤ F |sawtooth ξ θ|} :=
    measurableSet_le measurable_const
      (hF_meas.comp (continuous_abs.measurable.comp (measurable_sawtooth ξ)))
  have hmeasR : MeasurableSet {t : ℝ | u ≤ F |t|} :=
    measurableSet_le measurable_const (hF_meas.comp continuous_abs.measurable)
  rw [withDensity_apply w hmeasL, withDensity_apply w hmeasR,
    Measure.restrict_restrict hmeasL, Measure.restrict_restrict hmeasR]
  rcases exists_threshold_of_continuousOn_antitoneOn hF_cont hF_anti with
    hbelow | ⟨R, hR_mem, hR_iff⟩
  · have hEL : {θ : ℝ | u ≤ F |sawtooth ξ θ|} ∩ I = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun θ h => not_lt_of_ge h.1 (hbelow _ ⟨abs_nonneg _, abs_sawtooth_le_half ξ θ⟩)
    have hER : {t : ℝ | u ≤ F |t|} ∩ I = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun t h => not_lt_of_ge h.1
        (hbelow _ ⟨abs_nonneg t, abs_le.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩)
    rw [hEL, hER]
  · let A : Set ℝ := Set.Icc (-R) R
    have hEL : {θ : ℝ | u ≤ F |sawtooth ξ θ|} ∩ I = {θ ∈ I | |sawtooth ξ θ| ≤ R} := by
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, (hR_iff _ ⟨abs_nonneg _, abs_sawtooth_le_half ξ θ⟩).mp h1⟩,
        fun ⟨h2, h1⟩ => ⟨(hR_iff _ ⟨abs_nonneg _, abs_sawtooth_le_half ξ θ⟩).mpr h1, h2⟩⟩
    have hER : {t : ℝ | u ≤ F |t|} ∩ I = I ∩ A := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, A]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, abs_le.mp ((hR_iff _ ⟨abs_nonneg t,
          abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩).mp h1)⟩,
        fun ⟨h2, h1⟩ => ⟨(hR_iff _ ⟨abs_nonneg t,
          abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩).mpr (abs_le.mpr h1), h2⟩⟩
    have hAE : (I ∩ A : Set ℝ) =ᵐ[volume] A := by
      have hsub : I ∩ A = A \ {1 / 2} := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, I, A, Set.mem_Ico,
          Set.mem_Icc]
        exact ⟨fun ⟨⟨_, h2⟩, hA⟩ => ⟨hA, ne_of_lt h2⟩,
          fun ⟨⟨h1, h2⟩, hne⟩ => ⟨⟨by linarith [hR_mem.2],
            lt_of_le_of_ne (by linarith [hR_mem.2]) hne⟩, ⟨h1, h2⟩⟩⟩
      rw [hsub]
      exact MeasureTheory.sdiff_null_ae_eq_self Real.volume_singleton
    rw [hEL, hER, setLIntegral_congr hAE]
    refine setLIntegral_rpow_abs_le_of_volume_le hp1 hR_mem.1
      (measurableSet_Ico.inter (measurableSet_le
        (continuous_abs.measurable.comp (measurable_sawtooth ξ)) measurable_const)) ?_
    rw [volume_sawtooth_sublevel_eq]
    exact measure_mono Set.inter_subset_right

/-- Symmetric decreasing rearrangement (bathtub principle): for every `y > 0`, `0 < p < 1`,
and arbitrary shift `ξ ∈ ℝ`, the weighted-`L^p` integral of `periodicGaussian1D y ξ` is
maximized at `ξ = 0`. -/
theorem periodicGaussian1D_weighted_lp_le_center {y p : ℝ} (hy : 0 < y) (hp0 : 0 < p) (hp1 : p < 1)
    (ξ : ℝ) :
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (periodicGaussian1D y ξ θ) ^ p * |θ| ^ (p - 1) ≤
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (periodicGaussian1D y 0 θ) ^ p * |θ| ^ (p - 1) := by
  let F : ℝ → ℝ := fun r => (periodicGaussian1D y 0 r) ^ p
  have hanti : AntitoneOn (periodicGaussian1D y 0) (Set.Icc 0 (1 / 2)) :=
    periodicGaussian1D_antitone_Icc hy
  have hF_meas : Measurable F := (measurable_periodicGaussian1D y 0).pow_const p
  have hF_cont : ContinuousOn F (Set.Icc 0 (1 / 2)) :=
    (continuous_periodicGaussian1D_zero hy).continuousOn.rpow_const (fun _ _ => Or.inr hp0.le)
  have hF_nonneg : ∀ r, 0 ≤ F r := fun r => Real.rpow_nonneg (periodicGaussian1D_nonneg y 0 r) p
  have hF_anti : AntitoneOn F (Set.Icc 0 (1 / 2)) := fun _ ha _ hb hab =>
    Real.rpow_le_rpow (periodicGaussian1D_nonneg y 0 _) (hanti ha hb hab) hp0.le
  let L : ℝ → ℝ := fun θ => (periodicGaussian1D y ξ θ) ^ p * |θ| ^ (p - 1)
  let R : ℝ → ℝ := fun θ => (periodicGaussian1D y 0 θ) ^ p * |θ| ^ (p - 1)
  have hL_fun : L = fun θ : ℝ => F |sawtooth ξ θ| * |θ| ^ (p - 1) := funext fun θ => by
    dsimp [L, F]
    rw [periodicGaussian1D_eq_zero_sawtooth y ξ θ, periodicGaussian1D_zero_abs]
  have hR_fun : R = fun θ : ℝ => F |θ| * |θ| ^ (p - 1) := funext fun θ => by
    dsimp [R, F]
    rw [periodicGaussian1D_zero_abs]
  have hnn : ∀ s θ, 0 ≤ (periodicGaussian1D y s θ) ^ p * |θ| ^ (p - 1) := fun s θ =>
    mul_nonneg (Real.rpow_nonneg (periodicGaussian1D_nonneg y s θ) p)
      (Real.rpow_nonneg (abs_nonneg θ) _)
  have hIcoIcc := MeasureTheory.Ico_ae_eq_Icc (μ := volume) (a := -(1 / 2 : ℝ)) (b := 1 / 2)
  have hlin_le : ∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (L θ) ≤
      ∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (R θ) := by
    rw [← MeasureTheory.setLIntegral_congr hIcoIcc, ← MeasureTheory.setLIntegral_congr hIcoIcc,
      hL_fun, hR_fun]
    exact lintegral_sawtooth_weighted_le hF_meas hF_cont hF_nonneg hF_anti hp1 ξ
  have hR_lin_ne_top : ∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (R θ) ≠ ⊤ := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrableOn_periodicGaussian1D_weighted hy hp0 0) (Filter.Eventually.of_forall (hnn 0))]
    exact ENNReal.ofReal_ne_top
  change ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), L θ ≤
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), R θ
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hnn ξ))
      (((measurable_periodicGaussian1D y ξ).pow_const p).mul
        (by measurability)).aestronglyMeasurable,
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hnn 0))
      (((measurable_periodicGaussian1D y 0).pow_const p).mul
        (by measurability)).aestronglyMeasurable]
  ennreal_to_real using hlin_le


end Cslib.Analysis.Fourier.WeightedLpGaussian
