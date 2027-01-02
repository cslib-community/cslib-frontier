/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.Entropy
import CslibFrontier.Probability.MutualInformation.Projection
import CslibFrontier.Probability.Divergence.Mixture

/-!
# Information on a finite convex hull

Use the sum of the output laws as a finite reference. All mixture densities
then lie in the unit interval, including on the boundary of the simplex.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal

variable {ι X Y T : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace T] [FirstCountableTopology T]

private lemma continuous_output_klDiv (R : ι → Measure Y) [∀ i, IsProbabilityMeasure (R i)]
    (w : T → ι → ℝ≥0∞) (hw : ∀ i, Continuous fun t => w t i) (hw1 : ∀ t i, w t i ≤ 1) :
    Continuous (fun t => klDiv (∑ i, w t i • R i) (∑ i, R i)) ∧
    ∀ t, klDiv (∑ i, w t i • R i) (∑ i, R i) ≠ ⊤ := by
  let ν := ∑ i, R i
  have hle (i : ι) : R i ≤ ν := Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ i)
  let D := fun (t : T) => ∑ i, w t i • (R i).rnDeriv ν
  have hm (t : T) : Measurable (D t) := by
    change Measurable fun y => D t y
    simp only [D, Finset.sum_apply]
    exact Finset.measurable_sum _ fun i _ =>
      (Measure.measurable_rnDeriv (R i) ν).const_smul (w t i)
  have hd (t : T) : ν.withDensity (D t) = ∑ i, w t i • R i := by
    have he := withDensity_tsum (μ := ν) fun i =>
      (Measure.measurable_rnDeriv (R i) ν).const_smul (w t i)
    rw [tsum_fintype, Measure.sum_fintype] at he
    unfold D
    rw [he]
    simp_rw [withDensity_smul _ (Measure.measurable_rnDeriv _ _),
      Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (hle _))]
  have h (t : T) : ν.withDensity (D t) ≤ ν := by
    rw [hd]
    refine Finset.sum_le_sum fun i _ => Measure.le_iff.mpr fun s _ => ?_
    rw [smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' (hw1 t i)
  have hD (t : T) : D t ≤ᵐ[ν] 1 := by
    exact (Measure.rnDeriv_withDensity ν (hm t)).symm.le.trans (Measure.rnDeriv_le_one_of_le (h t))
  let F := fun t y => klFun (D t y).toReal
  obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    continuous_klFun.continuousOn
  have hb (t : T) : ∀ᵐ y ∂ν, ‖F t y‖ ≤ C := by
    filter_upwards [hD t] with y hy
    exact hC _ ⟨ENNReal.toReal_nonneg, by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hy⟩
  have hme (t : T) : AEStronglyMeasurable (F t) ν :=
    (measurable_klFun.comp (hm t).ennreal_toReal).aestronglyMeasurable
  have he (t : T) : klDiv (∑ i, w t i • R i) ν = ENNReal.ofReal (∫ y, F t y ∂ν) := by
    have hi := (integrable_const C (μ := ν)).mono' (hme t) (hb t)
    have := isFiniteMeasure_of_le ν (h t)
    rw [← hd, klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _),
      ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun _ => klFun_nonneg ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae ((Measure.rnDeriv_withDensity ν (hm t)).mono fun y hy => by
      simp only [F, hy])
  change Continuous (fun t => klDiv (∑ i, w t i • R i) ν) ∧ ∀ t, klDiv (∑ i, w t i • R i) ν ≠ ⊤
  simp only [he]
  refine ⟨ENNReal.continuous_ofReal.comp
    (continuous_of_dominated hme hb (integrable_const C) ?_), fun _ => ENNReal.ofReal_ne_top⟩
  filter_upwards [ae_all_iff.mpr fun i => Measure.rnDeriv_lt_top (R i) ν] with y hy
  simp only [F, D, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply continuous_klFun.comp
  apply ENNReal.continuousOn_toReal.comp_continuous
  · exact continuous_finsetSum _ fun i _ =>
      (ENNReal.continuous_mul_const (hy i).ne).comp (hw i)
  exact fun t => ENNReal.sum_ne_top.mpr fun i _ =>
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (hw1 t i)) (hy i).ne

/-- Continuity in the mixture coefficients in [PolyanskiyWu2025], CUP prepublication
2024-08-16, Proposition 4.13(c), pp. 81–82. The coefficients need not be identifiable. -/
theorem continuous_measureMutualInfo_mixture
    (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (κ : Kernel X Y) [IsMarkovKernel κ] (hP : ∀ i, measureMutualInfo (P i ⊗ₘ κ) ≠ ⊤)
    (w : T → ι → ℝ≥0∞) (hw : ∀ i, Continuous fun t => w t i)
    (hs : ∀ t, ∑ i, w t i = 1) :
    Continuous fun t => measureMutualInfo ((∑ i, w t i • P i) ⊗ₘ κ) := by
  classical
  let R := fun i => κ ∘ₘ P i
  let ν := ∑ i, R i
  let μ := fun t => ∑ i, w t i • P i
  have hp (t : T) : IsProbabilityMeasure (μ t) := by
    constructor
    simp only [μ, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, hs]
  have hw1 (t : T) (i : ι) : w t i ≤ 1 :=
    (Finset.single_le_sum (f := w t) (fun j _ => zero_le) (Finset.mem_univ i)).trans_eq (hs t)
  have ho (t : T) : κ ∘ₘ μ t = ∑ i, w t i • R i := by
    unfold μ R
    rw [← Measure.sum_fintype, Measure.bind_sum _ _ κ.aemeasurable, Measure.sum_fintype]
    simp_rw [Measure.comp_smul]
  obtain ⟨hc, hf⟩ := continuous_output_klDiv R w hw hw1
  let D := fun A : Measure X => klDiv (A ⊗ₘ κ) (A ⊗ₘ Kernel.const X ν)
  have golden (A : Measure X) [IsProbabilityMeasure A] :
      D A = measureMutualInfo (A ⊗ₘ κ) + klDiv (κ ∘ₘ A) ν := by
    have h := klDiv_fst_prod_eq_measureMutualInfo_add (A ⊗ₘ κ) ν
    rw [Measure.fst_compProd, Measure.snd_compProd, ← Measure.compProd_const] at h
    exact h
  have hi (i : ι) : D (P i) ≠ ⊤ := by
    rw [golden]
    refine ENNReal.add_ne_top.mpr ⟨hP i, ?_⟩
    have h := (continuous_output_klDiv R (fun (_ : Unit) j => if j = i then 1 else 0)
      (fun j => continuous_const) (fun t j => by split <;> simp)).2 ()
    simpa [ν, ite_smul] using h
  have he (t : T) : measureMutualInfo (μ t ⊗ₘ κ) =
      (∑ i, w t i * D (P i)) - klDiv (∑ i, w t i • R i) ν := by
    have hwf (i : ι) := ne_top_of_le_ne_top ENNReal.one_ne_top (hw1 t i)
    have (i : ι) : IsFiniteMeasure (w t i • P i) := (P i).smul_finite (hwf i)
    have hd (s : Finset ι) : D (∑ i ∈ s, w t i • P i) = ∑ i ∈ s, w t i * D (P i) := by
      induction s using Finset.induction_on with
      | empty => simp [D]
      | @insert i s h ih =>
        unfold D at ih ⊢
        rw [Finset.sum_insert h, Finset.sum_insert h, klDiv_compProd_add_left,
          klDiv_compProd_smul_left (hwf i), ih]
    have hv := golden (μ t)
    rw [ho] at hv
    rw [← hd Finset.univ, show ∑ i, w t i • P i = μ t from rfl, hv,
      ENNReal.add_sub_cancel_right (hf t)]
  change Continuous fun t => measureMutualInfo (μ t ⊗ₘ κ)
  simp only [he]
  apply ENNReal.continuousOn_sub.comp_continuous
    ((continuous_finsetSum _ fun i _ => (ENNReal.continuous_mul_const (hi i)).comp (hw i)).prodMk
      hc)
  exact fun t heq => hf t (congrArg Prod.snd heq)

/-- [PolyanskiyWu2025], CUP prepublication 2024-08-16, Proposition 4.13(b), pp. 81–82.
For a finite input alphabet and an arbitrary output space, continuity of every input
mass implies continuity of the mutual information for a fixed channel. -/
theorem continuous_measureMutualInfo_finite_input [Finite X] [MeasurableSingletonClass X]
    (κ : Kernel X Y) [IsMarkovKernel κ] (P : T → Measure X) [∀ t, IsProbabilityMeasure (P t)]
    (hp : ∀ x, Continuous fun t => P t {x}) :
    Continuous fun t => measureMutualInfo (P t ⊗ₘ κ) := by
  let := Fintype.ofFinite X
  have hd (x : X) : measureMutualInfo (Measure.dirac x ⊗ₘ κ) ≠ ⊤ := by
    rw [measureMutualInfo_eq_zero_of_fst_eq_dirac _ (Measure.fst_compProd _ _)]
    exact ENNReal.zero_ne_top
  have he (t : T) : ∑ x, P t {x} • Measure.dirac x = P t := by
    rw [← Measure.sum_fintype, Measure.sum_smul_dirac]
  have hs (t : T) : ∑ x, P t {x} = 1 := by
    simpa only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one] using
      congrArg (fun μ : Measure X => μ Set.univ) (he t)
  simpa only [he] using
    continuous_measureMutualInfo_mixture Measure.dirac κ hd (fun t x => P t {x}) hp hs

/-- [PolyanskiyWu2025], CUP prepublication 2024-08-16, Proposition 4.13(c), pp. 81–82.
Continuity on the hull itself, for any Hausdorff topology making finite mixtures
continuous in their weights. The compact simplex maps onto the hull by a quotient
map. Unlike the printed argument, this does not require affine independence. -/
theorem continuousOn_measureMutualInfo_hull
    [TopologicalSpace (Measure X)] [T2Space (Measure X)]
    (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (κ : Kernel X Y) [IsMarkovKernel κ] (hP : ∀ i, measureMutualInfo (P i ⊗ₘ κ) ≠ ⊤)
    (hc : Continuous fun w : {w : ι → ℝ≥0∞ // ∑ i, w i = 1} => ∑ i, w.val i • P i) :
    ContinuousOn (fun μ => measureMutualInfo (μ ⊗ₘ κ))
      (Set.range fun w : {w : ι → ℝ≥0∞ // ∑ i, w i = 1} => ∑ i, w.val i • P i) := by
  let S := {w : ι → ℝ≥0∞ | ∑ i, w i = 1}
  have : CompactSpace S := isCompact_iff_compactSpace.mp
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).isCompact
  let f := fun w : S => ∑ i, w.val i • P i
  have h : Continuous (Set.rangeFactorization f) := hc.subtype_mk _
  rw [continuousOn_iff_continuous_domRestrict,
    (h.isClosedMap.isQuotientMap h Set.rangeFactorization_surjective).continuous_iff]
  exact continuous_measureMutualInfo_mixture P κ hP (fun w : S => w.val)
    (fun i => (continuous_apply i).comp continuous_subtypeVal) (fun w => w.property)

-- Footnote 5 needs separation. With the indiscrete topology every mixture map is
-- continuous, yet the noiseless bit distinguishes a point mass from a fair input.
private example :
    letI : TopologicalSpace (Measure Bool) := ⊤
    let mix := fun w : {w : Bool → ℝ≥0∞ // ∑ i, w i = 1} =>
      ∑ i, w.val i • Measure.dirac i
    Continuous mix ∧ (∀ i : Bool, measureMutualInfo (Measure.dirac i ⊗ₘ Kernel.id) ≠ ⊤) ∧
      ¬ ContinuousOn (fun μ => measureMutualInfo (μ ⊗ₘ Kernel.id)) (Set.range mix) := by
  let : TopologicalSpace (Measure Bool) := ⊤
  intro mix
  have hz (i : Bool) : measureMutualInfo (Measure.dirac i ⊗ₘ Kernel.id) = 0 := by
    exact measureMutualInfo_eq_zero_of_fst_eq_dirac _ (Measure.fst_compProd _ _)
  refine ⟨continuous_of_indiscreteTopology, fun i => by simp [hz], ?_⟩
  intro hc
  let μ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
  have : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let x : Set.range mix := ⟨μ, ⟨fun _ => 2⁻¹,
    by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]⟩,
    by simp [mix, μ]⟩
  let y : Set.range mix := ⟨Measure.dirac true, ⟨fun b => if b then 1 else 0, by simp⟩,
    by simp [mix]⟩
  have he : measureMutualInfo (μ ⊗ₘ Kernel.id) = measureMutualInfo
      (Measure.dirac true ⊗ₘ Kernel.id) :=
    ((TopologicalSpace.indiscrete_iff_forall_inseparable.mp inferInstance x y).map
      (continuousOn_iff_continuous_domRestrict.mp hc)).eq
  rw [hz, measureMutualInfo_eq_zero_iff, Measure.fst_compProd, Measure.snd_compProd] at he
  have h := congrArg (fun P => P ({true} ×ˢ {false})) he
  rw [Measure.prod_prod] at h
  simp [μ, Measure.compProd_add_left, Measure.compProd_smul_left, Measure.dirac_compProd,
    Kernel.id_apply] at h

/-- Conditional entropy is continuous in the masses of a finite input law
for any fixed channel, [PolyanskiyWu2025], CUP prepublication 2024-08-16,
Theorem 5.2, p. 92. The posterior need not vary continuously pointwise. -/
theorem continuous_kernelConditionalEntropy_posterior [Finite X] [MeasurableSingletonClass X]
    [Nonempty X] (κ : Kernel X Y) [IsMarkovKernel κ]
    (P : T → Measure X) [∀ t, IsProbabilityMeasure (P t)]
    (hp : ∀ x, Continuous fun t => P t {x}) :
    Continuous fun t => kernelConditionalEntropy (κ ∘ₘ P t) (κ†(P t)) := by
  let := Fintype.ofFinite X
  let c := ENNReal.ofReal (Real.log 2)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne'
  have ht : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have he (t : T) : kernelConditionalEntropy (κ ∘ₘ P t) (κ†(P t)) =
      (PMF.extendedEntropy (P t).toPMF * c - measureMutualInfo (P t ⊗ₘ κ)) / c := by
    have h := measureMutualInfo_add_kernelConditionalEntropy (κ ∘ₘ P t) (κ†(P t))
    simp only [compProd_posterior_eq_map_swap, measureMutualInfo_swap, posterior_comp_self] at h
    have hi : measureMutualInfo (P t ⊗ₘ κ) ≠ ⊤ := by
      rw [PMF.extendedEntropy_eq_ofReal] at h
      exact (ENNReal.add_ne_top.mp (h ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht)).1
    erw [← h, ENNReal.add_sub_cancel_left hi, ENNReal.mul_div_cancel_right hc ht]
  have hh : Continuous fun t => PMF.extendedEntropy (P t).toPMF * c := by
    simp only [PMF.extendedEntropy_eq_ofReal, PMF.entropy_eq_sum, Measure.toPMF_apply]
    refine (ENNReal.continuous_mul_const ht).comp (ENNReal.continuous_ofReal.comp
      ((continuous_finsetSum _ fun x _ => Real.continuous_negMulLog.comp
        (ENNReal.continuousOn_toReal.comp_continuous (hp x) ?_)).div_const _))
    exact fun t => measure_ne_top _ _
  simp only [he, div_eq_mul_inv]
  refine (ENNReal.continuous_mul_const (ENNReal.inv_ne_top.mpr hc)).comp
    (ENNReal.continuousOn_sub.comp_continuous
      (hh.prodMk (continuous_measureMutualInfo_finite_input κ P hp)) ?_)
  intro t h
  have ht' : PMF.extendedEntropy (P t).toPMF * c = ⊤ := congrArg Prod.fst h
  rw [PMF.extendedEntropy_eq_ofReal] at ht'
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht ht'

end Cslib.Probability
