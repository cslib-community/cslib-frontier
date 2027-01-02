/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.Rademacher.Classification
public import CslibFrontier.MachineLearning.Rademacher.Linear
public import CslibFrontier.MachineLearning.Rademacher.LinearL1
public import CslibFrontier.MachineLearning.Rademacher.Margin
public import CslibFrontier.MachineLearning.Rademacher.Measurable
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.InnerProductSpace.PiL2 -- shake: keep
import Mathlib.Analysis.Normed.Lp.MeasurableSpace -- shake: keep
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap -- shake: keep

/-!
# Measurable Rademacher applications on uncountable domains

This module transfers pointwise sequential separability (`IsPointwiseSeparable`) through standard
function-class constructions and lifts the Rademacher complexity generalization bounds of
`Classification.lean`, `Margin.lean`, `UniformMargin.lean`, `Linear.lean`, and `LinearL1.lean`
from finite `PMF` domains to arbitrary measurable spaces `[MeasurableSpace Z]`, including
uncountable Euclidean domains `Fin d → ℝ` and separable inner product spaces.

## Main results

### Pointwise separability transfers
* `Cslib.MachineLearning.isPointwiseSeparable_image_of_continuousOn`: continuous parameterizations
  over separable first-countable parameter sets.
* `Cslib.MachineLearning.IsPointwiseSeparable.image_comp`,
  `Cslib.MachineLearning.IsPointwiseSeparable.image_comp_of_continuous`: example-dependent and
  example-independent continuous post-composition with measurable feature maps.
* `Cslib.MachineLearning.IsPointwiseSeparable.convexHull`: rational-simplex approximation transfers
  pointwise separability to `convexHull ℝ F`.
* `Cslib.MachineLearning.IsPointwiseSeparable.marginLossClass`,
  `Cslib.MachineLearning.IsPointwiseSeparable.bitClass_lossClass`: margin-loss and 0-1 loss
  transfers.
* `Cslib.MachineLearning.isPointwiseSeparable_linearPredictors`,
  `Cslib.MachineLearning.isPointwiseSeparable_l1LinearPredictors`,
  `Cslib.MachineLearning.isPointwiseSeparable_signClass_thresholds`: pointwise separability of
  `ℓ₂`-bounded linear predictors in separable inner product spaces, `ℓ₁`-bounded linear predictors
  in `Fin n → ℝ`, and 1D threshold classifiers on uncountable `ℝ`.

### Uncountable binary classification and agnostic ERM
* `Cslib.MachineLearning.measureRademacherComplexity_bitClass_lossClass`: 0-1 loss reduction
  [MohriRostamizadehTalwalkar2018, Lemma 3.4].
* `Cslib.MachineLearning.measureRademacherComplexity_signClass_le_growthFunction`,
  `Cslib.MachineLearning.measureRademacherComplexity_signClass_le_vc`: population growth-function
  and VC-dimension Rademacher bounds [MohriRostamizadehTalwalkar2018, Corollary 3.8, Corollary
  3.18].
* `Cslib.MachineLearning.measureRademacherComplexity_classification_bound`,
  `Cslib.MachineLearning.empiricalRademacherComplexity_classification_bound_measure`,
  `Cslib.MachineLearning.growthFunction_classification_bound_measure`,
  `Cslib.MachineLearning.vc_classification_bound_measure`: population, empirical, growth-function,
  and VC binary classification bounds [MohriRostamizadehTalwalkar2018, Theorem 3.5, Corollaries
  3.9 and 3.19].
* `Cslib.MachineLearning.PACLearning.IsERM.measureRademacherComplexity_agnostic_bound`,
  `Cslib.MachineLearning.PACLearning.IsERM.vc_agnostic_bound_measure`: agnostic ERM bounds on
  arbitrary measurable domains.

### Uncountable margin and uniform-in-margin bounds
* `Cslib.MachineLearning.measureRademacherComplexity_marginLossClass_le`: contraction of
  `marginLossClass ρ H` by `1 / ρ`.
* `Cslib.MachineLearning.measureRademacherComplexity_margin_bound`,
  `Cslib.MachineLearning.empiricalRademacherComplexity_margin_bound_measure`: fixed-`ρ` margin
  bounds [MohriRostamizadehTalwalkar2018, Theorem 5.8].
* `Cslib.MachineLearning.uniform_measureRademacherComplexity_margin_bound`,
  `Cslib.MachineLearning.uniform_empiricalRademacherComplexity_margin_bound_measure`: uniform-in-`ρ`
  margin bounds [MohriRostamizadehTalwalkar2018, Theorem 5.9; KoltchinskiiPanchenko2002].

### Uncountable linear predictor bounds (`ℓ₂` and `ℓ₁`)
* `Cslib.MachineLearning.measureRademacherComplexity_linearPredictors_le`: `ℓ₂`-ball Rademacher
  bound `B R / √m` [ShalevShwartzBenDavid2014, Lemma 26.10, p. 382; MohriRostamizadehTalwalkar2018,
  Theorem 5.10].
* `Cslib.MachineLearning.linearPredictors_lipschitz_bound_measure`: generalization bound for
  `ℓ₂`-bounded linear predictors with `L`-Lipschitz losses [ShalevShwartzBenDavid2014,
  Theorem 26.12, p. 384].
* `Cslib.MachineLearning.linearPredictors_margin_bound_measure`,
  `Cslib.MachineLearning.linearPredictors_norm_stratified_margin_bound_measure`: fixed-norm and
  norm-stratified linear margin bounds [MohriRostamizadehTalwalkar2018, Corollary 5.11;
  ShalevShwartzBenDavid2014, Theorem 26.14, p. 385].
* `Cslib.MachineLearning.measureRademacherComplexity_l1LinearPredictors_le`,
  `Cslib.MachineLearning.l1LinearPredictors_lipschitz_bound_measure`: `ℓ₁`-ball Rademacher and
  `L`-Lipschitz generalization bounds [ShalevShwartzBenDavid2014, Lemma 26.11, p. 383;
  Theorem 26.15, p. 386].

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Chapter 26 (Lemmas 26.10-26.11, Theorems 26.12,
  26.14-26.15)
* [M. Mohri, A. Rostamizadeh, A. Talwalkar, *Foundations of Machine Learning*, 2nd
  ed.][MohriRostamizadehTalwalkar2018], Chapters 3 and 5 (Theorems 3.5, 5.8-5.10, Corollaries
  3.9, 3.19, 5.11)
* [P. L. Bartlett, S. Mendelson, *Rademacher and Gaussian complexities: risk bounds and
  structural results*][BartlettMendelson2002]
* [V. Koltchinskii, D. Panchenko, *Empirical margin distributions and bounding the generalization
  error of combined classifiers*][KoltchinskiiPanchenko2002]
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Cslib.MachineLearning

open Cslib.BitString Cslib.MachineLearning.PACLearning

/-! ### Pointwise separability transfers -/

section Transfers

variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]

/-- **Continuous parameterizations over separable spaces**: if `S ⊆ Θ` is a separable
first-countable subspace of `Θ`, `Ψ θ` is measurable for every `θ ∈ S`, and `θ ↦ Ψ θ z` is
continuous on `S` for every `z : Z`, then `Ψ '' S` is pointwise separable. -/
theorem isPointwiseSeparable_image_of_continuousOn {Θ : Type*} [TopologicalSpace Θ]
    {S : Set Θ} [FirstCountableTopology S] [TopologicalSpace.SeparableSpace S]
    (Ψ : Θ → Z → ℝ) (hmeas : ∀ θ ∈ S, Measurable (Ψ θ))
    (hcont : ∀ z : Z, ContinuousOn (fun θ => Ψ θ z) S) :
    IsPointwiseSeparable (Ψ '' S) := by
  rw [isPointwiseSeparable_iff]
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense S
  refine ⟨?_, Ψ '' (Subtype.val '' D), image_mono (Subtype.coe_image_subset S D),
    (hD_count.image _).image _, ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact hmeas θ hθ
  · rintro _ ⟨θ, hθ, rfl⟩
    have hmem : (⟨θ, hθ⟩ : S) ∈ closure D := hD_dense ⟨θ, hθ⟩
    obtain ⟨u, huD, hu_tend⟩ := mem_closure_iff_seq_limit.mp hmem
    refine ⟨fun n => Ψ (u n).val, fun n => ⟨(u n).val, ⟨u n, huD n, rfl⟩, rfl⟩, fun z => ?_⟩
    have hsub_tend : Tendsto (fun n => (u n).val) atTop (nhdsWithin θ S) :=
      tendsto_nhdsWithin_iff.2
        ⟨continuous_subtypeVal.continuousAt.tendsto.comp hu_tend,
          Eventually.of_forall fun n => (u n).property⟩
    exact (hcont z θ hθ).tendsto.comp hsub_tend

/-- **Continuous post-composition**: composing a pointwise separable class `F : Set (X → ℝ)` with
a feature map `g : Z → X` and example-dependent continuous maps `φ z : ℝ → ℝ` preserves pointwise
separability, provided each composed function is measurable. -/
theorem IsPointwiseSeparable.image_comp {F : Set (X → ℝ)} (hF : IsPointwiseSeparable F)
    (g : Z → X) {φ : Z → ℝ → ℝ} (hcont : ∀ z, Continuous (φ z))
    (hmeas : ∀ f ∈ F, Measurable (fun z => φ z (f (g z)))) :
    IsPointwiseSeparable ((fun (f : X → ℝ) z => φ z (f (g z))) '' F) := by
  obtain ⟨_, F₀, hsub, hcount, hseq⟩ := isPointwiseSeparable_iff.1 hF
  rw [isPointwiseSeparable_iff]
  refine ⟨?_, (fun (f : X → ℝ) z => φ z (f (g z))) '' F₀, image_mono hsub, hcount.image _, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact hmeas f hf
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨u, hu, htend⟩ := hseq f hf
    refine ⟨fun n z => φ z (u n (g z)), fun n => ⟨u n, hu n, rfl⟩, fun z => ?_⟩
    exact (hcont z).continuousAt.tendsto.comp (htend (g z))

/-- **Continuous post-composition with a measurable feature map**: composing a pointwise separable
class `F : Set (X → ℝ)` with a measurable feature map `g : Z → X` and a continuous map `φ : ℝ → ℝ`
(covering both Lipschitz losses via `LipschitzWith.continuous` and non-Lipschitz continuous losses
such as `t ↦ t ^ 2`) preserves pointwise separability automatically. -/
theorem IsPointwiseSeparable.image_comp_of_continuous {F : Set (X → ℝ)}
    (hF : IsPointwiseSeparable F) {g : Z → X} (hg : Measurable g) {φ : ℝ → ℝ}
    (hφ : Continuous φ) :
    IsPointwiseSeparable ((fun (f : X → ℝ) z => φ (f (g z))) '' F) :=
  hF.image_comp g (fun _ => hφ)
    fun _ hf => hφ.measurable.comp ((hF.measurable hf).comp hg)

/-- **Convex-hull transfer**: taking the convex hull of a pointwise separable class preserves
pointwise separability via rational simplex combinations of the countable dense subclass. -/
theorem IsPointwiseSeparable.convexHull {F : Set (Z → ℝ)} (hF : IsPointwiseSeparable F) :
    IsPointwiseSeparable (_root_.convexHull ℝ F) := by
  obtain ⟨hmeas, F₀, hsub, hcount, hseq⟩ := isPointwiseSeparable_iff.1 hF
  have : Countable F₀ := hcount.to_subtype
  let Simp (n : ℕ) := {q : Fin n → ℚ // (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}
  let mkComb (n : ℕ) (p : Simp n × (Fin n → F₀)) : Z → ℝ :=
    fun z => ∑ i, (p.1.val i : ℝ) * (p.2 i).val z
  have hcm {ι : Type} (t : Finset ι) (w : ι → ℝ) (g : ι → Z → ℝ) (hw : ∑ i ∈ t, w i = 1) (z : Z) :
      t.centerMass w g z = ∑ i ∈ t, w i * g i z := by
    simp only [Finset.centerMass, hw, inv_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      one_mul]
  rw [isPointwiseSeparable_iff]
  refine ⟨?_, ⋃ n : ℕ, range (mkComb n), ?_, countable_iUnion fun n => countable_range _, ?_⟩
  · intro f hf
    rw [_root_.convexHull_eq] at hf
    obtain ⟨ι, t, w, g, -, hw₁, hg, rfl⟩ := hf
    rw [show (t.centerMass w g : Z → ℝ) = fun z => ∑ i ∈ t, w i * g i z from funext (hcm t w g hw₁)]
    exact Finset.measurable_sum _ fun i hi => measurable_const.mul (hmeas (g i) (hg i hi))
  · rintro _ ⟨_, ⟨n, rfl⟩, ⟨q, u⟩, rfl⟩
    have hsum1 : ∑ i : Fin n, (q.val i : ℝ) = 1 := by exact_mod_cast q.property.2
    rw [show mkComb n (q, u) = Finset.univ.centerMass (fun i : Fin n => (q.val i : ℝ))
        (fun i => (u i).val) from (funext (hcm Finset.univ _ _ hsum1)).symm]
    exact Finset.univ.centerMass_mem_convexHull (fun i _ => by exact_mod_cast q.property.1 i)
      (hsum1.symm ▸ zero_lt_one) (fun i _ => hsub (u i).property)
  · intro f hf
    rw [_root_.convexHull_eq] at hf
    obtain ⟨ι, t, w, g, hw₀, hw₁, hg, rfl⟩ := hf
    let e : Fin t.card ≃ t := t.equivFin.symm
    let c : Fin t.card → ℝ := fun j => w (e j).val
    have hc₁ : ∑ j, c j = 1 :=
      hw₁ ▸ ((Finset.sum_coe_sort t w).symm ▸ Equiv.sum_comp e (fun x : t => w x.val))
    choose r hr_gt hr_lt using fun (j : Fin t.card) (k : ℕ) =>
      exists_rat_btwn (lt_add_of_pos_right (c j) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    have hS_pos k : (0 : ℚ) < ∑ i, r i k := by
      exact_mod_cast zero_lt_one.trans_le (hc₁ ▸ Finset.sum_le_sum fun i _ => (hr_gt i k).le)
    let q (k : ℕ) : Simp t.card := ⟨fun j => r j k / ∑ i, r i k,
      fun j => div_nonneg (by exact_mod_cast ((hw₀ _ (e j).property).trans_lt (hr_gt j k)).le)
        (hS_pos k).le,
      by rw [← Finset.sum_div, div_self (hS_pos k).ne']⟩
    choose u hu_mem hu_tend using fun j : Fin t.card => hseq _ (hg _ (e j).property)
    refine ⟨fun k => mkComb t.card (q k, fun j => ⟨u j k, hu_mem j k⟩),
      fun k => mem_iUnion.2 ⟨t.card, ⟨_, rfl⟩⟩, fun z => ?_⟩
    have hf_eq : t.centerMass w g z = ∑ j : Fin t.card, c j * g (e j).val z := by
      rw [hcm t w g hw₁ z]
      exact ((Finset.sum_coe_sort t fun i => w i * g i z).symm ▸
        Equiv.sum_comp e fun x : t => w x.val * g x.val z).symm
    have hr_tend (j : Fin t.card) : Tendsto (fun k => (r j k : ℝ)) atTop (nhds (c j)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := c j)).add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun k => (hr_gt j k).le) (fun k => (hr_lt j k).le)
    rw [hf_eq]
    refine tendsto_finsetSum _ fun j _ => (?_ : Tendsto (fun k => ((q k).val j : ℝ)) _ _).mul
      (hu_tend j z)
    rw [show (fun k => ((q k).val j : ℝ)) = fun k => (r j k : ℝ) / ∑ i, (r i k : ℝ) from
      funext fun k => by simp [q], ← div_one (c j)]
    exact (hr_tend j).div (hc₁ ▸ tendsto_finsetSum _ fun i _ => hr_tend i) one_ne_zero

/-- **Margin-loss transfer**: for any `ρ : ℝ`, composing a pointwise separable hypothesis class
`H : Set (X → ℝ)` with `marginLoss ρ` on labeled examples `X × Bool` preserves pointwise
separability. -/
theorem IsPointwiseSeparable.marginLossClass {H : Set (X → ℝ)} (hH : IsPointwiseSeparable H)
    (ρ : ℝ) : IsPointwiseSeparable (marginLossClass ρ H) := by
  have hml_cont : Continuous (marginLoss ρ) := by
    have heq : marginLoss ρ = fun u => min 1 (max 0 (1 - u / ρ)) := funext (marginLoss_def ρ)
    rw [heq]
    exact continuous_const.min (continuous_const.max
      (continuous_const.sub (continuous_id.div_const ρ)))
  have hcont (p : X × Bool) : Continuous (fun t : ℝ => marginLoss ρ (signVal p.2 * t)) :=
    hml_cont.comp (continuous_const.mul continuous_id)
  have hmeas (h : X → ℝ) (hh : h ∈ H) :
      Measurable (fun p : X × Bool => marginLoss ρ (signVal p.2 * h p.1)) := by
    have hsign : Measurable (fun p : X × Bool => signVal p.2) :=
      (measurable_of_countable (fun b : Bool => signVal b)).comp measurable_snd
    exact hml_cont.measurable.comp (hsign.mul ((hH.measurable hh).comp measurable_fst))
  have heq : Cslib.MachineLearning.marginLossClass ρ H =
      (fun (h : X → ℝ) (p : X × Bool) => marginLoss ρ (signVal p.2 * h p.1)) '' H := by
    ext f
    simp only [mem_marginLossClass, mem_image]
  rw [heq]
  exact hH.image_comp (Z := X × Bool) Prod.fst hcont hmeas

/-- **0-1 loss transfer**: if the sign class `signClass C` of a binary concept class is pointwise
separable, then so is the 0-1 loss class `bitClass (lossClass C)` on `X × Bool`. -/
theorem IsPointwiseSeparable.bitClass_lossClass {C : ConceptClass X Bool}
    (hC : IsPointwiseSeparable (signClass C)) :
    IsPointwiseSeparable (bitClass (lossClass C)) := by
  have hbit (a y : Bool) : bitVal ℝ (decide (a ≠ y)) =
      1 / 2 + 1 / 2 * (signVal (!y) * signVal a) := by
    cases a <;> cases y <;> norm_num
  have heq : bitClass (lossClass C) =
      (fun (f : X → ℝ) (p : X × Bool) => 1 / 2 + 1 / 2 * (signVal (!p.2) * f p.1)) ''
        signClass C := by
    ext g
    simp only [mem_bitClass_lossClass, mem_image, mem_signClass]
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨fun x => signVal (h x), ⟨h, hh, rfl⟩, funext fun p => (hbit (h p.1) p.2).symm⟩
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨h, hh, funext fun p => hbit (h p.1) p.2⟩
  rw [heq]
  refine hC.image_comp Prod.fst
    (fun p => continuous_const.add (continuous_const.mul (continuous_const.mul continuous_id)))
    fun f hf => ?_
  have hsign : Measurable (fun p : X × Bool => signVal (!p.2)) :=
    (measurable_of_countable (fun b : Bool => signVal (!b))).comp measurable_snd
  exact measurable_const.add
    (measurable_const.mul (hsign.mul ((hC.measurable hf).comp measurable_fst)))

/-- **`ℓ₂`-bounded linear predictors are pointwise separable** for any measurable feature map into
a separable real inner product space `E`. -/
theorem isPointwiseSeparable_linearPredictors {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {φ : Z → E} (hφ : Measurable φ) (B : ℝ) :
    IsPointwiseSeparable (linearPredictors φ B) := by
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have heq : linearPredictors φ B = (fun w : E => fun z => ⟪w, φ z⟫) '' Metric.closedBall 0 B := by
    ext h
    simp only [mem_linearPredictors, mem_image, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact isPointwiseSeparable_image_of_continuousOn (S := Metric.closedBall (0 : E) B)
    (fun w z => ⟪w, φ z⟫)
    (fun w _ => (continuous_const.inner continuous_id).measurable.comp hφ)
    (fun z => (continuous_id.inner continuous_const).continuousOn)

/-- **`ℓ₁`-bounded linear predictors are pointwise separable** for any measurable feature map
`φ : Z → Fin n → ℝ`. -/
theorem isPointwiseSeparable_l1LinearPredictors {n : ℕ} {φ : Z → Fin n → ℝ} (hφ : Measurable φ)
    (B : ℝ) : IsPointwiseSeparable (l1LinearPredictors φ B) := by
  have heq : l1LinearPredictors φ B =
      (fun w : Fin n → ℝ => fun z => w ⬝ᵥ φ z) '' {w | ∑ j, |w j| ≤ B} := by
    ext h
    simp only [mem_l1LinearPredictors, mem_image, mem_ofPred_eq]
  rw [heq]
  exact isPointwiseSeparable_image_of_continuousOn (S := {w : Fin n → ℝ | ∑ j, |w j| ≤ B})
    (fun w z => w ⬝ᵥ φ z)
    (fun w _ => Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ((measurable_pi_apply j).comp hφ))
    (fun z => (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul continuous_const).continuousOn)

/-- **1D threshold classifiers on uncountable `ℝ` are pointwise separable**: approximating any
threshold `t : ℝ` from the right by rationals `q_n ↓ t` yields pointwise convergence everywhere
on `ℝ`. -/
theorem isPointwiseSeparable_signClass_thresholds :
    IsPointwiseSeparable (signClass (Set.range fun t : ℝ => fun x : ℝ => decide (t < x))) := by
  rw [isPointwiseSeparable_iff]
  have hmeas_thr (t : ℝ) : Measurable (fun x : ℝ => signVal (decide (t < x))) := by
    have heq : (fun x : ℝ => signVal (decide (t < x))) =
        fun x => if t < x then (-1 : ℝ) else 1 := by
      funext x
      by_cases hx : t < x <;> simp [hx]
    rw [heq]
    exact measurable_const.ite measurableSet_Ioi measurable_const
  let F₀ : Set (ℝ → ℝ) := Set.range fun q : ℚ => fun x : ℝ => signVal (decide ((q : ℝ) < x))
  refine ⟨?_, F₀, ?_, countable_range _, ?_⟩
  · intro f hf
    obtain ⟨_, ⟨t, rfl⟩, rfl⟩ := mem_signClass.1 hf
    exact hmeas_thr t
  · rintro _ ⟨q, rfl⟩
    exact mem_signClass.2 ⟨fun x => decide ((q : ℝ) < x), ⟨(q : ℝ), rfl⟩, rfl⟩
  · intro f hf
    obtain ⟨_, ⟨t, rfl⟩, rfl⟩ := mem_signClass.1 hf
    have hq : ∀ n : ℕ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((n : ℝ) + 1) :=
      fun n => exists_rat_btwn (lt_add_of_pos_right t (by positivity))
    choose q hq_gt hq_lt using hq
    refine ⟨fun n x => signVal (decide ((q n : ℝ) < x)), fun n => ⟨q n, rfl⟩, fun x => ?_⟩
    by_cases hx : t < x
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      have hqn : (q n : ℝ) < x := (hq_lt n).trans (by linarith)
      simp [hx, hqn]
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
      have hqn : ¬ ((q n : ℝ) < x) := not_lt.2 ((not_lt.1 hx).trans (hq_gt n).le)
      simp [hx, hqn]

end Transfers

/-! ### Uncountable binary classification and agnostic ERM -/

section Classification

variable {α : Type*} [MeasurableSpace α]

/-- **0-1 loss reduction on arbitrary measurable spaces** [MohriRostamizadehTalwalkar2018,
Lemma 3.4]: for a binary concept class `C` whose sign class is pointwise separable, the population
Rademacher complexity of `bitClass (lossClass C)` under `μ` is half that of `signClass C` under
the unlabeled marginal `μ.map Prod.fst`. -/
theorem measureRademacherComplexity_bitClass_lossClass (μ : Measure (α × Bool))
    [IsFiniteMeasure μ] {C : ConceptClass α Bool}
    (hsep : IsPointwiseSeparable (signClass C)) (m : ℕ) :
    measureRademacherComplexity μ (bitClass (lossClass C)) m =
      measureRademacherComplexity (μ.map Prod.fst) (signClass C) m / 2 := by
  have hpi : Measure.pi (fun _ : Fin m => μ.map Prod.fst) =
      (Measure.pi fun _ : Fin m => μ).map (fun S i => (S i).1) :=
    (Measure.pi_map_pi fun _ => measurable_fst.aemeasurable).symm
  have hmap_meas : Measurable (fun S : Fin m → α × Bool => fun i => (S i).1) :=
    measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
  rw [measureRademacherComplexity_def, measureRademacherComplexity_def, hpi,
    integral_map hmap_meas.aemeasurable
      hsep.measurable_empiricalRademacherComplexity.aestronglyMeasurable,
    ← integral_div]
  congr 1 with S
  exact empiricalRademacherComplexity_bitClass_lossClass C S

/-- Expected 0-1 loss equals the misclassification probability `μ.real {p | h p.1 ≠ p.2}`. -/
private theorem integral_bitVal_decide_ne_eq_measureReal (μ : Measure (α × Bool))
    {h : α → Bool} (hh : Measurable (fun p : α × Bool => bitVal ℝ (decide (h p.1 ≠ p.2)))) :
    ∫ p, bitVal ℝ (decide (h p.1 ≠ p.2)) ∂μ = μ.real {p | h p.1 ≠ p.2} := by
  have hset : MeasurableSet {p : α × Bool | h p.1 ≠ p.2} := by
    have heq : {p : α × Bool | h p.1 ≠ p.2} =
        (fun p : α × Bool => bitVal ℝ (decide (h p.1 ≠ p.2))) ⁻¹' {1} := by
      ext p
      by_cases hp : h p.1 = p.2 <;> simp [hp, bitVal]
    rw [heq]
    exact hh (measurableSet_singleton 1)
  have hind : (fun p : α × Bool => bitVal ℝ (decide (h p.1 ≠ p.2))) =
      {p : α × Bool | h p.1 ≠ p.2}.indicator 1 := by
    funext p
    by_cases hp : h p.1 = p.2 <;> simp [hp, bitVal]
  rw [hind, integral_indicator_one hset]

/-- **Rademacher generalization bound for binary classification** on an arbitrary measurable domain
[MohriRostamizadehTalwalkar2018, Theorem 3.5, (3.17)]: with probability at least `1 - δ` over
`m > 0` independent draws from `μ`, every `h ∈ C` satisfies
`err_μ(h) ≤ err_S(h) + R_m(signClass C) + √(log (1 / δ) / (2 m))`. -/
theorem measureRademacherComplexity_classification_bound (μ : Measure (α × Bool))
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {C : ConceptClass α Bool}
    (hsep : IsPointwiseSeparable (signClass C)) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ h ∈ C, (empiricalMiscount h S : ℝ) / m +
        measureRademacherComplexity (μ.map Prod.fst) (signClass C) m +
          √(Real.log (1 / δ) / (2 * m)) < μ.real {p | h p.1 ≠ p.2}} ≤ δ := by
  have hsep_loss := hsep.bitClass_lossClass
  refine (measureReal_mono ?_).trans
    (measureRademacherComplexity_generalization_bound μ hm hsep_loss
      (fun _ hf => mem_Icc_of_mem_bitClass hf) hδ)
  rintro S ⟨h, hh, hlt⟩
  have hmem : (fun p : α × Bool => bitVal ℝ (decide (h p.1 ≠ p.2))) ∈ bitClass (lossClass C) :=
    mem_bitClass_lossClass.2 ⟨h, hh, rfl⟩
  refine ⟨_, hmem, ?_⟩
  rw [expect_bitVal_decide_ne,
    integral_bitVal_decide_ne_eq_measureReal μ (hsep_loss.measurable hmem),
    measureRademacherComplexity_bitClass_lossClass μ hsep m, sub_zero, one_mul]
  linarith

/-- **Data-dependent Rademacher generalization bound for binary classification** on an arbitrary
measurable domain [MohriRostamizadehTalwalkar2018, Theorem 3.5, (3.18)]: with probability at least
`1 - δ` over `m > 0` draws from `μ`, every `h ∈ C` satisfies
`err_μ(h) ≤ err_S(h) + R̂_{S_X}(signClass C) + 3 √(log (2 / δ) / (2 m))`. -/
theorem empiricalRademacherComplexity_classification_bound_measure (μ : Measure (α × Bool))
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {C : ConceptClass α Bool}
    (hsep : IsPointwiseSeparable (signClass C)) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ h ∈ C, (empiricalMiscount h S : ℝ) / m +
        empiricalRademacherComplexity (signClass C) (fun i => (S i).1) +
          3 * √(Real.log (2 / δ) / (2 * m)) < μ.real {p | h p.1 ≠ p.2}} ≤ δ := by
  have hsep_loss := hsep.bitClass_lossClass
  refine (measureReal_mono ?_).trans
    (empiricalRademacherComplexity_generalization_bound_measure μ hm hsep_loss
      (fun _ hf => mem_Icc_of_mem_bitClass hf) hδ)
  rintro S ⟨h, hh, hlt⟩
  have hmem : (fun p : α × Bool => bitVal ℝ (decide (h p.1 ≠ p.2))) ∈ bitClass (lossClass C) :=
    mem_bitClass_lossClass.2 ⟨h, hh, rfl⟩
  refine ⟨_, hmem, ?_⟩
  rw [expect_bitVal_decide_ne,
    integral_bitVal_decide_ne_eq_measureReal μ (hsep_loss.measurable hmem),
    empiricalRademacherComplexity_bitClass_lossClass, sub_zero, one_mul]
  linarith

/-- **Population growth-function Rademacher bound on arbitrary measurable domains**
[MohriRostamizadehTalwalkar2018, Corollary 3.8]: for a nonempty binary concept class `C` and
sample size `m > 0`, `R_m(signClass C) ≤ √(2 log Π_C(m) / m)`. -/
theorem measureRademacherComplexity_signClass_le_growthFunction (μ : Measure α)
    [IsProbabilityMeasure μ] {C : ConceptClass α Bool} (hC : C.Nonempty) {m : ℕ} (hm : 0 < m) :
    measureRademacherComplexity μ (signClass C) m ≤ √(2 * Real.log (growthFunction C m) / m) :=
  measureRademacherComplexity_le μ (fun _ hf => abs_le_one_of_mem_signClass hf)
    fun S => empiricalRademacherComplexity_signClass_le hC hm S

/-- **Population VC-dimension Rademacher bound on arbitrary measurable domains**
[MohriRostamizadehTalwalkar2018, Corollary 3.18]: if every finite set shattered by `C` has at most
`d` points and `0 < d ≤ m`, then `R_m(signClass C) ≤ √(2 d log (e m / d) / m)`. -/
theorem measureRademacherComplexity_signClass_le_vc (μ : Measure α) [IsProbabilityMeasure μ]
    {C : ConceptClass α Bool} {d : ℕ} (hd : 0 < d)
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} (hdm : d ≤ m) :
    measureRademacherComplexity μ (signClass C) m ≤
      √(2 * (d * Real.log (Real.exp 1 * m / d)) / m) :=
  measureRademacherComplexity_le μ (fun _ hf => abs_le_one_of_mem_signClass hf)
    fun S => empiricalRademacherComplexity_signClass_le_vc hd hC hdm S

/-- **Growth-function classification bound on arbitrary measurable domains**
[MohriRostamizadehTalwalkar2018, Corollary 3.9]: for a nonempty binary class `C` with pointwise
separable `signClass C` and `m > 0`, with probability at least `1 - δ`, every `h ∈ C` satisfies
`err_μ(h) ≤ err_S(h) + √(2 log Π_C(m) / m) + √(log (1 / δ) / (2 m))`. -/
theorem growthFunction_classification_bound_measure (μ : Measure (α × Bool))
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {C : ConceptClass α Bool} (hC : C.Nonempty)
    (hsep : IsPointwiseSeparable (signClass C)) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ h ∈ C, (empiricalMiscount h S : ℝ) / m + √(2 * Real.log (growthFunction C m) / m) +
        √(Real.log (1 / δ) / (2 * m)) < μ.real {p | h p.1 ≠ p.2}} ≤ δ := by
  have : IsProbabilityMeasure (μ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hR := measureRademacherComplexity_signClass_le_growthFunction (μ.map Prod.fst) hC hm
  refine (measureReal_mono ?_).trans
    (measureRademacherComplexity_classification_bound μ hm hsep hδ)
  rintro S ⟨h, hh, hlt⟩
  exact ⟨h, hh, by linarith⟩

/-- **VC-dimension classification bound on arbitrary measurable domains**
[MohriRostamizadehTalwalkar2018, Corollary 3.19]: if every finite set shattered by `C` has at most
`d` points (`0 < d ≤ m`) and `signClass C` is pointwise separable, then with probability at least
`1 - δ`, every `h ∈ C` satisfies
`err_μ(h) ≤ err_S(h) + √(2 d log (e m / d) / m) + √(log (1 / δ) / (2 m))`. -/
theorem vc_classification_bound_measure (μ : Measure (α × Bool)) [IsProbabilityMeasure μ]
    {C : ConceptClass α Bool} {d : ℕ} (hd : 0 < d)
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} (hdm : d ≤ m)
    (hsep : IsPointwiseSeparable (signClass C)) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ h ∈ C, (empiricalMiscount h S : ℝ) / m +
        √(2 * (d * Real.log (Real.exp 1 * m / d)) / m) +
          √(Real.log (1 / δ) / (2 * m)) < μ.real {p | h p.1 ≠ p.2}} ≤ δ := by
  have : IsProbabilityMeasure (μ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hR := measureRademacherComplexity_signClass_le_vc (μ.map Prod.fst) hd hC hdm
  refine (measureReal_mono ?_).trans
    (measureRademacherComplexity_classification_bound μ (hd.trans_le hdm) hsep hδ)
  rintro S ⟨h, hh, hlt⟩
  exact ⟨h, hh, by linarith⟩

/-- **Agnostic ERM excess-risk bound on arbitrary measurable domains**: for a binary concept class
`C` with pointwise separable `signClass C`, sample size `m > 0`, and any empirical risk minimizer
`A` for `C`, with probability at least `1 - δ`,
`err_μ(A S) ≤ err_μ(c) + R_m(signClass C) + √(2 log (2 / δ) / m)` simultaneously for all `c ∈ C`
(with no measurability requirement on `A` and no attainment requirement on `optimalError μ C`). -/
theorem PACLearning.IsERM.measureRademacherComplexity_agnostic_bound (μ : Measure (α × Bool))
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {C : ConceptClass α Bool}
    (hsep : IsPointwiseSeparable (signClass C)) {A : Learner α Bool m} (hA : IsERM A C)
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ c ∈ C, μ.real {p | c p.1 ≠ p.2} +
        measureRademacherComplexity (μ.map Prod.fst) (signClass C) m +
          √(2 * Real.log (2 / δ) / m) < μ.real {p | A S p.1 ≠ p.2}} ≤ δ := by
  have hsep_loss := hsep.bitClass_lossClass
  let AL : (Fin m → α × Bool) → α × Bool → ℝ :=
    fun S p => bitVal ℝ (decide (A S p.1 ≠ p.2))
  have hAL_mem : ∀ S, AL S ∈ bitClass (lossClass C) :=
    fun S => mem_bitClass_lossClass.2 ⟨A S, (hA S).1, rfl⟩
  have hAL_min : ∀ S, ∀ f ∈ bitClass (lossClass C), 𝔼 i, AL S (S i) ≤ 𝔼 i, f (S i) := by
    intro S f hf
    obtain ⟨c, hc, rfl⟩ := mem_bitClass_lossClass.1 hf
    change 𝔼 i, bitVal ℝ (decide (A S (S i).1 ≠ (S i).2)) ≤
      𝔼 i, bitVal ℝ (decide (c (S i).1 ≠ (S i).2))
    rw [expect_bitVal_decide_ne, expect_bitVal_decide_ne]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 ((hA S).2 c hc)) (Nat.cast_nonneg _)
  refine (measureReal_mono ?_).trans
    (measureRademacherComplexity_erm_bound μ hm hsep_loss
      (fun _ hf => mem_Icc_of_mem_bitClass hf) hAL_mem hAL_min hδ)
  rintro S ⟨c, hc, hlt⟩
  have hmem_c : (fun p : α × Bool => bitVal ℝ (decide (c p.1 ≠ p.2))) ∈ bitClass (lossClass C) :=
    mem_bitClass_lossClass.2 ⟨c, hc, rfl⟩
  refine ⟨_, hmem_c, ?_⟩
  rw [integral_bitVal_decide_ne_eq_measureReal μ (hsep_loss.measurable hmem_c),
    integral_bitVal_decide_ne_eq_measureReal μ (hsep_loss.measurable (hAL_mem S)),
    measureRademacherComplexity_bitClass_lossClass μ hsep m, sub_zero, one_mul]
  linarith

/-- **Agnostic VC bound for ERM on arbitrary measurable domains**: if every finite set shattered
by `C` has at most `d` points (`0 < d ≤ m`) and `signClass C` is pointwise separable, then with
probability at least `1 - δ`, an ERM learner `A` satisfies
`err_μ(A S) ≤ err_μ(c) + √(2 d log (e m / d) / m) + √(2 log (2 / δ) / m)` for all `c ∈ C`. -/
theorem PACLearning.IsERM.vc_agnostic_bound_measure (μ : Measure (α × Bool))
    [IsProbabilityMeasure μ] {C : ConceptClass α Bool} {d : ℕ} (hd : 0 < d)
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} (hdm : d ≤ m)
    (hsep : IsPointwiseSeparable (signClass C)) {A : Learner α Bool m} (hA : IsERM A C)
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ c ∈ C, μ.real {p | c p.1 ≠ p.2} +
        √(2 * (d * Real.log (Real.exp 1 * m / d)) / m) + √(2 * Real.log (2 / δ) / m) <
          μ.real {p | A S p.1 ≠ p.2}} ≤ δ := by
  have : IsProbabilityMeasure (μ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hR := measureRademacherComplexity_signClass_le_vc (μ.map Prod.fst) hd hC hdm
  refine (measureReal_mono ?_).trans
    (hA.measureRademacherComplexity_agnostic_bound μ (hd.trans_le hdm) hsep hδ)
  rintro S ⟨c, hc, hlt⟩
  exact ⟨c, hc, by linarith⟩

end Classification

/-! ### Uncountable margin and uniform-in-margin bounds -/

section Margin

variable {α : Type*} [MeasurableSpace α]

/-- **Contraction of `marginLossClass` on arbitrary probability spaces**
[MohriRostamizadehTalwalkar2018, proof of Theorem 5.8]: for `ρ > 0` and a uniformly bounded
pointwise separable class `H : Set (α → ℝ)`, the population Rademacher complexity of
`marginLossClass ρ H` under `μ` is at most `(1 / ρ)` times that of `H` under `μ.map Prod.fst`. -/
theorem measureRademacherComplexity_marginLossClass_le (μ : Measure (α × Bool))
    [IsFiniteMeasure μ] {ρ : ℝ} (hρ : 0 < ρ) {H : Set (α → ℝ)}
    (hsep : IsPointwiseSeparable H) {B : ℝ} (hH : ∀ h ∈ H, ∀ x, |h x| ≤ B) (m : ℕ) :
    measureRademacherComplexity μ (marginLossClass ρ H) m ≤
      (1 / ρ) * measureRademacherComplexity (μ.map Prod.fst) H m := by
  have hlip (p : α × Bool) :
      LipschitzWith (1 / ρ).toNNReal (fun u : ℝ => marginLoss ρ (signVal p.2 * u)) := by
    have hsign : LipschitzWith 1 (fun u : ℝ => signVal p.2 * u) :=
      LipschitzWith.of_dist_le_mul fun u v => by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_signVal, NNReal.coe_one]
    have hcomp := (lipschitzWith_marginLoss hρ).comp hsign
    simpa only [mul_one, Function.comp_def] using hcomp
  have heq : marginLossClass ρ H =
      (fun (h : α → ℝ) (p : α × Bool) => marginLoss ρ (signVal p.2 * h p.1)) '' H := by
    ext f
    simp only [mem_marginLossClass, mem_image]
  rw [heq]
  have h := measureRademacherComplexity_image_comp_le_of_map μ hsep hH measurable_fst hlip m
  rwa [Real.coe_toNNReal _ (one_div_nonneg.2 hρ.le)] at h

/-- For `ρ > 0` and measurable `h : α → ℝ`, the misclassification probability
`μ.real {p | signVal p.2 * h p.1 ≤ 0}` is bounded above by the expected `ρ`-margin loss. -/
private theorem measureReal_marginError_le_integral_marginLoss (μ : Measure (α × Bool))
    [IsProbabilityMeasure μ] {ρ : ℝ} (hρ : 0 < ρ) {h : α → ℝ} (hh : Measurable h) :
    μ.real {p | signVal p.2 * h p.1 ≤ 0} ≤ ∫ p, marginLoss ρ (signVal p.2 * h p.1) ∂μ := by
  have hprod : Measurable (fun p : α × Bool => signVal p.2 * h p.1) :=
    ((measurable_of_countable (fun b : Bool => signVal b)).comp measurable_snd).mul
      (hh.comp measurable_fst)
  have hset : MeasurableSet {p : α × Bool | signVal p.2 * h p.1 ≤ 0} :=
    hprod measurableSet_Iic
  have hint_ml : Integrable (fun p : α × Bool => marginLoss ρ (signVal p.2 * h p.1)) μ := by
    have hml_meas : Measurable (marginLoss ρ) := (lipschitzWith_marginLoss hρ).continuous.measurable
    exact Integrable.of_bound (hml_meas.comp hprod).aestronglyMeasurable 1
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (marginLoss_nonneg _ _)]
        exact marginLoss_le_one _ _)
  rw [← integral_indicator_one hset]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hset) hint_ml fun p => ?_
  by_cases hp : signVal p.2 * h p.1 ≤ 0
  · have hp' : p ∈ {q : α × Bool | signVal q.2 * h q.1 ≤ 0} := hp
    rw [Set.indicator_of_mem hp', Pi.one_apply, marginLoss_of_nonpos hρ hp]
  · have hp' : p ∉ {q : α × Bool | signVal q.2 * h q.1 ≤ 0} := hp
    rw [Set.indicator_of_notMem hp']
    exact marginLoss_nonneg _ _

/-- **Fixed-margin generalization bound on arbitrary measurable domains**
[MohriRostamizadehTalwalkar2018, Theorem 5.8, (5.39)]: for a uniformly bounded pointwise separable
class `H : Set (α → ℝ)`, margin `ρ > 0`, `m > 0`, and `δ > 0`, with probability at least `1 - δ`
every `h ∈ H` satisfies
`Pr_μ[signVal y * h x ≤ 0] ≤ R̂_{S, ρ}(h) + (2 / ρ) R_m(H) + √(log (1 / δ) / (2 m))`. -/
theorem measureRademacherComplexity_margin_bound (μ : Measure (α × Bool))
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {H : Set (α → ℝ)}
    (hsep : IsPointwiseSeparable H) {B : ℝ} (hH : ∀ h ∈ H, ∀ x, |h x| ≤ B)
    {ρ : ℝ} (hρ : 0 < ρ) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ h ∈ H, empiricalMarginLoss ρ h S +
        2 / ρ * measureRademacherComplexity (μ.map Prod.fst) H m +
          √(Real.log (1 / δ) / (2 * m)) < μ.real {p | signVal p.2 * h p.1 ≤ 0}} ≤ δ := by
  have hcon := measureRademacherComplexity_marginLossClass_le μ hρ hsep hH m
  have hmul : 2 * measureRademacherComplexity μ (marginLossClass ρ H) m ≤
      2 / ρ * measureRademacherComplexity (μ.map Prod.fst) H m := by
    rw [div_eq_mul_one_div, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcon zero_le_two
  refine (measureReal_mono ?_).trans
    (measureRademacherComplexity_generalization_bound μ hm (hsep.marginLossClass ρ)
      (fun _ hf => mem_Icc_of_mem_marginLossClass hf) hδ)
  rintro S ⟨h, hh, hlt⟩
  refine ⟨fun p => marginLoss ρ (signVal p.2 * h p.1), mem_marginLossClass.2 ⟨h, hh, rfl⟩, ?_⟩
  have herr := measureReal_marginError_le_integral_marginLoss μ hρ (hsep.measurable hh)
  rw [← empiricalMarginLoss_def, sub_zero, one_mul]
  linarith

/-- **Data-dependent fixed-margin generalization bound on arbitrary measurable domains**
[MohriRostamizadehTalwalkar2018, Theorem 5.8, (5.40)]: with probability at least `1 - δ` every
`h ∈ H` satisfies
`Pr_μ[signVal y * h x ≤ 0] ≤ R̂_{S, ρ}(h) + (2 / ρ) R̂_{S_X}(H) + 3 √(log (2 / δ) / (2 m))`. -/
theorem empiricalRademacherComplexity_margin_bound_measure (μ : Measure (α × Bool))
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {H : Set (α → ℝ)}
    (hsep : IsPointwiseSeparable H) {B : ℝ} (hH : ∀ h ∈ H, ∀ x, |h x| ≤ B)
    {ρ : ℝ} (hρ : 0 < ρ) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ h ∈ H, empiricalMarginLoss ρ h S +
        2 / ρ * empiricalRademacherComplexity H (fun i => (S i).1) +
          3 * √(Real.log (2 / δ) / (2 * m)) < μ.real {p | signVal p.2 * h p.1 ≤ 0}} ≤ δ := by
  refine (measureReal_mono ?_).trans
    (empiricalRademacherComplexity_generalization_bound_measure μ hm (hsep.marginLossClass ρ)
      (fun _ hf => mem_Icc_of_mem_marginLossClass hf) hδ)
  rintro S ⟨h, hh, hlt⟩
  have hcon := empiricalRademacherComplexity_marginLossClass_le hρ hH S
  have hmul : 2 * empiricalRademacherComplexity (marginLossClass ρ H) S ≤
      2 / ρ * empiricalRademacherComplexity H (fun i => (S i).1) := by
    rw [div_eq_mul_one_div, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcon zero_le_two
  refine ⟨fun p => marginLoss ρ (signVal p.2 * h p.1), mem_marginLossClass.2 ⟨h, hh, rfl⟩, ?_⟩
  have herr := measureReal_marginError_le_integral_marginLoss μ hρ (hsep.measurable hh)
  rw [← empiricalMarginLoss_def, sub_zero, one_mul]
  linarith

/-! #### Telescoping countable union bound and stratification -/

/-- Telescoping union bound on any probability space: if `ν.real (E n) ≤ δ / ((n + 1) (n + 2))`
for all `n : ℕ`, then `ν.real (⋃ n, E n) ≤ δ`. -/
private theorem measureReal_iUnion_le_of_telescoping {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (E : ℕ → Set Ω) {δ : ℝ} (hδ : 0 < δ)
    (hE : ∀ n : ℕ, ν.real (E n) ≤ δ / ((n + 1 : ℕ) * (n + 2 : ℕ))) :
    ν.real (⋃ n, E n) ≤ δ := by
  have hpart : ∀ N : ℕ, ∑ n ∈ range N, (1 : ℝ) / ((n + 1 : ℕ) * (n + 2 : ℕ)) =
      1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  have hsum_one : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) * (n + 2 : ℕ))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun _ => by positivity]
    simp_rw [hpart]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hhas : HasSum (fun n : ℕ => δ / ((n + 1 : ℕ) * (n + 2 : ℕ))) δ := by
    simpa only [div_eq_mul_inv, one_mul, mul_one] using hsum_one.mul_left δ
  have hle : ν (⋃ n, E n) ≤ ENNReal.ofReal δ := by
    rw [← hhas.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hhas.summable]
    exact (measure_iUnion_le E).trans (tsum_le_tsum fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top ν (E n)) (by positivity)).2 (hE n))
  exact ENNReal.toReal_le_of_le_ofReal hδ.le hle

omit [MeasurableSpace α] in
/-- Translating `2 ^ (n + 1) ≤ x` into `(n : ℝ) + 1 ≤ log₂ x`. -/
private theorem succ_le_logb_two_of_pow_le {x : ℝ} {n : ℕ} (hpow : (2 : ℝ) ^ (n + 1) ≤ x) :
    (n : ℝ) + 1 ≤ Real.logb 2 x := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    Nat.cast_add, Nat.cast_one] at h

omit [MeasurableSpace α] in
/-- Splitting `√(log (c * (n + 1) * (n + 2) / δ) / (2 m))` against any real bound `L ≥ n + 1`. -/
private theorem sqrt_log_telescoping_le {c L δ : ℝ} {m n : ℕ} (hc : 0 < c) (hm : 0 < m)
    (hδ : 0 < δ) (hL : (n : ℝ) + 1 ≤ L) :
    √(Real.log (c / (δ / ((n + 1 : ℕ) * (n + 2 : ℕ)))) / (2 * m)) ≤
      √(Real.log L / m) + √(Real.log (2 * c / δ) / (2 * m)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hprod : ((n + 1 : ℕ) * (n + 2 : ℕ) : ℝ) ≤ 2 * L ^ 2 := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    nlinarith
  have hlog : Real.log (c * ((n + 1 : ℕ) * (n + 2 : ℕ) : ℝ) / δ) ≤
      2 * Real.log L + Real.log (2 * c / δ) := by
    have hmul : c * ((n + 1 : ℕ) * (n + 2 : ℕ) : ℝ) / δ ≤ L ^ 2 * (2 * c / δ) := by
      have : c * ((n + 1 : ℕ) * (n + 2 : ℕ) : ℝ) / δ ≤ c * (2 * L ^ 2) / δ := by gcongr
      exact this.trans_eq (by ring)
    calc Real.log (c * ((n + 1 : ℕ) * (n + 2 : ℕ) : ℝ) / δ)
        ≤ Real.log (L ^ 2 * (2 * c / δ)) := Real.log_le_log (by positivity) hmul
      _ = Real.log (L ^ 2) + Real.log (2 * c / δ) := Real.log_mul (by positivity) (by positivity)
      _ = 2 * Real.log L + Real.log (2 * c / δ) := by
          rw [Real.log_pow]
          norm_num
  have hsqrt_add (u v : ℝ) : √(u + v) ≤ √u + √v := by
    rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 v with hv | hv
    · rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v]
    · rw [Real.sqrt_eq_zero_of_nonpos hv.le, add_zero]
      exact Real.sqrt_le_sqrt (by linarith)
    · rw [Real.sqrt_eq_zero_of_nonpos hu.le, zero_add]
      exact Real.sqrt_le_sqrt (by linarith)
    · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
      positivity
  rw [div_div_eq_mul_div]
  calc √(Real.log (c * ((n + 1 : ℕ) * (n + 2 : ℕ) : ℝ) / δ) / (2 * m))
      ≤ √((2 * Real.log L + Real.log (2 * c / δ)) / (2 * m)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog (by positivity))
    _ = √(Real.log L / m + Real.log (2 * c / δ) / (2 * m)) := by
        congr 1
        field_simp
    _ ≤ √(Real.log L / m) + √(Real.log (2 * c / δ) / (2 * m)) := hsqrt_add _ _

/-- Dyadic-margin stratification wrapper on `Measure.pi`. -/
private theorem uniform_margin_bound_of_fixed_measure (μ : Measure (α × Bool))
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {H : Set (α → ℝ)}
    (R : (Fin m → α × Bool) → ℝ) (hR : ∀ S, 0 ≤ R S) {r δ k c : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hk : 0 ≤ k) (hc : 0 < c)
    (hfix : ∀ ρ' δ', 0 < ρ' → 0 < δ' →
      (Measure.pi fun _ : Fin m => μ).real
        {S | ∃ h ∈ H, empiricalMarginLoss ρ' h S + 2 / ρ' * R S +
          k * √(Real.log (c / δ') / (2 * m)) < μ.real {p | signVal p.2 * h p.1 ≤ 0}} ≤ δ') :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ h ∈ H, ∃ ρ ∈ Set.Ioc 0 r, empiricalMarginLoss ρ h S + 4 / ρ * R S +
        k * √(Real.log (Real.logb 2 (2 * r / ρ)) / m) +
        k * √(Real.log (2 * c / δ) / (2 * m)) < μ.real {p | signVal p.2 * h p.1 ≤ 0}} ≤ δ := by
  let ρn : ℕ → ℝ := fun n => r / 2 ^ (n + 1)
  let δn : ℕ → ℝ := fun n => δ / ((n + 1 : ℕ) * (n + 2 : ℕ))
  let E : ℕ → Set (Fin m → α × Bool) := fun n =>
    {S | ∃ h ∈ H, empiricalMarginLoss (ρn n) h S + 2 / ρn n * R S +
      k * √(Real.log (c / δn n) / (2 * m)) < μ.real {p | signVal p.2 * h p.1 ≤ 0}}
  refine (measureReal_mono ?_).trans (measureReal_iUnion_le_of_telescoping _ E hδ
    fun n => hfix (ρn n) (δn n) (by positivity) (by positivity))
  rintro S ⟨h, hh, ρ, hρ, hlt⟩
  obtain ⟨n, hρ_gt, hρ_le⟩ := exists_dyadic_bracket hρ.1 hρ.2
  refine mem_iUnion.2 ⟨n, h, hh, ?_⟩
  have hloss := empiricalMarginLoss_mono_of_pos (by positivity : 0 < ρn n) hρ_gt.le h S
  have hrad : 2 / ρn n * R S ≤ 4 / ρ * R S := by
    refine mul_le_mul_of_nonneg_right ?_ (hR S)
    have h2 : ρ ≤ 2 * ρn n := hρ_le.trans_eq <| by
      dsimp only [ρn]
      rw [pow_succ']
      ring
    exact (div_le_div_iff₀ (by positivity) hρ.1).2 (by linarith)
  have hlb : (n : ℝ) + 1 ≤ Real.logb 2 (2 * r / ρ) :=
    succ_le_logb_two_of_pow_le (by
      rw [le_div_iff₀ hρ.1, pow_succ']
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).1 hρ_le])
  have hsqrt := mul_le_mul_of_nonneg_left (sqrt_log_telescoping_le hc hm hδ hlb) hk
  dsimp only [ρn, δn] at hloss hrad ⊢
  linarith

/-- **Uniform-in-margin generalization bound on arbitrary measurable domains**
[MohriRostamizadehTalwalkar2018, Theorem 5.9; KoltchinskiiPanchenko2002]: for a uniformly bounded
pointwise separable class `H : Set (α → ℝ)`, scale `r > 0`, `m > 0`, and `δ > 0`, with probability
at least `1 - δ`, every `h ∈ H` and every `ρ ∈ (0, r]` simultaneously satisfy
`Pr_μ[signVal y * h x ≤ 0] ≤ R̂_{S, ρ}(h) + (4 / ρ) R_m(H) + √(log (log₂ (2 r / ρ)) / m) +`
`√(log (2 / δ) / (2 m))`. -/
theorem uniform_measureRademacherComplexity_margin_bound (μ : Measure (α × Bool))
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {H : Set (α → ℝ)}
    (hsep : IsPointwiseSeparable H) {B : ℝ} (hH : ∀ h ∈ H, ∀ x, |h x| ≤ B)
    {r : ℝ} (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ h ∈ H, ∃ ρ ∈ Set.Ioc 0 r, empiricalMarginLoss ρ h S +
        4 / ρ * measureRademacherComplexity (μ.map Prod.fst) H m +
          √(Real.log (Real.logb 2 (2 * r / ρ)) / m) +
          √(Real.log (2 / δ) / (2 * m)) < μ.real {p | signVal p.2 * h p.1 ≤ 0}} ≤ δ := by
  simpa using uniform_margin_bound_of_fixed_measure μ hm
    (fun _ => measureRademacherComplexity (μ.map Prod.fst) H m)
    (fun _ => measureRademacherComplexity_nonneg _ hH m) hr hδ zero_le_one zero_lt_one
    fun ρ' δ' hρ' hδ' => by
      simpa using measureRademacherComplexity_margin_bound μ hm hsep hH hρ' hδ'

/-- **Data-dependent uniform-in-margin generalization bound on arbitrary measurable domains**
[MohriRostamizadehTalwalkar2018, Theorem 5.9; KoltchinskiiPanchenko2002]: with probability at least
`1 - δ`, every `h ∈ H` and every `ρ ∈ (0, r]` simultaneously satisfy
`Pr_μ[signVal y * h x ≤ 0] ≤ R̂_{S, ρ}(h) + (4 / ρ) R̂_{S_X}(H) +`
`3 √(log (log₂ (2 r / ρ)) / m) + 3 √(log (4 / δ) / (2 m))`. -/
theorem uniform_empiricalRademacherComplexity_margin_bound_measure (μ : Measure (α × Bool))
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {H : Set (α → ℝ)}
    (hsep : IsPointwiseSeparable H) {B : ℝ} (hH : ∀ h ∈ H, ∀ x, |h x| ≤ B)
    {r : ℝ} (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ h ∈ H, ∃ ρ ∈ Set.Ioc 0 r, empiricalMarginLoss ρ h S +
        4 / ρ * empiricalRademacherComplexity H (fun i => (S i).1) +
          3 * √(Real.log (Real.logb 2 (2 * r / ρ)) / m) +
          3 * √(Real.log (4 / δ) / (2 * m)) < μ.real {p | signVal p.2 * h p.1 ≤ 0}} ≤ δ := by
  rcases H.eq_empty_or_nonempty with rfl | hne
  · simp [hδ.le]
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using uniform_margin_bound_of_fixed_measure μ hm
    (fun S => empiricalRademacherComplexity H (fun i => (S i).1))
    (fun S => empiricalRademacherComplexity_nonneg hne hH (fun i => (S i).1))
    hr hδ (by norm_num) two_pos fun ρ' δ' hρ' hδ' =>
      empiricalRademacherComplexity_margin_bound_measure μ hm hsep hH hρ' hδ'

end Margin

/-! ### Uncountable linear predictor bounds (`ℓ₂` and `ℓ₁`) -/

section Linear

variable {Z : Type*} [MeasurableSpace Z]

/-- **Population Rademacher bound for `ℓ₂`-bounded linear predictors on arbitrary measurable
domains** [ShalevShwartzBenDavid2014, Lemma 26.10, p. 382; MohriRostamizadehTalwalkar2018,
Theorem 5.10]: for `B ≥ 0`, `m > 0`, and features `φ : Z → E` with `‖φ z‖ ≤ R`,
`measureRademacherComplexity μ (linearPredictors φ B) m ≤ B R / √m`. -/
theorem measureRademacherComplexity_linearPredictors_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure Z) [IsProbabilityMeasure μ] (φ : Z → E) {B R : ℝ}
    (hB : 0 ≤ B) (hφ : ∀ z, ‖φ z‖ ≤ R) {m : ℕ} (hm : 0 < m) :
    measureRademacherComplexity μ (linearPredictors φ B) m ≤ B * R / √m :=
  measureRademacherComplexity_le μ (fun _ hh z => abs_le_of_mem_linearPredictors hφ hh z)
    fun S => empiricalRademacherComplexity_linearPredictors_le φ hB hm S fun i => hφ (S i)

/-- **Generalization bound for `ℓ₂`-bounded linear predictors with `L`-Lipschitz losses**
[ShalevShwartzBenDavid2014, Theorem 26.12, p. 384]: on an arbitrary measurable domain `Z`, for a
feature map `φ : Z → E` into a separable inner product space with `‖φ z‖ ≤ R`, weight radius `B`,
and example-dependent `L`-Lipschitz losses `ℓ z` taking values in `[a, b]` on `[-B R, B R]` with
`z ↦ ℓ z ⟪w, φ z⟫` measurable for `‖w‖ ≤ B`, with probability at least `1 - δ` every `w` with
`‖w‖ ≤ B` satisfies `∫ z, ℓ z ⟪w, φ z⟫ ∂μ ≤ 𝔼 i, ℓ (S i) ⟪w, φ (S i)⟫ + 2 L B R / √m +`
`(b - a) √(log (1 / δ) / (2 m))`. -/
theorem linearPredictors_lipschitz_bound_measure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    (μ : Measure Z) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {φ : Z → E} {B R : ℝ} (hφ : ∀ z, ‖φ z‖ ≤ R)
    {ℓ : Z → ℝ → ℝ} {L : ℝ≥0} (hℓ_lip : ∀ z, LipschitzWith L (ℓ z)) {a b : ℝ}
    (hℓ_bdd : ∀ z t, |t| ≤ B * R → ℓ z t ∈ Set.Icc a b)
    (hℓ_meas : ∀ w : E, ‖w‖ ≤ B → Measurable (fun z => ℓ z ⟪w, φ z⟫)) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ w : E, ‖w‖ ≤ B ∧ 𝔼 i, ℓ (S i) ⟪w, φ (S i)⟫ + 2 * (L : ℝ) * B * R / √m +
        (b - a) * √(Real.log (1 / δ) / (2 * m)) < ∫ z, ℓ z ⟪w, φ z⟫ ∂μ} ≤ δ := by
  by_cases hB : 0 ≤ B
  swap
  · refine (measureReal_mono (s₂ := ∅) ?_).trans (by simp [hδ.le])
    rintro S ⟨w, hw, -⟩
    exact hB ((norm_nonneg w).trans hw)
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  let H := linearPredictors φ B
  let F := (fun (h : Z → ℝ) z => ℓ z (h z)) '' H
  have hF_eq : F = (fun w : E => fun z => ℓ z ⟪w, φ z⟫) '' Metric.closedBall 0 B := by
    ext f
    simp only [F, H, mem_image, mem_linearPredictors, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨fun z => ⟪w, φ z⟫, ⟨w, hw, rfl⟩, rfl⟩
  have hsep_F : IsPointwiseSeparable F := by
    rw [hF_eq]
    exact isPointwiseSeparable_image_of_continuousOn (S := Metric.closedBall (0 : E) B)
      (fun w z => ℓ z ⟪w, φ z⟫) (fun w hw => hℓ_meas w (by simpa using hw))
      (fun z => ((hℓ_lip z).continuous.comp (continuous_id.inner continuous_const)).continuousOn)
  have hF_Icc : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc a b := by
    rintro _ ⟨h, hh, rfl⟩ z
    exact hℓ_bdd z (h z) (abs_le_of_mem_linearPredictors hφ hh z)
  have hcon : measureRademacherComplexity μ F m ≤ (L : ℝ) * (B * R / √m) :=
    measureRademacherComplexity_le μ
      (fun f hf z => abs_le_max_abs_abs (hF_Icc f hf z).1 (hF_Icc f hf z).2)
      fun S => (empiricalRademacherComplexity_image_comp_le_of_map
        (fun _ hh z => abs_le_of_mem_linearPredictors hφ hh z) id hℓ_lip S).trans
        (mul_le_mul_of_nonneg_left
          (empiricalRademacherComplexity_linearPredictors_le φ hB hm S fun i => hφ (S i))
          L.coe_nonneg)
  refine (measureReal_mono ?_).trans
    (measureRademacherComplexity_generalization_bound μ hm hsep_F hF_Icc hδ)
  rintro S ⟨w, hw, hlt⟩
  refine ⟨fun z => ℓ z ⟪w, φ z⟫, ⟨fun z => ⟪w, φ z⟫, mem_linearPredictors.2 ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
  have hmul : 2 * measureRademacherComplexity μ F m ≤ 2 * (L : ℝ) * B * R / √m := by
    calc 2 * measureRademacherComplexity μ F m
        ≤ 2 * ((L : ℝ) * (B * R / √m)) := mul_le_mul_of_nonneg_left hcon zero_le_two
      _ = 2 * (L : ℝ) * B * R / √m := by ring
  linarith

/-- **Fixed-norm margin bound for linear classifiers on arbitrary measurable domains**
[MohriRostamizadehTalwalkar2018, Corollary 5.11, (5.44); ShalevShwartzBenDavid2014,
Theorem 26.13, p. 384]: with probability at least `1 - δ`, every `w` with `‖w‖ ≤ B` satisfies
`Pr_μ[signVal y * ⟪w, φ x⟫ ≤ 0] ≤ R̂_{S, ρ}(w) + 2 B R / (ρ √m) + √(log (1 / δ) / (2 m))`. -/
theorem linearPredictors_margin_bound_measure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure (Z × Bool)) [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 0 < m) {φ : Z → E} (hφ_meas : Measurable φ) {B R : ℝ} (hφ : ∀ z, ‖φ z‖ ≤ R)
    {ρ : ℝ} (hρ : 0 < ρ) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ w : E, ‖w‖ ≤ B ∧ empiricalMarginLoss ρ (fun z => ⟪w, φ z⟫) S +
        2 * B * R / (ρ * √m) + √(Real.log (1 / δ) / (2 * m)) <
          μ.real {p | signVal p.2 * ⟪w, φ p.1⟫ ≤ 0}} ≤ δ := by
  by_cases hB : 0 ≤ B
  swap
  · refine (measureReal_mono (s₂ := ∅) ?_).trans (by simp [hδ.le])
    rintro S ⟨w, hw, -⟩
    exact hB ((norm_nonneg w).trans hw)
  have : IsProbabilityMeasure (μ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hR := measureRademacherComplexity_linearPredictors_le (μ.map Prod.fst) φ hB hφ hm
  refine (measureReal_mono ?_).trans
    (measureRademacherComplexity_margin_bound μ hm (isPointwiseSeparable_linearPredictors hφ_meas B)
      (fun _ hh z => abs_le_of_mem_linearPredictors hφ hh z) hρ hδ)
  rintro S ⟨w, hw, hlt⟩
  refine ⟨fun z => ⟪w, φ z⟫, mem_linearPredictors.2 ⟨w, hw, rfl⟩, ?_⟩
  have hmul : 2 / ρ * measureRademacherComplexity (μ.map Prod.fst) (linearPredictors φ B) m ≤
      2 * B * R / (ρ * √m) := by
    calc 2 / ρ * measureRademacherComplexity (μ.map Prod.fst) (linearPredictors φ B) m
        ≤ 2 / ρ * (B * R / √m) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = 2 * B * R / (ρ * √m) := by ring
  linarith

/-- **Norm-stratified linear margin bound on arbitrary measurable domains**
[ShalevShwartzBenDavid2014, Theorem 26.14, p. 385]: stratifying weight norms over the dyadic grid
`Bₙ = 2 ^ n` with failure budgets `δₙ = δ / ((n + 1) (n + 2))` yields, with probability at least
`1 - δ` simultaneously for **all** `w : E` (with no a-priori norm bound),
`Pr_μ[signVal y * ⟪w, φ x⟫ ≤ 0] ≤ R̂_{S, 1}(w) + 4 max 1 ‖w‖ R / √m +`
`√(log (log₂ (4 max 1 ‖w‖)) / m) + √(log (2 / δ) / (2 m))`. For any hard-SVM separator with
unit empirical margin (`R̂_{S, 1}(w) = 0`), the first term vanishes. -/
theorem linearPredictors_norm_stratified_margin_bound_measure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure (Z × Bool)) [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 0 < m) {φ : Z → E} (hφ_meas : Measurable φ) {R : ℝ} (hφ : ∀ z, ‖φ z‖ ≤ R)
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ w : E, empiricalMarginLoss 1 (fun z => ⟪w, φ z⟫) S +
        4 * max 1 ‖w‖ * R / √m + √(Real.log (Real.logb 2 (4 * max 1 ‖w‖)) / m) +
          √(Real.log (2 / δ) / (2 * m)) < μ.real {p | signVal p.2 * ⟪w, φ p.1⟫ ≤ 0}} ≤ δ := by
  obtain ⟨⟨z₀, _⟩⟩ := nonempty_of_isProbabilityMeasure μ
  have hR : 0 ≤ R := (norm_nonneg (φ z₀)).trans (hφ z₀)
  let Bn : ℕ → ℝ := fun n => (2 : ℝ) ^ n
  let δn : ℕ → ℝ := fun n => δ / ((n + 1 : ℕ) * (n + 2 : ℕ))
  let E_n : ℕ → Set (Fin m → Z × Bool) := fun n =>
    {S | ∃ w : E, ‖w‖ ≤ Bn n ∧ empiricalMarginLoss 1 (fun z => ⟪w, φ z⟫) S +
      2 * Bn n * R / (1 * √m) + √(Real.log (1 / δn n) / (2 * m)) <
        μ.real {p | signVal p.2 * ⟪w, φ p.1⟫ ≤ 0}}
  refine (measureReal_mono ?_).trans (measureReal_iUnion_le_of_telescoping _ E_n hδ fun n =>
    linearPredictors_margin_bound_measure μ hm hφ_meas hφ zero_lt_one (by positivity))
  rintro S ⟨w, hlt⟩
  let M := max 1 ‖w‖
  have hM1 : 1 ≤ M := le_max_left 1 ‖w‖
  have hex : ∃ n : ℕ, M ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M one_lt_two
    exact ⟨n, hn.le⟩
  classical
  let n := Nat.find hex
  have hn_ge : M ≤ (2 : ℝ) ^ n := Nat.find_spec hex
  have hn_le : (2 : ℝ) ^ n ≤ 2 * M := by
    cases h : n with
    | zero => linarith
    | succ k =>
      have hk : (2 : ℝ) ^ k < M := lt_of_not_ge (Nat.find_min hex (by omega))
      rw [pow_succ']
      linarith
  have hlb : (n : ℝ) + 1 ≤ Real.logb 2 (4 * M) :=
    succ_le_logb_two_of_pow_le (by
      rw [pow_succ']
      linarith)
  refine mem_iUnion.2 ⟨n, w, (le_max_right 1 ‖w‖).trans hn_ge, ?_⟩
  have hterm1 : 2 * Bn n * R / (1 * √m) ≤ 4 * M * R / √m := by
    rw [one_mul]
    have hnum : 2 * Bn n * R ≤ 4 * M * R := by
      dsimp only [Bn]
      nlinarith
    exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
  have hsqrt := sqrt_log_telescoping_le zero_lt_one hm hδ hlb
  rw [mul_one] at hsqrt
  dsimp only [δn] at hsqrt ⊢
  linarith

omit [MeasurableSpace Z] in
/-- Uniform pointwise bound on `ℓ₁`-bounded linear predictors from `ℓ∞`-bounded features. -/
private theorem abs_le_of_mem_l1LinearPredictors {n : ℕ} (hn : 0 < n) {φ : Z → Fin n → ℝ}
    {B R : ℝ} (hφ : ∀ z j, |φ z j| ≤ R) {h : Z → ℝ} (hh : h ∈ l1LinearPredictors φ B) (z : Z) :
    |h z| ≤ B * R := by
  obtain ⟨w, hw, rfl⟩ := mem_l1LinearPredictors.1 hh
  calc |w ⬝ᵥ φ z| ≤ ∑ j, |w j * φ z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |w j| * R := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hφ z j) (abs_nonneg _)
    _ = (∑ j, |w j|) * R := (Finset.sum_mul _ _ _).symm
    _ ≤ B * R := mul_le_mul_of_nonneg_right hw ((abs_nonneg _).trans (hφ z ⟨0, hn⟩))

/-- **Population Rademacher bound for `ℓ₁`-bounded linear predictors on arbitrary measurable
domains** [ShalevShwartzBenDavid2014, Lemma 26.11, p. 383]: for `0 < n`, `0 < m`, `B ≥ 0`, and
features `φ : Z → Fin n → ℝ` with coordinate bound `|φ z j| ≤ R`,
`measureRademacherComplexity μ (l1LinearPredictors φ B) m ≤ B R √(2 log (2 n) / m)`. -/
theorem measureRademacherComplexity_l1LinearPredictors_le {n : ℕ} (hn : 0 < n) (μ : Measure Z)
    [IsProbabilityMeasure μ] (φ : Z → Fin n → ℝ) {B R : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ z j, |φ z j| ≤ R) {m : ℕ} (hm : 0 < m) :
    measureRademacherComplexity μ (l1LinearPredictors φ B) m ≤
      B * R * √(2 * Real.log (2 * n) / m) :=
  measureRademacherComplexity_le μ (fun _ hh z => abs_le_of_mem_l1LinearPredictors hn hφ hh z)
    fun S => empiricalRademacherComplexity_l1LinearPredictors_le hn φ hB hm S fun i => hφ (S i)

/-- **Generalization bound for `ℓ₁`-bounded linear predictors with `L`-Lipschitz losses**
[ShalevShwartzBenDavid2014, Theorem 26.15, p. 386]: on an arbitrary measurable domain `Z` (in
particular `Fin n → ℝ` with `φ = id`), for `0 < n`, `0 < m`, weight radius `B`, feature map
`φ : Z → Fin n → ℝ` with `|φ z j| ≤ R`, and `L`-Lipschitz losses `ℓ z` taking values in `[a, b]`
on `[-B R, B R]` with `z ↦ ℓ z (w ⬝ᵥ φ z)` measurable for `∑ j, |w j| ≤ B`, with probability at
least `1 - δ` every `w` with `∑ j, |w j| ≤ B` satisfies
`∫ z, ℓ z (w ⬝ᵥ φ z) ∂μ ≤ 𝔼 i, ℓ (S i) (w ⬝ᵥ φ (S i)) + 2 L B R √(2 log (2 n) / m) +`
`(b - a) √(log (1 / δ) / (2 m))`. -/
theorem l1LinearPredictors_lipschitz_bound_measure {n : ℕ} (hn : 0 < n) (μ : Measure Z)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {φ : Z → Fin n → ℝ}
    {B R : ℝ} (hφ : ∀ z j, |φ z j| ≤ R) {ℓ : Z → ℝ → ℝ} {L : ℝ≥0}
    (hℓ_lip : ∀ z, LipschitzWith L (ℓ z)) {a b : ℝ}
    (hℓ_bdd : ∀ z t, |t| ≤ B * R → ℓ z t ∈ Set.Icc a b)
    (hℓ_meas : ∀ w : Fin n → ℝ, ∑ j, |w j| ≤ B → Measurable (fun z => ℓ z (w ⬝ᵥ φ z)))
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ w : Fin n → ℝ, ∑ j, |w j| ≤ B ∧ 𝔼 i, ℓ (S i) (w ⬝ᵥ φ (S i)) +
        2 * (L : ℝ) * B * R * √(2 * Real.log (2 * n) / m) +
          (b - a) * √(Real.log (1 / δ) / (2 * m)) < ∫ z, ℓ z (w ⬝ᵥ φ z) ∂μ} ≤ δ := by
  by_cases hB : 0 ≤ B
  swap
  · refine (measureReal_mono (s₂ := ∅) ?_).trans (by simp [hδ.le])
    rintro S ⟨w, hw, -⟩
    exact hB ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hw)
  let H := l1LinearPredictors φ B
  let F := (fun (h : Z → ℝ) z => ℓ z (h z)) '' H
  have hF_eq : F = (fun w : Fin n → ℝ => fun z => ℓ z (w ⬝ᵥ φ z)) '' {w | ∑ j, |w j| ≤ B} := by
    ext f
    simp only [F, H, mem_image, mem_l1LinearPredictors, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨fun z => w ⬝ᵥ φ z, ⟨w, hw, rfl⟩, rfl⟩
  have hsep_F : IsPointwiseSeparable F := by
    rw [hF_eq]
    exact isPointwiseSeparable_image_of_continuousOn (S := {w : Fin n → ℝ | ∑ j, |w j| ≤ B})
      (fun w z => ℓ z (w ⬝ᵥ φ z)) (fun w hw => hℓ_meas w hw)
      (fun z => ((hℓ_lip z).continuous.comp
        (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const)).continuousOn)
  have hH_bdd : ∀ h ∈ H, ∀ z, |h z| ≤ B * R :=
    fun _ hh z => abs_le_of_mem_l1LinearPredictors hn hφ hh z
  have hF_Icc : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc a b := by
    rintro _ ⟨h, hh, rfl⟩ z
    exact hℓ_bdd z (h z) (hH_bdd h hh z)
  have hcon : measureRademacherComplexity μ F m ≤
      (L : ℝ) * (B * R * √(2 * Real.log (2 * n) / m)) :=
    measureRademacherComplexity_le μ
      (fun f hf z => abs_le_max_abs_abs (hF_Icc f hf z).1 (hF_Icc f hf z).2)
      fun S => (empiricalRademacherComplexity_image_comp_le_of_map hH_bdd id hℓ_lip S).trans
        (mul_le_mul_of_nonneg_left
          (empiricalRademacherComplexity_l1LinearPredictors_le hn φ hB hm S fun i => hφ (S i))
          L.coe_nonneg)
  refine (measureReal_mono ?_).trans
    (measureRademacherComplexity_generalization_bound μ hm hsep_F hF_Icc hδ)
  rintro S ⟨w, hw, hlt⟩
  refine ⟨fun z => ℓ z (w ⬝ᵥ φ z),
    ⟨fun z => w ⬝ᵥ φ z, mem_l1LinearPredictors.2 ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
  have hmul : 2 * measureRademacherComplexity μ F m ≤
      2 * (L : ℝ) * B * R * √(2 * Real.log (2 * n) / m) := by
    calc 2 * measureRademacherComplexity μ F m
        ≤ 2 * ((L : ℝ) * (B * R * √(2 * Real.log (2 * n) / m))) :=
          mul_le_mul_of_nonneg_left hcon zero_le_two
      _ = 2 * (L : ℝ) * B * R * √(2 * Real.log (2 * n) / m) := by ring
  linarith

end Linear

/-! ### Inline uncountable `ℝ^d` non-vacuity witnesses -/

-- Non-vacuity witness on uncountable `Fin d → ℝ` (`ℓ₂` linear predictors via `EuclideanSpace`):
-- `WithLp.toLp 2` is measurable and `EuclideanSpace ℝ (Fin d)` is separable.
private example (d : ℕ) (B : ℝ) :
    IsPointwiseSeparable
      (linearPredictors (Z := Fin d → ℝ) (E := EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2) B) :=
  isPointwiseSeparable_linearPredictors (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable B

-- Non-vacuity witness on uncountable `Fin d → ℝ` (`ℓ₁` linear predictors with `φ = id`).
private example (d : ℕ) (B : ℝ) :
    IsPointwiseSeparable (l1LinearPredictors (Z := Fin d → ℝ) (n := d) id B) :=
  isPointwiseSeparable_l1LinearPredictors measurable_id B

-- Non-vacuity witness on uncountable `ℝ`: 1D thresholds satisfy the measurable classification
-- generalization bound.
private example (μ : Measure (ℝ × Bool)) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin 1 => μ).real
      {S | ∃ h ∈ Set.range (fun t : ℝ => fun x : ℝ => decide (t < x)),
        (empiricalMiscount h S : ℝ) / 1 +
          measureRademacherComplexity (μ.map Prod.fst)
            (signClass (Set.range fun t : ℝ => fun x : ℝ => decide (t < x))) 1 +
            √(Real.log (1 / (1 / 2 : ℝ)) / (2 * 1)) < μ.real {p | h p.1 ≠ p.2}} ≤ 1 / 2 := by
  simpa only [Nat.cast_one] using
    measureRademacherComplexity_classification_bound μ (m := 1) zero_lt_one
      isPointwiseSeparable_signClass_thresholds (δ := 1 / 2) (by norm_num)

end Cslib.MachineLearning
