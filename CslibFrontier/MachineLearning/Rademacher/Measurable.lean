/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.Rademacher.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import CslibFrontier.MachineLearning.PACLearning.DoubleSample
import CslibFrontier.MachineLearning.Rademacher.Contraction
import CslibFrontier.MachineLearning.Rademacher.ConvexHull
import CslibFrontier.MachineLearning.Rademacher.Generalization
import CslibFrontier.Probability.BitString.Massart
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.Product
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Measurable Rademacher complexity on product probability spaces

This module lifts population Rademacher complexity and its generalization bounds from finite
`PMF` domains (`CslibFrontier.MachineLearning.Rademacher.Generalization`) to arbitrary measurable
spaces `[MeasurableSpace Z]` equipped with a probability measure `μ` and product sample law
`Measure.pi (fun _ : Fin m => μ)`.

Because an uncountable function class `F : Set (Z → ℝ)` can produce non-measurable empirical
suprema, we introduce **pointwise sequential separability** (`IsPointwiseSeparable F`): every
`f ∈ F` is measurable and there exists a countable subclass `F₀ ⊆ F` whose pointwise sequential
limits exhaust `F`. For any `IsPointwiseSeparable F`, `empiricalRademacherComplexity F S` reduces
to a countable supremum over `F₀` and is strictly `Measurable`; when `F` is uniformly bounded,
dominated convergence likewise equates the empirical-process supremum
`⨆ f : F, (∫ z, f z ∂μ - 𝔼 i, f (S i))` to a countable supremum over `F₀`, making both
`Measurable` and `Integrable` on `Measure.pi (fun _ : Fin m => μ)`.

With measurability and integrability established, coordinate-swap invariance of `μ^m × μ^m`
(`Cslib.MachineLearning.PACLearning.measurePreserving_swapSamples`) yields measurable
symmetrization [ShalevShwartzBenDavid2014, Lemma 26.2, p. 376] and expected ERM excess risk
[ShalevShwartzBenDavid2014, Theorem 26.3, p. 377], and McDiarmid's inequality on `Measure.pi`
(`Cslib.Probability.measureReal_gt_integral_add_sqrt_of_const_boundedDifferences_pi`) yields the
population, data-dependent, and ERM high-probability generalization bounds
[ShalevShwartzBenDavid2014, Theorem 26.5, p. 378; MohriRostamizadehTalwalkar2018, Theorem 3.3].
On finite domains with measurable singletons, `measureRademacherComplexity D.toMeasure F m` agrees
exactly with the discrete `PMF` complexity `rademacherComplexity D F m`.

## Main definitions

* `Cslib.MachineLearning.IsPointwiseSeparable`: every `f ∈ F` is measurable and a countable
  subclass `F₀ ⊆ F` exhausts `F` via pointwise sequential limits.
* `Cslib.MachineLearning.measureRademacherComplexity`: the population Rademacher complexity
  `∫ S, empiricalRademacherComplexity F S ∂Measure.pi (fun _ : Fin m => μ)`.

## Main results

* `Cslib.MachineLearning.IsPointwiseSeparable.of_countable`,
  `Cslib.MachineLearning.IsPointwiseSeparable.of_countable_domain`,
  `Cslib.MachineLearning.IsPointwiseSeparable.neg`: basic pointwise separability criteria.
* `Cslib.MachineLearning.IsPointwiseSeparable.measurable_empiricalRademacherComplexity`,
  `Cslib.MachineLearning.IsPointwiseSeparable.integrable_empiricalRademacherComplexity`,
  `Cslib.MachineLearning.IsPointwiseSeparable.measurable_ciSup_integral_sub_expect`,
  `Cslib.MachineLearning.IsPointwiseSeparable.integrable_ciSup_integral_sub_expect`: measurability
  and integrability of empirical Rademacher complexity and empirical-process suprema.
* `Cslib.MachineLearning.measureRademacherComplexity_toMeasure`: exact agreement with
  `rademacherComplexity` on finite `PMF` domains.
* `Cslib.MachineLearning.measureRademacherComplexity_image_comp_le_of_map`,
  `Cslib.MachineLearning.measureRademacherComplexity_convexHull`,
  `Cslib.MachineLearning.measureRademacherComplexity_le_of_finset`: measurable contraction,
  convex-hull invariance, and Massart's finite-class bound.
* `Cslib.MachineLearning.integral_ciSup_sub_expect_le_two_mul_measureRademacherComplexity`:
  measurable symmetrization [ShalevShwartzBenDavid2014, Lemma 26.2, p. 376].
* `Cslib.MachineLearning.integral_sub_le_two_mul_measureRademacherComplexity_of_isERM`:
  expected ERM excess risk [ShalevShwartzBenDavid2014, Theorem 26.3, p. 377].
* `Cslib.MachineLearning.measureRademacherComplexity_generalization_bound`,
  `Cslib.MachineLearning.empiricalRademacherComplexity_generalization_bound_measure`:
  population and data-dependent high-probability generalization bounds on `Measure.pi`
  [ShalevShwartzBenDavid2014, Theorem 26.5, p. 378; MohriRostamizadehTalwalkar2018, Theorem 3.3].
* `Cslib.MachineLearning.measureRademacherComplexity_erm_bound`,
  `Cslib.MachineLearning.empiricalRademacherComplexity_erm_bound_measure`:
  population and data-dependent ERM excess-risk bounds on `Measure.pi`
  [ShalevShwartzBenDavid2014, Theorem 26.5, p. 378].

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Chapter 26 (Lemma 26.2, Theorem 26.3, Theorem 26.5)
* [M. Mohri, A. Rostamizadeh, A. Talwalkar, *Foundations of Machine Learning*, 2nd
  ed.][MohriRostamizadehTalwalkar2018], Chapter 3 (Definitions 3.1-3.2, Theorem 3.3)
* [P. L. Bartlett, S. Mendelson, *Rademacher and Gaussian complexities: risk bounds and
  structural results*][BartlettMendelson2002]
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Cslib.MachineLearning

open Cslib.BitString
open Cslib.ForMathlib.Fintype (bddAbove_range_expect)
open Cslib.MachineLearning.PACLearning (fst_swapSamples_apply measurePreserving_swapSamples
  snd_swapSamples_apply swapSamples)

/-! ### Pointwise sequential separability -/

section PointwiseSeparable

variable {Z : Type*} [MeasurableSpace Z]

/-- A class `F : Set (Z → ℝ)` of real-valued functions on a measurable space `Z` is **pointwise
separable** if every `f ∈ F` is measurable and there exists a countable subclass `F₀ ⊆ F` whose
pointwise sequential limits exhaust `F`. -/
def IsPointwiseSeparable (F : Set (Z → ℝ)) : Prop :=
  (∀ f ∈ F, Measurable f) ∧
    ∃ F₀ : Set (Z → ℝ), F₀ ⊆ F ∧ F₀.Countable ∧
      ∀ f ∈ F, ∃ u : ℕ → Z → ℝ, (∀ n, u n ∈ F₀) ∧
        ∀ z, Tendsto (fun n => u n z) atTop (nhds (f z))

/-- Unfolding equivalence for `IsPointwiseSeparable`. -/
theorem isPointwiseSeparable_iff {F : Set (Z → ℝ)} :
    IsPointwiseSeparable F ↔
      (∀ f ∈ F, Measurable f) ∧
        ∃ F₀ : Set (Z → ℝ), F₀ ⊆ F ∧ F₀.Countable ∧
          ∀ f ∈ F, ∃ u : ℕ → Z → ℝ, (∀ n, u n ∈ F₀) ∧
            ∀ z, Tendsto (fun n => u n z) atTop (nhds (f z)) :=
  Iff.rfl

/-- Every function in a pointwise separable class is measurable. -/
theorem IsPointwiseSeparable.measurable {F : Set (Z → ℝ)} (hF : IsPointwiseSeparable F)
    {f : Z → ℝ} (hf : f ∈ F) : Measurable f :=
  hF.1 f hf

/-- Extract a countable pointwise-sequentially-dense subclass from `IsPointwiseSeparable F`. -/
theorem IsPointwiseSeparable.exists_countable_subset {F : Set (Z → ℝ)}
    (hF : IsPointwiseSeparable F) :
    ∃ F₀ : Set (Z → ℝ), F₀ ⊆ F ∧ F₀.Countable ∧
      ∀ f ∈ F, ∃ u : ℕ → Z → ℝ, (∀ n, u n ∈ F₀) ∧
        ∀ z, Tendsto (fun n => u n z) atTop (nhds (f z)) :=
  hF.2

/-- Every countable class of measurable functions is pointwise separable. -/
theorem IsPointwiseSeparable.of_countable {F : Set (Z → ℝ)} (hcount : F.Countable)
    (hmeas : ∀ f ∈ F, Measurable f) : IsPointwiseSeparable F :=
  ⟨hmeas, F, Subset.rfl, hcount, fun f hf => ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩

/-- The empty function class is pointwise separable. -/
@[simp, scoped grind .]
theorem isPointwiseSeparable_empty : IsPointwiseSeparable (∅ : Set (Z → ℝ)) :=
  IsPointwiseSeparable.of_countable countable_empty fun _ hf => False.elim hf

/-- A singleton measurable function forms a pointwise separable class. -/
theorem isPointwiseSeparable_singleton {f : Z → ℝ} (hf : Measurable f) :
    IsPointwiseSeparable ({f} : Set (Z → ℝ)) :=
  IsPointwiseSeparable.of_countable (countable_singleton f) fun _ hg => hg ▸ hf

/-- On a countable domain with measurable singletons, every function class is pointwise separable:
the product topology on `Z → ℝ` is second countable, hence first countable and hereditarily
separable. -/
theorem IsPointwiseSeparable.of_countable_domain [Countable Z] [MeasurableSingletonClass Z]
    (F : Set (Z → ℝ)) : IsPointwiseSeparable F := by
  refine ⟨fun f _ => measurable_of_countable f, ?_⟩
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (↥F)
  refine ⟨Subtype.val '' D, Subtype.coe_image_subset F D, hD_count.image _, fun f hf => ?_⟩
  have hmem : (⟨f, hf⟩ : ↥F) ∈ closure D := hD_dense ⟨f, hf⟩
  obtain ⟨u, huD, hu_tend⟩ := mem_closure_iff_seq_limit.mp hmem
  refine ⟨fun n => (u n : Z → ℝ), fun n => ⟨u n, huD n, rfl⟩, fun z => ?_⟩
  exact (tendsto_pi_nhds.mp (continuous_subtypeVal.continuousAt.tendsto.comp hu_tend)) z

/-- Negating every function preserves pointwise separability. -/
theorem IsPointwiseSeparable.neg {F : Set (Z → ℝ)} (hF : IsPointwiseSeparable F) :
    IsPointwiseSeparable ((fun f z => -f z) '' F) := by
  obtain ⟨hmeas, F₀, hsub, hcount, hseq⟩ := hF
  refine ⟨?_, (fun f z => -f z) '' F₀, image_mono hsub, hcount.image _, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (hmeas f hf).neg
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨u, hu, htend⟩ := hseq f hf
    exact ⟨fun n z => -u n z, fun n => ⟨u n, hu n, rfl⟩, fun z => (htend z).neg⟩

end PointwiseSeparable

/-! ### Countable supremum reduction, measurability, and integrability -/

section Reduction

/-- If `F₀ ⊆ F` and every `f ∈ F` is approximated in `Φ`-value by a sequence in `F₀`, then the
real supremum of `Φ` over `F` equals its supremum over `F₀`. -/
theorem ciSup_eq_of_subset_tendsto {α : Type*} {F₀ F : Set α} (hsub : F₀ ⊆ F)
    (Φ : α → ℝ)
    (htend : ∀ f ∈ F, ∃ u : ℕ → α, (∀ n, u n ∈ F₀) ∧
      Tendsto (fun n => Φ (u n)) atTop (nhds (Φ f))) :
    (⨆ f : F, Φ f.val) = ⨆ f : F₀, Φ f.val := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · have hF₀ : F₀ = ∅ := Set.eq_empty_of_subset hsub rfl
    subst hF₀
    simp only [Real.iSup_of_isEmpty]
  obtain ⟨f₁, hf₁⟩ := hne
  obtain ⟨u₁, hu₁, -⟩ := htend f₁ hf₁
  have : Nonempty F := ⟨⟨f₁, hf₁⟩⟩
  have : Nonempty F₀ := ⟨⟨u₁ 0, hu₁ 0⟩⟩
  by_cases hbdd₀ : BddAbove (Set.range fun f : F₀ => Φ f.val)
  · have hbdd : BddAbove (Set.range fun f : F => Φ f.val) := by
      obtain ⟨M, hM⟩ := hbdd₀
      refine ⟨M, ?_⟩
      rintro _ ⟨f, rfl⟩
      obtain ⟨u, hu, hu_tend⟩ := htend f.val f.property
      exact le_of_tendsto hu_tend (Eventually.of_forall fun n => hM ⟨⟨u n, hu n⟩, rfl⟩)
    refine le_antisymm (ciSup_le fun f => ?_)
      (ciSup_le fun f => le_ciSup hbdd ⟨f.val, hsub f.property⟩)
    obtain ⟨u, hu, hu_tend⟩ := htend f.val f.property
    exact le_of_tendsto hu_tend (Eventually.of_forall fun n => le_ciSup hbdd₀ ⟨u n, hu n⟩)
  · have hnbdd : ¬ BddAbove (Set.range fun f : F => Φ f.val) := by
      intro ⟨M, hM⟩
      refine hbdd₀ ⟨M, ?_⟩
      rintro _ ⟨f, rfl⟩
      exact hM ⟨⟨f.val, hsub f.property⟩, rfl⟩
    rw [Real.iSup_of_not_bddAbove hnbdd, Real.iSup_of_not_bddAbove hbdd₀]

variable {Z : Type*} [MeasurableSpace Z]

/-- Every uniformly bounded function in a pointwise separable class is integrable against any
finite measure. -/
private theorem IsPointwiseSeparable.integrable {μ : Measure Z} [IsFiniteMeasure μ]
    {F : Set (Z → ℝ)} (hF : IsPointwiseSeparable F) {B : ℝ} (hbdd : ∀ f ∈ F, ∀ z, |f z| ≤ B)
    {f : Z → ℝ} (hf : f ∈ F) : Integrable f μ :=
  Integrable.of_bound (hF.measurable hf).aestronglyMeasurable B
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hbdd f hf z)

/-- An `[a, b]`-bounded pointwise separable class has population integrals bounded below by `a`. -/
private theorem bddBelow_range_integral (μ : Measure Z) [IsProbabilityMeasure μ]
    {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F) {a b : ℝ}
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc a b) :
    BddBelow (Set.range fun f : F => ∫ z, f.val z ∂μ) := by
  have hB : ∀ f ∈ F, ∀ z, |f z| ≤ max |a| |b| := fun f hf z =>
    abs_le_max_abs_abs (hF f hf z).1 (hF f hf z).2
  refine ⟨a, ?_⟩
  rintro _ ⟨f, rfl⟩
  have hmono : ∫ _ : Z, a ∂μ ≤ ∫ z, f.val z ∂μ :=
    integral_mono (integrable_const a) (hsep.integrable hB f.property)
      fun z => (hF f.val f.property z).1
  simpa using hmono

/-- The empirical-process deviations `∫ z, f z ∂μ - 𝔼 i, f (S i)` over a uniformly bounded class
are bounded above. -/
private theorem bddAbove_range_integral_sub_expect (μ : Measure Z) [IsProbabilityMeasure μ]
    {m : ℕ} {F : Set (Z → ℝ)} {B : ℝ} (hbdd : ∀ f ∈ F, ∀ z, |f z| ≤ B) (S : Fin m → Z) :
    BddAbove (Set.range fun f : F => ∫ z, f.val z ∂μ - 𝔼 i, f.val (S i)) := by
  refine ⟨max B 0 + max B 0, ?_⟩
  rintro _ ⟨f, rfl⟩
  have hB : 0 ≤ max B 0 := le_max_right B 0
  have h1 : ∫ z, f.val z ∂μ ≤ max B 0 := by
    by_cases hint : Integrable f.val μ
    · exact (integral_mono hint (integrable_const (max B 0)) fun z =>
        (le_abs_self _).trans ((hbdd f.val f.property z).trans (le_max_left _ _))).trans_eq
        (by simp)
    · rw [integral_undef hint]
      exact hB
  have h2 : -max B 0 ≤ 𝔼 i, f.val (S i) := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      exact Finset.le_expect Finset.univ_nonempty fun i _ =>
        neg_le_of_abs_le ((hbdd f.val f.property (S i)).trans (le_max_left _ _))
  dsimp only
  linarith

/-- Bounding the absolute value of `⨆ f : F, g f` by `M ≥ 0` when every `|g f| ≤ M`. -/
private theorem abs_ciSup_le_of_forall_abs_le {ι : Type*} {g : ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ i, |g i| ≤ M) : |⨆ i, g i| ≤ M := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simpa only [Real.iSup_of_isEmpty, abs_zero] using hM
  have : Nonempty ι := ⟨i₀⟩
  have hbdd : BddAbove (Set.range g) := ⟨M, fun _ ⟨i, hi⟩ => hi ▸ (abs_le.1 (hg i)).2⟩
  exact abs_le.2 ⟨(abs_le.1 (hg i₀)).1.trans (le_ciSup hbdd i₀),
    ciSup_le fun i => (abs_le.1 (hg i)).2⟩

/-- For a pointwise separable class, `empiricalRademacherComplexity F` is a measurable function
of the sample `S : Fin m → Z`. -/
theorem IsPointwiseSeparable.measurable_empiricalRademacherComplexity {m : ℕ}
    {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F) :
    Measurable (fun S : Fin m → Z => empiricalRademacherComplexity F S) := by
  obtain ⟨hmeas, F₀, hsub, hcount, hseq⟩ := hsep
  have : Countable F₀ := hcount.to_subtype
  have heq : (fun S : Fin m → Z => empiricalRademacherComplexity F S) =
      fun S => 𝔼 σ : Fin m → Bool, ⨆ f : F₀, 𝔼 i, signVal (σ i) * f.val (S i) := by
    funext S
    rw [empiricalRademacherComplexity_def, rademacherAverage_def]
    refine Finset.expect_congr rfl fun σ _ => ciSup_eq_of_subset_tendsto hsub
      (fun g => 𝔼 i, signVal (σ i) * g (S i))
      fun f hf => ?_
    obtain ⟨u, hu, htend⟩ := hseq f hf
    refine ⟨u, hu, ?_⟩
    simp only [Fintype.expect_eq_sum_div_card]
    exact (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (htend (S i))).div_const _
  rw [heq]
  simp only [Fintype.expect_eq_sum_div_card]
  refine (Finset.measurable_sum _ fun σ _ => Measurable.iSup fun f : F₀ => ?_).div_const _
  refine (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((hmeas f.val (hsub f.property)).comp (measurable_pi_apply i))).div_const _

/-- For a uniformly bounded pointwise separable class, `empiricalRademacherComplexity F` is
integrable with respect to `Measure.pi (fun _ : Fin m => μ)`. -/
theorem IsPointwiseSeparable.integrable_empiricalRademacherComplexity (μ : Measure Z)
    [IsFiniteMeasure μ] {m : ℕ} {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F) {B : ℝ}
    (hbdd : ∀ f ∈ F, ∀ z, |f z| ≤ B) :
    Integrable (fun S : Fin m → Z => empiricalRademacherComplexity F S)
      (Measure.pi fun _ : Fin m => μ) := by
  have hmeas := hsep.measurable_empiricalRademacherComplexity (m := m)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max B 0) (Eventually.of_forall fun S => ?_)
  rw [Real.norm_eq_abs, empiricalRademacherComplexity_def, rademacherAverage_def]
  refine (Finset.abs_expect_le _ _).trans <| Finset.expect_le Finset.univ_nonempty fun σ _ =>
    abs_ciSup_le_of_forall_abs_le (le_max_right B 0) fun f => ?_
  refine (Finset.abs_expect_le _ _).trans ?_
  rcases m.eq_zero_or_pos with rfl | hm
  · simp only [Finset.univ_eq_empty, Finset.expect_empty, le_max_right]
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.expect_le Finset.univ_nonempty fun i _ => by
      rw [abs_mul, abs_signVal, one_mul]
      exact (hbdd f.val f.property _).trans (le_max_left _ _)

/-- For a uniformly bounded pointwise separable class, the empirical-process supremum
`S ↦ ⨆ f : F, (∫ z, f z ∂μ - 𝔼 i, f (S i))` is measurable on `Fin m → Z`. -/
theorem IsPointwiseSeparable.measurable_ciSup_integral_sub_expect (μ : Measure Z)
    [IsFiniteMeasure μ] {m : ℕ} {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F) {B : ℝ}
    (hbdd : ∀ f ∈ F, ∀ z, |f z| ≤ B) :
    Measurable (fun S : Fin m → Z =>
      ⨆ f : F, (∫ z, f.val z ∂μ - 𝔼 i, f.val (S i))) := by
  obtain ⟨hmeas, F₀, hsub, hcount, hseq⟩ := hsep
  have : Countable F₀ := hcount.to_subtype
  have heq : (fun S : Fin m → Z => ⨆ f : F, (∫ z, f.val z ∂μ - 𝔼 i, f.val (S i))) =
      fun S => ⨆ f : F₀, (∫ z, f.val z ∂μ - 𝔼 i, f.val (S i)) := by
    funext S
    refine ciSup_eq_of_subset_tendsto hsub (fun g => ∫ z, g z ∂μ - 𝔼 i, g (S i))
      fun f hf => ?_
    obtain ⟨u, hu, htend⟩ := hseq f hf
    refine ⟨u, hu, ?_⟩
    have hint_tend : Tendsto (fun n => ∫ z, u n z ∂μ) atTop (nhds (∫ z, f z ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => max B 0)
        (fun n => (hmeas (u n) (hsub (hu n))).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun z => by
          simpa only [Real.norm_eq_abs] using
            (hbdd (u n) (hsub (hu n)) z).trans (le_max_left _ _))
        (Eventually.of_forall htend)
    have hexp_tend : Tendsto (fun n => 𝔼 i, u n (S i)) atTop (nhds (𝔼 i, f (S i))) := by
      simp only [Fintype.expect_eq_sum_div_card]
      exact (tendsto_finsetSum _ fun i _ => htend (S i)).div_const _
    exact hint_tend.sub hexp_tend
  rw [heq]
  refine Measurable.iSup fun f : F₀ => measurable_const.sub ?_
  simp only [Fintype.expect_eq_sum_div_card]
  exact (Finset.measurable_sum _ fun i _ =>
    (hmeas f.val (hsub f.property)).comp (measurable_pi_apply i)).div_const _

/-- For a uniformly bounded pointwise separable class, the empirical-process supremum
`S ↦ ⨆ f : F, (∫ z, f z ∂μ - 𝔼 i, f (S i))` is integrable on `Measure.pi (fun _ : Fin m => μ)`. -/
theorem IsPointwiseSeparable.integrable_ciSup_integral_sub_expect (μ : Measure Z)
    [IsFiniteMeasure μ] {m : ℕ} {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F) {B : ℝ}
    (hbdd : ∀ f ∈ F, ∀ z, |f z| ≤ B) :
    Integrable (fun S : Fin m → Z =>
      ⨆ f : F, (∫ z, f.val z ∂μ - 𝔼 i, f.val (S i)))
      (Measure.pi fun _ : Fin m => μ) := by
  refine Integrable.of_bound
    (hsep.measurable_ciSup_integral_sub_expect μ hbdd).aestronglyMeasurable
    ((μ.real Set.univ + 1) * max B 0) (Eventually.of_forall fun S => ?_)
  rw [Real.norm_eq_abs]
  refine abs_ciSup_le_of_forall_abs_le (by positivity) fun f => ?_
  have h1 : |∫ z, f.val z ∂μ| ≤ μ.real Set.univ * max B 0 := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_mono (hsep.integrable hbdd f.property).norm (integrable_const (max B 0)) fun z => by
        simpa only [Real.norm_eq_abs] using (hbdd f.val f.property z).trans (le_max_left _ _))
      |>.trans_eq (by simp [smul_eq_mul])
  have h2 : |𝔼 i, f.val (S i)| ≤ max B 0 := by
    refine (Finset.abs_expect_le _ _).trans ?_
    rcases m.eq_zero_or_pos with rfl | hm
    · simp only [Finset.univ_eq_empty, Finset.expect_empty, le_max_right]
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      exact Finset.expect_le Finset.univ_nonempty fun i _ =>
        (hbdd f.val f.property _).trans (le_max_left _ _)
  linarith [abs_sub (∫ z, f.val z ∂μ) (𝔼 i, f.val (S i))]

end Reduction

/-! ### Population Rademacher complexity on `Measure.pi` -/

section MeasureRademacher

variable {Z : Type*} [MeasurableSpace Z]

/-- The **population Rademacher complexity** of a function class `F : Set (Z → ℝ)` for `m`
independent draws from `μ` on an arbitrary measurable space `Z`
[MohriRostamizadehTalwalkar2018, Definition 3.2; ShalevShwartzBenDavid2014, Chapter 26]:
`∫ S, empiricalRademacherComplexity F S ∂Measure.pi (fun _ : Fin m => μ)`. -/
noncomputable def measureRademacherComplexity (μ : Measure Z) (F : Set (Z → ℝ)) (m : ℕ) : ℝ :=
  ∫ S : Fin m → Z, empiricalRademacherComplexity F S ∂Measure.pi fun _ : Fin m => μ

/-- Defining equation for `measureRademacherComplexity`. -/
theorem measureRademacherComplexity_def (μ : Measure Z) (F : Set (Z → ℝ)) (m : ℕ) :
    measureRademacherComplexity μ F m =
      ∫ S : Fin m → Z, empiricalRademacherComplexity F S ∂Measure.pi fun _ : Fin m => μ := by
  rw [measureRademacherComplexity]

/-- The empty class has zero population Rademacher complexity. -/
@[simp, scoped grind =]
theorem measureRademacherComplexity_empty (μ : Measure Z) (m : ℕ) :
    measureRademacherComplexity μ (∅ : Set (Z → ℝ)) m = 0 := by
  simp only [measureRademacherComplexity_def, empiricalRademacherComplexity_empty, integral_zero]

/-- A singleton class has zero population Rademacher complexity. -/
@[simp, scoped grind =]
theorem measureRademacherComplexity_singleton (μ : Measure Z) (f : Z → ℝ) (m : ℕ) :
    measureRademacherComplexity μ {f} m = 0 := by
  simp only [measureRademacherComplexity_def, empiricalRademacherComplexity_singleton,
    integral_zero]

/-- A uniformly bounded class has nonnegative population Rademacher complexity. -/
theorem measureRademacherComplexity_nonneg (μ : Measure Z) {F : Set (Z → ℝ)}
    {B : ℝ} (hF : ∀ f ∈ F, ∀ z, |f z| ≤ B) (m : ℕ) :
    0 ≤ measureRademacherComplexity μ F m := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp only [measureRademacherComplexity_empty, le_rfl]
  · exact integral_nonneg fun S => empiricalRademacherComplexity_nonneg hne hF S

/-- A uniform bound on `empiricalRademacherComplexity F S` across all samples bounds
`measureRademacherComplexity μ F m`. -/
theorem measureRademacherComplexity_le (μ : Measure Z) [IsProbabilityMeasure μ]
    {F : Set (Z → ℝ)} {B : ℝ} (hF : ∀ f ∈ F, ∀ z, |f z| ≤ B) {m : ℕ} {c : ℝ}
    (hc : ∀ S : Fin m → Z, empiricalRademacherComplexity F S ≤ c) :
    measureRademacherComplexity μ F m ≤ c := by
  rw [measureRademacherComplexity_def]
  by_cases hint : Integrable (fun S : Fin m → Z => empiricalRademacherComplexity F S)
      (Measure.pi fun _ : Fin m => μ)
  · exact (integral_mono hint (integrable_const c) hc).trans_eq (by simp)
  · rw [integral_undef hint]
    obtain ⟨S₀⟩ := nonempty_of_isProbabilityMeasure (Measure.pi fun _ : Fin m => μ)
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simpa only [empiricalRademacherComplexity_empty] using hc S₀
    · exact (empiricalRademacherComplexity_nonneg hne hF S₀).trans (hc S₀)

/-- Population Rademacher complexity is monotone in a bounded pointwise separable superclass. -/
theorem measureRademacherComplexity_mono (μ : Measure Z) [IsFiniteMeasure μ]
    {F G : Set (Z → ℝ)} (hFG : F ⊆ G) (hsepG : IsPointwiseSeparable G) {B : ℝ}
    (hG : ∀ g ∈ G, ∀ z, |g z| ≤ B) (m : ℕ) :
    measureRademacherComplexity μ F m ≤ measureRademacherComplexity μ G m := by
  rw [measureRademacherComplexity_def, measureRademacherComplexity_def]
  by_cases hintF : Integrable (fun S : Fin m → Z => empiricalRademacherComplexity F S)
      (Measure.pi fun _ : Fin m => μ)
  · exact integral_mono hintF (hsepG.integrable_empiricalRademacherComplexity μ hG)
      fun S => empiricalRademacherComplexity_mono hFG hG S
  · rw [integral_undef hintF, ← measureRademacherComplexity_def]
    exact measureRademacherComplexity_nonneg μ hG m

/-- Negating every function preserves population Rademacher complexity. -/
theorem measureRademacherComplexity_neg (μ : Measure Z) (F : Set (Z → ℝ)) (m : ℕ) :
    measureRademacherComplexity μ ((fun f z => -f z) '' F) m =
      measureRademacherComplexity μ F m := by
  rw [measureRademacherComplexity_def, measureRademacherComplexity_def]
  congr 1 with S
  rw [empiricalRademacherComplexity_def, empiricalRademacherComplexity_def,
    rademacherAverage_def, rademacherAverage_def]
  refine Fintype.expect_equiv
    (Function.Involutive.toPerm (fun (σ : Fin m → Bool) i => !σ i)
      fun _ => funext fun _ => Bool.not_not _) _ _ fun σ => ?_
  change sSup (Set.range fun g : ((fun f z => -f z) '' F) =>
        𝔼 i, signVal (σ i) * g.val (S i)) =
      sSup (Set.range fun f : F => 𝔼 i, signVal (!σ i) * f.val (S i))
  congr 1
  ext y
  simp only [Set.mem_range, Subtype.exists, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f, hf, Finset.expect_congr rfl fun i _ => by cases σ i <;> simp⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun z => -f z, ⟨f, hf, rfl⟩,
      Finset.expect_congr rfl fun i _ => by cases σ i <;> simp⟩

/-- Taking the convex hull of a uniformly bounded class preserves its population Rademacher
complexity [ShalevShwartzBenDavid2014, Lemma 26.7; MohriRostamizadehTalwalkar2018, Lemma 7.4]. -/
theorem measureRademacherComplexity_convexHull (μ : Measure Z) {F : Set (Z → ℝ)} {B : ℝ}
    (hF : ∀ f ∈ F, ∀ z, |f z| ≤ B) (m : ℕ) :
    measureRademacherComplexity μ (convexHull ℝ F) m = measureRademacherComplexity μ F m := by
  rw [measureRademacherComplexity_def, measureRademacherComplexity_def]
  congr 1 with S
  exact empiricalRademacherComplexity_convexHull hF S

/-- **Massart's lemma for a nonempty finite class** on an arbitrary probability space (`0 < m`):
`measureRademacherComplexity μ F m ≤ B √(2 log |F| / m)`
[MohriRostamizadehTalwalkar2018, Theorem 3.7; ShalevShwartzBenDavid2014, Lemma 26.8]. -/
theorem measureRademacherComplexity_le_of_finset (μ : Measure Z) [IsProbabilityMeasure μ]
    {F : Finset (Z → ℝ)} (hFne : F.Nonempty) {B : ℝ} (hF : ∀ f ∈ F, ∀ z, |f z| ≤ B)
    {m : ℕ} (hm : 0 < m) :
    measureRademacherComplexity μ (F : Set (Z → ℝ)) m ≤ B * √(2 * Real.log F.card / m) :=
  measureRademacherComplexity_le μ (fun f hf => hF f hf)
    fun S => empiricalRademacherComplexity_le_of_finset hFne hF hm S

/-- **Exact bridge to finite `PMF` Rademacher complexity**: on a finite domain with measurable
singletons, `measureRademacherComplexity D.toMeasure F m` equals `rademacherComplexity D F m`. -/
@[scoped grind =]
theorem measureRademacherComplexity_toMeasure [Fintype Z] [MeasurableSingletonClass Z]
    (D : PMF Z) (F : Set (Z → ℝ)) (m : ℕ) :
    measureRademacherComplexity D.toMeasure F m = rademacherComplexity D F m := by
  rw [measureRademacherComplexity_def, ← Probability.PMF.toMeasure_pi, PMF.integral_eq_sum,
    rademacherComplexity_def]
  simp only [smul_eq_mul]

/-- **Measurable Talagrand contraction** under example-dependent `K`-Lipschitz maps
[MohriRostamizadehTalwalkar2018, Lemma 5.7; ShalevShwartzBenDavid2014, Lemma 26.9]: for a
measurable feature map `g : Z → X` and a uniformly bounded pointwise separable class
`F : Set (X → ℝ)`, `R_m({z ↦ φ z (f (g z)) | f ∈ F}) ≤ K * R_m(F)` under `μ.map g`. -/
theorem measureRademacherComplexity_image_comp_le_of_map {X : Type*} [MeasurableSpace X]
    (μ : Measure Z) [IsFiniteMeasure μ] {F : Set (X → ℝ)} (hsep : IsPointwiseSeparable F)
    {B : ℝ} (hF : ∀ f ∈ F, ∀ x, |f x| ≤ B) {g : Z → X} (hg : Measurable g)
    {φ : Z → ℝ → ℝ} {K : ℝ≥0} (hφ : ∀ z, LipschitzWith K (φ z)) (m : ℕ) :
    measureRademacherComplexity μ ((fun (f : X → ℝ) z => φ z (f (g z))) '' F) m ≤
      (K : ℝ) * measureRademacherComplexity (μ.map g) F m := by
  have hpi : Measure.pi (fun _ : Fin m => μ.map g) =
      (Measure.pi fun _ : Fin m => μ).map (fun S i => g (S i)) :=
    (Measure.pi_map_pi fun _ => hg.aemeasurable).symm
  have hmap_meas : Measurable (fun S : Fin m → Z => fun i => g (S i)) :=
    measurable_pi_iff.2 fun i => hg.comp (measurable_pi_apply i)
  have hrhs : measureRademacherComplexity (μ.map g) F m =
      ∫ S : Fin m → Z, empiricalRademacherComplexity F (fun i => g (S i))
        ∂(Measure.pi fun _ : Fin m => μ) := by
    rw [measureRademacherComplexity_def, hpi,
      integral_map hmap_meas.aemeasurable
        hsep.measurable_empiricalRademacherComplexity.aestronglyMeasurable]
  rw [measureRademacherComplexity_def]
  by_cases hint : Integrable (fun S : Fin m → Z =>
      empiricalRademacherComplexity ((fun (f : X → ℝ) z => φ z (f (g z))) '' F) S)
      (Measure.pi fun _ : Fin m => μ)
  · have hint_rhs : Integrable (fun S : Fin m → Z =>
        (K : ℝ) * empiricalRademacherComplexity F (fun i => g (S i)))
        (Measure.pi fun _ : Fin m => μ) := by
      have hcomp := hsep.integrable_empiricalRademacherComplexity (μ.map g) (m := m) hF
      rw [hpi] at hcomp
      exact ((integrable_map_measure hcomp.aestronglyMeasurable hmap_meas.aemeasurable).1
        hcomp).const_mul (K : ℝ)
    calc ∫ S, empiricalRademacherComplexity ((fun (f : X → ℝ) z => φ z (f (g z))) '' F) S
            ∂(Measure.pi fun _ : Fin m => μ)
        ≤ ∫ S, (K : ℝ) * empiricalRademacherComplexity F (fun i => g (S i))
            ∂(Measure.pi fun _ : Fin m => μ) :=
          integral_mono hint hint_rhs
            fun S => empiricalRademacherComplexity_image_comp_le_of_map hF g hφ S
      _ = (K : ℝ) * measureRademacherComplexity (μ.map g) F m := by
          rw [integral_const_mul, hrhs]
  · rw [integral_undef hint]
    exact mul_nonneg K.coe_nonneg (measureRademacherComplexity_nonneg _ hF m)

end MeasureRademacher

/-! ### Measurable symmetrization and expected ERM excess risk -/

section Symmetrization

variable {Z : Type*} [MeasurableSpace Z]

/-- Pushing an integral forward along a measure-preserving map. -/
theorem integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hφ : MeasurePreserving φ μ ν) {f : β → ℝ} (hf : AEStronglyMeasurable f ν) :
    ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  conv_rhs => rw [← hφ.map_eq]
  rw [integral_map hφ.measurable.aemeasurable (hφ.map_eq.symm ▸ hf)]

/-- Averaged over `m > 0` i.i.d. draws from `μ`, the empirical mean of an integrable function equals
its population mean. -/
private theorem integral_expect_eq_integral (μ : Measure Z) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) {f : Z → ℝ} (hf : Integrable f μ) :
    ∫ S : Fin m → Z, (𝔼 i, f (S i)) ∂Measure.pi (fun _ : Fin m => μ) = ∫ z, f z ∂μ := by
  have hint (i : Fin m) : Integrable (fun S : Fin m → Z => f (S i))
      (Measure.pi fun _ : Fin m => μ) :=
    (measurePreserving_eval (fun _ : Fin m => μ) i).integrable_comp_of_integrable hf
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rw [integral_div, integral_finsetSum _ fun i _ => hint i,
    Finset.sum_congr rfl fun i _ =>
      integral_comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => μ) i)
        hf.aestronglyMeasurable,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hm.ne')

/-- The empirical average `S ↦ 𝔼 i, f (S i)` is integrable on `μ^m` when `f` is integrable. -/
private theorem integrable_expect_eval (μ : Measure Z) [IsProbabilityMeasure μ]
    {m : ℕ} {f : Z → ℝ} (hf : Integrable f μ) :
    Integrable (fun S : Fin m → Z => 𝔼 i, f (S i)) (Measure.pi fun _ : Fin m => μ) := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ fun i _ =>
    (measurePreserving_eval (fun _ : Fin m => μ) i).integrable_comp_of_integrable hf).div_const _

omit [MeasurableSpace Z] in
/-- The double-sample empirical differences over a uniformly bounded class are bounded above. -/
private theorem bddAbove_range_expect_sub {m : ℕ} {F : Set (Z → ℝ)} {B : ℝ}
    (hbdd : ∀ f ∈ F, ∀ z, |f z| ≤ B) (p : (Fin m → Z) × (Fin m → Z)) :
    BddAbove (Set.range fun f : F => 𝔼 i, (f.val (p.2 i) - f.val (p.1 i))) :=
  bddAbove_range_expect _ (B := 2 * max B 0) fun f i =>
    (le_abs_self _).trans ((abs_sub _ _).trans
      (by linarith [(hbdd f.val f.property (p.2 i)).trans (le_max_left B 0),
        (hbdd f.val f.property (p.1 i)).trans (le_max_left B 0)]))

/-- The double-sample supremum `(S, S') ↦ ⨆ f : F, 𝔼 i, (f (S' i) - f (S i))` is measurable on
`(Fin m → Z) × (Fin m → Z)` for any pointwise separable class. -/
private theorem measurable_ciSup_expect_sub_prod {m : ℕ} {F : Set (Z → ℝ)}
    (hsep : IsPointwiseSeparable F) :
    Measurable (fun p : (Fin m → Z) × (Fin m → Z) =>
      ⨆ f : F, 𝔼 i, (f.val (p.2 i) - f.val (p.1 i))) := by
  obtain ⟨hmeas, F₀, hsub, hcount, hseq⟩ := hsep
  have : Countable F₀ := hcount.to_subtype
  have heq : (fun p : (Fin m → Z) × (Fin m → Z) =>
      ⨆ f : F, 𝔼 i, (f.val (p.2 i) - f.val (p.1 i))) =
      fun p => ⨆ f : F₀, 𝔼 i, (f.val (p.2 i) - f.val (p.1 i)) := funext fun p =>
    ciSup_eq_of_subset_tendsto hsub (fun g => 𝔼 i, (g (p.2 i) - g (p.1 i)))
      fun f hf => by
        obtain ⟨u, hu, htend⟩ := hseq f hf
        refine ⟨u, hu, ?_⟩
        simp only [Fintype.expect_eq_sum_div_card]
        exact (tendsto_finsetSum _ fun i _ => (htend (p.2 i)).sub (htend (p.1 i))).div_const _
  rw [heq]
  refine Measurable.iSup fun f : F₀ => ?_
  simp only [Fintype.expect_eq_sum_div_card]
  exact (Finset.measurable_sum _ fun i _ =>
    ((hmeas f.val (hsub f.property)).comp ((measurable_pi_apply i).comp measurable_snd)).sub
      ((hmeas f.val (hsub f.property)).comp
        ((measurable_pi_apply i).comp measurable_fst))).div_const _

omit [MeasurableSpace Z] in
/-- Pointwise bound on the double-sample supremum for a uniformly bounded class. -/
private theorem abs_ciSup_expect_sub_le {m : ℕ} {F : Set (Z → ℝ)} {B : ℝ}
    (hbdd : ∀ f ∈ F, ∀ z, |f z| ≤ B) (p : (Fin m → Z) × (Fin m → Z)) :
    |⨆ f : F, 𝔼 i, (f.val (p.2 i) - f.val (p.1 i))| ≤ 2 * max B 0 := by
  refine abs_ciSup_le_of_forall_abs_le (by positivity) fun f => (Finset.abs_expect_le _ _).trans ?_
  rcases m.eq_zero_or_pos with rfl | hm
  · simp only [Finset.univ_eq_empty, Finset.expect_empty]
    positivity
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.expect_le Finset.univ_nonempty fun i _ =>
      (abs_sub _ _).trans (by linarith [(hbdd f.val f.property (p.2 i)).trans (le_max_left B 0),
        (hbdd f.val f.property (p.1 i)).trans (le_max_left B 0)])

/-- Integrability of the double-sample supremum on `μ^m × μ^m`. -/
private theorem integrable_ciSup_expect_sub_prod (μ : Measure Z) [IsProbabilityMeasure μ]
    {m : ℕ} {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F) {B : ℝ}
    (hbdd : ∀ f ∈ F, ∀ z, |f z| ≤ B) :
    Integrable (fun p : (Fin m → Z) × (Fin m → Z) =>
      ⨆ f : F, 𝔼 i, (f.val (p.2 i) - f.val (p.1 i)))
      ((Measure.pi fun _ : Fin m => μ).prod (Measure.pi fun _ : Fin m => μ)) :=
  Integrable.of_bound (measurable_ciSup_expect_sub_prod hsep).aestronglyMeasurable
    (2 * max B 0) (Eventually.of_forall fun p => by
      simpa only [Real.norm_eq_abs] using abs_ciSup_expect_sub_le hbdd p)

/-- **Measurable symmetrization** [ShalevShwartzBenDavid2014, Lemma 26.2, p. 376;
MohriRostamizadehTalwalkar2018, (3.8)-(3.13)]: for any probability measure `μ` on an arbitrary
measurable space `Z`, sample size `m > 0`, and uniformly bounded pointwise separable class
`F : Set (Z → ℝ)`, the expected worst-case deviation between population and empirical means is at
most twice the population Rademacher complexity. -/
theorem integral_ciSup_sub_expect_le_two_mul_measureRademacherComplexity
    (μ : Measure Z) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F) {B : ℝ}
    (hbdd : ∀ f ∈ F, ∀ z, |f z| ≤ B) :
    ∫ S : Fin m → Z, (⨆ f : F, (∫ z, f.val z ∂μ - 𝔼 i, f.val (S i)))
        ∂Measure.pi (fun _ : Fin m => μ) ≤
      2 * measureRademacherComplexity μ F m := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp [measureRademacherComplexity_empty]
  have : Nonempty F := hne.to_subtype
  set ν := Measure.pi (fun _ : Fin m => μ)
  set G := fun p : (Fin m → Z) × (Fin m → Z) => ⨆ f : F, 𝔼 i, (f.val (p.2 i) - f.val (p.1 i))
  have hG_int : Integrable G (ν.prod ν) := integrable_ciSup_expect_sub_prod μ hsep hbdd
  have hR_int := hsep.integrable_empiricalRademacherComplexity μ (m := m) hbdd
  have hR_proj {π : (Fin m → Z) × (Fin m → Z) → Fin m → Z} (hπ : MeasurePreserving π (ν.prod ν) ν) :
      Integrable (fun p => empiricalRademacherComplexity F (π p)) (ν.prod ν) :=
    hπ.integrable_comp_of_integrable hR_int
  calc ∫ S, (⨆ f : F, (∫ z, f.val z ∂μ - 𝔼 i, f.val (S i))) ∂ν
      ≤ ∫ p, G p ∂(ν.prod ν) := by
        rw [integral_prod _ hG_int]
        refine integral_mono_ae (hsep.integrable_ciSup_integral_sub_expect μ hbdd)
          hG_int.integral_prod_left (hG_int.prod_right_ae.mono fun S hGS => ciSup_le fun f => ?_)
        have hf_int := integrable_expect_eval μ (m := m) (hsep.integrable hbdd f.property)
        rw [show ∫ z, f.val z ∂μ - 𝔼 i, f.val (S i) =
            ∫ S', (𝔼 i, f.val (S' i) - 𝔼 i, f.val (S i)) ∂ν by
          rw [integral_sub hf_int (integrable_const _),
            integral_expect_eq_integral μ hm (hsep.integrable hbdd f.property), integral_const]
          simp]
        exact integral_mono (hf_int.sub (integrable_const _)) hGS fun S' => by
          dsimp only [Pi.sub_apply, G]
          rw [← Finset.expect_sub_distrib]
          exact le_ciSup (bddAbove_range_expect_sub hbdd (S, S')) f
    _ = ∫ p, (𝔼 σ : Fin m → Bool, G (swapSamples σ p)) ∂(ν.prod ν) := by
        simp only [Fintype.expect_eq_sum_div_card]
        rw [integral_div, integral_finsetSum Finset.univ (f := fun σ p => G (swapSamples σ p))
          fun σ _ => (measurePreserving_swapSamples μ σ).integrable_comp_of_integrable hG_int,
          Finset.sum_congr rfl fun σ _ => integral_comp_measurePreserving
            (measurePreserving_swapSamples μ σ) hG_int.aestronglyMeasurable,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact (mul_div_cancel_left₀ _ (by positivity)).symm
    _ ≤ ∫ p, (empiricalRademacherComplexity F p.2 + empiricalRademacherComplexity F p.1)
          ∂(ν.prod ν) := integral_mono (by
            simp only [Fintype.expect_eq_sum_div_card]
            exact (integrable_finsetSum _ fun σ _ =>
              (measurePreserving_swapSamples μ σ).integrable_comp_of_integrable hG_int).div_const _)
          ((hR_proj measurePreserving_snd).add (hR_proj measurePreserving_fst)) fun p => by
        refine (Finset.expect_le_expect
          (g := fun σ => (⨆ f : F, 𝔼 i, signVal (σ i) * f.val (p.2 i)) +
            ⨆ f : F, 𝔼 i, signVal (!σ i) * f.val (p.1 i))
          fun σ _ => ciSup_le fun f => ?_).trans_eq ?_
        · have hterm (i : Fin m) : f.val ((swapSamples σ p).2 i) - f.val ((swapSamples σ p).1 i) =
              signVal (σ i) * f.val (p.2 i) + signVal (!σ i) * f.val (p.1 i) := by
            cases h : σ i <;> simp [fst_swapSamples_apply, snd_swapSamples_apply, h] <;> ring
          simp_rw [hterm, Finset.expect_add_distrib]
          have hb (S : Fin m → Z) (τ : Fin m → Bool) := bddAbove_range_expect_signVal_mul
            (fun (g : F) i => g.val (S i)) (fun g _ => hbdd g.val g.property _) τ
          exact add_le_add (le_ciSup (hb p.2 σ) f) (le_ciSup (hb p.1 fun i => !σ i) f)
        · rw [Finset.expect_add_distrib, empiricalRademacherComplexity_def,
            empiricalRademacherComplexity_def, rademacherAverage_def, rademacherAverage_def]
          congr 1
          exact Fintype.expect_equiv (Function.Involutive.toPerm (fun (σ : Fin m → Bool) i => !σ i)
            fun _ => funext fun _ => Bool.not_not _) _ _ fun _ => rfl
    _ = 2 * measureRademacherComplexity μ F m := by
        rw [integral_add (hR_proj measurePreserving_snd) (hR_proj measurePreserving_fst),
          integral_comp_measurePreserving measurePreserving_snd hR_int.aestronglyMeasurable,
          integral_comp_measurePreserving measurePreserving_fst hR_int.aestronglyMeasurable,
          ← measureRademacherComplexity_def, two_mul]

/-- **Expected ERM excess risk** [ShalevShwartzBenDavid2014, Theorem 26.3, p. 377]: for a
uniformly bounded pointwise separable class `F`, sample size `m > 0`, and any empirical risk
minimizer `A` choosing `A S ∈ F`, the expected excess risk over any comparator `f₀ ∈ F` is at most
`2 R_m(F)`. If `S ↦ ∫ z, A S z ∂μ` is not integrable, the Bochner integral is `0 ≤ 2 R_m(F)`. -/
theorem integral_sub_le_two_mul_measureRademacherComplexity_of_isERM
    (μ : Measure Z) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F) {B : ℝ}
    (hbdd : ∀ f ∈ F, ∀ z, |f z| ≤ B) {A : (Fin m → Z) → Z → ℝ}
    (hA_mem : ∀ S, A S ∈ F) (hA_min : ∀ S, ∀ f ∈ F, 𝔼 i, A S (S i) ≤ 𝔼 i, f (S i))
    {f₀ : Z → ℝ} (hf₀ : f₀ ∈ F) :
    ∫ S : Fin m → Z, (∫ z, A S z ∂μ - ∫ z, f₀ z ∂μ) ∂Measure.pi (fun _ : Fin m => μ) ≤
      2 * measureRademacherComplexity μ F m := by
  set ν := Measure.pi (fun _ : Fin m => μ)
  by_cases hA_int : Integrable (fun S : Fin m → Z => ∫ z, A S z ∂μ) ν
  · have hf₀_emp_int := integrable_expect_eval μ (m := m) (hsep.integrable hbdd hf₀)
    have hEq : ∫ S, (∫ z, A S z ∂μ - ∫ z, f₀ z ∂μ) ∂ν =
        ∫ S, (∫ z, A S z ∂μ - 𝔼 i, f₀ (S i)) ∂ν := by
      rw [integral_sub hA_int (integrable_const _), integral_sub hA_int hf₀_emp_int,
        integral_const, integral_expect_eq_integral μ hm (hsep.integrable hbdd hf₀)]
      simp
    rw [hEq]
    refine (integral_mono (hA_int.sub hf₀_emp_int)
      (hsep.integrable_ciSup_integral_sub_expect μ hbdd) fun S => ?_).trans
      (integral_ciSup_sub_expect_le_two_mul_measureRademacherComplexity μ hm hsep hbdd)
    have hsup := le_ciSup (bddAbove_range_integral_sub_expect μ hbdd S) ⟨A S, hA_mem S⟩
    have hmin := hA_min S f₀ hf₀
    change ∫ z, A S z ∂μ - 𝔼 i, f₀ (S i) ≤ _
    dsimp only at hsup
    linarith
  · have hsub_not : ¬ Integrable (fun S : Fin m → Z => ∫ z, A S z ∂μ - ∫ z, f₀ z ∂μ) ν := by
      intro h
      exact hA_int ((h.add (integrable_const (∫ z, f₀ z ∂μ))).congr
        (Eventually.of_forall fun S => sub_add_cancel _ _))
    rw [integral_undef hsub_not]
    exact mul_nonneg zero_le_two (measureRademacherComplexity_nonneg μ hbdd m)

end Symmetrization

/-! ### High-probability generalization and ERM bounds on `Measure.pi` -/

section Generalization

variable {Z : Type*} [MeasurableSpace Z]

/-- Bounded differences for the empirical-process supremum of an `[a, b]`-bounded class. -/
private theorem hasBoundedDifferences_ciSup_integral_sub_expect (μ : Measure Z)
    [IsProbabilityMeasure μ] {m : ℕ} {F : Set (Z → ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc a b) :
    Probability.HasBoundedDifferences
      (fun S : Fin m → Z => ⨆ f : F, (∫ z, f.val z ∂μ - 𝔼 i, f.val (S i)))
      fun _ => (b - a) / m :=
  Probability.HasBoundedDifferences.ciSup
    (fun _ => div_nonneg (sub_nonneg.2 hab) (Nat.cast_nonneg m))
    (fun f => by
      simpa only [Fintype.card_fin] using
        (Probability.hasBoundedDifferences_expect_coord_of_mem_Icc
          (score := fun _ : Fin m => f.val) fun _ z => hF f.val f.property z).const_sub _)
    (bddAbove_range_integral_sub_expect μ fun f hf z =>
      abs_le_max_abs_abs (hF f hf z).1 (hF f hf z).2)

/-- **Population Rademacher generalization bound on `Measure.pi`**
[ShalevShwartzBenDavid2014, Theorem 26.5(1), p. 378; MohriRostamizadehTalwalkar2018, Theorem 3.3,
(3.3)]: for a pointwise separable class `F` with values in `[a, b]`, sample size `m > 0`, and
`δ > 0`, with probability at least `1 - δ` over `m` independent draws from `μ`, every `f ∈ F`
satisfies `∫ f ∂μ ≤ Ê_S f + 2 R_m(F) + (b - a) √(log (1 / δ) / (2 m))`. -/
theorem measureRademacherComplexity_generalization_bound (μ : Measure Z) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F) {a b : ℝ}
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc a b) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ f ∈ F, 𝔼 i, f (S i) + 2 * measureRademacherComplexity μ F m +
        (b - a) * √(Real.log (1 / δ) / (2 * m)) < ∫ z, f z ∂μ} ≤ δ := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp [hδ.le]
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hab : a ≤ b := (hF f₀ hf₀ z₀).1.trans (hF f₀ hf₀ z₀).2
  have hB : ∀ f ∈ F, ∀ z, |f z| ≤ max |a| |b| := fun f hf z =>
    abs_le_max_abs_abs (hF f hf z).1 (hF f hf z).2
  set Φ : (Fin m → Z) → ℝ := fun S => ⨆ f : F, (∫ z, f.val z ∂μ - 𝔼 i, f.val (S i))
  have htail := Probability.measureReal_gt_integral_add_sqrt_of_const_boundedDifferences_pi
    (μ := fun _ : Fin m => μ) hm
    (hsep.measurable_ciSup_integral_sub_expect μ hB)
    (hasBoundedDifferences_ciSup_integral_sub_expect μ hab hF) hδ
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne')] at htail
  have hmean := integral_ciSup_sub_expect_le_two_mul_measureRademacherComplexity μ hm hsep hB
  refine (measureReal_mono ?_).trans htail
  rintro S ⟨f, hf, hlt⟩
  have hsup := le_ciSup (bddAbove_range_integral_sub_expect μ hB S) ⟨f, hf⟩
  dsimp only at hsup
  change (∫ w, Φ w ∂Measure.pi fun _ : Fin m => μ) +
    (b - a) * √(Real.log (1 / δ) / (2 * m)) < Φ S
  linarith

/-- Lower tail of `empiricalRademacherComplexity F` on `Measure.pi`: the empirical complexity falls
below `R_m(F) - (b - a) √(log (1 / δ) / (2 m))` with probability at most `δ`. -/
private theorem measureReal_empiricalRademacherComplexity_lt_le (μ : Measure Z)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {F : Set (Z → ℝ)}
    (hsep : IsPointwiseSeparable F) {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc a b) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | empiricalRademacherComplexity F S <
        measureRademacherComplexity μ F m - (b - a) * √(Real.log (1 / δ) / (2 * m))} ≤ δ := by
  have htail := Probability.measureReal_gt_integral_add_sqrt_of_const_boundedDifferences_pi
    (μ := fun _ : Fin m => μ) hm
    hsep.measurable_empiricalRademacherComplexity.neg
    (hasBoundedDifferences_empiricalRademacherComplexity (m := m) hab hF).neg hδ
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne'), integral_neg',
    ← measureRademacherComplexity_def] at htail
  refine (measureReal_mono ?_).trans htail
  intro S hS
  change -measureRademacherComplexity μ F m +
    (b - a) * √(Real.log (1 / δ) / (2 * m)) < -empiricalRademacherComplexity F S
  linarith [show empiricalRademacherComplexity F S <
    measureRademacherComplexity μ F m - (b - a) * √(Real.log (1 / δ) / (2 * m)) from hS]

/-- **Data-dependent Rademacher generalization bound on `Measure.pi`**
[ShalevShwartzBenDavid2014, Theorem 26.5(2), p. 378; MohriRostamizadehTalwalkar2018, Theorem 3.3,
(3.4)]: for a pointwise separable class `F` with values in `[a, b]`, sample size `m > 0`, and
`δ > 0`, with probability at least `1 - δ`, every `f ∈ F` satisfies
`∫ f ∂μ ≤ Ê_S f + 2 R̂_S(F) + 3 (b - a) √(log (2 / δ) / (2 m))`. -/
theorem empiricalRademacherComplexity_generalization_bound_measure (μ : Measure Z)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {F : Set (Z → ℝ)}
    (hsep : IsPointwiseSeparable F) {a b : ℝ} (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc a b)
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ f ∈ F, 𝔼 i, f (S i) + 2 * empiricalRademacherComplexity F S +
        3 * ((b - a) * √(Real.log (2 / δ) / (2 * m))) < ∫ z, f z ∂μ} ≤ δ := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp [hδ.le]
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hab : a ≤ b := (hF f₀ hf₀ z₀).1.trans (hF f₀ hf₀ z₀).2
  have h1 := measureRademacherComplexity_generalization_bound μ hm hsep hF (half_pos hδ)
  have h2 := measureReal_empiricalRademacherComplexity_lt_le μ hm hsep hab hF (half_pos hδ)
  rw [one_div_div] at h1 h2
  set ε := (b - a) * √(Real.log (2 / δ) / (2 * m))
  refine (measureReal_mono (s₂ :=
    {S | ∃ f ∈ F, 𝔼 i, f (S i) + 2 * measureRademacherComplexity μ F m + ε < ∫ z, f z ∂μ} ∪
    {S | empiricalRademacherComplexity F S < measureRademacherComplexity μ F m - ε})
    ?_).trans ((measureReal_union_le _ _).trans (by linarith [h1, h2]))
  rintro S ⟨f, hf, hlt⟩
  by_contra hS
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hS
  linarith [hS.1 f hf, hS.2]

/-- Single-function Hoeffding upper tail on `Measure.pi`: the empirical mean of an `[a, b]`-valued
measurable function exceeds its population mean by `(b - a) √(log (1 / δ) / (2 m))` with
probability at most `δ`. -/
private theorem measureReal_expect_gt_integral_add_sqrt_le (μ : Measure Z) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) {f : Z → ℝ} (hf_meas : Measurable f) {a b : ℝ}
    (hf : ∀ z, f z ∈ Set.Icc a b) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∫ z, f z ∂μ + (b - a) * √(Real.log (1 / δ) / (2 * m)) < 𝔼 i, f (S i)} ≤ δ := by
  have hmeas : Measurable (fun S : Fin m → Z => 𝔼 i, f (S i)) := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact (Finset.measurable_sum _ fun i _ => hf_meas.comp (measurable_pi_apply i)).div_const _
  have hdiff : Probability.HasBoundedDifferences (fun S : Fin m → Z => 𝔼 i, f (S i))
      fun _ => (b - a) / m := by
    simpa only [Fintype.card_fin] using
      Probability.hasBoundedDifferences_expect_coord_of_mem_Icc
        (score := fun _ : Fin m => f) fun _ z => hf z
  have htail := Probability.measureReal_gt_integral_add_sqrt_of_const_boundedDifferences_pi
    (μ := fun _ : Fin m => μ) hm hmeas hdiff hδ
  have hint : Integrable f μ := Integrable.of_bound hf_meas.aestronglyMeasurable (max |a| |b|)
    (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using abs_le_max_abs_abs (hf z).1 (hf z).2)
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne'),
    integral_expect_eq_integral μ hm hint] at htail
  exact htail

omit [MeasurableSpace Z] in
/-- Upgrading a fixed-comparator high-probability excess-risk bound to all comparators
simultaneously without assuming infimum attainment or measurability of the learner, using
continuity from below (`Monotone.measure_iUnion`). -/
private theorem measureReal_exists_lt_of_forall_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {F : Set (Z → ℝ)} (hFne : F.Nonempty)
    (v : (Z → ℝ) → ℝ) (hbdd : BddBelow (Set.range fun f : F => v f.val)) (g : Ω → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hcomp : ∀ f ∈ F, ν.real {S | v f < g S} ≤ δ) :
    ν.real {S | ∃ f ∈ F, v f < g S} ≤ δ := by
  have : Nonempty F := hFne.to_subtype
  set I := ⨅ f : F, v f.val
  let E : ℕ → Set Ω := fun n => {S | I + 1 / ((n : ℝ) + 1) < g S}
  have hmono : Monotone E := fun m n hmn S hS => by
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    change I + 1 / ((n : ℝ) + 1) < g S
    linarith [show I + 1 / ((m : ℝ) + 1) < g S from hS]
  have hunion : {S | ∃ f ∈ F, v f < g S} = ⋃ n : ℕ, E n := by
    ext S
    simp only [mem_ofPred_eq, mem_iUnion, E]
    constructor
    · rintro ⟨f, hf, hlt⟩
      have hI : I < g S := (ciInf_le hbdd ⟨f, hf⟩).trans_lt hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hI)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      obtain ⟨f, hf⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right I
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      exact ⟨f.val, f.property, hf.trans hn⟩
  have hle_enn (n : ℕ) : ν (E n) ≤ ENNReal.ofReal δ := by
    obtain ⟨f, hf⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right I
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    have hsub : E n ⊆ {S | v f.val < g S} := fun S hS => hf.trans hS
    have hreal : ν.real (E n) ≤ δ := (measureReal_mono hsub).trans (hcomp f.val f.property)
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top ν (E n)) hδ).2 hreal
  rw [hunion, measureReal_def, hmono.measure_iUnion]
  exact ENNReal.toReal_le_of_le_ofReal hδ (iSup_le hle_enn)

/-- **Population ERM excess-risk bound on `Measure.pi`**
[ShalevShwartzBenDavid2014, Theorem 26.5(3), p. 378]: for a pointwise separable `[a, b]`-bounded
class `F`, sample size `m > 0`, `δ > 0`, and any empirical risk minimizer `A` choosing `A S ∈ F`,
with probability at least `1 - δ`, every comparator `f ∈ F` satisfies
`∫ A S ∂μ ≤ ∫ f ∂μ + 2 R_m(F) + (b - a) √(2 log (2 / δ) / m)`. Neither measurability of `A` nor
attainment of `⨅ f ∈ F, ∫ f ∂μ` is required. -/
theorem measureRademacherComplexity_erm_bound (μ : Measure Z) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F) {a b : ℝ}
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc a b) {A : (Fin m → Z) → Z → ℝ}
    (hA_mem : ∀ S, A S ∈ F) (hA_min : ∀ S, ∀ f ∈ F, 𝔼 i, A S (S i) ≤ 𝔼 i, f (S i))
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ f ∈ F, ∫ z, f z ∂μ + 2 * measureRademacherComplexity μ F m +
        (b - a) * √(2 * Real.log (2 / δ) / m) < ∫ z, A S z ∂μ} ≤ δ := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp [hδ.le]
  have hε : √(2 * Real.log (2 / δ) / m) = 2 * √(Real.log (1 / (δ / 2)) / (2 * m)) := by
    rw [one_div_div, show 2 * Real.log (2 / δ) / m = 2 ^ 2 * (Real.log (2 / δ) / (2 * m)) by
      field_simp, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hgoal := measureReal_exists_lt_of_forall_le (Measure.pi fun _ : Fin m => μ) hne
    (fun f => ∫ z, f z ∂μ) (bddBelow_range_integral μ hsep hF)
    (fun S => ∫ z, A S z ∂μ - 2 * measureRademacherComplexity μ F m -
      (b - a) * √(2 * Real.log (2 / δ) / m)) hδ.le fun f₀ hf₀ => by
    have h1 := measureRademacherComplexity_generalization_bound μ hm hsep hF (half_pos hδ)
    have h2 := measureReal_expect_gt_integral_add_sqrt_le μ hm (hsep.measurable hf₀)
      (hF f₀ hf₀) (half_pos hδ)
    refine (measureReal_mono (s₂ :=
      {S | ∃ f ∈ F, 𝔼 i, f (S i) + 2 * measureRademacherComplexity μ F m +
        (b - a) * √(Real.log (1 / (δ / 2)) / (2 * m)) < ∫ z, f z ∂μ} ∪
      {S | ∫ z, f₀ z ∂μ + (b - a) * √(Real.log (1 / (δ / 2)) / (2 * m)) < 𝔼 i, f₀ (S i)})
      ?_).trans ((measureReal_union_le _ _).trans (by linarith [h1, h2]))
    intro S hS
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hS hnot
    rw [hε] at hS
    linarith [hnot.1 (A S) (hA_mem S), hnot.2, hA_min S f₀ hf₀]
  refine (measureReal_mono ?_).trans hgoal
  rintro S ⟨f, hf, hlt⟩
  exact ⟨f, hf, by linarith⟩

/-- **Data-dependent ERM excess-risk bound on `Measure.pi`**
[ShalevShwartzBenDavid2014, Theorem 26.5(3), p. 378]: for a pointwise separable `[a, b]`-bounded
class `F`, sample size `m > 0`, `δ > 0`, and any empirical risk minimizer `A` choosing `A S ∈ F`,
with probability at least `1 - δ`, every comparator `f ∈ F` satisfies
`∫ A S ∂μ ≤ ∫ f ∂μ + 2 R̂_S(F) + 4 (b - a) √(log (3 / δ) / (2 m))`. -/
theorem empiricalRademacherComplexity_erm_bound_measure (μ : Measure Z) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F) {a b : ℝ}
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc a b) {A : (Fin m → Z) → Z → ℝ}
    (hA_mem : ∀ S, A S ∈ F) (hA_min : ∀ S, ∀ f ∈ F, 𝔼 i, A S (S i) ≤ 𝔼 i, f (S i))
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ f ∈ F, ∫ z, f z ∂μ + 2 * empiricalRademacherComplexity F S +
        4 * ((b - a) * √(Real.log (3 / δ) / (2 * m))) < ∫ z, A S z ∂μ} ≤ δ := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨f₁, hf₁⟩
  · simp [hδ.le]
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hab : a ≤ b := (hF f₁ hf₁ z₀).1.trans (hF f₁ hf₁ z₀).2
  have hδ3 : 0 < δ / 3 := by positivity
  set ε := (b - a) * √(Real.log (3 / δ) / (2 * m))
  have h1 := measureRademacherComplexity_generalization_bound μ hm hsep hF hδ3
  have h2 := measureReal_empiricalRademacherComplexity_lt_le μ hm hsep hab hF hδ3
  rw [one_div_div] at h1 h2
  have hgoal := measureReal_exists_lt_of_forall_le (Measure.pi fun _ : Fin m => μ) ⟨f₁, hf₁⟩
    (fun f => ∫ z, f z ∂μ) (bddBelow_range_integral μ hsep hF)
    (fun S => ∫ z, A S z ∂μ - 2 * empiricalRademacherComplexity F S - 4 * ε) hδ.le fun f₀ hf₀ => by
    have h3 := measureReal_expect_gt_integral_add_sqrt_le μ hm (hsep.measurable hf₀)
      (hF f₀ hf₀) hδ3
    rw [one_div_div] at h3
    set E₁ : Set (Fin m → Z) :=
      {S | ∃ f ∈ F, 𝔼 i, f (S i) + 2 * measureRademacherComplexity μ F m + ε < ∫ z, f z ∂μ}
    set E₂ : Set (Fin m → Z) :=
      {S | empiricalRademacherComplexity F S < measureRademacherComplexity μ F m - ε}
    set E₃ : Set (Fin m → Z) := {S | ∫ z, f₀ z ∂μ + ε < 𝔼 i, f₀ (S i)}
    have hsub : {S | ∫ z, f₀ z ∂μ < ∫ z, A S z ∂μ - 2 * empiricalRademacherComplexity F S - 4 * ε}
        ⊆ (E₁ ∪ E₂) ∪ E₃ := by
      intro S hS
      by_contra hnot
      simp only [E₁, E₂, E₃, Set.mem_union, mem_ofPred_eq, not_or, not_exists, not_and,
        not_lt] at hS hnot
      linarith [hnot.1.1 (A S) (hA_mem S), hnot.1.2, hnot.2, hA_min S f₀ hf₀]
    calc (Measure.pi fun _ : Fin m => μ).real
          {S | ∫ z, f₀ z ∂μ < ∫ z, A S z ∂μ - 2 * empiricalRademacherComplexity F S - 4 * ε}
        ≤ (Measure.pi fun _ : Fin m => μ).real ((E₁ ∪ E₂) ∪ E₃) := measureReal_mono hsub
      _ ≤ (Measure.pi fun _ : Fin m => μ).real (E₁ ∪ E₂) +
            (Measure.pi fun _ : Fin m => μ).real E₃ := measureReal_union_le _ _
      _ ≤ (Measure.pi fun _ : Fin m => μ).real E₁ + (Measure.pi fun _ : Fin m => μ).real E₂ +
            (Measure.pi fun _ : Fin m => μ).real E₃ :=
          add_le_add (measureReal_union_le E₁ E₂) le_rfl
      _ ≤ δ := by linarith [h1, h2, h3]
  refine (measureReal_mono ?_).trans hgoal
  rintro S ⟨f, hf, hlt⟩
  exact ⟨f, hf, by linarith⟩

/-- **Finite-class Rademacher generalization bound on `Measure.pi`**: for a finite class of
measurable `[0, 1]`-valued functions on an arbitrary probability space, Massart's lemma yields
`∫ f ∂μ ≤ Ê_S f + 2 √(2 log |F| / m) + √(log (1 / δ) / (2 m))` with probability at least `1 - δ`
[MohriRostamizadehTalwalkar2018, Theorems 3.3 and 3.7]. -/
theorem measureRademacher_generalization_bound_of_finset (μ : Measure Z) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) {F : Finset (Z → ℝ)} (hmeas : ∀ f ∈ F, Measurable f)
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc 0 1) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ f ∈ F, 𝔼 i, f (S i) + 2 * √(2 * Real.log F.card / m) +
        √(Real.log (1 / δ) / (2 * m)) < ∫ z, f z ∂μ} ≤ δ := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp [hδ.le]
  have hsep : IsPointwiseSeparable (F : Set (Z → ℝ)) :=
    IsPointwiseSeparable.of_countable F.countable_toSet fun f hf => hmeas f hf
  have hR : measureRademacherComplexity μ (F : Set (Z → ℝ)) m ≤ √(2 * Real.log F.card / m) := by
    simpa only [one_mul] using measureRademacherComplexity_le_of_finset μ hFne
      (fun f hf z => abs_le.2 ⟨by linarith [(hF f hf z).1], (hF f hf z).2⟩) hm
  refine (measureReal_mono ?_).trans
    (measureRademacherComplexity_generalization_bound μ hm hsep
      (F := (F : Set (Z → ℝ))) (fun f hf => hF f hf) hδ)
  rintro S ⟨f, hf, hlt⟩
  refine ⟨f, hf, ?_⟩
  rw [sub_zero, one_mul]
  linarith

end Generalization

/-! ### Inline non-vacuity and automation witnesses -/

-- Non-vacuity witness on uncountable `ℝ`: a countable class of measurable step functions is
-- pointwise separable.
private example :
    IsPointwiseSeparable
      ((fun q : ℚ => fun x : ℝ => if x ≤ (q : ℝ) then (1 : ℝ) else 0) '' Set.univ) :=
  IsPointwiseSeparable.of_countable ((Set.to_countable _).image _) <| by
    rintro _ ⟨q, -, rfl⟩
    exact measurable_const.ite measurableSet_Iic measurable_const

-- Automation API witness: all four scoped `simp`/`grind` rules (`isPointwiseSeparable_empty`,
-- `measureRademacherComplexity_empty`, `measureRademacherComplexity_singleton`, and
-- `measureRademacherComplexity_toMeasure`) fire end-to-end without manual unfolding.
private example (μ : Measure ℝ) (m : ℕ) (D : PMF Bool) (F : Set (Bool → ℝ)) :
    IsPointwiseSeparable (∅ : Set (ℝ → ℝ)) ∧
      measureRademacherComplexity μ (∅ : Set (ℝ → ℝ)) m = 0 ∧
      measureRademacherComplexity μ ({fun x : ℝ => x} : Set (ℝ → ℝ)) m = 0 ∧
      measureRademacherComplexity D.toMeasure F m = rademacherComplexity D F m := by
  grind

end Cslib.MachineLearning
