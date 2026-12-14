/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Finite mixtures of pushforwards of a probability measure

## Main definitions

* `weightedImage` averages the pushforwards of a probability measure under finitely many maps.
* `randomImage` bundles the continuous operation on laws when the maps are continuous.

## Main results

* `weightedImage_apply` and `randomImage_apply` compute the probability of a measurable event.
* `integral_weightedImage` and `integral_randomImage` average continuous observables on a compact
  target over the choices of map.
-/

public noncomputable section

open scoped NNReal BigOperators

namespace MeasureTheory.ProbabilityMeasure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]
  {I : Type*} [Fintype I]

/-- A weighted mixture of Mathlib pushforwards. The event formula below assumes measurable maps. -/
def weightedImage (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → X → Y)
    (μ : ProbabilityMeasure X) : ProbabilityMeasure Y := by
  let m : FiniteMeasure Y := ∑ i, w i • (μ.map (f i)).toFiniteMeasure
  have hm : m.mass = 1 := by simpa [m, FiniteMeasure.mass, sum_apply] using hw
  exact ⟨m, isProbabilityMeasure_iff_real.2 (by simpa using! hm)⟩

omit [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y] in
/-- The underlying measure of a finite random image. -/
theorem weightedImage_toMeasure (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → X → Y)
    (μ : ProbabilityMeasure X) :
    (weightedImage w hw f μ : Measure Y) = ∑ i, w i • (μ : Measure X).map (f i) := by
  change ((∑ i, w i • (μ.map (f i)).toFiniteMeasure : FiniteMeasure Y) : Measure Y) = _
  simp [FiniteMeasure.toMeasure_smul]

/-- Push forward under a finite random choice of continuous map, with fixed probabilities. -/
def randomImage (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → C(X, Y)) :
    C(ProbabilityMeasure X, ProbabilityMeasure Y) := by
  refine ⟨weightedImage w hw (fun i => f i),
    (ProbabilityMeasure.toFiniteMeasure_isEmbedding Y).continuous_iff.mpr ?_⟩
  change Continuous (fun μ : ProbabilityMeasure X =>
    ∑ i, w i • (μ.map (f i)).toFiniteMeasure)
  exact continuous_finsetSum _ fun i _ => (continuous_const (y := w i)).smul
    (ProbabilityMeasure.toFiniteMeasure_continuous.comp (ProbabilityMeasure.continuous_map
      (f i).continuous))

/-- Forgetting continuity of the maps gives the same random image law. -/
theorem randomImage_eq_weightedImage (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → C(X, Y))
    (μ : ProbabilityMeasure X) : randomImage w hw f μ = weightedImage w hw (fun i => f i) μ := by
  unfold randomImage
  rfl

omit [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y] in
/-- Event probabilities after a random measurable map. -/
theorem weightedImage_apply (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → X → Y)
    (hf : ∀ i, Measurable (f i)) (μ : ProbabilityMeasure X) {s : Set Y} (hs : MeasurableSet s) :
    weightedImage w hw f μ s = ∑ i, w i * μ (f i ⁻¹' s) := by
  change (∑ i, w i • (μ.map (f i)).toFiniteMeasure) s = _
  simp [sum_apply, ProbabilityMeasure.map_apply _ (hf _).aemeasurable hs]

/-- On measurable events the random image is the weighted sum of the preimage probabilities. -/
theorem randomImage_apply (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → C(X, Y))
    (μ : ProbabilityMeasure X) {s : Set Y} (hs : MeasurableSet s) :
    randomImage w hw f μ s = ∑ i, w i * μ (f i ⁻¹' s) :=
  weightedImage_apply w hw _ (fun i => (f i).continuous.measurable) μ hs

omit [TopologicalSpace X] [BorelSpace X] in
/-- Integrating a continuous observable after a random pushforward amounts to averaging
its integrals over the individual maps. -/
theorem integral_weightedImage [CompactSpace Y] (w : I → ℝ≥0) (hw : ∑ i, w i = 1)
    (f : I → X → Y) (hf : ∀ i, Measurable (f i)) (μ : ProbabilityMeasure X) (g : C(Y, ℝ)) :
    ∫ y, g y ∂(weightedImage w hw f μ : Measure Y) =
      ∑ i, (w i : ℝ) * ∫ x, g (f i x) ∂(μ : Measure X) := by
  change ∫ y, g y ∂((∑ i, w i • (μ.map (f i)).toFiniteMeasure : FiniteMeasure Y) : Measure Y) = _
  rw [FiniteMeasure.toMeasure_sum]
  simp only [FiniteMeasure.toMeasure_smul,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
  rw [integral_finsetSum_measure (s := Finset.univ)
    (μ := fun i => w i • (μ.map (f i) : Measure Y)) (fun i _ =>
    (g.continuous.integrable_of_hasCompactSupport (μ := (μ.map (f i) : Measure Y))
      (HasCompactSupport.of_compactSpace _)).smul_measure_nnreal)]
  simp only [integral_smul_nnreal_measure, ProbabilityMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable (hf _) g.continuous.stronglyMeasurable,
    NNReal.smul_def, smul_eq_mul]

/-- Integrate a continuous observable against a finite random image of continuous maps. -/
theorem integral_randomImage [CompactSpace Y] (w : I → ℝ≥0) (hw : ∑ i, w i = 1)
    (f : I → C(X, Y)) (μ : ProbabilityMeasure X) (g : C(Y, ℝ)) :
    ∫ y, g y ∂(randomImage w hw f μ : Measure Y) =
      ∑ i, (w i : ℝ) * ∫ x, g (f i x) ∂(μ : Measure X) :=
  integral_weightedImage w hw _ (fun i => (f i).continuous.measurable) μ g

end MeasureTheory.ProbabilityMeasure
