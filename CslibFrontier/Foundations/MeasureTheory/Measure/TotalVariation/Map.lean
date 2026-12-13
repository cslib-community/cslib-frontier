/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, full-L1 total variation under measurable maps)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# Total variation under measurable maps and on events

## Main results

* `Cslib.ForMathlib.MeasureTheory.etvDist_map_le`: a measurable map contracts extended total
  variation.
* `Cslib.ForMathlib.MeasureTheory.tvDist_map_le`: the corresponding real-valued inequality.
* `Cslib.ForMathlib.MeasureTheory.abs_measureReal_sub_le_tvDist_div_two`: for probability
  measures, every measurable event satisfies `|μ.real s - ν.real s| ≤ tvDist μ ν / 2`.

The map inequalities allow finite measures with different total masses. The existing full-L1
convention is preserved: the distance between probability measures lies in `[0, 2]`.

## References

These are measure-level consequences of Mathlib's `VectorMeasure.variation_map_le`,
`VectorMeasure.norm_measure_le_variation`, and the existing signed-measure definition of total
variation. No new distance is defined.
-/

public section

open MeasureTheory

namespace Cslib.ForMathlib.MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Measurable postprocessing cannot increase the extended total variation of finite measures.
No equal-mass or probability assumption is required. -/
theorem etvDist_map_le {f : X → Y} (hf : Measurable f) :
    etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν := by
  have hmap : (μ.map f).toSignedMeasure - (ν.map f).toSignedMeasure =
      (μ.toSignedMeasure - ν.toSignedMeasure).map f := by
    ext s hs
    rw [Measure.toSignedMeasure_sub_apply hs, VectorMeasure.map_apply _ hf hs,
      Measure.toSignedMeasure_sub_apply (hf hs)]
    simp only [Measure.real, Measure.map_apply hf hs]
  simp only [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
  rw [hmap]
  exact (VectorMeasure.variation_map_le Set.univ).trans_eq
    (by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ])

/-- Measurable postprocessing cannot increase the full-L1 distance of finite measures.
Finiteness prevents the real-valued distance from hiding an infinite extended distance. -/
theorem tvDist_map_le {f : X → Y} (hf : Measurable f) :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν :=
  ENNReal.toReal_mono (etvDist_ne_top μ ν) (etvDist_map_le μ ν hf)

/-- For probability measures, every measurable event `s` satisfies
`|μ.real s - ν.real s| ≤ tvDist μ ν / 2` (in Mathlib's full-L1 convention `tvDist ∈ [0, 2]`). -/
theorem abs_measureReal_sub_le_tvDist_div_two
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set X} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ tvDist μ ν / 2 := by
  let σ : SignedMeasure X := μ.toSignedMeasure - ν.toSignedMeasure
  have hfin : IsFiniteMeasure σ.variation := by
    have hlt := etvDist_lt_top μ ν
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist] at hlt
    exact ⟨hlt⟩
  have htv : σ.variation.real Set.univ = tvDist μ ν := by
    simp only [tvDist, etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist, Measure.real, σ]
  have h1 : |μ.real s - ν.real s| ≤ σ.variation.real s := by
    simpa only [σ, Measure.toSignedMeasure_sub_apply hs, Real.norm_eq_abs] using
      VectorMeasure.norm_measure_le_variation (μ := σ) (E := s) (measure_ne_top _ _)
  have h2 : |μ.real s - ν.real s| ≤ σ.variation.real sᶜ := by
    have h := VectorMeasure.norm_measure_le_variation (μ := σ) (E := sᶜ) (measure_ne_top _ _)
    rw [Measure.toSignedMeasure_sub_apply hs.compl, Real.norm_eq_abs,
      probReal_compl_eq_one_sub hs, probReal_compl_eq_one_sub hs,
      sub_sub_sub_cancel_left, abs_sub_comm] at h
    exact h
  have hadd := measureReal_add_measureReal_compl (μ := σ.variation) hs
  linarith

end Cslib.ForMathlib.MeasureTheory
