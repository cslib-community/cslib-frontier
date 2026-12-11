/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Map
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Mixture
import CslibFrontier.Probability.PMF
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! Full-L1 total-variation map and mixture tests: strict coarsening, unequal masses, mod-1
postprocessing, sharp weight changes, empty mixtures, and tagged conditional laws. -/

set_option linter.privateModule false

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace CslibFrontierTests.TotalVariation

private theorem atoms_distance : tvDist (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 2 := by
  have h : Measure.dirac (0 : ℝ) ⟂ₘ Measure.dirac (1 : ℝ) :=
    ⟨{1}, measurableSet_singleton _, by simp, by simp⟩
  rw [tvDist_of_mutuallySingular h]
  norm_num

example : tvDist ((Measure.dirac (0 : ℝ)).map (fun _ ↦ (0 : ℝ)))
      ((Measure.dirac (1 : ℝ)).map (fun _ ↦ (0 : ℝ))) = 0 ∧
    tvDist ((2 : ℝ≥0) • Measure.dirac (1 : ℝ)) 0 = 2 ∧
    tvDist (((2 : ℝ≥0) • Measure.dirac (1 : ℝ)).map (fun x ↦ x + 4))
      ((0 : Measure ℝ).map (fun x ↦ x + 4)) ≤ 2 ∧
    etvDist (((2 : ℝ≥0) • Measure.dirac (1 : ℝ)).map (fun x ↦ -x))
      ((0 : Measure ℝ).map (fun x ↦ -x)) ≤ 2 ∧
    tvDist ((Measure.dirac (0 : ℝ)).map (fun x : ℝ ↦ (x : UnitAddCircle)))
      ((Measure.dirac (1 : ℝ)).map (fun x : ℝ ↦ (x : UnitAddCircle))) ≤ 2 := by
  refine ⟨by simp, by simp [tvDist_zero_right, Measure.real], ?_, ?_, ?_⟩
  · have h := Cslib.ForMathlib.MeasureTheory.tvDist_map_le
        ((2 : ℝ≥0) • Measure.dirac (1 : ℝ)) 0
        (show Measurable (fun x : ℝ ↦ x + 4) by fun_prop)
    simpa [tvDist_zero_right, Measure.real] using h
  · have h := Cslib.ForMathlib.MeasureTheory.etvDist_map_le
        ((2 : ℝ≥0) • Measure.dirac (1 : ℝ)) 0
        (show Measurable (fun x : ℝ ↦ -x) by fun_prop)
    simpa using h
  · exact (Cslib.ForMathlib.MeasureTheory.tvDist_map_le (Measure.dirac (0 : ℝ))
      (Measure.dirac (1 : ℝ))
      (f := fun x : ℝ ↦ (x : UnitAddCircle)) (by fun_prop)).trans_eq atoms_distance

example : tvDist (Measure.dirac (0 : ℝ) + Measure.dirac 1)
      (Measure.dirac 1 + Measure.dirac 0) ≤ 4 ∧
    tvDist ((3 : ℝ≥0) • Measure.dirac (0 : ℝ)) ((3 : ℝ≥0) • Measure.dirac (1 : ℝ)) = 6 ∧
    tvDist ((3 : ℝ≥0) • Measure.dirac (0 : ℝ)) ((1 : ℝ≥0) • Measure.dirac (0 : ℝ)) = 2 ∧
    tvDist ((2 : ℝ≥0) • ((3 : ℝ≥0) • Measure.dirac (0 : ℝ)))
      ((1 : ℝ≥0) • ((3 : ℝ≥0) • Measure.dirac (0 : ℝ))) = 3 ∧
    tvDist (∑ _i : Fin 2, (3 : ℝ≥0) • Measure.dirac (0 : ℝ))
      (∑ _i : Fin 2, (1 : ℝ≥0) • Measure.dirac (0 : ℝ)) ≤ 4 ∧
    tvDist (∑ _i : Fin 2, (1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ))
      (∑ _i : Fin 2, (1 / 2 : ℝ≥0) • Measure.dirac (1 : ℝ)) = 2 := by
  refine ⟨(tvDist_add_le _ _ _ _).trans (by
      rw [atoms_distance, tvDist_comm (Measure.dirac 1), atoms_distance]; norm_num),
    by rw [tvDist_nnreal_smul, atoms_distance]; norm_num,
    by rw [tvDist_nnreal_smul_same]; norm_num,
    by rw [tvDist_nnreal_smul_same]; norm_num [Measure.real], ?_, ?_⟩
  · have h := tvDist_finsetSum_smul_le (Finset.univ : Finset (Fin 2))
      (fun _ ↦ (3 : ℝ≥0)) (fun _ ↦ (1 : ℝ≥0))
      (fun _ ↦ Measure.dirac (0 : ℝ)) (fun _ ↦ Measure.dirac (0 : ℝ))
    convert h using 1; norm_num
  · simp only [Fin.sum_univ_two, ← add_smul]; norm_num; exact atoms_distance

example (p q : PMF (Fin 6)) (μ ν : Fin 6 → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (ε δ : ℝ) (hcomponent : ∀ i, tvDist (μ i) (ν i) ≤ 4 * ε)
    (hweights : ∑ i, |(p i).toReal - (q i).toReal| ≤ δ) :
    tvDist
      (∑ i, (p i).toNNReal • (μ i).map (fun x ↦ (i, x)))
      (∑ i, (q i).toNNReal • (ν i).map (fun x ↦ (i, x))) ≤ 4 * ε + δ := by
  have hm (i : Fin 6) : Measurable (fun x : ℝ ↦ (i, x)) := by fun_prop
  apply (tvDist_finsetSum_smul_le Finset.univ (fun i ↦ (p i).toNNReal)
    (fun i ↦ (q i).toNNReal) (fun i ↦ (μ i).map (fun x ↦ (i, x)))
    (fun i ↦ (ν i).map (fun x ↦ (i, x)))).trans
  simp only [probReal_univ, mul_one, ENNReal.coe_toNNReal_eq_toReal, Finset.sum_add_distrib]
  have hc : ∑ i, (p i).toReal * tvDist ((μ i).map (fun x ↦ (i, x)))
      ((ν i).map (fun x ↦ (i, x))) ≤ 4 * ε := by
    calc
      _ ≤ ∑ i, (p i).toReal * (4 * ε) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left
          ((Cslib.ForMathlib.MeasureTheory.tvDist_map_le (μ i) (ν i) (hm i)).trans (hcomponent i))
          ENNReal.toReal_nonneg
      _ = _ := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  exact add_le_add hc hweights

end CslibFrontierTests.TotalVariation
