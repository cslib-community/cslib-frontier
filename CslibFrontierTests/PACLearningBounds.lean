/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.PACLearning.DualVCDimension
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Thresholds
import CslibFrontier.MachineLearning.PACLearning.EpsilonApproximation

/-!
# Dual VC dimension and ε-approximation tests

Consolidated tests for dual threshold-class shattering and `1/4`-approximation
existence and point-mass witnesses.
-/

set_option linter.privateModule false

/-! ## Checks for the dual class: Assouad's bound for the thresholds `x < θ` on `ℕ`, which have VC
Checks for the dual class: Assouad's bound for the thresholds `x < θ` on `ℕ`, which have VC -/
namespace CslibFrontierTests.DualVCDimension

open Cslib.MachineLearning.PACLearning Cslib.MachineLearning.OnlineLearning.MistakeBound

/-- The thresholds on `ℕ` shatter no two points. -/
theorem card_le_one_of_setShatters_thresholdClass (W : Finset ℕ)
    (hW : SetShatters (thresholdClass ℕ) ↑W) : W.card ≤ 1 :=
  not_lt.1 fun h => not_setShatters_thresholdClass h hW

/-- So the dual class of the thresholds shatters at most `2 ^ 2 - 1 = 3` thresholds. -/
example (F : Finset ↥(thresholdClass ℕ)) (hF : SetShatters (dualClass (thresholdClass ℕ)) ↑F) :
    F.card ≤ 3 :=
  card_le_of_setShatters_dualClass card_le_one_of_setShatters_thresholdClass hF

/-- The same bound for `vcDim`. -/
example : vcDim (dualClass (thresholdClass ℕ)) ≤ 3 := by
  have h := vcDim_dualClass_le
    (hasFiniteVCDim_iff.2 ⟨1, card_le_one_of_setShatters_thresholdClass⟩)
  rwa [vcDim_thresholdClass] at h

/-- The threshold `x < 1` as a concept of `thresholdClass ℕ`. -/
def one : ↥(thresholdClass ℕ) := ⟨thresholdConcept 1, mem_thresholdClass.2 ⟨1, rfl⟩⟩

/-- The dual class shatters the family `{x < 1}`: the point `0` lies below the threshold and the
point `1` does not. -/
example : SetShatters (dualClass (thresholdClass ℕ)) {one} := by
  intro V hV
  rcases Set.subset_singleton_iff_eq.1 hV with rfl | rfl
  · refine ⟨_, mem_dualClass.2 ⟨1, rfl⟩, Set.eq_empty_of_forall_notMem fun c ⟨hc, hc1⟩ => ?_⟩
    rw [Set.mem_singleton_iff.1 hc1] at hc
    simp [one, thresholdConcept_apply] at hc
  · refine ⟨_, mem_dualClass.2 ⟨0, rfl⟩, Set.ext fun c => ⟨fun h => h.2, fun hc => ⟨?_, hc⟩⟩⟩
    rw [Set.mem_singleton_iff.1 hc]
    simp [one, thresholdConcept_apply]

end CslibFrontierTests.DualVCDimension

/-! ## Checks for ε-approximations: the class of all Boolean functions on `Bool` shatters at most
two -/
namespace CslibFrontierTests.EpsilonApproximation

open MeasureTheory Cslib.MachineLearning.PACLearning

/-- A `1/4`-approximation for all Boolean functions on `Bool`, under any probability measure. -/
theorem exists_isEpsApprox_bool (μ : Measure Bool) [IsProbabilityMeasure μ] :
    ∃ S : Fin ⌈uniformConvergenceSampleSize 2 (1 / 4) (1 / 2)⌉₊ → Bool,
      IsEpsApprox μ Set.univ (1 / 4) S :=
  exists_isEpsApprox_of_uniformConvergenceSampleSize_le _ (fun W _ => W.card_le_univ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Nat.le_ceil _)

/-- A `1/4`-approximation under the point mass at `true` contains `true`: the relative frequency
of `true` is within `1/4` of `1`. -/
example {m : ℕ} {S : Fin m → Bool} (hS : IsEpsApprox (Measure.dirac true) Set.univ (1 / 4) S) :
    ∃ i, S i = true := by
  have h := hS id (Set.mem_univ _)
  have hμ : ((Measure.dirac true) {z : Bool | id z = true}).toReal = 1 := by
    rw [Measure.dirac_apply_of_mem (by simp)]
    simp
  rw [hμ] at h
  by_contra hne
  simp only [not_exists, Bool.not_eq_true] at hne
  have : (Finset.univ.filter fun i => id (S i) = true) = ∅ :=
    Finset.filter_false_of_mem fun i _ => by simp [hne i]
  rw [this, Finset.card_empty, Nat.cast_zero, zero_div, zero_sub, abs_neg] at h
  norm_num [abs_of_pos] at h

end CslibFrontierTests.EpsilonApproximation
