/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Halving
import CslibFrontier.MachineLearning.PACLearning.Compression.Agnostic
import CslibFrontier.MachineLearning.PACLearning.Compression.MistakeBound
import CslibFrontier.MachineLearning.PACLearning.Compression.MoranYehudayoff
import CslibFrontier.MachineLearning.PACLearning.Compression.Order

/-!
# Concrete sample compression scheme and non-compressibility tests

Checks threshold, interval, halving, and agnostic (`GeneralCompressionScheme`) compression schemes
on realizable and noisy non-realizable concrete samples, and proves that
`Set.univ : ConceptClass ℕ Bool` admits no finite sample compression scheme.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SampleCompression

open Cslib.MachineLearning.PACLearning Cslib.MachineLearning.OnlineLearning.MistakeBound

private def thresholdSample : LabeledSample ℕ Bool 4 :=
  ![(3, true), (7, false), (4, true), (0, true)]

private def intervalSample : LabeledSample ℕ Bool 5 :=
  ![(4, true), (1, false), (2, true), (8, false), (5, true)]

-- Threshold scheme keeps the largest positive example; fails on a non-realizable sample.
example : lowerSetScheme.compress thresholdSample = [2] ∧
    (∀ i, lowerSetScheme.learner thresholdSample (thresholdSample i).1 = (thresholdSample i).2) ∧
    lowerSetScheme.learner (![(1, false), (2, true)] : LabeledSample ℕ Bool 2) 1 = true := by
  decide

-- Interval scheme keeps smallest and largest positive examples.
example : (ordConnectedScheme.ofSubset lowerSetClass_subset_ordConnectedClass).compress
      thresholdSample = [3, 2] ∧
    ordConnectedScheme.compress intervalSample = [2, 4] ∧
    ∀ i, ordConnectedScheme.learner intervalSample (intervalSample i).1 =
      (intervalSample i).2 := by
  decide

private def three : Finset (Fin 2 → Bool) :=
  {fun _ => false, fun i => decide (i = 1), fun _ => true}

private theorem mistakeBound_halving_three_le :
    mistakeBound (halving three) (three : Set _) ≤ (1 : ℕ) :=
  (mistakeBound_halving_le three).trans (by decide)

private def halvingScheme : SampleCompressionScheme (three : Set (Fin 2 → Bool)) 1 :=
  .ofMistakeBound (halving three) mistakeBound_halving_three_le

private def falseSample : LabeledSample (Fin 2) Bool 3 := ![(0, false), (1, false), (0, false)]

-- Halving keeps the mistake example `[1]`, and keeps `[]` when making zero mistakes.
example : halvingScheme.compress falseSample = [1] ∧
    (∀ i, halvingScheme.learner falseSample (falseSample i).1 = (falseSample i).2) ∧
    halvingScheme.compress (![(0, false), (1, true)] : LabeledSample (Fin 2) Bool 2) = [] := by
  decide

-- Negative witness: `Set.univ : ConceptClass ℕ Bool` has infinite VC dimension, hence no scheme.
example : ¬ ∃ k : ℕ, Nonempty (SampleCompressionScheme (Set.univ : ConceptClass ℕ Bool) k) := by
  rw [exists_sampleCompressionScheme_iff_hasFiniteVCDim, hasFiniteVCDim_iff]
  rintro ⟨d, hd⟩
  have hsh : SetShatters (Set.univ : ConceptClass ℕ Bool) ↑(Finset.range (d + 1)) := by
    intro A hA
    classical
    refine ⟨fun n => decide (n ∈ A), Set.mem_univ _, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
      Finset.mem_coe]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hA hx⟩⟩
  have hle := hd (Finset.range (d + 1)) hsh
  simp only [Finset.card_range] at hle
  omega

section Agnostic

open MeasureTheory
open scoped ENNReal

/-- Size-`1` general compression scheme keeping index `0` and outputting its constant label. -/
private def firstLabelScheme : GeneralCompressionScheme Bool Bool 1 where
  compress {m} _ := if h : 0 < m then [⟨0, h⟩] else []
  reconstruct xs _ := match xs with | (_, y) :: _ => y | [] => false
  length_compress_le {m} _ := by split_ifs <;> simp

/-- Non-realizable noisy distribution on `Bool × Bool` with Bayes error `1 / 4`. -/
private noncomputable def noisyBoolMeasure : Measure (Bool × Bool) :=
  ((3 / 4 : ℝ≥0∞) • Measure.dirac (false, true)) +
    ((1 / 4 : ℝ≥0∞) • Measure.dirac (false, false))

private instance : IsProbabilityMeasure noisyBoolMeasure := by
  constructor
  rw [noisyBoolMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    mul_one, mul_one, ← ENNReal.add_div]
  have h4 : (3 : ℝ≥0∞) + 1 = 4 := by norm_num
  rw [h4]
  exact ENNReal.div_self (by norm_num) (by norm_num)

-- Concrete held-out miscount `1` and error `1 / 3` on a 4-point sample.
example :
    let S : LabeledSample Bool Bool 4 := fun i =>
      if i.val = 2 then (false, false) else (false, true)
    let J := firstLabelScheme.keptSet S
    heldOutMiscount J (firstLabelScheme.learner S) S = 1 ∧
      heldOutError J (firstLabelScheme.learner S) S = 1 / 3 := by
  intro S J
  have hkeep : J = ({0} : Finset (Fin 4)) := by
    simp [J, GeneralCompressionScheme.keptSet, firstLabelScheme]
  have hlearn : firstLabelScheme.learner S = fun _ => true := by
    funext x
    simp [GeneralCompressionScheme.learner, firstLabelScheme, S]
  have hcard : Jᶜ.card = 3 := by rw [hkeep]; decide
  have hmis : heldOutMiscount J (firstLabelScheme.learner S) S = 1 := by
    rw [heldOutMiscount, hkeep, hlearn]
    decide
  refine ⟨hmis, ?_⟩
  rw [heldOutError, hmis, hcard]
  norm_num

-- Non-realizable witness (`error ≥ 1 / 4` for every hypothesis) and `< 1` Hoeffding bound.
example (h : Bool → Bool) : (1 / 4 : ℝ≥0∞) ≤ error noisyBoolMeasure h := by
  rw [error, noisyBoolMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  cases hb : h false
  · have h1 : (false, true) ∈ {q : Bool × Bool | h q.1 ≠ q.2} := by simp [hb]
    rw [Measure.dirac_apply_of_mem h1, mul_one]
    exact (ENNReal.div_le_div_right (by norm_num) 4).trans le_self_add
  · have h2 : (false, false) ∈ {q : Bool × Bool | h q.1 ≠ q.2} := by simp [hb]
    rw [Measure.dirac_apply_of_mem h2, mul_one]
    exact le_add_self

example :
    Measure.pi (fun _ : Fin 10 => noisyBoolMeasure)
        {S | Real.sqrt ((1 * Real.log (10 + 1 : ℝ) + Real.log (2 / (1 / 10 : ℝ))) /
            (2 * ((10 - 1 : ℕ) : ℝ))) ≤
          |heldOutError (firstLabelScheme.keptSet S) (firstLabelScheme.learner S) S -
            (error noisyBoolMeasure (firstLabelScheme.learner S)).toReal|} ≤
      ENNReal.ofReal (1 / 10) := by
  simpa using firstLabelScheme.measure_pi_hoeffding_gt_le (measurableReconstruction_of_countable _)
    noisyBoolMeasure (m := 10) (by omega) (δ := 1 / 10) (by norm_num)

end Agnostic

end CslibFrontierTests.SampleCompression
