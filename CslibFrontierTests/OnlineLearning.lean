/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.OnlineLearning.Hedge
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Halving
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.OnlineToBatch
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.SOA
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Thresholds
import CslibFrontier.MachineLearning.OnlineLearning.WeightedMajority
import CslibFrontier.MachineLearning.OnlineLearning.ZeroSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for online learning with experts and online-to-batch conversion

Covers multiplicative weights, Hedge, weighted majority, matching pennies minimax approximation,
tuned regret bounds, halving prefix-majority PAC conversion (including zero-sample non-vacuity),
and bounded vs unbounded threshold mistake bounds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OnlineLearning

section Experts

open Finset Real Cslib.MachineLearning.OnlineLearning.Experts Cslib.Probability Convexity

example : prob (mwFactor (1 / 2)) (fun _ (i : Bool) => if i then 1 else 0) 1 true = 1 / 3 := by
  norm_num [prob, potential, weight, Fintype.sum_bool]

example {ι : Type*} [Fintype ι] (η : ℝ) (t : ℕ) (i : ι) :
    prob (hedgeFactor η) (fun _ _ => 0) t i = 1 / Fintype.card ι := by
  simp only [prob, potential, weight, hedgeFactor_apply, mul_zero, neg_zero, exp_zero,
    prod_const_one, sum_const, card_univ, nsmul_eq_mul, mul_one]

example (η : ℝ) :
    weight (mwFactor η) (expertLoss (fun t (_ : Unit) => decide (t = 1)) fun _ => true) 3 () =
      (1 - η) ^ 2 := by
  rw [weight_mwFactor_expertLoss]
  rfl

example {ι : Type*} [Fintype ι] (advice : ℕ → ι → Bool) (outcome : ℕ → Bool) (i : ι)
    (hi : ∀ t, advice t i = outcome t) (T : ℕ) :
    (#{t ∈ range T | weightedMajority advice outcome (1 / 2) t ≠ outcome t} : ℝ) ≤
      4 * log (Fintype.card ι) := by
  have h := weightedMajority_mistakes_le (T := T) (advice := advice) (outcome := outcome)
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl i
  simp only [hi, ne_eq, not_true_eq_false, filter_false, card_empty, Nat.cast_zero,
    mul_zero, zero_add] at h
  linarith

-- Without the weighted-majority hypothesis the mistake bound fails.
example : ¬ (#{t ∈ range 1 | (fun _ => false) t ≠ (fun _ => true) t} : ℝ) ≤
    2 * (1 + 1 / 2) * #{t ∈ range 1 | (fun _ (_ : Unit) => true) t () ≠ (fun _ => true) t} +
      2 * log (Fintype.card Unit) / (1 / 2) := by
  norm_num

-- Quadratic `exp` estimate fails at `y = -2`: `exp 2 > 7`.
example : ¬ exp (-(-2 : ℝ)) ≤ 1 - (-2) + (-2) ^ 2 := by
  have h := exp_one_gt_d9
  have h2 : exp (-(-2 : ℝ)) = exp 1 * exp 1 := by
    rw [← exp_add]
    norm_num
  rw [h2]
  nlinarith

private noncomputable def pennies (i j : Bool) : ℝ := if i = j then 1 else 0

private noncomputable def uniform : StdSimplex ℝ Bool :=
  .duple true false (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

private theorem isMinimaxValue_pennies : IsMinimaxValue pennies (1 / 2) := by
  refine ⟨⟨uniform, fun j => ?_⟩, uniform, fun i => ?_⟩
  · cases j <;> norm_num [uniform, pennies, StdSimplex.duple, Fintype.sum_bool]
  · cases i <;> norm_num [uniform, pennies, StdSimplex.duple, Fintype.sum_bool]

example : ¬ IsMinimaxValue pennies (2 / 5) := fun h => by
  have := h.unique isMinimaxValue_pennies
  norm_num at this

private theorem pennies_mem_Icc (i j : Bool) : pennies i j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold pennies
  split_ifs <;> norm_num

example :
    let T := ⌈4 * log (Fintype.card Bool) / (1 / 4) ^ 2⌉₊
    (∀ j, ∑ k, averageProb (prob (mwFactor (1 / 4 / 2))
        (fun s i => pennies i (bestResponsePlay pennies (1 / 4 / 2) s))) T k * pennies k j ≤
          1 / 2 + 1 / 4) ∧
      ∀ i, 1 / 2 - 1 / 4 ≤
        ∑ l, empirical (bestResponsePlay pennies (1 / 4 / 2)) T l * pennies i l :=
  bestResponsePlay_approx_optimal (by simp only [Fintype.card_bool, le_refl]) pennies_mem_Icc
    (by norm_num) (by norm_num) isMinimaxValue_pennies

example (ℓ : ℕ → Bool → ℝ) (hℓ : ∀ s < 4, ∀ i, |ℓ s i| ≤ 1) (i : Bool) :
    ∑ t ∈ range 4, ∑ j, prob (mwFactor √(log (Fintype.card Bool) / (4 : ℕ))) ℓ t j * ℓ t j ≤
      ∑ t ∈ range 4, ℓ t i + 2 * √((4 : ℕ) * log (Fintype.card Bool)) :=
  mw_regret_le_sqrt (by simp only [Fintype.card_bool, le_refl])
    (by
      have := log_two_lt_d9
      simp only [Fintype.card_bool, Nat.cast_ofNat]
      linarith) hℓ i

example (ℓ : ℕ → Bool → ℝ) (hℓ : ∀ s < 1, ∀ i, |ℓ s i| ≤ 1) (i : Bool) :
    ∑ t ∈ range 1, ∑ j, prob (hedgeFactor √(log (Fintype.card Bool) / (1 : ℕ))) ℓ t j * ℓ t j ≤
      ∑ t ∈ range 1, ℓ t i + 2 * √((1 : ℕ) * log (Fintype.card Bool)) :=
  hedge_regret_le_sqrt (by simp only [Fintype.card_bool, le_refl])
    (by
      have := log_two_lt_d9
      simp only [Fintype.card_bool, Nat.cast_ofNat, Nat.cast_one]
      linarith) hℓ i

end Experts

section OnlineToBatch

open Cslib.MachineLearning Cslib.MachineLearning.OnlineLearning.MistakeBound MeasureTheory
open PACLearning (ConceptClass LabeledSample error IsPACLearnerFor IsPACLearnable
  realizableDistributions IsRealizableBy)
open scoped NNReal ENNReal

private def three : Finset (Fin 2 → Bool) :=
  {fun _ => false, fun i => decide (i = 1), fun _ => true}

private theorem mistakeBound_halving_three_le :
    mistakeBound (halving three) (three : ConceptClass (Fin 2) Bool) ≤ 1 := by
  have := mistakeBound_halving_le three
  have h3 : Nat.log 2 three.card = 1 := by decide
  rwa [h3, Nat.cast_one] at this

private def sampleTT : LabeledSample (Fin 2) Bool 2 := ![(0, true), (1, true)]

example : prefixHypothesis (halving three) sampleTT 0 0 = false ∧
    prefixHypothesis (halving three) sampleTT 1 0 = true ∧
    prefixHypothesis (halving three) sampleTT 2 0 = true ∧
    prefixMajority (halving three) sampleTT 0 = true := by decide

example : prefixMajority (halving three) ![((0 : Fin 2), false), (1, false)] 1 = false := by
  decide

private noncomputable def half : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

-- Seven examples suffice via halving; zero examples do not suffice.
example : IsPACLearnerFor 7 half half
    (three : ConceptClass (Fin 2) Bool) (realizableDistributions three) := by
  refine isPACLearnerFor_prefixMajority (isMeasurableLearner_of_countable _)
    mistakeBound_halving_three_le ?_
  simp only [half]
  norm_num

example : ¬ IsPACLearnerFor 0 half half
    (three : ConceptClass (Fin 2) Bool) (realizableDistributions three) := by
  rintro ⟨A, hA⟩
  set y := !(A (fun i => i.elim0) 0)
  set D : Measure (Fin 2 × Bool) := Measure.dirac (0, y)
  have hc : (fun _ => y) ∈ (three : ConceptClass (Fin 2) Bool) := by
    cases hy : y <;> simp [three]
  have hD : D ∈ realizableDistributions (three : ConceptClass (Fin 2) Bool) :=
    ⟨fun _ => y, hc, by simp [D, error]⟩
  have key := hA D hD
  rw [IsRealizableBy.optimalError_eq_zero hD, zero_add] at key
  have hset : {S : LabeledSample (Fin 2) Bool 0 |
      ((half.val : ℝ≥0) : ℝ≥0∞) < error D (A S)} = Set.univ := by
    refine Set.eq_univ_of_forall fun S => ?_
    have hS : S = fun i => i.elim0 := Subsingleton.elim _ _
    have herr : error D (A S) = 1 := by
      rw [hS]
      simp [D, error, y]
    change ((half.val : ℝ≥0) : ℝ≥0∞) < error D (A S)
    rw [herr, half]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) < 1)
  rw [hset, measure_univ, half] at key
  exact absurd key (by exact_mod_cast (by norm_num : ¬ (1 : ℝ≥0) ≤ 1 / 2))

example : IsPACLearnable (thresholdClassUpTo 7) (realizableDistributions (thresholdClassUpTo 7)) :=
  isPACLearnable_of_mistakeBound_le (isMeasurableLearner_of_countable _) (M := 3) (by
    rw [mistakeBound_soa, littlestoneDim_thresholdClassUpTo, show Nat.log 2 (7 + 1) = 3 by decide])

example : optimalMistakeBound (thresholdClass ℕ) = ⊤ := by
  rw [optimalMistakeBound_eq_littlestoneDim, littlestoneDim_thresholdClass]

end OnlineToBatch

end CslibFrontierTests.OnlineLearning
