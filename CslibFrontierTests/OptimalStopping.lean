/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.OptimalStopping.FullInfoSecretary
import CslibFrontier.Probability.OptimalStopping.Mixtures
import CslibFrontier.Probability.OptimalStopping.MultiProphet
import CslibFrontier.Probability.OptimalStopping.Prophet
import CslibFrontier.Probability.OptimalStopping.ProphetIID
import CslibFrontier.Probability.OptimalStopping.Secretary
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Tests for optimal stopping: secretary, full-information, prophet, mixtures, and multi-prophet

Covers exact small-`n` secretary cutoff probabilities, prophet median and Kleinberg–Weinberg
thresholds on `tightLaws`, tie-breaking coin necessity on `fiveOrOne`, behavioral/mixed stopping
equivalences on a 2-step horizon, Alaei's `k = 2` multiple-choice prophet witness, and
Gilbert–Mosteller full-information secretary thresholds, exact win probabilities, numeric brackets,
and strict separation from no-information secretary rules for `n ≥ 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OptimalStopping

open Cslib.Probability.OptimalStopping
open scoped ENNReal NNReal

/-! ### The secretary problem -/

section Secretary

open Cslib.Probability.OptimalStopping.Secretary

private theorem successProb_cutoffRule_two_three : successProb (cutoffRule 2) 3 = 1 / 2 := by
  rw [successProb_cutoffRule (le_refl 2)]
  norm_num [Finset.sum_Icc_succ_top]

example : successProb (cutoffRule 1) 1 = 1 := by
  rw [successProb_cutoffRule_one]
  norm_num

private theorem optimalCutoff_three : optimalCutoff 3 = 2 := by
  refine le_antisymm (optimalCutoff_le (by norm_num) (by norm_num [Finset.sum_Ico_succ_top])) ?_
  by_contra hlt
  have h := sum_optimalCutoff_le 3
  rw [show optimalCutoff 3 = 1 by have := one_le_optimalCutoff 3; omega] at h
  norm_num [Finset.sum_Ico_succ_top] at h

example (rule : Rule) : successProb rule 3 ≤ 1 / 2 := by
  have := successProb_le_successProb_optimalCutoff rule 3
  rwa [optimalCutoff_three, successProb_cutoffRule_two_three] at this

private theorem stopIndex_never : ∀ past xs : List ℕ, stopIndex (fun _ => false) past xs = none
  | _, [] => rfl
  | past, x :: xs => by simp [stopIndex, stopIndex_never (x :: past) xs]

example (n : ℕ) : successProb (fun _ => false) n = 0 := by
  simp [successProb, Wins, stopIndex_never]

end Secretary

/-! ### The prophet inequality -/

section Prophet

open Cslib.Probability.OptimalStopping.Prophet

private theorem jointLaw_pure (a : ℝ≥0) : jointLaw [PMF.pure a] = PMF.pure [a] := by
  simp [jointLaw_cons, PMF.pure_bind, PMF.pure_map]

example : (jointLaw [PMF.pure (1 : ℝ≥0)]).toOuterMeasure {xs | listMax xs < 1} ≤ 1 / 2 ∧
    1 / 2 ≤ (jointLaw [PMF.pure (1 : ℝ≥0)]).toOuterMeasure {xs | listMax xs ≤ 1} := by
  simp [jointLaw_pure, PMF.toOuterMeasure_pure_apply, listMax]

private theorem toOuterMeasure_eq_tsum {α : Type*} (p : PMF α) (s : Set α) [DecidablePred (· ∈ s)] :
    p.toOuterMeasure s = ∑' x, p x * if x ∈ s then 1 else 0 := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

private theorem median_tightLaws_one :
    (jointLaw (tightLaws 1)).toOuterMeasure {xs | listMax xs < 1} ≤ 1 / 2 ∧
      1 / 2 ≤ (jointLaw (tightLaws 1)).toOuterMeasure {xs | listMax xs ≤ 1} := by
  classical
  constructor <;>
  · rw [toOuterMeasure_eq_tsum, tightLaws_eq, tsum_jointLaw_cons_mul,
      Cslib.Probability.PMF.tsum_pure_mul, tsum_jointLaw_cons_mul, tsum_longShot_mul]
    simp only [tsum_jointLaw_nil_mul, Set.mem_ofPred_eq, listMax]
    norm_num

example : expectedMax (tightLaws 1) ≤ 2 * expectedReward (thresholdRule 1) (tightLaws 1) := by
  refine expectedMax_le_two_mul_expectedReward_thresholdRule_of_le _ median_tightLaws_one.1 ?_
  rw [expectedMax_tightLaws, ← ENNReal.toReal_le_toReal (by finiteness) (by simp)]
  norm_num [ENNReal.toReal_div]

private theorem expectedMax_tightLaws_one : expectedMax (tightLaws 1) = 3 / 2 := by
  rw [expectedMax_tightLaws]
  norm_num

example (stop : List ℝ≥0 → Bool) :
    expectedReward stop (tightLaws 1) < 3 / 4 * expectedMax (tightLaws 1) := by
  refine (expectedReward_tightLaws_le 1 stop).trans_lt ?_
  rw [expectedMax_tightLaws_one, ← ENNReal.toReal_lt_toReal (by simp) (by finiteness)]
  norm_num [ENNReal.toReal_div]

example : expectedMax (tightLaws 1) ≤
    2 * expectedReward (thresholdRule (expectedMax (tightLaws 1) / 2).toNNReal) (tightLaws 1) :=
  expectedMax_le_two_mul_expectedReward_half _ (by rw [expectedMax_tightLaws_one]; finiteness)

example : ∃ k, ∀ stop, expectedReward stop (tightLaws k) < 51 / 100 * expectedMax (tightLaws k) :=
  exists_tightLaws_lt (by
    rw [← ENNReal.toReal_lt_toReal (by simp) (by finiteness)]
    norm_num [ENNReal.toReal_div])

example (k : ℕ) : valueFrom reward (tightLaws k) [] = 1 := by
  refine le_antisymm ?_ ?_
  · rw [valueFrom_eq_iSup]
    exact iSup_le fun stop => expectedReward_tightLaws_le k stop
  · rw [valueFrom_eq_iSup]
    refine le_iSup_of_le (fun _ => true) (le_of_eq ?_)
    rw [tightLaws_eq, tsum_jointLaw_cons_mul]
    simp only [payoff_cons, ite_true, reward]
    simp [Cslib.Probability.PMF.tsum_mul_const]

end Prophet

/-! ### I.i.d. prophet inequality and tie-breaking coin necessity -/

section ProphetIID

open Cslib.Probability.OptimalStopping.Prophet

private noncomputable def fiveOrOne : PMF ℝ≥0 :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin 5)).map fun i => if i.val = 0 then 5 else 1

private theorem tsum_fiveOrOne_mul (f : ℝ≥0 → ℝ≥0∞) :
    ∑' x, fiveOrOne x * f x = (f 5 + 4 * f 1) / 5 := by
  rw [fiveOrOne, Cslib.Probability.PMF.tsum_map_mul, tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← Finset.mul_sum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_one_ne_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [ENNReal.div_eq_inv_mul]

private theorem inv_five : (5 : ℝ≥0∞)⁻¹ = ((5⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

private theorem expectedReward_acceptRule_le (a : ℝ≥0 → Bool) :
    expectedReward (acceptRule a) [fiveOrOne, fiveOrOne] ≤ 9 / 5 := by
  rw [expectedReward]
  simp only [tsum_jointLaw_cons_mul, tsum_jointLaw_nil_mul, payoff_cons, payoff_nil, acceptRule,
    reward, tsum_fiveOrOne_mul]
  rcases Bool.eq_false_or_eq_true (a 5) with h5 | h5 <;>
    rcases Bool.eq_false_or_eq_true (a 1) with h1 | h1 <;>
    simp only [h5, h1, Bool.false_eq_true, ↓reduceIte] <;>
    · simp only [div_eq_mul_inv, inv_five]
      norm_cast
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num

private theorem expectedMax_fiveOrOne : expectedMax [fiveOrOne, fiveOrOne] = 61 / 25 := by
  have h55 : listMax [5, 5] = 5 := by simp [listMax]
  have h51 : listMax [5, 1] = 5 := by simp [listMax]
  have h15 : listMax [1, 5] = 5 := by simp [listMax]
  have h11 : listMax [1, 1] = 1 := by simp [listMax]
  rw [expectedMax]
  simp only [tsum_jointLaw_cons_mul, tsum_jointLaw_nil_mul, tsum_fiveOrOne_mul, h55, h51, h15,
    h11]
  have h25 : (25 : ℝ≥0∞)⁻¹ = ((25⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  simp only [div_eq_mul_inv, inv_five, h25]
  norm_cast
  rw [← NNReal.coe_inj]
  push_cast
  norm_num

private theorem one_sub_one_sub_inv_two_sq : (1 - (1 - (2 : ℝ≥0∞)⁻¹) ^ 2) = 3 / 4 := by
  rw [ENNReal.one_sub_inv_two]
  refine ENNReal.sub_eq_of_eq_add (by simp) ?_
  have h2 : (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  have h4 : (4 : ℝ≥0∞)⁻¹ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  simp only [div_eq_mul_inv, h2, h4]
  norm_cast
  rw [← NNReal.coe_inj]
  push_cast
  norm_num

private noncomputable def threeEighths : PMF Bool :=
  PMF.ofFintype (fun b => cond b ((3 / 8 : ℝ≥0) : ℝ≥0∞) ((5 / 8 : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    norm_cast
    rw [← NNReal.coe_inj]
    push_cast
    norm_num)

private theorem acceptProb_fiveOrOne :
    (withCoin threeEighths fiveOrOne).toOuterMeasure {o | tieAccept 1 o = true} =
      ((2 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hIoi : fiveOrOne.toOuterMeasure (Set.Ioi 1) = 1 / 5 := by
    rw [PMF.toOuterMeasure_apply]
    have : ∀ x, (Set.Ioi (1 : ℝ≥0)).indicator fiveOrOne x =
        fiveOrOne x * (if 1 < x then 1 else 0) := fun x => by
      by_cases h : (1 : ℝ≥0) < x <;> simp [h]
    simp only [this, tsum_fiveOrOne_mul]
    norm_num
  have h1 : fiveOrOne 1 = 4 / 5 := by
    have : fiveOrOne 1 = ∑' x, fiveOrOne x * (if x = 1 then 1 else 0) := by
      rw [tsum_eq_single 1 fun x hx => by simp [hx]]; simp
    rw [this, tsum_fiveOrOne_mul]
    norm_num
  rw [toOuterMeasure_tieAccept, hIoi, h1]
  simp only [threeEighths, PMF.ofFintype_apply, Bool.cond_true, Nat.cast_ofNat]
  have h2 : (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  simp only [div_eq_mul_inv, inv_five, h2]
  norm_cast
  rw [← NNReal.coe_inj]
  push_cast
  norm_num

-- Tie-breaking coin necessity: memoryless deterministic rules fall below `3/4 * E[max]`,
-- while threshold `1` with a `3/8` coin attains it.
example :
    (∀ a : ℝ≥0 → Bool, expectedReward (acceptRule a) [fiveOrOne, fiveOrOne] <
        (1 - (1 - ((2 : ℕ) : ℝ≥0∞)⁻¹) ^ 2) * expectedMax [fiveOrOne, fiveOrOne]) ∧
      (1 - (1 - ((2 : ℕ) : ℝ≥0∞)⁻¹) ^ 2) * expectedMax [fiveOrOne, fiveOrOne] ≤
        tieExpectedReward 1 threeEighths [fiveOrOne, fiveOrOne] := by
  refine ⟨fun a => (expectedReward_acceptRule_le a).trans_lt ?_,
    one_sub_pow_mul_expectedMax_le (n := 2) fiveOrOne 1 threeEighths acceptProb_fiveOrOne⟩
  rw [Nat.cast_ofNat, one_sub_one_sub_inv_two_sq, expectedMax_fiveOrOne]
  have h4 : (4 : ℝ≥0∞)⁻¹ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  have h25 : (25 : ℝ≥0∞)⁻¹ = ((25⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  simp only [div_eq_mul_inv, inv_five, h4, h25]
  norm_cast
  rw [← NNReal.coe_lt_coe]
  push_cast
  norm_num

example : 3 / 4 * (61 / 25 : ℝ≥0∞) ≤
    expectedReward (optimalRule reward (List.replicate 2 fiveOrOne))
      (List.replicate 2 fiveOrOne) := by
  have h := (one_sub_pow_mul_expectedMax_le_expectedReward_optimalRule fiveOrOne 2).1
  rwa [Nat.cast_ofNat, one_sub_one_sub_inv_two_sq, List.replicate_succ, List.replicate_one,
    expectedMax_fiveOrOne] at h

end ProphetIID

/-! ### Behavioral/mixed stopping rules and multi-prophet witnesses -/

section MixturesAndMultiProphet

open Cslib.Probability.OptimalStopping.Prophet
open Cslib.Probability.OptimalStopping.MatroidProphet
open Cslib.Probability.OptimalStopping.MultiProphet

private noncomputable def fairCoin : PMF Bool :=
  PMF.ofFintype (fun _ : Bool => (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])

private noncomputable def fairCoinRule : BehavioralRule Bool := fun _ => fairCoin

private theorem fairCoinRule_apply (h : List Bool) (b : Bool) : fairCoinRule h b = 2⁻¹ := by
  simp [fairCoinRule, fairCoin]

private theorem fairCoinRule_stopIndex_values :
    randomizedStopIndex fairCoinRule [] [true, false] (some 0) = 2⁻¹ ∧
    randomizedStopIndex fairCoinRule [] [true, false] (some 1) = 4⁻¹ ∧
    randomizedStopIndex fairCoinRule [] [true, false] none = 4⁻¹ := by
  have hhalf : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp [randomizedStopIndex, fairCoinRule_apply]
  · simp [randomizedStopIndex, fairCoinRule_apply, hhalf]
  · simp [randomizedStopIndex, fairCoinRule_apply, hhalf]

example :
    unitUniform {u | stopIndex (quantileRule fairCoinRule u) [] [true, false] = some 0} = 2⁻¹ ∧
    unitUniform {u | stopIndex (quantileRule fairCoinRule u) [] [true, false] = some 1} = 4⁻¹ ∧
    unitUniform {u | stopIndex (quantileRule fairCoinRule u) [] [true, false] = none} = 4⁻¹ ∧
    (mixedOfBehavioral 2 fairCoinRule).map (fun stop => stopIndex stop [] [true, false]) =
      randomizedStopIndex fairCoinRule [] [true, false] := by
  refine ⟨?_, ?_, ?_, (randomizedStopIndex_eq_map_mixedOfBehavioral 2 fairCoinRule (by simp)).symm⟩
  · rw [← randomizedStopIndex_eq_unitUniform_quantileRule]; exact fairCoinRule_stopIndex_values.1
  · rw [← randomizedStopIndex_eq_unitUniform_quantileRule]; exact fairCoinRule_stopIndex_values.2.1
  · rw [← randomizedStopIndex_eq_unitUniform_quantileRule]; exact fairCoinRule_stopIndex_values.2.2

private noncomputable def halfAlwaysHalfNever : PMF (List Bool → Bool) :=
  fairCoin.map fun b => fun _ => b

example :
    randomizedStopIndex (behavioralOfMixed halfAlwaysHalfNever) [] [true, false] (some 0) = 2⁻¹ ∧
    randomizedStopIndex (behavioralOfMixed halfAlwaysHalfNever) [] [true, false] none = 2⁻¹ := by
  rw [randomizedStopIndex_behavioralOfMixed, halfAlwaysHalfNever, PMF.map_comp]
  constructor
  · rw [PMF.map_apply, tsum_fintype]
    simp [stopIndex, fairCoin]
  · rw [PMF.map_apply, tsum_fintype]
    simp [stopIndex, fairCoin]

private noncomputable def triLaws : Fin 3 → PMF ℝ≥0
  | ⟨0, _⟩ => PMF.pure 2
  | ⟨1, _⟩ => PMF.pure 1
  | ⟨2, _⟩ => longShot 1

example :
    ∃ policy : DetKPolicy 3,
      ENNReal.ofReal (1 - 1 / Real.sqrt 5) * expectedOpt (uniformMatroid (Fin 3) 2) triLaws ≤
        expectedDetKWeight 2 policy triLaws ∧
      ∀ w : Fin 3 → ℝ≥0, (detKRun 2 policy w).card ≤ 2 := by
  obtain ⟨policy, hbound⟩ := exists_multiProphet_bound (k := 2) (by omega) triLaws
  refine ⟨policy, ?_, fun w => detKRun_card_le 2 policy w⟩
  have h5 : magicianGamma 2 = 1 - 1 / Real.sqrt 5 := by
    simp [magicianGamma]; norm_num
  rwa [h5] at hbound

example : detKRun 2 (fun _ _ x => decide (1 ≤ x)) ![2, 0, 1] = {0, 2} := by
  ext i
  fin_cases i <;> simp [detKRun, List.finRange]

example {n k : ℕ} (policy : DetKPolicy n) (μ : Fin n → PMF ℝ≥0) :
    expectedDetKWeight k policy μ ≤ expectedOpt (uniformMatroid (Fin n) k) μ := by
  rw [expectedDetKWeight, expectedOpt, piFintype_eq_map_piFin μ (Equiv.refl (Fin n)),
    Cslib.Probability.PMF.tsum_map_mul]
  simp only [Equiv.refl_symm, Equiv.refl_apply]
  refine tsum_le_tsum fun w => mul_le_mul_right ?_ _
  have hle : ∑ i ∈ detKRun k policy w, w i ≤ optWeight (uniformMatroid (Fin n) k) w :=
    sum_le_optWeight (uniformMatroid_indep_finset_iff.mpr (detKRun_card_le k policy w))
  have hle' := ENNReal.coe_le_coe.mpr hle
  push_cast at hle'
  exact hle'

end MixturesAndMultiProphet

/-! ### Full-information secretary problem -/

section FullInfoSecretary

open Cslib.Probability.OptimalStopping.FullInfoSecretary

-- Exact Gilbert–Mosteller thresholds for `r = 0, 1, 2` and strict monotonicity.
example :
    gmThreshold 0 = 0 ∧
    gmThreshold 1 = 1 / 2 ∧
    gmThreshold 2 = (1 + Real.sqrt 6) / 5 ∧
    gmThreshold 1 < gmThreshold 2 :=
  ⟨gmThreshold_zero, gmThreshold_one, gmThreshold_two, gmThreshold_strictMono (by omega)⟩

-- Exact optimal full-information win probabilities for `n = 1, 2, 3`.
example :
    winProb (gmThresholdRule 1) 1 = 1 ∧
    winProb (gmThresholdRule 2) 2 = 3 / 4 ∧
    winProb (gmThresholdRule 3) 3 = (293 + 48 * Real.sqrt 6) / 600 := by
  simp only [winProb_gmThresholdRule]
  exact ⟨gmValue_one_zero, gmValue_two_zero, gmValue_three_zero⟩

-- No measurable rule wins the `n = 2` full-information problem with probability above `3/4`.
example {stop : List ℝ → Bool} (hmeas : MeasurableRule stop 2) : winProb stop 2 ≤ 3 / 4 := by
  have h := winProb_le_winProb_gmThresholdRule hmeas
  rwa [winProb_gmThresholdRule, gmValue_two_zero] at h

-- Monotonicity check: the optimal `n = 3` win probability does not exceed `n = 2`.
example : winProb (gmThresholdRule 3) 3 ≤ winProb (gmThresholdRule 2) 2 := by
  simp only [winProb_gmThresholdRule]
  exact gmValue_zero_succ_le (by omega)

-- Asymptotic limit and numeric brackets for `gmC ≈ 0.804352` and `c_GM ≈ 0.580164`.
example :
    gmC ∈ Set.Ioo (8043 / 10000 : ℝ) (8044 / 10000) ∧
    (58 / 100 : ℝ) < gilbertMostellerConst ∧
    gilbertMostellerConst < (581 / 1000 : ℝ) ∧
    Filter.Tendsto (fun n : ℕ => winProb (gmThresholdRule n) n)
      Filter.atTop (nhds gilbertMostellerConst) := by
  refine ⟨gmC_mem_Ioo, gilbertMostellerConst_gt_58_div_100,
    gilbertMostellerConst_lt_581_div_1000, ?_⟩
  simpa only [winProb_gmThresholdRule] using tendsto_gmValue_zero

-- Universal `> 0.58` lower bound and strict separation from every no-information secretary rule
-- for every `n ≥ 2`.
example {n : ℕ} (hn : 2 ≤ n) (rule : Secretary.Rule) :
    (58 / 100 : ℝ) < winProb (gmThresholdRule n) n ∧
    Secretary.successProb rule n < winProb (gmThresholdRule n) n :=
  ⟨winProb_gmThresholdRule_gt_58_div_100 (by omega), secretary_successProb_lt_fullInfo hn rule⟩

end FullInfoSecretary

end CslibFrontierTests.OptimalStopping
