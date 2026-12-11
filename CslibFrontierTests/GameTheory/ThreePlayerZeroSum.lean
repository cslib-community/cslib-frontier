/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.Strategic.IrrationalNash
import CslibFrontier.GameTheory.Strategic.PricingGame
import CslibFrontier.GameTheory.Strategic.ThreePlayerZeroSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-player zero-sum reduction tests

Checked witnesses exercising `CslibFrontier.GameTheory.Strategic.ThreePlayerZeroSum`
([TardosVazirani2007], Exercise 1.3, p. 26):

1. **Prisoner's Dilemma lifted to a 3-player zero-sum game**: verifies the game is zero-sum
   (`toThreePlayerZeroSum_isZeroSum`), that `(defect, defect, unit)` is a pure & mixed Nash
   equilibrium, and that `(cooperate, cooperate, unit)` is NOT a Nash equilibrium.
2. **Matching Pennies lifted to a 3-player zero-sum game**: verifies the unique mixed Nash
   equilibrium `(1/2, 1/2)` lifts to `threePlayerProfile ![1/2, 1/2] ![1/2, 1/2]`.
3. **Encoded `BimatrixCode` reduction**: verifies `toThreePlayerZeroSumCode` produces a
   well-formed zero-sum `ThreePlayerZeroSumCode` preserving rational Nash equilibria on a concrete
   non-zero-sum `2 × 2` bimatrix code (`[[3, 0], [5, 1]]`, `[[3, 5], [0, 1]]`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.ThreePlayerZeroSum

open Cslib.GameTheory BimatrixGame

/-! ### 1. Prisoner's Dilemma lifted to 3-player zero-sum -/

/-- Prisoner's Dilemma payoff matrices (action `0` = cooperate, action `1` = defect). -/
def pdGame : BimatrixGame (Fin 2) (Fin 2) :=
  ⟨!![3, 0; 5, 1], !![3, 5; 0, 1]⟩

/-- The lifted Prisoner's Dilemma is zero-sum, has `(1, 1, unit)` as a pure Nash equilibrium, and
does not have `(0, 0, unit)` as a pure Nash equilibrium. -/
theorem pd_threePlayerZeroSum_witness :
    pdGame.toThreePlayerZeroSum.IsZeroSum ∧
    pdGame.toThreePlayerZeroSum.IsPureNash
      (fun | 0 => ULift.up (1 : Fin 2) | 1 => ULift.up (1 : Fin 2) | 2 => PUnit.unit) ∧
    ¬ pdGame.toThreePlayerZeroSum.IsPureNash
      (fun | 0 => ULift.up (0 : Fin 2) | 1 => ULift.up (0 : Fin 2) | 2 => PUnit.unit) := by
  refine ⟨pdGame.toThreePlayerZeroSum_isZeroSum, ?_, ?_⟩
  · rw [pdGame.isPureNash_toThreePlayerZeroSum_iff]
    intro b a
    cases b <;> obtain ⟨k⟩ := a <;> fin_cases k <;> simp [pdGame, BimatrixGame.toCostGame]
  · rw [pdGame.isPureNash_toThreePlayerZeroSum_iff]
    intro h
    have h0 := h false (ULift.up 1)
    simp [pdGame, BimatrixGame.toCostGame] at h0
    norm_num at h0

/-! ### 2. Matching Pennies mixed Nash lifting -/

/-- Matching Pennies (`±1` zero-sum game). -/
def mpGame : BimatrixGame (Fin 2) (Fin 2) :=
  ⟨!![1, -1; -1, 1], !![-1, 1; 1, -1]⟩

theorem mp_threePlayerZeroSum_mixed :
    mpGame.toThreePlayerZeroSum.IsMixedNash
      (BimatrixGame.threePlayerProfile ![1 / 2, 1 / 2] ![1 / 2, 1 / 2]) := by
  rw [← isNash_iff_isMixedNash_toThreePlayerZeroSum]
  have hmix : IsMixedStrategy (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
    rw [isMixedStrategy_iff, Fin.sum_univ_two]
    exact ⟨fun i => by fin_cases i <;> norm_num, by norm_num⟩
  rw [isNash_iff, isBestResponse₁_iff, isBestResponse₂_iff]
  refine ⟨⟨hmix, fun i _ => isPureBestResponse₁_iff.2 fun i' => ?_⟩,
    ⟨hmix, fun j _ => isPureBestResponse₂_iff.2 fun j' => ?_⟩⟩
  · fin_cases i <;> fin_cases i' <;>
      simp [mpGame, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · fin_cases j <;> fin_cases j' <;>
      simp [mpGame, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-! ### 3. Encoded `BimatrixCode` reduction witness -/

/-- Encoded Prisoner's Dilemma `BimatrixCode`. -/
def pdCode : BimatrixCode :=
  ⟨[[3, 0], [5, 1]], [[3, 5], [0, 1]]⟩

theorem pdCode_threePlayerZeroSum_witness :
    pdCode.toThreePlayerZeroSumCode.WellFormed ∧
    pdCode.toThreePlayerZeroSumCode.IsRationalNash [0, 1] [0, 1] [1] ∧
    ¬ pdCode.toThreePlayerZeroSumCode.IsRationalNash [1, 0] [1, 0] [1] := by
  have hwf : pdCode.WellFormed := by
    rw [BimatrixCode.wellFormed_iff_wellFormedB]
    decide
  have hsumR : ∀ f : Fin pdCode.rows → ℚ, ∑ i, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
    fun f => Fin.sum_univ_two f
  have hsumC : ∀ f : Fin pdCode.cols → ℚ, ∑ j, f j = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
    fun f => Fin.sum_univ_two f
  refine ⟨(BimatrixCode.wellFormed_toThreePlayerZeroSumCode_iff pdCode).2 hwf, ?_, ?_⟩
  · rw [BimatrixCode.isRationalNash_toThreePlayerZeroSumCode_iff hwf]
    refine ⟨?_, rfl⟩
    refine ⟨rfl, rfl, by simp, by norm_num, by simp, by norm_num, fun i => ?_, fun j => ?_⟩
    · fin_cases i <;>
        · simp_rw [hsumC, hsumR]
          simp [pdCode, BimatrixCode.toMatA]
    · fin_cases j <;>
        · simp_rw [hsumC, hsumR]
          simp [pdCode, BimatrixCode.toMatB]
  · rw [BimatrixCode.isRationalNash_toThreePlayerZeroSumCode_iff hwf]
    rintro ⟨h, _⟩
    have h0 := h.2.2.2.2.2.2.1 ⟨1, by decide⟩
    simp_rw [hsumC, hsumR] at h0
    simp [pdCode, BimatrixCode.toMatA] at h0
    norm_num at h0

end CslibFrontierTests.GameTheory.ThreePlayerZeroSum

/-! ### Extreme point boundary witness -/

namespace CslibFrontierTests.GameTheory.IrrationalNash

open Cslib.GameTheory

private def strictDominantGame : CostGame (Fin 2) (fun _ => Bool) where
  cost i s := if s i then 0 else 1

theorem strictDominantGame_mem_extremePoints :
    productWeight (fun _ : Fin 2 => Pi.single true (1 : ℝ)) ∈
      strictDominantGame.correlatedPolytope.extremePoints ℝ := by
  have hpure : strictDominantGame.IsPureNash (fun _ => true) := by
    intro i a
    cases a <;> simp [strictDominantGame]
  have hmem : productWeight (fun _ : Fin 2 => Pi.single true (1 : ℝ)) ∈
      strictDominantGame.correlatedPolytope :=
    ((CostGame.isMixedNash_single_iff strictDominantGame _).2
      hpure).productWeight_mem_correlatedPolytope
  refine mem_extremePoints_iff_left.2 ⟨hmem, fun w₁ hw₁ w₂ hw₂ hseg => ?_⟩
  have huniq (w : (Fin 2 → Bool) → ℝ) (hw : w ∈ strictDominantGame.correlatedPolytope) :
      w = productWeight (fun _ : Fin 2 => Pi.single true (1 : ℝ)) := by
    have hzero (s : Fin 2 → Bool) (hs : s ≠ fun _ => true) : w s = 0 := by
      have hne : ∃ i : Fin 2, s i = false := by
        by_contra hall
        push Not at hall
        exact hs (funext fun i => Bool.eq_true_of_not_eq_false (hall i))
      obtain ⟨i, hi⟩ := hne
      have hce := hw.2 i (fun _ => true)
      have hle : ∑ t : Fin 2 → Bool, w t * strictDominantGame.cost i t ≤ 0 := by
        simpa [strictDominantGame] using hce
      have hnn : ∀ t : Fin 2 → Bool, 0 ≤ w t * strictDominantGame.cost i t := fun t => by
        dsimp only [strictDominantGame]
        split_ifs
        · simp
        · exact mul_nonneg (hw.1.nonneg t) zero_le_one
      have hzero_sum : ∑ t : Fin 2 → Bool, w t * strictDominantGame.cost i t = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun t _ => hnn t)
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hnn t).1 hzero_sum s
        (Finset.mem_univ s)
      simpa [strictDominantGame, hi] using hs0
    funext s
    rw [productWeight_single]
    by_cases hs : s = fun _ => true
    · subst hs
      have hsum := hw.1.sum_eq_one
      rw [Finset.sum_eq_single (fun _ => true) (fun t _ ht => hzero t ht) (by simp)] at hsum
      simpa using hsum
    · simp [hs, hzero s hs]
  exact huniq w₁ hw₁

/-- Direct downstream evaluation of `irrationalThreePlayerGame.cost` under an ordinary `module`
import (without `import all`). -/
example : irrationalThreePlayerGame.cost 0 (fun _ => false) = 0 := rfl

example : irrationalThreePlayerGame.cost 0 (fun _ => false) = 0 := by simp

/-- Every cost entry of `irrationalThreePlayerGame` lies in `{-2, -1, 0, 1, 2}`. -/
theorem irrationalThreePlayerGame_cost_mem_range (i : Fin 3) (s : Fin 3 → Bool) :
    irrationalThreePlayerGame.cost i s ∈ ({-2, -1, 0, 1, 2} : Set ℝ) := by
  obtain ⟨z, hz, hlo, hhi⟩ := irrationalThreePlayerGame_cost_int i s
  have hz5 : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by omega
  rcases hz5 with rfl | rfl | rfl | rfl | rfl <;> simp [hz]

/-- All five values `{-2, -1, 0, 1, 2}` are attained as costs of `irrationalThreePlayerGame`. -/
theorem irrationalThreePlayerGame_cost_attains_all :
    irrationalThreePlayerGame.cost 1 (fun _ => true) = -2 ∧
    irrationalThreePlayerGame.cost 0 (fun | 0 => true | 1 => false | 2 => false) = -1 ∧
    irrationalThreePlayerGame.cost 0 (fun _ => false) = 0 ∧
    irrationalThreePlayerGame.cost 0 (fun | 0 => true | 1 => true | 2 => false) = 1 ∧
    irrationalThreePlayerGame.cost 0 (fun _ => true) = 2 := by
  let s₁₀₀ : Fin 3 → Bool := fun | 0 => true | 1 => false | 2 => false
  let s₁₁₀ : Fin 3 → Bool := fun | 0 => true | 1 => true | 2 => false
  have h₁₀₀ : s₁₀₀ 0 = true ∧ s₁₀₀ 1 = false ∧ s₁₀₀ 2 = false := ⟨rfl, rfl, rfl⟩
  have h₁₁₀ : s₁₁₀ 0 = true ∧ s₁₁₀ 1 = true ∧ s₁₁₀ 2 = false := ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · simp only [irrationalThreePlayerGame_cost_one, eq_self, ↓reduceIte]
    norm_num
  · change irrationalThreePlayerGame.cost 0 s₁₀₀ = -1
    simp only [irrationalThreePlayerGame_cost_zero, h₁₀₀.1, h₁₀₀.2.1, h₁₀₀.2.2, eq_self,
      ↓reduceIte, Bool.false_eq_true]
    norm_num
  · change irrationalThreePlayerGame.cost 0 s₁₁₀ = 1
    simp only [irrationalThreePlayerGame_cost_zero, h₁₁₀.1, h₁₁₀.2.1, h₁₁₀.2.2, eq_self,
      ↓reduceIte, Bool.false_eq_true]
    norm_num
  · simp only [irrationalThreePlayerGame_cost_zero, eq_self, ↓reduceIte]
    norm_num

/-- Downstream evaluation of `irrationalThreePlayerGame.deviationCost` at
`irrationalThreePlayerEq`. -/
example : irrationalThreePlayerGame.deviationCost irrationalThreePlayerEq 0 false = 0 := by
  simp

example : irrationalThreePlayerGame.deviationCost irrationalThreePlayerEq 0 true = 0 := by
  rw [irrationalThreePlayerGame_deviationCost_true
    (fun i => (isMixedNash_irrationalThreePlayerGame_iff.2 rfl).1 i)]
  simp only [irrationalThreePlayerEq_true, eq_self, ↓reduceIte, one_mul]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  linarith

end CslibFrontierTests.GameTheory.IrrationalNash

/-! ### Matching pennies totally mixed Nash uniqueness -/

namespace CslibFrontierTests.GameTheory.Semialgebraic

open Cslib Cslib.GameTheory

private def pennies : CostGame (Fin 2) (fun _ => Bool) where
  cost i s := if (s 0 == s 1) = (i == 0) then 0 else 1

private theorem pennies_deviationCost_eq (p : Fin 2 → Bool → ℝ) (i : Fin 2) (a : Bool) :
    pennies.deviationCost p i a =
      ∑ s : Bool × Bool, p 0 s.1 * p 1 s.2 *
        pennies.cost i (Function.update ![s.1, s.2] i a) := by
  rw [CostGame.deviationCost_def, ← (piFinTwoEquiv fun _ => Bool).symm.sum_comp]
  simp [productWeight_def, Fin.prod_univ_two]
  rfl

theorem pennies_isTotallyMixedNash_iff (p : Fin 2 → Bool → ℝ) :
    pennies.IsTotallyMixedNash p ↔ ∀ i b, p i b = 1 / 2 := by
  rw [CostGame.isTotallyMixedNash_iff]
  simp only [pennies_deviationCost_eq, Fintype.sum_prod_type, Fintype.sum_bool, Fin.forall_fin_two,
    Bool.forall_bool]
  norm_num [pennies, Function.update, Fin.forall_fin_two]
  constructor
  · rintro ⟨-, ⟨h0, h1⟩, e0, e1⟩
    have k1 : p 1 true = p 1 false := by
      linear_combination e0.1 - (p 1 true - p 1 false) * h0
    have k0 : p 0 false = p 0 true := by
      linear_combination e1.1 - (p 0 false - p 0 true) * h1
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h00, h01⟩, h10, h11⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [h00, h01, h10, h11] <;> norm_num

end CslibFrontierTests.GameTheory.Semialgebraic

/-! ### Discontinuous pricing-game tie-breaking and Borel payoff boundaries -/

namespace CslibFrontierTests.GameTheory.PricingGame

open Cslib.GameTheory.PricingGame MeasureTheory Set

example : seller1Payoff (3 / 4) (3 / 4) = 3 / 2 ∧ seller2Payoff (3 / 4) (3 / 4) = 3 / 4 := by
  simp only [seller1Payoff, seller2Payoff, le_refl, ↓reduceIte, lt_irrefl]
  norm_num

example :
    borelPayoff₁Pure (3 / 4) pricingEqMeasure = 1 ∧
      borelPayoff₂Pure pricingEqMeasure (3 / 4) = 1 ∧
      borelPayoff₁Pure (1 / 4) pricingEqMeasure = 1 / 2 ∧
      borelPayoff₂Pure pricingEqMeasure (1 / 4) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [borelPayoff₁Pure_pricingEqMeasure (by norm_num)]; norm_num
  · rw [borelPayoff₂Pure_pricingEqMeasure (by norm_num)]; norm_num
  · rw [borelPayoff₁Pure_pricingEqMeasure (by norm_num)]; norm_num
  · rw [borelPayoff₂Pure_pricingEqMeasure (by norm_num)]; norm_num

end CslibFrontierTests.GameTheory.PricingGame
