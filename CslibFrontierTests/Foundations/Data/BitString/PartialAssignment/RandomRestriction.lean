/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Unit tests for `Cslib.BitString.rpWeight` and `Cslib.BitString.rpProb` -/

namespace CslibFrontierTests.BitString.PartialAssignment.RandomRestriction

open Cslib.BitString Finset Function

-- 1. Single-coordinate weights, nonnegativity, and unit-sum normalization at `p = 1 / 2`.
example :
    rpCoordWeight (1 / 2 : ℝ) none = 1 / 2 ∧
    rpCoordWeight (1 / 2 : ℝ) (some true) = 1 / 4 ∧
    0 ≤ rpCoordWeight (1 / 2 : ℝ) (some false) ∧
    ∑ o : Option Bool, rpCoordWeight (1 / 2 : ℝ) o = 1 := by
  refine ⟨rfl, ?_, rpCoordWeight_nonneg (by norm_num) (by norm_num) _, sum_rpCoordWeight _⟩
  simp only [rpCoordWeight]
  norm_num

-- 2. Concrete product weights, update ratios, and inverse ratios on `Fin 2`.
example :
    let ρ0 : PartialAssignment (Fin 2) := fun i => if i = 0 then none else some true
    rpWeight (1 / 2 : ℝ) ρ0 = 1 / 8 ∧
    rpWeight (1 / 2 : ℝ) (update ρ0 0 (some false)) = 1 / 16 ∧
    rpWeight (1 / 2 : ℝ) ρ0 =
      (2 * (1 / 2) / (1 - (1 / 2))) * rpWeight (1 / 2 : ℝ) (update ρ0 0 (some false)) := by
  intro ρ0
  have hupd := rpWeight_update_some (p := (1 / 2 : ℝ)) (by norm_num) (show ρ0 0 = none from rfl)
    false
  have hinv := rpWeight_eq_mul_update_some (p := (1 / 2 : ℝ)) (by norm_num)
    (show ρ0 0 = none from rfl) false
  have hinv0 := rpWeight_eq_mul_update_some (p := (0 : ℝ)) (by norm_num)
    (show ρ0 0 = none from rfl) false
  have hw : rpWeight (1 / 2 : ℝ) ρ0 = 1 / 8 := by
    simp [rpWeight, ρ0, Fin.prod_univ_two, rpCoordWeight]; norm_num
  have _ : rpWeight (0 : ℝ) ρ0 = 0 := by
    simpa only [mul_zero, zero_div, zero_mul] using hinv0
  exact ⟨hw, by rw [hupd, hw]; norm_num, hinv⟩

-- 3. `rpProb` on a two-element set, monotonicity, nonnegativity, and `rpProb_univ`.
example :
    let ρ0 : PartialAssignment (Fin 2) := fun i => if i = 0 then none else some true
    let ρ1 : PartialAssignment (Fin 2) := fun _ => none
    rpProb (1 / 2 : ℝ) {ρ0, ρ1} = 3 / 8 ∧
    rpProb (1 / 2 : ℝ) {ρ0} ≤ rpProb (1 / 2 : ℝ) {ρ0, ρ1} ∧
    0 ≤ rpProb (1 / 2 : ℝ) {ρ0} ∧
    rpProb (1 / 2 : ℝ) (univ : Finset (PartialAssignment (Fin 2))) = 1 := by
  intro ρ0 ρ1
  have hne : ρ0 ≠ ρ1 := fun h => by have := congrFun h 1; simp [ρ0, ρ1] at this
  refine ⟨?_, rpProb_mono (by norm_num) (by norm_num) (by simp),
    rpProb_nonneg (by norm_num) (by norm_num) _, rpProb_univ _⟩
  rw [rpProb, sum_pair hne]
  simp [rpWeight, ρ0, ρ1, Fin.prod_univ_two, rpCoordWeight]; norm_num

end CslibFrontierTests.BitString.PartialAssignment.RandomRestriction
