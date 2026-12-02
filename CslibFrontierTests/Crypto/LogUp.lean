/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.LogUp
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete and Boundary Tests for Grand-Product Multiset Check and LogUp

Concrete tests over prime fields `ZMod 11` and `ZMod 3`:
1. Permutation equivalence and grand-product mismatch probability bound (`≤ 3 / 11`) over `ZMod 11`.
2. Valid LogUp lookup over `ZMod 11`: `f = [2, 5, 2, 7]`, `t = [2, 5, 7]`, `m = ![2, 1, 1]`.
3. Invalid out-of-table witness `f = [2, 9]` over `ZMod 11`: rejected in `RatFunc (ZMod 11)`,
   rejected at challenge `β = 1`, and concrete challenge acceptance probability `≤ 3 / 11`.
4. Sharp characteristic-wraparound counterexample over `ZMod 3`: when `f.length = 3` violates
   `f.length < 3`, `f = [1, 1, 1]` against the empty table `t = []` satisfies the LogUp identity
   identically in `RatFunc (ZMod 3)` because `3 = 0` in `ZMod 3`.
5. Pole-agreement boundary over `ZMod 3`: `f = [1, 2]` against `t = [1]` (`m = ![1]`) agrees at
   `β = -2` via `0⁻¹ = 0`, illustrating why `toOuterMeasure_logUp_eval_eq_le` excludes poles.
-/

public section

namespace CslibFrontierTests.Crypto.LogUp

open Cslib.Probability Cslib.Crypto.Protocols.LogUp

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

theorem grandProd_perm_and_mismatch_zmod11 :
    let a : List (ZMod 11) := [1, 2, 2]
    let b : List (ZMod 11) := [1, 1, 2]
    grandProdPoly ([2, 5, 2, 7] : List (ZMod 11)) =
        grandProdPoly ([7, 2, 5, 2] : List (ZMod 11)) ∧
      grandProdPoly a ≠ grandProdPoly b ∧
      (PMF.uniformOfFintype (ZMod 11)).toOuterMeasure
          {γ | (a.map (fun x => γ + x)).prod = (b.map (fun x => γ + x)).prod} ≤
        (3 : ENNReal) / 11 := by
  have hne : Multiset.ofList ([1, 2, 2] : List (ZMod 11)) ≠ Multiset.ofList [1, 1, 2] := by
    decide
  refine ⟨(grandProdPoly_eq_iff _ _).mpr (by decide),
    (grandProdPoly_eq_iff _ _).not.mpr hne, ?_⟩
  simpa [ZMod.card] using toOuterMeasure_grandProd_eval_eq_le (F := ZMod 11) hne

theorem logUp_valid_zmod11 :
    let f : List (ZMod 11) := [2, 5, 2, 7]
    let t : List (ZMod 11) := [2, 5, 7]
    let m : Fin t.length → ℕ := ![2, 1, 1]
    logUpWitnessRat f = logUpTableRat t m ∧
      (∀ β : ZMod 11, logUpWitnessEval f β = logUpTableEval t m β) ∧
      logUpWitnessEval f 1 = (6 : ZMod 11) := by
  have ht : ([2, 5, 7] : List (ZMod 11)).Nodup := by decide
  have hmem : ∀ x ∈ ([2, 5, 2, 7] : List (ZMod 11)), x ∈ [2, 5, 7] := by decide
  have hm : ∀ j : Fin ([2, 5, 7] : List (ZMod 11)).length,
      (![2, 1, 1] : Fin 3 → ℕ) j = ([2, 5, 2, 7] : List (ZMod 11)).count ([2, 5, 7])[j] := by
    intro j
    fin_cases j <;> decide
  refine ⟨logUp_complete_ratFunc ht hmem hm, logUp_complete_eval ht hmem hm, ?_⟩
  have h3 : (3 : ZMod 11)⁻¹ = 4 := inv_eq_of_mul_eq_one_left (by decide)
  have h6 : (6 : ZMod 11)⁻¹ = 2 := inv_eq_of_mul_eq_one_left (by decide)
  have h8 : (8 : ZMod 11)⁻¹ = 7 := inv_eq_of_mul_eq_one_left (by decide)
  simp only [logUpWitnessEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [show (1 + 2 : ZMod 11) = 3 by decide, show (1 + 5 : ZMod 11) = 6 by decide,
    show (1 + 7 : ZMod 11) = 8 by decide, h3, h6, h8]
  decide

theorem logUp_invalid_outOfTable_zmod11 :
    let f : List (ZMod 11) := [2, 9]
    let t : List (ZMod 11) := [2, 5, 7]
    let m : Fin t.length → ℕ := ![1, 0, 0]
    logUpWitnessRat f ≠ logUpTableRat t m ∧
      logUpWitnessEval f 1 ≠ logUpTableEval t m 1 ∧
      (PMF.uniformOfFintype (ZMod 11)).toOuterMeasure
          {β : ZMod 11 | (∀ x ∈ f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
            logUpWitnessEval f β = logUpTableEval t m β} ≤
        (3 : ENNReal) / 11 := by
  have ht : ([2, 5, 7] : List (ZMod 11)).Nodup := by decide
  have hf : ([2, 9] : List (ZMod 11)).length < 11 := by decide
  have hm : ∀ j : Fin ([2, 5, 7] : List (ZMod 11)).length,
      (![1, 0, 0] : Fin 3 → ℕ) j < 11 := by
    intro j
    fin_cases j <;> decide
  have hnot : ¬ (∀ x ∈ ([2, 9] : List (ZMod 11)), x ∈ [2, 5, 7]) := by decide
  refine ⟨fun heq => hnot (logUp_sound_zmod ht hf hm heq).left, ?_, ?_⟩
  · have h3 : (3 : ZMod 11)⁻¹ = 4 := inv_eq_of_mul_eq_one_left (by decide)
    have h10 : (10 : ZMod 11)⁻¹ = 10 := inv_eq_of_mul_eq_one_left (by decide)
    dsimp only [logUpWitnessEval, logUpTableEval]
    simp only [List.length_cons, List.length_nil]
    rw [Fin.sum_univ_three]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.cast_one, Nat.cast_zero, one_mul, zero_mul]
    change (1 + 2 : ZMod 11)⁻¹ + (1 + 9 : ZMod 11)⁻¹ ≠ (1 + 2 : ZMod 11)⁻¹
    rw [show (1 + 2 : ZMod 11) = 3 by decide,
      show (1 + 9 : ZMod 11) = 10 by decide, h3, h10]
    decide
  · have hbound := toOuterMeasure_logUp_eval_eq_le (q := 11) ht hf hm
      (Or.inl ⟨9, by decide, by decide⟩)
    have hcard : ([2, 9].toFinset ∪ [2, 5, 7].toFinset : Finset (ZMod 11)).card - 1 = 3 := by
      decide
    rw [hcard] at hbound
    exact hbound

theorem logUp_charWraparound_zmod3 :
    let f : List (ZMod 3) := [1, 1, 1]
    let t : List (ZMod 3) := []
    let m : Fin t.length → ℕ := Fin.elim0
    logUpWitnessRat f = logUpTableRat t m ∧
      (∀ β : ZMod 3, logUpWitnessEval f β = logUpTableEval t m β) ∧
      (∃ x ∈ f, x ∉ t) := by
  have hrat :
      logUpWitnessRat ([1, 1, 1] : List (ZMod 3)) =
        logUpTableRat ([] : List (ZMod 3)) Fin.elim0 := by
    unfold logUpWitnessRat logUpTableRat
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
    have hzero3 : ((3 : ℕ) : RatFunc (ZMod 3)) = 0 := by
      rw [← map_natCast (RatFunc.C (K := ZMod 3)) 3, ZMod.natCast_self, map_zero]
    have hsum3 :
        (RatFunc.X + RatFunc.C (1 : ZMod 3))⁻¹ +
            ((RatFunc.X + RatFunc.C (1 : ZMod 3))⁻¹ +
              (RatFunc.X + RatFunc.C (1 : ZMod 3))⁻¹) =
          ((3 : ℕ) : RatFunc (ZMod 3)) * (RatFunc.X + RatFunc.C (1 : ZMod 3))⁻¹ := by
      ring
    rw [hsum3, hzero3, zero_mul]
  refine ⟨hrat, ?_, ⟨1, by decide, by decide⟩⟩
  intro β
  unfold logUpWitnessEval logUpTableEval
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
  have h3 : ∀ x : ZMod 3, x + (x + x) = 0 := by decide
  exact h3 _

theorem logUp_poleAgreement_zmod3 :
    logUpWitnessEval ([1, 2] : List (ZMod 3)) (-2) =
        logUpTableEval ([1] : List (ZMod 3)) ![1] (-2) ∧
      (-2 : ZMod 3) + 2 = 0 ∧
      ∃ x ∈ ([1, 2] : List (ZMod 3)), x ∉ ([1] : List (ZMod 3)) := by
  refine ⟨?_, by decide, ⟨2, by decide, by decide⟩⟩
  unfold logUpWitnessEval logUpTableEval
  simp [show (-2 + 2 : ZMod 3) = 0 by decide]

end CslibFrontierTests.Crypto.LogUp
