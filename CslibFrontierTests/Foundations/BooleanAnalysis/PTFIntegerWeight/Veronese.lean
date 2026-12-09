/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.Veronese
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Veronese Matrix Clients and `d = 0` Boundary Check

Exercises `Cslib.BitString.veroneseBitMatrix`, `Cslib.BitString.veroneseSignMatrix`,
`Cslib.BitString.abs_det_veroneseSignMatrix_eq`, and the column-replacement Cramer bounds at
`n = 2, d = 1` with asymmetric rows `00, 10, 11`, plus the `d = 0` (`N = 1`) boundary showing why
`exists_sq_det_veroneseBitMatrix_gt` requires `2 ≤ N`.
-/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.PTFIntegerWeight.Veronese

open Cslib.BitString Finset

/-- Enumerating `veroneseIndex 2 1` (`∅, {0}, {1}`) with asymmetric rows `00, 10, 11` gives
`|det V_{2, 1}| = 1` and `|det Ψ_1| = 4 = 2 ^ K(2, 1)`. -/
example :
    let rows : veroneseIndex 2 1 → (Fin 2 → Bool) := fun S =>
      if S.val = ∅ then ![false, false]
      else if (0 : Fin 2) ∈ S.val then ![true, false]
      else ![true, true]
    Function.Injective rows ∧
    Fintype.card (veroneseIndex 2 1) = 3 ∧
    veroneseDegreeSum 2 1 = 2 ∧
    |(veroneseBitMatrix 2 1 rows).det| = 1 ∧
    |(veroneseSignMatrix 2 1 rows).det| = 4 ∧
    ((veroneseBitMatrix 2 1 rows).updateCol ⟨{(0 : Fin 2)}, by decide⟩
      (fun r =>
        if r.val = ∅ then 0 else if (0 : Fin 2) ∈ r.val then (-1 / 2 : ℝ) else -1)).det ^ 2 *
      (4 : ℝ) ^ (∑ U : veroneseIndex 2 1, if {(0 : Fin 2)} ⊆ U.val then 1 else #U.val) ≤ 27 := by
  intro rows
  let S0 : veroneseIndex 2 1 := ⟨∅, by decide⟩
  let S1 : veroneseIndex 2 1 := ⟨{0}, by decide⟩
  let S2 : veroneseIndex 2 1 := ⟨{1}, by decide⟩
  have hS_inj : Function.Injective rows := by
    intro a b hab
    rcases a with ⟨sa, hsa⟩; rcases b with ⟨sb, hsb⟩
    have ha : sa = ∅ ∨ sa = {0} ∨ sa = {1} := by decide +revert
    have hb : sb = ∅ ∨ sb = {0} ∨ sb = {1} := by decide +revert
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | rfl | (exfalso; have := congrFun hab 0; have := congrFun hab 1; simp_all [rows])
  have hcard : Fintype.card (veroneseIndex 2 1) = 3 := by
    rw [card_veroneseIndex_eq_sum_choose]; decide
  have hK : veroneseDegreeSum 2 1 = 2 := by
    rw [veroneseDegreeSum_eq_sum_choose]; decide
  let e : Fin 3 ≃ veroneseIndex 2 1 :=
    { toFun := fun i => match i with | 0 => S0 | 1 => S1 | 2 => S2
      invFun := fun S => if S.val = ∅ then 0 else if (0 : Fin 2) ∈ S.val then 1 else 2
      left_inv := fun i => by fin_cases i <;> decide
      right_inv := fun ⟨s, hs⟩ => by
        have hs' : s = ∅ ∨ s = {0} ∨ s = {1} := by decide +revert
        rcases hs' with rfl | rfl | rfl <;> dsimp }
  have hbit_det : (veroneseBitMatrix 2 1 rows).det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self e (veroneseBitMatrix 2 1 rows), Matrix.det_fin_three]
    have hm : ∀ (a b : Fin 3),
        (veroneseBitMatrix 2 1 rows).submatrix e e a b =
          match a, b with
          | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
          | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0
          | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 := fun a b => by
      fin_cases a <;> fin_cases b <;>
        simp [veroneseBitMatrix, monomial, bitVal, rows, e, S0, S1, S2]
    simp only [hm]; norm_num
  have hsign_abs : |(veroneseSignMatrix 2 1 rows).det| = 4 := by
    rw [abs_det_veroneseSignMatrix_eq, hK, hbit_det]
    norm_num
  have hcramer := sq_det_veroneseBitMatrix_updateCol_le 2 1 rows S1 (by decide)
    (fun r => if r.val = ∅ then 0 else if (0 : Fin 2) ∈ r.val then (-1 / 2 : ℝ) else -1)
    fun r => by split_ifs <;> constructor <;> norm_num
  rw [hcard] at hcramer
  refine ⟨hS_inj, hcard, hK, by rw [hbit_det]; norm_num, hsign_abs, ?_⟩
  simp only [S1, singleton_subset_iff] at hcramer
  refine hcramer.trans_eq (by norm_num)

/-- At `d = 0` (`N = 1`), every `1 × 1` character submatrix `veroneseSignMatrixSubset 1 0 R` has
squared determinant `1 = 1!`, explaining why `exists_sq_det_veroneseBitMatrix_gt` needs `2 ≤ N`. -/
example (R : Set.powersetCard (Fin 1 → Bool) (Fintype.card (veroneseIndex 1 0))) :
    Fintype.card (veroneseIndex 1 0) = 1 ∧ (veroneseSignMatrixSubset 1 0 R).det ^ 2 = 1 := by
  have hcard : Fintype.card (veroneseIndex 1 0) = 1 := by
    rw [card_veroneseIndex_eq_sum_choose]; decide
  let s0 : veroneseIndex 1 0 := ⟨∅, by decide⟩
  let e : Fin 1 ≃ veroneseIndex 1 0 :=
    { toFun := fun _ => s0
      invFun := fun _ => 0
      left_inv := fun i => (Fin.eq_zero i).symm
      right_inv := fun S => Subtype.ext (by
        have h := S.property
        exact (card_eq_zero.mp (Nat.le_zero.mp h)).symm) }
  have hdet : (veroneseSignMatrixSubset 1 0 R).det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self e (veroneseSignMatrixSubset 1 0 R), Matrix.det_fin_one]
    simp [veroneseSignMatrixSubset, veroneseSignMatrix, e, s0]
  exact ⟨hcard, by rw [hdet, one_pow]⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.PTFIntegerWeight.Veronese
