/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Computability.Complexity.Problems.VectorPartition.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Vector Partition Tests

Concrete evaluations of `vectorPartitionCount`, `vectorPartitionCount_eq_ncard`,
`PiecewiseQuasipoly.eval`, and `computableInPolyTime_vectorPartitionCount`.
-/

namespace Cslib.Complexity.VectorPartition.Tests

open Cslib.Complexity.VectorPartition

/-- 1D coin-change matrix `A = [1  2]`. -/
private def coinMatrix : Matrix (Fin 1) (Fin 2) ℕ :=
  fun _ j => if j.val = 0 then 1 else 2

private theorem coinMatrix_noZeroCol : ∀ j : Fin 2, ∃ i : Fin 1, 0 < coinMatrix i j := by
  intro j
  refine ⟨0, ?_⟩
  fin_cases j <;> simp [coinMatrix]

private theorem coinMatrix_four : vectorPartitionCount coinMatrix (fun _ => 4) = 3 := by
  classical
  have hcard : vectorPartitionCount coinMatrix (fun _ => 4) =
      ({(![4, 0] : Fin 2 → ℕ), ![2, 1], ![0, 2]} : Finset (Fin 2 → ℕ)).card := by
    unfold vectorPartitionCount
    dsimp only
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_two,
      coinMatrix, Finset.mem_insert, Finset.mem_singleton]
    have hsup : (Finset.univ.image fun _ : Fin 1 => (4 : ℤ).toNat).sup id = 4 := by
      simp
    rw [hsup]
    constructor
    · rintro ⟨_, h⟩
      have h0 : (x 0 : ℤ) + 2 * (x 1 : ℤ) = 4 := by simpa using h 0
      have hx1 : x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2 := by omega
      rcases hx1 with h1 | h1 | h1
      · left; funext j; fin_cases j <;> simp <;> omega
      · right; left; funext j; fin_cases j <;> simp <;> omega
      · right; right; funext j; fin_cases j <;> simp <;> omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨fun j => by fin_cases j <;> decide, fun i => by fin_cases i; norm_num⟩
      · exact ⟨fun j => by fin_cases j <;> decide, fun i => by fin_cases i; norm_num⟩
      · exact ⟨fun j => by fin_cases j <;> decide, fun i => by fin_cases i; norm_num⟩
  rw [hcard]
  have h12 : (![4, 0] : Fin 2 → ℕ) ≠ ![2, 1] := fun h => by
    have := congrFun h 0; norm_num at this
  have h13 : (![4, 0] : Fin 2 → ℕ) ≠ ![0, 2] := fun h => by
    have := congrFun h 0; norm_num at this
  have h23 : (![2, 1] : Fin 2 → ℕ) ≠ ![0, 2] := fun h => by
    have := congrFun h 0; norm_num at this
  simp [Finset.card_insert_of_notMem, h12, h13, h23]

/-- Making change for `4` with coins `{1, 2}` has exactly 3 solutions: `(4, 0), (2, 1), (0, 2)`. -/
example : vectorPartitionCount coinMatrix (fun _ => 4) = 3 := coinMatrix_four

/-- Negative right-hand side yields zero partitions. -/
example : vectorPartitionCount coinMatrix (fun _ => -1) = 0 := by
  classical
  simp only [vectorPartitionCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  have h0 := h 0
  have hnn : (0 : ℤ) ≤ ∑ j : Fin 2, (coinMatrix 0 j : ℤ) * (x j : ℤ) :=
    Finset.sum_nonneg fun j _ => by positivity
  omega

/-- With `m = 0` columns, `b = 0` has 1 solution (`Fin.elim0`). -/
example (A : Matrix (Fin 1) (Fin 0) ℕ) : vectorPartitionCount A (fun _ => 0) = 1 := by
  classical
  have huniq :
      (Fintype.piFinset fun _ : Fin 0 => Finset.range
          ((Finset.univ.image fun _ : Fin 1 => (0 : ℤ).toNat).sup id + 1)).filter
        (fun x => ∀ i : Fin 1, ∑ j : Fin 0, (A i j : ℤ) * (x j : ℤ) = 0) = {Fin.elim0} := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
    exact ⟨fun _ => funext fun j => j.elim0, fun _ => ⟨fun j => j.elim0, fun _ => by simp⟩⟩
  simp only [vectorPartitionCount, huniq, Finset.card_singleton]

/-- With `m = 0` columns, a nonzero right-hand side has 0 solutions. -/
example (A : Matrix (Fin 1) (Fin 0) ℕ) : vectorPartitionCount A (fun _ => 1) = 0 := by
  classical
  simp only [vectorPartitionCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  have h0 := h 0
  simp at h0

/-- Unrestricted `Set.ncard` characterization holds for `coinMatrix`. -/
example :
    {x : Fin 2 → ℕ | ∀ i : Fin 1, ∑ j : Fin 2, (coinMatrix i j : ℤ) * (x j : ℤ) = 4}.ncard = 3 := by
  rw [← vectorPartitionCount_eq_ncard coinMatrix coinMatrix_noZeroCol (fun _ => 4)]
  exact coinMatrix_four

/-- Concrete `PiecewiseQuasipoly.eval` example: `b ↦ (b 0 : ℚ)` on even nonnegative `b 0`. -/
example :
    let pc : QuasiPiece 1 :=
      { ineqs := [{ coeffs := fun _ => 1, const := 0 }],
        modulus := 2,
        modulus_pos := by decide,
        res := fun _ => 0,
        poly := MvPolynomial.X 0 }
    PiecewiseQuasipoly.eval [pc] (fun _ => 6) = 6 ∧
    PiecewiseQuasipoly.eval [pc] (fun _ => 5) = 0 := by
  constructor
  · simp [PiecewiseQuasipoly.eval, QuasiPiece.eval, QuasiPiece.matches, AffineIneq.holds,
      AffineIneq.eval]
  · simp [PiecewiseQuasipoly.eval, QuasiPiece.eval, QuasiPiece.matches]

/-- Binary polynomial-time computability holds on `coinMatrix`. -/
example :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun l : List ℕ => vectorPartitionCount coinMatrix (fun i : Fin 1 => (l.getD i.val 0 : ℤ)))
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
  computableInPolyTime_vectorPartitionCount coinMatrix coinMatrix_noZeroCol

end Cslib.Complexity.VectorPartition.Tests
