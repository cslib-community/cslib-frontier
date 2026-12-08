/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate (Mathlib, degrees of polynomial determinants)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Degree of a polynomial determinant

Column-wise degree bounds on a matrix of polynomials add to bound the degree of its determinant.
-/

public section

open Polynomial

namespace Matrix

variable {F : Type*} [Field F]

/-- If entries in column `j` have degree at most `d j`, the determinant has degree at most
the sum of the column bounds. -/
theorem natDegree_det_le_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ F[X]) (d : κ → ℕ) (hM : ∀ i j, (M i j).natDegree ≤ d j) :
    M.det.natDegree ≤ ∑ j, d j := by
  rw [Matrix.det_apply]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  rw [Function.comp_apply, Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  have hunit : ((Equiv.Perm.sign σ : ℤ) : F[X]).natDegree = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hunit, zero_add]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => hM (σ i) i)

end Matrix
