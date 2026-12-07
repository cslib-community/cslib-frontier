/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of exact matrix cross interpolation)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.CrossInterpolation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Cross-interpolation boundary tests

A rectangular matrix with a nonsymmetric rank-two core gives total `9`; reversing its row and
column marginals gives `6`. A single modified entry in a rank-one matrix forces a second pivot.
The empty selection and a singular selected minor exercise the two boundaries of the
discrepancy oracle.
-/

open Matrix
open scoped Matrix BigOperators

-- This module contains regression witnesses, not a public library interface.
set_option linter.privateModule false

namespace CslibFrontierTests.MatrixCrossInterpolation

private def weighted : Matrix (Fin 2) (Fin 3) ℚ := ![![1, 2, 4], ![3, 6, 12]]

private def selectedRow : Fin 1 → Fin 2 := fun _ => 0

private def selectedCol : Fin 1 → Fin 3 := fun _ => 0

private theorem weighted_core : weighted.submatrix selectedRow selectedCol = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

private theorem weighted_reconstructed :
    crossInterpolation weighted selectedRow selectedCol = weighted := by
  ext i j
  rw [crossInterpolation_apply, weighted_core]
  simp only [inv_one, one_mulVec, dotProduct, Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;> norm_num [weighted, selectedRow, selectedCol]

-- Weighted entries count multiple interior completions: contraction is an integer larger than
-- the number of boundary assignments.
example : (∑ i, ∑ j, weighted i j) = 28 := by
  norm_num [weighted, Fin.sum_univ_succ]

example :
    (∑ i, ∑ j, weighted i j) =
      (fun a => ∑ i, weighted i (selectedCol a)) ⬝ᵥ
        ((weighted.submatrix selectedRow selectedCol)⁻¹ *ᵥ
          fun a => ∑ j, weighted (selectedRow a) j) := by
  conv_lhs => rw [← weighted_reconstructed]
  exact sum_crossInterpolation weighted selectedRow selectedCol

-- A nonsymmetric two-dimensional core makes exchanging the marginals observable.
private def oriented : Matrix (Fin 2) (Fin 3) ℚ := ![![1, 1, 2], ![0, 1, 4]]

private theorem oriented_core :
    oriented.submatrix (id : Fin 2 → Fin 2) (Fin.castSucc : Fin 2 → Fin 3) =
      ![![1, 1], ![0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem oriented_inverse :
    (oriented.submatrix (id : Fin 2 → Fin 2) (Fin.castSucc : Fin 2 → Fin 3))⁻¹ =
      ![![1, -1], ![0, 1]] := by
  apply Matrix.inv_eq_right_inv
  rw [oriented_core]
  decide +kernel

private theorem oriented_reconstructed :
    crossInterpolation oriented (id : Fin 2 → Fin 2) (Fin.castSucc : Fin 2 → Fin 3) =
      oriented :=
  crossInterpolation_eq_of_rank_le (by rw [oriented_core]; decide +kernel)
    (by simpa using rank_le_card_height oriented)

example :
    (∑ i, ∑ j, oriented i j) =
      (fun a : Fin 2 => ∑ i, oriented i (Fin.castSucc a)) ⬝ᵥ
        ((oriented.submatrix id Fin.castSucc)⁻¹ *ᵥ fun a => ∑ j, oriented a j) := by
  conv_lhs => rw [← oriented_reconstructed]
  exact sum_crossInterpolation oriented id Fin.castSucc

example :
    (fun a : Fin 2 => ∑ i, oriented i (Fin.castSucc a)) ⬝ᵥ
        ((oriented.submatrix id Fin.castSucc)⁻¹ *ᵥ fun a => ∑ j, oriented a j) = 9 ∧
      (fun a : Fin 2 => ∑ j, oriented a j) ⬝ᵥ
        ((oriented.submatrix id Fin.castSucc)⁻¹ *ᵥ
          fun a => ∑ i, oriented i (Fin.castSucc a)) = 6 := by
  simp only [oriented_inverse]
  norm_num [oriented, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private def perturbed : Matrix (Fin 2) (Fin 3) ℚ := ![![1, 2, 4], ![3, 7, 12]]

private theorem perturbed_core : perturbed.submatrix selectedRow selectedCol = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

private theorem perturbed_discrepancy :
    perturbed 1 1 ≠ crossInterpolation perturbed selectedRow selectedCol 1 1 := by
  rw [crossInterpolation_apply, perturbed_core]
  norm_num [perturbed, selectedRow, selectedCol, dotProduct, Fin.sum_univ_one]

example : 1 < perturbed.rank :=
  rank_lt_of_ne_crossInterpolation (by simp [perturbed_core]) perturbed_discrepancy

example : crossResidualNumerator perturbed selectedRow selectedCol 1 1 = 1 := by
  rw [crossResidualNumerator_eq (by simp [perturbed_core]), crossInterpolation_apply,
    perturbed_core]
  norm_num [perturbed, selectedRow, selectedCol, dotProduct, Fin.sum_univ_one]

-- No pivots: the interpolant is zero and the discrepancy is the original entry.
example (A : Matrix (Fin 2) (Fin 3) ℚ) :
    crossInterpolation A (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → Fin 3) = 0 := by
  ext i j
  simp [crossInterpolation, Matrix.mul_apply]

example (A : Matrix (Fin 2) (Fin 3) ℚ) (i : Fin 2) (j : Fin 3) :
    crossResidualNumerator A (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → Fin 3) i j =
      A i j := by
  rw [crossResidualNumerator_eq (by simp)]
  simp [crossInterpolation, Matrix.mul_apply]

-- A zero selected core is a valid matrix input but does not satisfy the reconstruction premise.
private def singularCore : Matrix (Fin 2) (Fin 2) ℚ := ![![0, 1], ![1, 0]]

example : (singularCore.submatrix selectedRow selectedRow).det = 0 := by
  rw [Matrix.det_fin_one]
  rfl

end CslibFrontierTests.MatrixCrossInterpolation
