/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Dave Golland
-/

module
-- upstream: candidate (Mathlib, principal-minor determinant expansion)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Principal-minor expansion of a diagonal perturbation

In the determinant of `M + diagonal d`, choosing rows of `M` on `S` leaves a principal
minor on `S` and one diagonal factor `d i` for each index outside `S`.

## Main result

* `Cslib.ForMathlib.Matrix.det_add_diagonal_eq_sum_principal_minors`: the expansion over all
  subsets, including the empty minor.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

/-- The determinant of `M + diagonal d` is the sum of the principal minors of `M`, each
multiplied by the product of the diagonal entries `d i` outside that minor. -/
theorem det_add_diagonal_eq_sum_principal_minors {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (M : Matrix n n R) (d : n → R) :
    (M + diagonal d).det =
      ∑ S : Finset n, (M.submatrix (Subtype.val : S → n) Subtype.val).det * ∏ i ∈ Sᶜ, d i := by
  change detRowAlternating (M.row + (diagonal d).row) = _
  rw [detRowAlternating.map_add_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hrows : S.piecewise M.row (diagonal d).row =
      fun i => (if i ∈ Sᶜ then d i else 1) • S.piecewise M.row (1 : Matrix n n R).row i := by
    funext i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, ← Matrix.diagonal_one, ← Pi.single_smul', smul_eq_mul]
  rw [hrows, detRowAlternating.map_smul_univ, Finset.prod_ite_mem_eq, smul_eq_mul]
  change (∏ i ∈ Sᶜ, d i) * (Matrix.of (S.piecewise M.row (1 : Matrix n n R).row)).det = _
  rw [det_piecewise_one_eq_submatrix_det]
  exact mul_comm _ _

end Cslib.ForMathlib.Matrix
