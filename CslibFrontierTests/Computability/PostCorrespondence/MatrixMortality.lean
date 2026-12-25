/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.PostCorrespondence.MatrixMortality

/-!
# Tests for the mortality problem of integer matrices

Concrete mortal and non-mortal lists of integer matrices, and both directions of the reduction from
Post's correspondence problem on concrete instances.
-/

@[expose] public section

namespace CslibFrontierTests.MatrixMortality

open Cslib Cslib.PostCorrespondence Cslib.MatrixMortality

/-! ### Lists of matrices -/

example : ¬IsMortal ([] : List (Matrix (Fin 3) (Fin 3) ℤ)) := not_isMortal_nil

example : IsMortal [(0 : Matrix (Fin 3) (Fin 3) ℤ)] := isMortal_of_zero_mem (by simp)

/-- A nilpotent matrix forms a mortal list, although the list does not contain the zero matrix. -/
example : IsMortal [(!![0, 1, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℤ)] :=
  ⟨List.replicate 3 !![0, 1, 0; 0, 0, 1; 0, 0, 0], by decide, by decide, by decide⟩

example : (0 : Matrix (Fin 3) (Fin 3) ℤ) ∉ [!![0, 1, 0; 0, 0, 1; 0, 0, 0]] := by decide

/-- Matrices with nonzero determinants, not all of them invertible over the integers. -/
example : ¬IsMortal [(!![1, 1, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ),
    !![2, 0, 0; 0, 3, 1; 0, 0, -1]] :=
  not_isMortal_of_det_ne_zero (by simp [Matrix.det_fin_three])

example : ¬IsMortal [(!![2] : Matrix (Fin 1) (Fin 1) ℤ), !![-3]] := by
  rw [isMortal_one_iff]
  decide

/-! ### A solvable instance -/

/-- The dominoes `1 / 10` and `01 / 1`, with the match `101`. -/
def solvableInstance : List (Domino Bool) := [⟨[true], [true, false]⟩, ⟨[false, true], [true]⟩]

/-- The four matrices of `solvableInstance`. -/
def solvableMatrices : List (Matrix (Fin 3) (Fin 3) ℤ) :=
  [!![3, 0, 2; 0, 9, 5; 0, 0, 1], !![9, 0, 7; 0, 3, 2; 0, 0, 1],
    !![0, 0, 0; 0, 0, 0; 3, -9, -3], !![0, 0, 0; 0, 0, 0; 9, -3, 5]]

example : mortalityMatrices solvableInstance = solvableMatrices := by decide

/-- An explicit product that is zero: the rank-one matrix of the first domino, the matrix of the
second domino, and the rank-one matrix again. -/
theorem isMortal_solvableMatrices : IsMortal solvableMatrices :=
  ⟨[!![0, 0, 0; 0, 0, 0; 3, -9, -3], !![9, 0, 7; 0, 3, 2; 0, 0, 1],
    !![0, 0, 0; 0, 0, 0; 3, -9, -3]], by decide, by decide, by decide⟩

/-- Read back through the reduction, the zero product shows that the instance is solvable. -/
example : Solvable solvableInstance := by
  rw [← isMortal_mortalityMatrices_iff,
    show mortalityMatrices solvableInstance = solvableMatrices by decide]
  exact isMortal_solvableMatrices

/-- As an MPCP instance, the same match needs only two matrices. -/
example : IsMortal [(!![9, 0, 7; 0, 3, 2; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ),
    !![0, 0, 0; 0, 0, 0; 3, -9, -3]] := by
  rw [show [(!![9, 0, 7; 0, 3, 2; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ),
    !![0, 0, 0; 0, 0, 0; 3, -9, -3]] =
      borderedMatrices [⟨[true], [true, false]⟩] [⟨[false, true], [true]⟩] by decide,
    isMortal_borderedMatrices_start_iff
      ⟨⟨[true], [true, false]⟩, [⟨[false, true], [true]⟩]⟩]
  exact ⟨[⟨[false, true], [true]⟩], by simp, by decide⟩

/-! ### Unsolvable instances -/

/-- The single domino `11 / 1` has no match, so its two matrices are not mortal, although the second
one is singular. -/
example : ¬IsMortal [(!![9, 0, 8; 0, 3, 2; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ),
    !![0, 0, 0; 0, 0, 0; 9, -3, 6]] := by
  rw [show [(!![9, 0, 8; 0, 3, 2; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ),
    !![0, 0, 0; 0, 0, 0; 9, -3, 6]] = mortalityMatrices [⟨[true, true], [true]⟩] by decide,
    isMortal_mortalityMatrices_iff]
  exact not_solvable_of_length_lt (by simp)

/-- The empty instance has no matrices and no match. -/
example : ¬IsMortal (mortalityMatrices []) := not_isMortal_nil

/-! ### Decision problems -/

example : ¬ComputablePred (IsMortal : List (Matrix (Fin 5) (Fin 5) ℤ) → Prop) :=
  not_computablePred_isMortal_of_three_le (by decide)

end CslibFrontierTests.MatrixMortality
