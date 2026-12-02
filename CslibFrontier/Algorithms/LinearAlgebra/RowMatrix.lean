/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.LDLCertificate
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Real matrices of rational rows

Exact certificates give matrices as lists of rational rows, read with
`Mathlib.Tactic.Matrix.ofLists` and cast to `ℝ` (`Cslib.LinearAlgebra.realOfRows`,
`Cslib.LinearAlgebra.realOfList`). This module collects the row computations that the
certificate checkers share and the facts that carry them to the real matrices.

## Main definitions

* `Cslib.LinearAlgebra.realOfRows`, `Cslib.LinearAlgebra.realOfList`: the real matrix of rational
  rows and the real vector of a list of rationals.
* `Cslib.LinearAlgebra.isZeroRows`: whether rows read as a matrix are zero.
* `Cslib.LinearAlgebra.rowsMulVec`: the rows of a matrix-vector product.

## Main results

* `Cslib.LinearAlgebra.ofList_rowsMulVec`: `rowsMulVec` computes `ofLists A *ᵥ ofList v`.
* `Cslib.LinearAlgebra.realOfRows_mul`: `rowsMul` computes the product of the real matrices.
* `Cslib.LinearAlgebra.realOfRows_mulVec`: `rowsMulVec` computes the product of the real matrix
  with the real vector.
* `Cslib.LinearAlgebra.realOfRows_eq_zero`: an accepted `isZeroRows` gives the zero matrix.
-/

public section

open Matrix Mathlib.Tactic.Matrix

namespace Cslib.LinearAlgebra

/-- The real `m × n` matrix of rational rows. -/
abbrev realOfRows (m n : ℕ) (rows : List (List ℚ)) : Matrix (Fin m) (Fin n) ℝ :=
  (ofLists m n rows).map ((↑) : ℚ → ℝ)

/-- The real vector of a list of rationals, read with `ofList`. -/
abbrev realOfList (n : ℕ) (l : List ℚ) : Fin n → ℝ := fun i => ((ofList n l i : ℚ) : ℝ)

/-- Whether `rows`, read as an `m × n` matrix, is zero. -/
@[expose] def isZeroRows (m n : ℕ) (rows : List (List ℚ)) : Bool :=
  (List.range m).all fun i => (List.range n).all fun j => (rows.getD i []).getD j 0 == 0

private theorem ofLists_eq_zero_of_isZeroRows {m n : ℕ} {rows : List (List ℚ)}
    (h : isZeroRows m n rows = true) : ofLists m n rows = 0 := by
  ext i j
  simp only [isZeroRows, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  simpa [ofLists_apply, ofList_apply] using h i i.is_lt j j.is_lt

/-- The rows of `A *ᵥ v` for `A` read as `m × n` and `v` read as a length-`n` vector. -/
@[expose] def rowsMulVec (m n : ℕ) (A : List (List ℚ)) (v : List ℚ) : List ℚ :=
  List.ofFn fun i : Fin m => rowDot ((A.getD i []).take n) v

/-- `rowsMulVec` computes the product of `A`, read as `m × n`, with `v`. -/
theorem ofList_rowsMulVec (m n : ℕ) (A : List (List ℚ)) (v : List ℚ) :
    ofList m (rowsMulVec m n A v) = ofLists m n A *ᵥ ofList n v := by
  ext i
  rw [ofList_apply, rowsMulVec]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt,
    dite_true, Option.getD_some]
  rw [rowDot_eq_sum _ (List.length_take_le _ _)]
  simp only [mulVec, dotProduct, ofLists_apply, ofList_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [List.getD_eq_getElem?_getD, k.is_lt]

/-- `rowsMul` computes the product of the real matrices. -/
theorem realOfRows_mul (a b c : ℕ) (X Y : List (List ℚ)) :
    realOfRows a b X * realOfRows b c Y = realOfRows a c (rowsMul a b c X Y) := by
  rw [realOfRows, realOfRows, realOfRows, ofLists_rowsMul, map_mul_ratCast]

/-- `rowsMulVec` computes the product of the real matrix with the real vector. -/
theorem realOfRows_mulVec (m n : ℕ) (A : List (List ℚ)) (v : List ℚ) :
    realOfRows m n A *ᵥ realOfList n v = realOfList m (rowsMulVec m n A v) := by
  ext i
  rw [realOfList, ofList_rowsMulVec]
  exact (RingHom.map_mulVec (Rat.castHom ℝ) (ofLists m n A) (ofList n v) i).symm

/-- An entry of `rowsMulVec`, read with `List.getD`, is the entry of the real product. -/
theorem cast_getD_rowsMulVec (m n : ℕ) (A : List (List ℚ)) (v : List ℚ) (i : Fin m) :
    ((rowsMulVec m n A v).getD i 0 : ℝ) = (realOfRows m n A *ᵥ realOfList n v) i := by
  rw [realOfRows_mulVec]
  simp [realOfList, ofList_apply]

/-- An accepted `isZeroRows` gives the zero real matrix. -/
theorem realOfRows_eq_zero {m n : ℕ} {rows : List (List ℚ)}
    (h : isZeroRows m n rows = true) : realOfRows m n rows = 0 := by
  rw [realOfRows, ofLists_eq_zero_of_isZeroRows h, Matrix.map_zero _ Rat.cast_zero]

end Cslib.LinearAlgebra
