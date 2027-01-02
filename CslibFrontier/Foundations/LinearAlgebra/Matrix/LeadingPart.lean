/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Frobenius's rank inequality and a block-triangular rank bound)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Frobenius's rank inequality and the staircase rank bound

Over a field, **Frobenius's rank inequality**
`rank (A B) + rank (B C) ≤ rank (A B C) + rank B` holds for all matrices of compatible sizes
(`Cslib.ForMathlib.Matrix.rank_mul_add_rank_mul_le`).

Give every index of a square matrix `A` an integer *degree*, and suppose that `A` raises degrees
by at most `D`: its entry from a column of degree `j` to a row of degree `i` vanishes when
`j + D < i`. The *leading blocks* of `A` are its submatrices from the columns of degree `t` to the
rows of degree `t + D`. Below them the matrix is zero, so `A` is block triangular with respect to
these blocks, and its rank is at least the sum of their ranks
(`Cslib.ForMathlib.Matrix.sum_rank_submatrix_le_rank`). This is the form in which Lemma 2.1 of the
mod-three correlation note [AnthropicCryptoNotes2026ModThreeCorrelation] is used: a map that
raises degrees by at most `D` has rank at least that of its leading part. As there, the proof adds
the blocks one at a time, from the lowest degree up, with Frobenius's inequality.

## Main results

* `Cslib.ForMathlib.Matrix.rank_mul_add_rank_mul_le`: Frobenius's rank inequality.
* `Cslib.ForMathlib.Matrix.sum_rank_submatrix_le_rank`: a matrix that raises degrees by at most
  `D` has rank at least the sum of the ranks of its leading blocks.

## References

* [Claude, *How well can a polynomial modulo 2 count modulo 3?*, crypto-notes 000207,
  Lemma 2.1][AnthropicCryptoNotes2026ModThreeCorrelation]
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Module Finset

variable {K l m n o p : Type*} [Field K]

/-- Multiplication by `A` loses the part of the column space of `X` that `A` kills. -/
private theorem rank_mul_add_finrank_inf [Fintype m] [Fintype p] (A : Matrix l m K)
    (X : Matrix m p K) :
    (A * X).rank + finrank K (LinearMap.range X.mulVecLin ⊓ LinearMap.ker A.mulVecLin :
      Submodule K (m → K)) = X.rank := by
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, mulVecLin_mul, LinearMap.range_comp,
    ← (A.mulVecLin.domRestrict (LinearMap.range X.mulVecLin)).finrank_range_add_finrank_ker,
    LinearMap.range_domRestrict, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  rfl

/-- **Frobenius's rank inequality**: `rank (A B) + rank (B C) ≤ rank (A B C) + rank B`. -/
theorem rank_mul_add_rank_mul_le [Fintype m] [Fintype n] [Finite o] (A : Matrix l m K)
    (B : Matrix m n K) (C : Matrix n o K) :
    (A * B).rank + (B * C).rank ≤ (A * B * C).rank + B.rank := by
  have := Fintype.ofFinite o
  have h₁ := rank_mul_add_finrank_inf A B
  have h₂ := rank_mul_add_finrank_inf A (B * C)
  have mono := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker A.mulVecLin)
    (show LinearMap.range (B * C).mulVecLin ≤ LinearMap.range B.mulVecLin by
      rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _))
  rw [Matrix.mul_assoc]
  omega

/-- **The staircase rank bound** [Lemma 2.1][AnthropicCryptoNotes2026ModThreeCorrelation]: if the
square matrix `A` raises degrees by at most `D` (its entry from a column of degree `j` to a row of
degree `i` vanishes when `j + D < i`), then its rank is at least the sum, over any set of degrees
`t`, of the ranks of its leading blocks from the columns of degree `t` to the rows of degree
`t + D`. -/
theorem sum_rank_submatrix_le_rank [Finite n] {A : Matrix n n K} {deg : n → ℤ}
    {D : ℤ} (hA : ∀ i j, deg j + D < deg i → A i j = 0) (s : Finset ℤ) :
    ∑ t ∈ s, (A.submatrix (Subtype.val : {i // deg i = t + D} → n)
      (Subtype.val : {j // deg j = t} → n)).rank ≤ A.rank := by
  classical
  have := Fintype.ofFinite n
  let keep (s : Finset ℤ) : Matrix n n K := diagonal fun j => if deg j ∈ s then 1 else 0
  let block (t : ℤ) : Matrix n n K :=
    of fun i j => if deg i = t + D ∧ deg j = t then A i j else 0
  have sub (t : ℤ) : (A.submatrix (Subtype.val : {i // deg i = t + D} → n)
      (Subtype.val : {j // deg j = t} → n)).rank ≤ (block t).rank := by
    have : A.submatrix (Subtype.val : {i // deg i = t + D} → n)
        (Subtype.val : {j // deg j = t} → n) = (block t).submatrix Subtype.val Subtype.val := by
      ext i j
      simp [block, i.property, j.property]
    rw [this]
    exact rank_submatrix_le_of_finite_width _ _ _
  refine (sum_le_sum fun t _ => sub t).trans (le_trans ?_ (rank_mul_le_left A (keep s)))
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert t s below ih =>
    -- The rows of degree `t + D` vanish on the columns of degree below `t`.
    have frobenius := rank_mul_add_rank_mul_le (keep {t + D}) (A * keep (insert t s)) (keep s)
    have rows : keep {t + D} * (A * keep (insert t s)) = block t := by
      ext i j
      have := hA i j
      have := below (deg j)
      simp only [keep, block, diagonal_mul, mul_diagonal, of_apply, mem_singleton, mem_insert]
      grind
    have columns : A * keep (insert t s) * keep s = A * keep s := by
      ext i j
      by_cases h : deg j ∈ s <;> simp [keep, h]
    have corner : block t * keep s = 0 := by
      ext i j
      by_cases h : deg j ∈ s
      · simp [keep, block, h, (below (deg j) h).ne]
      · simp [keep, block, h]
    rw [rows, columns, corner, rank_zero] at frobenius
    rw [sum_insert fun h => (below t h).false]
    omega

end Cslib.ForMathlib.Matrix
