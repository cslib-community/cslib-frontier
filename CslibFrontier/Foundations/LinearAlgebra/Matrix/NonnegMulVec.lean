/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Entrywise nonnegative matrices acting on vectors

An entrywise nonnegative matrix acting by `Matrix.mulVec` preserves nonnegativity. Row sums
bounded by one give an upper bound for substochastic transitions. A positive entry in each column
forces any nonnegative vector mapped to zero to be zero.

## Main results

* `Cslib.ForMathlib.Matrix.mulVec_nonneg`: nonnegative matrices preserve nonnegative vectors.
* `Matrix.mulVec_le_one`: substochastic nonnegative matrices preserve the bound `≤ 1`.
* `Matrix.eq_zero_of_mulVec_nonpos_of_nonneg`: entrywise nonnegative matrices with a positive
  entry in every column have trivial kernel on nonnegative vectors.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {R : Type*}

/-- An entrywise nonnegative matrix maps nonnegative vectors to nonnegative vectors. -/
theorem mulVec_nonneg {m n : Type*} [Fintype n] [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {M : Matrix m n R} (hM : ∀ i j, 0 ≤ M i j) {v : n → R} (hv : 0 ≤ v) : 0 ≤ M *ᵥ v :=
  fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hM i j) (hv j)

end Cslib.ForMathlib.Matrix

namespace Matrix

variable {R : Type*}

/-- An entrywise nonnegative matrix whose rows sum to at most one maps vectors with entries at
most one to vectors with entries at most one. -/
theorem mulVec_le_one {m n : Type*} [Fintype n] [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {M : Matrix m n R} (hM : ∀ i j, 0 ≤ M i j) (hM1 : M *ᵥ 1 ≤ 1) {v : n → R}
    (hv : v ≤ 1) :
    M *ᵥ v ≤ 1 := fun i =>
  le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (hM i j)) (hM1 i)

/-- For a nonnegative matrix with a positive entry in every column, the zero vector is the only
nonnegative vector mapped to a nonpositive vector. -/
theorem eq_zero_of_mulVec_nonpos_of_nonneg {m n : Type*} [Fintype n] [Semiring R]
    [LinearOrder R] [IsStrictOrderedRing R] {M : Matrix m n R} (hM : ∀ i j, 0 ≤ M i j)
    (hcol : ∀ j, ∃ i, 0 < M i j) {v : n → R} (hv : 0 ≤ v) (hMv : M *ᵥ v ≤ 0) : v = 0 := by
  funext j
  obtain ⟨i, hi⟩ := hcol j
  have hprod : M i j * v j ≤ (M *ᵥ v) i :=
    Finset.single_le_sum (f := fun k => M i k * v k)
      (fun k _ => mul_nonneg (hM i k) (hv k)) (Finset.mem_univ j)
  exact le_antisymm (le_of_not_gt fun h => (mul_pos hi h).not_ge (hprod.trans (hMv i))) (hv j)

end Matrix
