/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Brandon Weeks
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The companion matrix of a monic polynomial

Multiplication by the root of a monic polynomial `P` in `R[X] / P` has the companion matrix of `P`
in the basis of powers of the root.

## Main definitions

* `Cslib.ForMathlib.Matrix.companionMatrix`: the companion matrix.

## Main results

* `Cslib.ForMathlib.Matrix.leftMulMatrix_adjoinRoot_root`: the matrix of multiplication by the root.
-/

public section

namespace Cslib.ForMathlib.Matrix

open Polynomial

variable {R : Type*} [CommRing R]

/-- The companion matrix of a monic polynomial of degree `n`, with ones below the diagonal and the
negated coefficients in the last column. -/
@[expose] def companionMatrix (P : R[X]) : Matrix (Fin P.natDegree) (Fin P.natDegree) R :=
  Matrix.of fun i j => if (j : ℕ) + 1 = P.natDegree then -P.coeff i
    else if (i : ℕ) = j + 1 then 1 else 0

/-- Left multiplication by `AdjoinRoot.root f` in `AdjoinRoot.powerBasis' hf` is the companion
matrix of `f` over any commutative ring `R`. -/
theorem leftMulMatrix_adjoinRoot_root {f : R[X]} (hf : f.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.root f) =
      companionMatrix f := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  have hmin := eq_of_monic_of_dvd_of_natDegree_le hf (AdjoinRoot.powerBasis' hf).minpolyGen_monic
    (AdjoinRoot.mk_eq_zero.mp (by
      simpa only [AdjoinRoot.powerBasis'_gen, AdjoinRoot.aeval_eq] using
        (AdjoinRoot.powerBasis' hf).aeval_minpolyGen))
    (AdjoinRoot.powerBasis' hf).natDegree_minpolyGen.le
  have h := (AdjoinRoot.powerBasis' hf).leftMulMatrix
  rw [hmin] at h
  exact h

/-- The entries of `leftMulMatrix_adjoinRoot_root`, with indices below the dimension of the power
basis. -/
theorem leftMulMatrix_adjoinRoot_root_apply {f : R[X]} (hf : f.Monic)
    (i j : Fin (AdjoinRoot.powerBasis' hf).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.root f) i j =
      if j.val + 1 = (AdjoinRoot.powerBasis' hf).dim then -f.coeff i.val
      else if i.val = j.val + 1 then 1 else 0 := by
  rw [leftMulMatrix_adjoinRoot_root]
  rfl

end Cslib.ForMathlib.Matrix
