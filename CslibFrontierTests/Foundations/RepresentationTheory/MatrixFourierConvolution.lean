/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.RepresentationTheory.MatrixFourierConvolution
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for `MatrixFourierConvolution`
-/

namespace CslibFrontierTests.MatrixFourierConvolution

open Cslib
open scoped Matrix

/-- Non-Abelian `S₃` matrix Fourier convolution homomorphism on permutation matrices. -/
example (f h : Equiv.Perm (Fin 3) → ℤ) :
    let s3PermRep : Equiv.Perm (Fin 3) →* Matrix (Fin 3) (Fin 3) ℤ :=
      { toFun := fun σ => Matrix.of fun i j => if σ j = i then 1 else 0
        map_one' := by
          ext i j
          simp [Matrix.one_apply, eq_comm]
        map_mul' := fun σ τ => by
          ext i j
          simp only [Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.mul_apply]
          rw [Finset.sum_eq_single (τ j)]
          · simp only [↓reduceIte, mul_one]
            rfl
          · intro k _ hk
            simp [hk.symm]
          · intro hmem
            exact (hmem (Finset.mem_univ _)).elim }
    fourierMat s3PermRep (groupConv f h) = fourierMat s3PermRep f * fourierMat s3PermRep h :=
  fourierMat_groupConv _ f h

/-- Concrete Frobenius trace identity on a non-symmetric `2 × 2` integer matrix. -/
example :
    let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 2], ![3, 4]]
    frobNormSq M = (M * Mᵀ).trace ∧ frobNormSq M = 30 := by
  intro M
  exact ⟨frobNormSq_eq_trace_mul_transpose M, by decide⟩

/-- Total mass of a convolution over `S₃` factors as the product of total masses. -/
example (f h : Equiv.Perm (Fin 3) → ℤ) :
    (∑ z : Equiv.Perm (Fin 3), groupConv f h z) =
      (∑ x : Equiv.Perm (Fin 3), f x) * (∑ y : Equiv.Perm (Fin 3), h y) :=
  MatrixFourier.sum_groupConv f h

end CslibFrontierTests.MatrixFourierConvolution
