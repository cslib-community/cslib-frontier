/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BareissPSD
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BirdDet
import Mathlib.Tactic.FinCases

set_option linter.privateModule false

/-! # Tests for Exact Integer Bareiss PSD Verification -/

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.BareissPSD

open Cslib.Matrix

/-- Positive rank-2 `K₃` Laplacian, rank-3 PD, rank-1 singular, and zero-diagonal PSD
matrices pass `bareissIsPSD`. -/
example :
    bareissIsPSD (!![2, -1, -1; -1, 2, -1; -1, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ) = true ∧
    bareissIsPSD (!![2, -1, 1; -1, 2, -1; 1, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ) = true ∧
    bareissIsPSD (!![1, -2; -2, 4] : Matrix (Fin 2) (Fin 2) ℤ) = true ∧
    bareissIsPSD (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = true := by
  decide

/-- Negative indefinite (`[[1, 2], [2, 1]]`, zero-diagonal `[[0, 1], [1, 0]]`, non-leading
negative Schur `[[1, 1, 0], [1, 1, 1], [0, 1, 1]]`) and asymmetric matrices fail `bareissIsPSD`. -/
example :
    bareissIsPSD (!![1, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) = false ∧
    bareissIsPSD (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) = false ∧
    bareissIsPSD (!![1, 1, 0; 1, 1, 1; 0, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ) = false ∧
    bareissIsPSD (!![2, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) = false := by
  decide

/-- Hadamard entry bound check on `[[2, -1], [-1, 2]]`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]
    bareissMaxEntry A (fun _ => false) 1 2 ≤ bareissEntryBound 2 2 :=
  bareissMaxEntry_le (A := !![2, -1; -1, 2]) (K := 2) (by decide)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)



end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.BareissPSD

/-! ## Consolidated tests from `LinearAlgebra/Matrix/BirdDet.lean` -/

/-!
# Strict-module client tests for `Cslib.Matrix.BirdDet`

Exercises `Cslib.Matrix.BirdDet.spec_eq_det` and the publicly re-exported `BirdDet.Spec` API under
ordinary `import` (without `import all`):
1. Boundary dimensions `n = 0` and `n = 1` over `ℤ`.
2. Concrete `2 × 2` and `3 × 3` matrices over `ℤ`, including a singular matrix and a matrix with
   zero diagonal entries (where naive unpivoted elimination fails).
-/

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.BirdDet

open Cslib.Matrix.BirdDet

private theorem eval_birdDet_fin1 (A : Matrix (Fin 1) (Fin 1) ℤ) (v : ℤ)
    (h : A 0 0 = v) : BirdDet.Spec.birdDet A = v ∧ A.det = v := by
  have hb : BirdDet.Spec.birdDet A = v := by
    rw [BirdDet.Spec.birdDetSpec_succ]
    simpa using h
  exact ⟨hb, by rw [← spec_eq_det, hb]⟩

private theorem eval_birdDet_fin2 (A : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ)
    (h : (-1 : ℤ) * ((-∑ k ∈ Finset.Ioi (0 : Fin 2), A k k) * A 0 0 +
      ∑ k ∈ Finset.Ioi (0 : Fin 2), A 0 k * A k 0) = v) :
    BirdDet.Spec.birdDet A = v ∧ A.det = v := by
  have hb : BirdDet.Spec.birdDet A = v := by
    simpa only [BirdDet.Spec.birdDetSpec_succ, pow_one, Function.iterate_one,
      BirdDet.Spec.stepEntry_eq, Matrix.of_apply] using h
  exact ⟨hb, by rw [← spec_eq_det, hb]⟩

-- Boundary witness: `n = 0` empty matrix has Bird determinant and `Matrix.det` equal to `1`.
example :
    let A : Matrix (Fin 0) (Fin 0) ℤ := Matrix.of Fin.elim0
    BirdDet.Spec.birdDet A = 1 ∧ A.det = 1 := by
  intro A
  exact ⟨BirdDet.Spec.birdDetSpec_zero A, by rw [← spec_eq_det, BirdDet.Spec.birdDetSpec_zero]⟩

-- Boundary witness: `n = 1` singleton matrices match their single entry.
example :
    let A : Matrix (Fin 1) (Fin 1) ℤ := !![7]
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![-3]
    (BirdDet.Spec.birdDet A = 7 ∧ A.det = 7) ∧
      (BirdDet.Spec.birdDet B = -3 ∧ B.det = -3) :=
  ⟨eval_birdDet_fin1 !![7] 7 rfl, eval_birdDet_fin1 !![-3] (-3) rfl⟩

-- Concrete `2 × 2` matrices over `ℤ` (invertible negative determinant and singular).
example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 3, 4]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![2, 4; 1, 2]
    (BirdDet.Spec.birdDet A = -2 ∧ A.det = -2) ∧
      (BirdDet.Spec.birdDet B = 0 ∧ B.det = 0) :=
  ⟨eval_birdDet_fin2 !![1, 2; 3, 4] (-2) (by decide),
    eval_birdDet_fin2 !![2, 4; 1, 2] 0 (by decide)⟩

-- Concrete `3 × 3` matrices over `ℤ`, including a zero-diagonal matrix.
example :
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![2, -1, 3; 0, 4, -2; 5, 1, -1]
    BirdDet.Spec.birdDet A = -54 ∧ A.det = -54 := by
  intro A
  have hb : BirdDet.Spec.birdDet A = -54 := by
    simp only [BirdDet.Spec.birdDetSpec_succ, Function.iterate_succ_apply',
      Function.iterate_zero_apply, BirdDet.Spec.stepEntry_eq, Matrix.of_apply]
    decide
  exact ⟨hb, by rw [← spec_eq_det, hb]⟩

example :
    let B : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 2; 3, 0, 1; 2, 3, 0]
    BirdDet.Spec.birdDet B = 20 ∧ B.det = 20 := by
  intro B
  have hb : BirdDet.Spec.birdDet B = 20 := by
    simp only [BirdDet.Spec.birdDetSpec_succ, Function.iterate_succ_apply',
      Function.iterate_zero_apply, BirdDet.Spec.stepEntry_eq, Matrix.of_apply]
    decide
  exact ⟨hb, by rw [← spec_eq_det, hb]⟩

-- Verify `BirdDet.Spec` unfolding API is publicly re-exported to ordinary importers.
example (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A.det = (-1 : ℤ) ^ 1 * BirdDet.Spec.stepEntry A A 0 0 := by
  rw [← spec_eq_det, BirdDet.Spec.birdDetSpec_succ]
  rfl


end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.BirdDet
