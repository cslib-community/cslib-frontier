/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.ClosedSubgroup.LieAlgebra

/-!
# Tests for `CslibFrontier.Foundations.LinearAlgebra.Matrix.ClosedSubgroup.LieAlgebra`

Concrete checks on `skewHermitianSubspace`, `hermitianSubspace`,
`exp_mem_unitaryGroup_of_skewHermitian`, `lieAlgebra` closure under addition, and
`commutator_mem_lieAlgebra` using non-commuting `2 × 2` skew-Hermitian matrices.
-/

open Cslib.Matrix.ClosedSubgroup
open scoped Matrix Topology

namespace CslibFrontierTests.MatrixClosedSubgroupLieAlgebra

/-- Concrete membership and non-membership witnesses for `skewHermitianSubspace` and
`hermitianSubspace` on `2 × 2` complex matrices. -/
example :
    !![Complex.I, 0; 0, -Complex.I] ∈ skewHermitianSubspace (Fin 2) ∧
      !![(0 : ℂ), 1; -1, 0] ∈ skewHermitianSubspace (Fin 2) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ skewHermitianSubspace (Fin 2) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ hermitianSubspace (Fin 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_skewHermitianSubspace]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [mem_skewHermitianSubspace]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro h
    rw [mem_skewHermitianSubspace] at h
    have h00 := congr_fun₂ h 0 0
    simp only [Matrix.conjTranspose_one, Matrix.neg_apply, Matrix.one_apply_eq] at h00
    have hre := congrArg Complex.re h00
    norm_num at hre
  · rw [mem_hermitianSubspace, Matrix.conjTranspose_one]

/-- Non-commuting `2 × 2` skew-Hermitian generators witness `exp_mem_unitaryGroup_of_skewHermitian`,
additive closure of `lieAlgebra` (via `Matrix.tendsto_lieTrotter`), and `commutator_mem_lieAlgebra`
with a nonzero commutator. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; -1, 0]
    let G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) := ⊤
    let hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin 2) ℂ)) := isClosed_univ
    NormedSpace.exp A ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      A * B - B * A ≠ 0 ∧
      A * B - B * A ∈ lieAlgebra G hG ∧
      A + B ∈ lieAlgebra G hG := by
  intro A B G hG
  have hA : A ∈ skewHermitianSubspace (Fin 2) := by
    rw [mem_skewHermitianSubspace]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B ∈ skewHermitianSubspace (Fin 2) := by
    rw [mem_skewHermitianSubspace]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hAlie : A ∈ lieAlgebra G hG := mem_lieAlgebra.mpr fun t =>
    ⟨⟨NormedSpace.exp (t • A),
      exp_mem_unitaryGroup_of_skewHermitian ((skewHermitianSubspace (Fin 2)).smul_mem t hA)⟩,
      trivial, rfl⟩
  have hBlie : B ∈ lieAlgebra G hG := mem_lieAlgebra.mpr fun t =>
    ⟨⟨NormedSpace.exp (t • B),
      exp_mem_unitaryGroup_of_skewHermitian ((skewHermitianSubspace (Fin 2)).smul_mem t hB)⟩,
      trivial, rfl⟩
  have hcomm_ne : A * B - B * A ≠ 0 := by
    intro h0
    have h01 := congr_fun₂ h0 0 1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply, A, B,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, mul_one, add_zero, zero_add, mul_zero] at h01
    have him := congrArg Complex.im h01
    norm_num at him
  exact ⟨exp_mem_unitaryGroup_of_skewHermitian hA, hcomm_ne,
    commutator_mem_lieAlgebra hAlie hBlie, (lieAlgebra G hG).add_mem hAlie hBlie⟩

end CslibFrontierTests.MatrixClosedSubgroupLieAlgebra
