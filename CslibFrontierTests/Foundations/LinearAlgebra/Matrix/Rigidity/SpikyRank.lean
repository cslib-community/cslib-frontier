/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.SpikyRank
import Mathlib.Tactic.NormNum

/-!
# Tests for Spiky Rank and Hadamard Lower Bounds

Concrete checks for `Matrix.SpikyMatrix`, `Matrix.IsSpiky`, `Matrix.spikyRank`,
`Matrix.sum_sqrt_mul_rigidity_le_spikyRank`, `Matrix.IsHadamard.n_le_six_mul_spikyRank`, and
`Matrix.sylvesterHadamard_spikyRank_ge`.
-/

open Matrix

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.Rigidity.SpikyRank

/-- Concrete `SpikyMatrix` realization and exact `spikyRank = 1` for the `2 × 2` identity matrix
over `ℚ`. -/
example :
    let S : SpikyMatrix (Fin 2) (Fin 2) ℚ :=
      ⟨fun i => i.val, fun j => j.val, fun _ => 1, fun _ => 1⟩
    S.toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
    IsSpiky (1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
    (1 : Matrix (Fin 2) (Fin 2) ℚ).spikyRank = 1 := by
  intro S
  have hS : S.toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, SpikyMatrix.toMatrix_apply]
  have hne : (1 : Matrix (Fin 2) (Fin 2) ℚ).spikyRank ≠ 0 := by
    intro h
    rw [spikyRank_eq_zero_iff] at h
    have h00 : (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 0 := congrFun (congrFun h 0) 0
    norm_num at h00
  have hle : (1 : Matrix (Fin 2) (Fin 2) ℚ).spikyRank ≤ 1 := spikyRank_one_le
  exact ⟨hS, ⟨S, hS⟩, by omega⟩

/-- Structural `spikyRank` checks and multi-scale AM-GM rigidity instantiation. -/
example (A : Matrix (Fin 2) (Fin 2) ℚ) :
    (0 : Matrix (Fin 2) (Fin 2) ℚ).spikyRank = 0 ∧
    Aᵀ.spikyRank = A.spikyRank ∧
    ∃ R S : ℕ → ℕ,
      (∀ k, A.rigidity (R k) ≤ S k) ∧
      (∑ k ∈ Finset.range 2, Real.sqrt ((R k : ℝ) * (A.rigidity (R k) : ℝ))) ≤
        (A.spikyRank : ℝ) * 4 := by
  refine ⟨spikyRank_zero, spikyRank_transpose A, ?_⟩
  obtain ⟨R, S, hRS, -, -, hsum⟩ := sum_sqrt_mul_rigidity_le_spikyRank A 2
  refine ⟨R, S, hRS, ?_⟩
  simpa using hsum

/-- Unconditional `Ω(n)` spiky-rank lower bounds for Sylvester–Hadamard matrices over `ℚ` and `ℝ`,
including a negative witness `¬ IsSpiky (sylvesterHadamard ℚ 12)`. -/
example :
    2 ≤ (sylvesterHadamard ℚ 12).spikyRank ∧
    ¬ IsSpiky (sylvesterHadamard ℚ 12) ∧
    6 ≤ 6 * (sylvesterHadamard ℝ 6).spikyRank := by
  have hQ : 2 ≤ (sylvesterHadamard ℚ 12).spikyRank := by
    have h := sylvesterHadamard_spikyRank_ge ℚ 12
    omega
  have hnotSpiky : ¬ IsSpiky (sylvesterHadamard ℚ 12) := by
    intro hS
    have hle := spikyRank_le_one_of_isSpiky hS
    omega
  have hR := (isHadamard_sylvesterHadamard ℝ 6).n_le_six_mul_spikyRank (Fintype.card_fin (2 ^ 6))
  exact ⟨hQ, hnotSpiky, hR⟩

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.Rigidity.SpikyRank
