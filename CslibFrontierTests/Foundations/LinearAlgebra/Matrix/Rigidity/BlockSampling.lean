/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.BlockSampling
import Mathlib.Tactic.NormNum

/-!
# Tests for Block Sampling and Spiky Rank Rigidity

Concrete non-vacuous witnesses exercising `Matrix.exists_rankOne_of_spikyRank_le` on the `2 × 2`
identity matrix and `Matrix.core_block_sampling_contradiction` on a concrete Sylvester–Hadamard
matrix (`n = 4320`, `L = 10`, `D = 60`, `ρ' = 1`).
-/

open Matrix

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.Rigidity.BlockSampling

/-- Concrete rank-1 extraction from `spikyRank ≤ 1` on the `2 × 2` real identity matrix. -/
example :
    ∃ (I : Finset (Fin (1 : Matrix (Fin 2) (Fin 2) ℝ).spikyRank × ℕ))
      (rowVec colVec : (Fin (1 : Matrix (Fin 2) (Fin 2) ℝ).spikyRank × ℕ) → Fin 2 → ℝ),
      (∀ i j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = ∑ e ∈ I, rowVec e i * colVec e j) ∧
      (∑ e ∈ I, ((Finset.univ.filter fun i => rowVec e i ≠ 0).card +
                 (Finset.univ.filter fun j => colVec e j ≠ 0).card)) ≤ 4 := by
  obtain ⟨I, rowVec, colVec, -, -, hEq, hW⟩ :=
    exists_rankOne_of_spikyRank_le (r := 1)
      (spikyRank_one_le (m := Fin 2) (K := ℝ))
  exact ⟨I, rowVec, colVec, hEq, by simpa using hW⟩

/-- Non-vacuity check for `Matrix.core_block_sampling_contradiction`: at `(n = 4320, L = 10,
D = 60, ρ' = 1)`, all six parameter hypotheses hold simultaneously and combine with
`Matrix.exists_rankOne_of_spikyRank_le` to prove `356 ≤ (sylvesterHadamard ℝ 4320).spikyRank`. -/
example : 356 ≤ (sylvesterHadamard ℝ 4320).spikyRank := by
  by_contra hlt
  have hle : (sylvesterHadamard ℝ 4320).spikyRank ≤ 355 := by omega
  obtain ⟨I, rowVec, colVec, hA_ne, -, hH_eq, hW⟩ := exists_rankOne_of_spikyRank_le hle
  have hHyp2 :
      ((∑ e ∈ I, ((Finset.univ.filter fun i => rowVec e i ≠ 0).card +
                  (Finset.univ.filter fun j => colVec e j ≠ 0).card) : ℕ) : ℝ) ≤
        (1 : ℝ) * ((2 ^ 4320 : ℕ) : ℝ) * (((4320 / 3 - 10) - 4320 / 6 + 1 : ℕ) : ℝ) := by
    have hnat :
        (∑ e ∈ I, ((Finset.univ.filter fun i => rowVec e i ≠ 0).card +
                   (Finset.univ.filter fun j => colVec e j ≠ 0).card)) ≤
          1 * 2 ^ 4320 * ((4320 / 3 - 10) - 4320 / 6 + 1) := by
      have h710 : 2 * 355 * 2 ^ 4320 ≤ 1 * 2 ^ 4320 * ((4320 / 3 - 10) - 4320 / 6 + 1) := by
        have hK : (4320 / 3 - 10) - 4320 / 6 + 1 = 711 := by norm_num
        rw [hK, one_mul, mul_comm (2 ^ 4320) 711]
        exact Nat.mul_le_mul_right _ (by norm_num)
      exact hW.trans h710
    exact_mod_cast hnat
  have hHyp5 : (48 : ℝ) * 1 * (1 + (60 : ℕ)) * (2 : ℝ) ^ (2 * (4320 / 3)) ≤ (2 : ℝ) ^ 4320 := by
    have hcoeff : (48 : ℝ) * 1 * (1 + (60 : ℕ)) ≤ (2 : ℝ) ^ 12 := by norm_num
    have hpow : (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 1440 :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc (48 : ℝ) * 1 * (1 + (60 : ℕ)) * (2 : ℝ) ^ (2 * (4320 / 3))
        ≤ (2 : ℝ) ^ 1440 * (2 : ℝ) ^ 2880 := by
          rw [show 2 * (4320 / 3) = 2880 by norm_num]
          exact mul_le_mul_of_nonneg_right (hcoeff.trans hpow) (by positivity)
      _ = (2 : ℝ) ^ 4320 := by rw [← pow_add]
  have hHyp6 :
      ((384 : ℝ) * (10 : ℕ) * (1 : ℝ) ^ 2) ^ 60 < (24 : ℝ) * 1 * (2 : ℝ) ^ (4320 / 6) := by
    have hbase : (384 : ℝ) * (10 : ℕ) * (1 : ℝ) ^ 2 < (2 : ℝ) ^ 12 := by norm_num
    have hlt1 : ((384 : ℝ) * (10 : ℕ) * (1 : ℝ) ^ 2) ^ 60 < ((2 : ℝ) ^ 12) ^ 60 :=
      pow_lt_pow_left₀ hbase (by positivity) (by norm_num)
    have hpow720 : ((2 : ℝ) ^ 12) ^ 60 = (2 : ℝ) ^ (4320 / 6) := by rw [← pow_mul]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (4320 / 6) := by positivity
    calc ((384 : ℝ) * (10 : ℕ) * (1 : ℝ) ^ 2) ^ 60
        < (2 : ℝ) ^ (4320 / 6) := hlt1.trans_eq hpow720
      _ < (24 : ℝ) * 1 * (2 : ℝ) ^ (4320 / 6) := by
          have h := mul_lt_mul_of_pos_right (by norm_num : (1 : ℝ) < 24 * 1) hpos
          rwa [one_mul] at h
  exact core_block_sampling_contradiction (isHadamard_sylvesterHadamard ℝ 4320)
    I rowVec colVec hA_ne hH_eq (L := 10) (D := 60) (ρ' := 1)
    (by norm_num) (by norm_num) le_rfl (by norm_num) hHyp2 (by norm_num) (by norm_num)
    hHyp5 hHyp6

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.Rigidity.BlockSampling
