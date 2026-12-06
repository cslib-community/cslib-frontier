/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.AlmanWilliams
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Asymptotic Non-Rigidity of Sylvester–Hadamard Matrices

Client-level concrete and non-vacuity checks for
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.AlmanWilliams` over `ZMod 2`, `ℚ`, and
`ℝ`:

* Concrete finite-threshold instantiation of
  `Matrix.exists_rank_le_sylvesterHadamard_row_edits_of_binEntropy_le` at `ε = 2`, `η = 1 / 16`,
  and `n = 8192` over `ZMod 2`.
* Positivity and `< 1` bounds on `Matrix.almanWilliamsRankDrop` and all-field instantiations of
  `Matrix.eventually_exists_rank_le_sylvesterHadamard_row_edits_rpow`,
  `Matrix.eventually_rigidity_sylvesterHadamard_le_rpow`,
  `Matrix.eventually_rigidity_sylvesterHadamard_linear_rank_lt_rpow`, and
  `Matrix.eventually_rigidity_sylvesterHadamard_div_lt`.
-/

open Filter Matrix Real

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.Rigidity.AlmanWilliams

/-- Concrete finite-threshold instantiation at `ε = 2`, `η = 1 / 16`, `n = 8192` over `ZMod 2`. -/
example :
    let c := ((1 / 16 : ℝ) / 4) ^ 2 / log 2
    (sylvesterHadamard (ZMod 2) 8192).rigidity ⌊(2 : ℝ) ^ ((1 - c) * (8192 : ℝ))⌋₊ ≤
      ⌊(2 : ℝ) ^ ((1 + (2 : ℝ)) * (8192 : ℝ))⌋₊ ∧
    ∃ B : Matrix (Fin (2 ^ 8192)) (Fin (2 ^ 8192)) (ZMod 2),
      (B.rank : ℝ) ≤ (2 : ℝ) ^ ((1 - c) * (8192 : ℝ)) ∧
      ∀ x : Fin (2 ^ 8192),
        (({y | sylvesterHadamard (ZMod 2) 8192 x y ≠ B x y} : Set (Fin (2 ^ 8192))).ncard : ℝ) ≤
          (2 : ℝ) ^ ((2 : ℝ) * (8192 : ℝ)) := by
  have hlog5 : log 5 ≤ 2 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have hq : (5 / 4 : ℝ) ≤ exp (1 / 4 : ℝ) := by linarith [add_one_le_exp (1 / 4 : ℝ)]
    have hpow : (5 / 4 : ℝ) ^ 8 ≤ (exp (1 / 4 : ℝ)) ^ 8 := by gcongr
    rw [← exp_natCast_mul] at hpow
    norm_num at hpow
    linarith
  have hent : binEntropy (4 * (1 / 16 : ℝ)) ≤ (2 / 2 : ℝ) * log 2 := by
    rw [show (2 / 2 : ℝ) * log 2 = log 2 by norm_num]
    exact binEntropy_le_log_two
  exact exists_rank_le_sylvesterHadamard_row_edits_of_binEntropy_le (ZMod 2)
    (ε := 2) (η := 1 / 16) (n := 8192)
    (by norm_num) (by norm_num) (by norm_num) hent
    (by norm_num) (by norm_num) (by push_cast; norm_num; linarith)

/-- Non-vacuity across characteristic `2` (`ZMod 2`) and characteristic `0` (`ℚ`, `ℝ`) for the
asymptotic non-rigidity theorems and Valiant rigidity refutation. -/
example :
    0 < almanWilliamsRankDrop (1 / 4) ∧
    almanWilliamsRankDrop (1 / 4) < 1 ∧
    (∃ (n : ℕ) (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)),
      (B.rank : ℝ) ≤ (2 : ℝ) ^ ((1 - almanWilliamsRankDrop (1 / 4)) * n) ∧
      ∀ x, (({y | sylvesterHadamard (ZMod 2) n x y ≠ B x y} : Set (Fin (2 ^ n))).ncard : ℝ) ≤
        (2 : ℝ) ^ ((1 / 4 : ℝ) * n)) ∧
    (∃ n : ℕ,
      ((sylvesterHadamard ℝ n).rigidity ⌊(1 / 4 : ℝ) * (2 ^ n : ℝ)⌋₊ : ℝ) <
        (2 : ℝ) ^ ((1 + (1 / 4 : ℝ)) * n)) ∧
    (∃ n : ℕ,
      (sylvesterHadamard ℚ n).rigidity (2 ^ n / 2) < 2 ^ n * 2 ^ (Nat.log 2 (2 ^ n) / 2)) ∧
    (∃ n : ℕ,
      (sylvesterHadamard (ZMod 2) n).rigidity (2 ^ n / 2) <
        2 ^ n * 2 ^ (Nat.log 2 (2 ^ n) / 2)) := by
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨nF2, -, B, hBrank, hBrows⟩ :=
    (eventually_exists_rank_le_sylvesterHadamard_row_edits_rpow (ZMod 2) hε).exists
  obtain ⟨nR, hnR⟩ :=
    (eventually_rigidity_sylvesterHadamard_linear_rank_lt_rpow ℝ hε hε).exists
  obtain ⟨nQ, hnQ⟩ :=
    (eventually_rigidity_sylvesterHadamard_div_lt ℚ (k := 2) (e := 2)
      (by decide) (by decide)).exists
  obtain ⟨nZ2, hnZ2⟩ :=
    (eventually_rigidity_sylvesterHadamard_div_lt (ZMod 2) (k := 2) (e := 2)
      (by decide) (by decide)).exists
  exact ⟨almanWilliamsRankDrop_pos hε, almanWilliamsRankDrop_lt_one (1 / 4),
    ⟨nF2, B, hBrank, hBrows⟩, ⟨nR, hnR⟩, ⟨nQ, hnQ⟩, ⟨nZ2, hnZ2⟩⟩

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.Rigidity.AlmanWilliams
