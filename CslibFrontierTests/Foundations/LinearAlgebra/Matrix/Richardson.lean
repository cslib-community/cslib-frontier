/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Richardson
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for preconditioned Richardson iteration

Concrete non-vacuous witnesses exercising exact algebraic Richardson iteration on a non-diagonal
`2 × 2` unipotent matrix (`richardsonRight`, `one_sub_mul_richardsonRight`,
`inv_sub_richardsonRight`), `card_cutTuple` / `card_cutConfig`, and the sharp layered contraction
bound (`sum_abs_intervalProd_sub_richardson_le`) on a concrete `L = 2`, `2 × 2` substochastic
transition sequence with nonzero preconditioner error `ε₀ = 1 / 8`.
-/

namespace CslibFrontierTests.Foundations.MatrixRichardson

open Matrix

/-- On the nilpotent perturbation `A = 1 - N` with `N = !![0, 1/2; 0, 0]` (`N ^ 2 = 0`) and
preconditioner `B = 1`, the `k = 2` Richardson iterate equals the exact inverse `!![1, 1/2; 0, 1]`
and the residual `(1 - A * B) ^ 2` vanishes identically. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -(1 / 2 : ℝ); 0, 1]
    richardsonRight A 1 2 = !![1, (1 / 2 : ℝ); 0, 1] ∧
      1 - A * richardsonRight A 1 2 = 0 ∧
      A * richardsonRight A 1 2 = 1 := by
  intro A
  have hres : (1 - A * (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : 1 - A * richardsonRight A 1 2 = 0 := by
    rw [one_sub_mul_richardsonRight, hres]
  have h2 : A * richardsonRight A 1 2 = 1 := (sub_eq_zero.mp h1).symm
  have hval : richardsonRight A 1 2 = !![1, (1 / 2 : ℝ); 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [richardsonRight, Finset.sum_range_succ, A, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hval, h1, h2⟩

/-- Concrete `L = 2`, width-`2` substochastic transition sequence with perturbed preconditioner
(`ε₀ = 1 / 8`): verifies `card_cutTuple 2 1 = 2`, `card_cutConfig 2 2 = 3`, and sharp contraction
`∑ t, |intervalProd M 0 2 s t - R_2 (0, s) (2, t)| ≤ (2 * 2 * (1 / 8)) ^ 2 = 1 / 4`. -/
example :
    Fintype.card (CutTuple 2 1) = 2 ∧
      Fintype.card (CutConfig 2 2) = 3 ∧
      let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun _ => !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2]
      let P : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun a b =>
        intervalProd M a.val b.val + !![(1 / 16 : ℝ), -(1 / 16 : ℝ); 0, 0]
      ∀ s : Fin 2,
        ∑ t : Fin 2,
            |intervalProd M 0 2 s t -
              richardsonRight (1 - layeredStepMatrix M) (blockUpperMatrix P) 2 (0, s) (2, t)| ≤
          1 / 4 := by
  refine ⟨by rw [card_cutTuple]; decide, by rw [card_cutConfig]; decide, ?_⟩
  intro M P s
  have h0 : ∀ i s t, 0 ≤ M i s t := fun _ s t => by
    fin_cases s <;> fin_cases t <;> norm_num [M]
  have h1 : ∀ i s, ∑ t, M i s t ≤ 1 := fun _ s => by
    fin_cases s <;> simp [M, Fin.sum_univ_two] <;> norm_num
  have hP : ∀ (a b : Fin 3), a < b → ∀ u,
      ∑ t, |P a b u t - intervalProd M a.val b.val u t| ≤ (1 / 8 : ℝ) := fun a b _ u => by
    fin_cases u <;> simp [P, Fin.sum_univ_two]
    norm_num
  have hbound := sum_abs_intervalProd_sub_richardson_le (M := M) (P := P) (ε₀ := 1 / 8)
    (by norm_num) h0 h1 hP 2 (a := 0) (b := 2) (by decide) s
  refine hbound.trans ?_
  norm_num

end CslibFrontierTests.Foundations.MatrixRichardson
