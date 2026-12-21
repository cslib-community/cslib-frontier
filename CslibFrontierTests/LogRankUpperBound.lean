/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.LogRankUpperBound
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Log-rank upper bound: rank-0 boundary and field-generality (`ℚ`) checks
-/

namespace CslibFrontierTests.Communication.LogRankUpperBound

open Finset Cslib Cslib.Communication

/-- Rank-`0` constant-`false` function has a full-density monochromatic rectangle and `0`-bit
communication complexity. -/
example :
    (∃ (A : Finset (Fin 3)) (B : Finset (Fin 4)) (b : Bool),
      (∀ x ∈ A, ∀ y ∈ B, false = b) ∧ 3 * 4 ≤ #A * #B) ∧
    Protocol.ecomplexityFun (fun (_ : Fin 3) (_ : Fin 3) => false) ≤ 0 := by
  have h0_34 : (communicationMatrix ℝ fun (_ : Fin 3) (_ : Fin 4) => false).rank = 0 := by
    have : (communicationMatrix ℝ fun (_ : Fin 3) (_ : Fin 4) => false) = 0 := by ext; simp
    rw [this, Matrix.rank_zero]
  have h0_33 : (communicationMatrix ℝ fun (_ : Fin 3) (_ : Fin 3) => false).rank = 0 := by
    have : (communicationMatrix ℝ fun (_ : Fin 3) (_ : Fin 3) => false) = 0 := by ext; simp
    rw [this, Matrix.rank_zero]
  exact ⟨by simpa [h0_34] using
      exists_monochromatic_rectangle_of_rank (fun (_ : Fin 3) (_ : Fin 4) => false),
    by simpa [h0_33] using ecomplexityFun_le_sqrt_rank (fun (_ : Fin 3) (_ : Fin 3) => false)⟩

/-- Field-generality witness: `ecomplexityFun_le_of_submatrixMonoDensity` works over `ℚ`. -/
example :
    Protocol.ecomplexityFun (fun x y : Fin 2 => decide (x = y)) ≤
      ((2 * Nat.clog 2 2 * (2 + Nat.clog 2 2 + 2) + 2 : ℕ) : ℕ∞) := by
  let f : Fin 2 → Fin 2 → Bool := fun x y => decide (x = y)
  have hr : (communicationMatrix ℚ f).rank = 2 := by
    have h1 : communicationMatrix ℚ f = 1 := by
      ext i j; by_cases hij : i = j <;> simp [f, Matrix.one_apply, hij]
    rw [h1, Matrix.rank_one, Fintype.card_fin]
  have hmono : SubmatrixMonoDensity ℚ f (fun _ => 2) := by
    intro S T hS hT
    obtain ⟨x₀, hx₀⟩ := hS
    obtain ⟨y₀, hy₀⟩ := hT
    refine ⟨{x₀}, {y₀}, f x₀ y₀, Finset.singleton_subset_iff.mpr hx₀,
      Finset.singleton_subset_iff.mpr hy₀, ?_, ?_⟩
    · intro x hx y hy; simp only [Finset.mem_singleton] at hx hy; rw [hx, hy]
    · have hSc : #S ≤ 2 := (Finset.card_le_univ S).trans (by simp)
      have hTc : #T ≤ 2 := (Finset.card_le_univ T).trans (by simp)
      simp only [Finset.card_singleton, one_mul]
      calc #S * #T ≤ 2 * 2 := Nat.mul_le_mul hSc hTc
        _ = 2 ^ 2 := by decide
  have h := ecomplexityFun_le_of_submatrixMonoDensity ℚ f (fun _ => 2) monotone_const hmono
  rw [hr] at h
  exact h

end CslibFrontierTests.Communication.LogRankUpperBound
