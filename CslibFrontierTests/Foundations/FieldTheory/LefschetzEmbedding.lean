/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.FieldTheory.LefschetzEmbedding
import Mathlib.Analysis.Real.Sqrt

/-!
# Tests for `CslibFrontier.Foundations.FieldTheory.LefschetzEmbedding`

Non-vacuous client witnesses exercising `exists_algIndep_fin_complex` on a concrete bivariate
polynomial and `exists_ringHom_adjoin_complex` on the concrete non-rational subfield `ℚ(√2) ⊆ ℝ`.
-/

namespace CslibFrontierTests.Foundations.FieldTheory.LefschetzEmbedding

open Cslib

/-- Concrete polynomial non-vanishing witness from `exists_algIndep_fin_complex 2`: there exist
`w₀, w₁ ∈ ℂ` algebraically independent over `ℚ`, so in particular `w₀ ^ 2 + w₁ ^ 2 ≠ 1`. -/
example : ∃ w : Fin 2 → ℂ, AlgebraicIndependent ℚ w ∧ w 0 ^ 2 + w 1 ^ 2 ≠ 1 := by
  obtain ⟨w, hw⟩ := exists_algIndep_fin_complex 2
  refine ⟨w, hw, fun h => ?_⟩
  let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
  have hzero : MvPolynomial.aeval w P = 0 := by
    simp [P, h]
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hw) P hzero
  have hconst := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ))) hP0
  norm_num [P] at hconst

/-- Concrete non-rational subfield witness for `exists_ringHom_adjoin_complex`: `ℚ(√2) ⊆ ℝ`
embeds via a ring homomorphism `φ : ℚ(√2) →+* ℂ` sending `√2` to a square root of `2` in `ℂ`
(and in particular `φ(√2) ≠ 0` and `φ(√2) ≠ 1`). -/
example :
    let S : Finset ℝ := {Real.sqrt 2}
    let K := IntermediateField.adjoin ℚ (S : Set ℝ)
    ∃ (φ : K →+* ℂ) (α : K), α.val = Real.sqrt 2 ∧ φ α ^ 2 = 2 ∧ φ α ≠ 0 ∧ φ α ≠ 1 := by
  intro S K
  obtain ⟨φ⟩ := exists_ringHom_adjoin_complex S
  let α : K := ⟨Real.sqrt 2, IntermediateField.subset_adjoin ℚ (S : Set ℝ) (by simp [S])⟩
  have hαsq : α ^ 2 = 2 := by
    apply Subtype.ext
    change (Real.sqrt 2) ^ 2 = (2 : ℝ)
    exact Real.sq_sqrt (by norm_num)
  have hφsq : φ α ^ 2 = 2 := by
    rw [← map_pow, hαsq, map_ofNat]
  refine ⟨φ, α, rfl, hφsq, ?_, ?_⟩
  · intro h0
    rw [h0] at hφsq
    norm_num at hφsq
  · intro h1
    rw [h1] at hφsq
    norm_num at hφsq

end CslibFrontierTests.Foundations.FieldTheory.LefschetzEmbedding
