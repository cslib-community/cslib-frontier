/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.MatrixSpectral

/-! # Concrete witnesses for `MatrixSpectral` -/

namespace CslibFrontierTests.MatrixSpectral

open Cslib.Analysis.Grothendieck Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

/-- Concrete rank-1 bilinear form `B(X, Y) = X 0 0 * Y 0 0` on `M₂(ℂ)` has `bilinOpNorm B = 1`. -/
example :
    let B : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun X =>
          { toFun := fun Y => X 0 0 * Y 0 0
            map_add' := fun Y₁ Y₂ => by simp [mul_add]
            map_smul' := fun c Y => by simp [mul_left_comm] }
        map_add' := fun X₁ X₂ => by ext; simp [add_mul]
        map_smul' := fun c X => by ext; simp [mul_assoc] }
    bilinOpNorm B = 1 := by
  intro B
  refine le_antisymm (bilinOpNorm_le B fun X Y hX hY => ?_) ?_
  · have hEntry (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : ‖M‖ ≤ 1) : ‖M 0 0‖ ≤ 1 := by
      have h := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      have h1 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
        simp [PiLp.norm_single]
      have hle : ‖M 0 0‖ ≤ ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm
          (M *ᵥ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp)‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h0 : (M *ᵥ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp) 0 = M 0 0 := by
          simp [mulVec, dotProduct]
        change ‖M 0 0‖ ^ 2 ≤ ‖(M *ᵥ _) 0‖ ^ 2 + ‖(M *ᵥ _) 1‖ ^ 2
        rw [h0]
        linarith [sq_nonneg ‖(M *ᵥ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp) 1‖]
      exact hle.trans (h.trans (by rw [h1, mul_one]; exact hM))
    simpa [B] using mul_le_mul (hEntry X hX) (hEntry Y hY) (norm_nonneg _) zero_le_one
  · have h := norm_bilin_le_bilinOpNorm_of_norm_le_one B
      (X := (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Y := (1 : Matrix (Fin 2) (Fin 2) ℂ))
      norm_one.le norm_one.le
    simpa [B] using h

/-- Spectral clamp and tail decomposition on `diag(2, -3)` at threshold `a = 1`. -/
example :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((2 : ℝ) : ℂ), ((-3 : ℝ) : ℂ)]
    hermitianClamp 1 H + hermitianTail 1 H = H ∧
      ‖hermitianClamp 1 H‖ ≤ 1 ∧
      hermitianClamp 1 H * hermitianClamp 1 H ≤ H * H ∧
      hermitianTail 1 H * hermitianTail 1 H ≤ (((16 : ℝ)⁻¹ : ℝ) : ℂ) • (H ^ 4) ∧
      ‖H‖ ^ 2 ≤ 13 := by
  intro H
  have hH : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  refine ⟨hermitianClamp_add_tail 1 hH, norm_hermitianClamp_le zero_le_one hH,
    hermitianClamp_sq_le zero_le_one hH, ?_, ?_⟩
  · simpa using hermitianTail_sq_le zero_lt_one hH
  · have htr : (H * H).trace.re = 13 := by
      simp only [H, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
      norm_num
    exact htr ▸ norm_sq_le_trace_sq_herm hH

/-- Non-commuting Hermitian matrices `A 0 = (1/√2) Z`, `A 1 = (1/√2) X` satisfy `∑ A_k² = 1`,
attaining the Rademacher 2nd-moment identity and noncommutative 4th-moment Khintchine ceiling
`≤ 3 • 1`. -/
example :
    let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![s • !![(1 : ℂ), 0; 0, -1], s • !![(0 : ℂ), 1; 1, 0]]
    (((2 ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (∑ ε : Fin 2 → Bool, radSum A ε * radSum A ε) = 1 ∧
      (((2 ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (∑ ε : Fin 2 → Bool, radSum A ε ^ 4) ≤ (3 : ℂ) • 1 := by
  intro s A
  have hs2 : s * s = ((1 / 2 : ℝ) : ℂ) := by
    dsimp [s]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hA : ∀ k : Fin 2, (A k).IsHermitian := by
    intro k
    fin_cases k <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [A, s]
  have hsum : ∑ k : Fin 2, A k * A k = 1 := by
    rw [Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, hs2] <;> norm_num
  exact ⟨(rademacher_second_moment_eq A).trans hsum,
    rademacher_fourth_moment_le_three hA hsum.le⟩

end CslibFrontierTests.MatrixSpectral
