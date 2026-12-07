/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.MatrixSpectral

/-!
# Tests for `MatrixSpectral`

Concrete `2 × 2` Hermitian matrix witnesses exercising Hermitian spectral clamp/tail truncation and
the operator-valued 2nd- and 4th-moment Rademacher Khintchine inequalities.
-/

namespace CslibFrontierTests.Foundations.Analysis.NoncommutativeGrothendieck.MatrixSpectral

open Cslib.Analysis.Grothendieck Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- Spectral clamp decomposition of `diag(2, -3)` at threshold `a = 1`: clamp + tail recovers `H`,
the clamped part has operator norm `≤ 1`, and its square and tail satisfy the Loewner bounds. -/
example :
    let diagH : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), (-3 : ℂ)]
    ∃ hH : diagH.IsHermitian,
      hermitianClamp 1 hH + hermitianTail 1 hH = diagH ∧
      ‖hermitianClamp 1 hH‖ ≤ 1 ∧
      hermitianClamp 1 hH * hermitianClamp 1 hH ≤ diagH * diagH ∧
      hermitianTail 1 hH * hermitianTail 1 hH ≤
        (((16 * (1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • (diagH ^ 4) := by
  intro diagH
  have hH : diagH.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagH, Matrix.conjTranspose_apply]
  exact ⟨hH, hermitianClamp_add_tail 1 hH,
    norm_hermitianClamp_le zero_le_one hH,
    hermitianClamp_sq_le zero_le_one hH,
    hermitianTail_sq_le zero_lt_one hH⟩

/-- Noncommutative 2nd- and 4th-moment Rademacher Khintchine bounds on `{(1/√2) X, (1/√2) Z}`:
the 2nd moment equals `I₂` and the 4th moment is bounded by `3 • I₂` in the Loewner order. -/
example :
    let scaledPauli : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![((Real.sqrt 2)⁻¹ : ℂ) • !![(0 : ℂ), 1; 1, 0],
        ((Real.sqrt 2)⁻¹ : ℂ) • !![(1 : ℂ), 0; 0, -1]]
    (((2 ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (∑ ε : Fin 2 → Bool, radSum scaledPauli ε * radSum scaledPauli ε) =
        1 ∧
      (((2 ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (∑ ε : Fin 2 → Bool, radSum scaledPauli ε ^ 4) ≤ (3 : ℂ) • 1 := by
  intro scaledPauli
  have hH : ∀ k : Fin 2, (scaledPauli k).IsHermitian := fun k => by
    fin_cases k
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [scaledPauli, Matrix.conjTranspose_apply]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [scaledPauli, Matrix.conjTranspose_apply]
  have hsum : ∑ k : Fin 2, scaledPauli k * scaledPauli k = 1 := by
    have hsq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num)]
      push_cast
      rfl
    have hX : !![(0 : ℂ), 1; 1, 0] * !![(0 : ℂ), 1; 1, 0] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hZ : !![(1 : ℂ), 0; 0, -1] * !![(1 : ℂ), 0; 0, -1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [Fin.sum_univ_two]
    dsimp only [scaledPauli, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hsq, hX, hZ, ← add_smul]
    norm_num
  exact ⟨(rademacher_second_moment_eq scaledPauli).trans hsum,
    rademacher_fourth_moment_le_three hH (le_of_eq hsum)⟩

end CslibFrontierTests.Foundations.Analysis.NoncommutativeGrothendieck.MatrixSpectral
