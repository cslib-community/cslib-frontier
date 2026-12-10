/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.Mismatch
import Mathlib.Tactic.NormNum

/-! # Rational instances of the mismatch bounds

* A source with `|Γ_s| ≤ 1/5` (VSWR `1.5`) and a load with `|Γ_L| ≤ 1/3` (VSWR `2`): the mismatch
  factor ranges exactly over `[225/256, 225/196]`, and the delivered fraction of the available
  power is at least `3/4` (a worst-case mismatch loss of `10 log₁₀ (4/3) ≈ 1.25 dB`), attained.
* A `50 Ω` source driving a `100 Ω` load, with `z0 = 50 Ω`: `Γ_s = 0`, `Γ_L = 1/3`, and the load
  receives `8/9` of the available power.
* A two-port with `S₁₁ = S₂₂ = 3/10` and `S₁₂ = S₂₁ = 4/5` under a load with `|Γ| ≤ 1/3`: its input
  reflection coefficient is within `32/135` of `S₁₁`, attained on `|Γ| = 1/3`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Mismatch

open Cslib.Electrical

theorem factor_range :
    IsLeast (mismatchFactors (1 / 5) (1 / 3)) (225 / 256) ∧
      IsGreatest (mismatchFactors (1 / 5) (1 / 3)) (225 / 196) := by
  have h1 := isLeast_mismatchFactor (ρs := 1 / 5) (ρL := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 := isGreatest_mismatchFactor (ρs := 1 / 5) (ρL := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h1 h2
  exact ⟨h1, h2⟩

theorem ratio_least :
    IsLeast (mismatchRatios (1 / 5) (1 / 3)) (3 / 4) := by
  have h := isLeast_mismatchRatio (ρs := 1 / 5) (ρL := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem fifty_into_hundred : mismatchRatio (reflection 50 50) (reflection 50 100) = 8 / 9 := by
  have h1 : reflection 50 50 = 0 := by simp [reflection]
  have h2 : reflection 50 100 = ((1 / 3 : ℝ) : ℂ) := by
    simp only [reflection]
    push_cast
    norm_num
  rw [mismatchRatio, mismatchFactor, h1, h2]
  simp only [norm_zero, zero_mul, sub_zero, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- The two-port of the instance. -/
noncomputable def S : Matrix (Fin 2) (Fin 2) ℂ := !![3 / 10, 4 / 5; 4 / 5, 3 / 10]

theorem input_disk {Γ : ℂ} (hΓ : ‖Γ‖ ≤ 1 / 3) : ‖TwoPort.terminate S Γ - 3 / 10‖ ≤ 32 / 135 := by
  have h := TwoPort.norm_terminate_sub_le S hΓ (by
    simp only [S, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    norm_num)
  simp only [S, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h
  norm_num at h
  exact h

/-- The radius `32/135` is attained on the circle `|Γ| = 1/3`. -/
theorem input_disk_attained :
    ∃ Γ : ℂ, ‖Γ‖ = 1 / 3 ∧ ‖TwoPort.terminate S Γ - 3 / 10‖ = 32 / 135 := by
  have h := TwoPort.exists_norm_terminate_sub_eq S (ρ := 1 / 3) (by norm_num) (by
    simp only [S, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    norm_num)
  simp only [S, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h
  norm_num at h
  exact h

end CslibFrontierTests.Mismatch
