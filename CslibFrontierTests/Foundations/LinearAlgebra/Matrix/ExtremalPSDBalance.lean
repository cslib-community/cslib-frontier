/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtremalPSDBalance
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for ExtremalPSDData Existence and Weight-Ratio Balance -/

public section

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.ExtremalPSDBalance

open _root_.Matrix Cslib.Matrix

example :
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 0], !![0, 0; 0, 2]]
    ∃ E : ExtremalPSDData B, ∀ e₁ ∈ E.S, ∀ e₂ ∈ E.S,
      E.p e₁ / E.p e₂ ≤ (2 * 2 : ℝ) ^ (2 * 2 * 2 + 3 * 2 + 3) := by
  intro B
  have hPSD : ∀ e, ((B e).map (Int.cast : ℤ → ℝ)).PosSemidef := fun e => by
    fin_cases e
    · have h : (B 0).map (Int.cast : ℤ → ℝ) = Matrix.vecMulVec ![1, 0] ![1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.vecMulVec]
      simpa [h] using Matrix.posSemidef_vecMulVec_self_star ![(1 : ℝ), 0]
    · have h : (B 1).map (Int.cast : ℤ → ℝ) = Matrix.diagonal ![0, 2] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [B]
      simp [h]
  obtain ⟨E⟩ := exists_extremalPSDData (B := B) (by norm_num) hPSD
    (fun e => by fin_cases e <;> decide)
  refine ⟨E, extremalPSDData_weight_ratio_le (K₁ := 2) E fun e _ i j => ?_⟩
  fin_cases e <;> fin_cases i <;> fin_cases j <;> decide

/--
info: 'Cslib.Matrix.exists_extremalPSDData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.exists_extremalPSDData

/--
info: 'Cslib.Matrix.extremalPSDData_weight_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.extremalPSDData_weight_ratio_le

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.ExtremalPSDBalance
