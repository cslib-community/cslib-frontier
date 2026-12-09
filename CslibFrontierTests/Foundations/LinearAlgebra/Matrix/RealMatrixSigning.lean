/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.RealMatrixSigning
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for Arbitrary-Rank Real Symmetric Matrix Signing -/

public section

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.RealMatrixSigning

open _root_.Matrix Cslib.RealMatrixSigning Finset
open scoped BigOperators MatrixOrder

/-- Positive `d' = 1, m = 16, r = 1, s = 1, δ = 1 / 16` witness: `t = 2√(1/16) = 1/2`,
with `P_e = !![1/16], Q_e = 0` so all-`+1` has eigenvalue `1 > 1 / √2` and genuine signing
cancellation is required. -/
example :
    let P : Fin 16 → Matrix (Fin 1) (Fin 1) ℝ := fun _ => !![1 / 16]
    let Q : Fin 16 → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 0
    ∃ σ : Fin 16 → ℝ, (∀ e, σ e = 1 ∨ σ e = -1) ∧
      (((1 / 2 : ℝ) / Real.sqrt (1 - 1 / 2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        ∑ e : Fin 16, σ e • (P e - Q e)).PosDef := by
  intro P Q
  have hv (e : Fin 16) : P e = vecMulVec ![1 / 4] ![1 / 4] := by
    ext i j; fin_cases i; fin_cases j; simp [P, vecMulVec]; norm_num
  have hP (e : Fin 16) : (P e).PosSemidef := by
    rw [hv e]; simpa using Matrix.posSemidef_vecMulVec_self_star ![(1 / 4 : ℝ)]
  have hQ (e : Fin 16) : (Q e).PosSemidef := Matrix.PosSemidef.zero
  have hPr (e : Fin 16) : (P e).rank ≤ 1 := by
    rw [hv e]; exact Matrix.rank_vecMulVec_le _ _
  have hQr (e : Fin 16) : (Q e).rank ≤ 1 := by simp [Q]
  have hsum : ∑ e : Fin 16, (P e + Q e) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [P, Q]
  have htr (e : Fin 16) : (P e + Q e).trace ≤ 1 / 16 := by simp [P, Q, Matrix.trace]
  have ht : 2 * Real.sqrt ((((1 : ℕ) : ℝ) * (1 / 16))) = 1 / 2 := by
    rw [Nat.cast_one, one_mul, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  obtain ⟨σ, hσ, hpd⟩ := exists_real_signing_of_two_sqrt_le_half (r := 1) (s := 1) (δ := 1 / 16)
    (by decide) (by decide) P Q hP hQ hPr hQr hsum.le (by norm_num)
    (by rw [ht]) htr
  rw [ht] at hpd
  exact ⟨σ, hσ, hpd⟩

/-- Concrete parameter check on `wachterDelta2`: at `s = 1, δ = 1 / 16`, `wachterDelta2 < 1 / 2`. -/
example : wachterDelta2 1 (1 / 16) < 1 / 2 := by
  unfold wachterDelta2
  have hsq : Real.sqrt ((1 : ℝ) * (1 / 16) * (1 - 1 * (1 / 16))) < 3 / 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

/--
info: 'Cslib.RealMatrixSigning.exists_real_signing_lambda_max_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealMatrixSigning.exists_real_signing_lambda_max_lt

/--
info: 'Cslib.RealMatrixSigning.exists_real_signing_of_two_sqrt_le_half'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealMatrixSigning.exists_real_signing_of_two_sqrt_le_half

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.RealMatrixSigning
