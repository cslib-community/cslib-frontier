/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Foundations.Quantum.DensityMatrix.GentleMeasurement
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure

/-! # Tests for `GentleMeasurement`

Concrete non-vacuity and boundary witnesses for `GentleMeasurement`:
- `1×1` (`Unit`) boundary witness (`ρ = 1`, `Λ = 1`, `ε = 0`),
- exact rank-2 trace-norm identity on single-qubit orthogonal states (`Bool`),
- exact single-qubit tightness witness for normalized Gentle Measurement (`|0⟩⟨0|` vs. `|+⟩⟨+|`,
  `ε = 1 / 2`, `traceDistance = √(1 / 2)`),
- multi-projector non-commuting Gao Quantum Union Bound witness (`[|+⟩⟨+|, |0⟩⟨0|]` on `|0⟩⟨0|`),
- non-projective POVM Quantum Union Bound witness (`[(1/2) • 1]` on `|0⟩⟨0|`),
- pure-vector telescoping witness (`norm_sub_prod_sqrt_mulVec_sq_add_half_le`).
-/

-- Regression tests intentionally export no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Quantum.DensityMatrix.GentleMeasurement

open Cslib.Quantum Matrix
open scoped MatrixOrder ComplexOrder

private noncomputable def plusKet : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (fun _ : Bool => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))

private theorem norm_plusKet : ‖plusKet‖ = 1 := by
  have hsq : ‖plusKet‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [plusKet, Fintype.sum_bool, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg plusKet]

/-- `1×1` (`Unit`) boundary witness: `ρ = 1`, `Λ = 1`, `ε = 0` gives zero disturbance. -/
example :
    let ρ : Matrix Unit Unit ℂ := 1
    (ρ - CFC.sqrt ρ * ρ * CFC.sqrt ρ).traceNorm ≤ 2 * Real.sqrt 0 ∧
      IsDensityMatrix (normalizeDensity (CFC.sqrt ρ * ρ * CFC.sqrt ρ)) ∧
      traceDistance ρ (normalizeDensity (CFC.sqrt ρ * ρ * CFC.sqrt ρ)) ≤ Real.sqrt 0 := by
  intro ρ
  have hρ : IsDensityMatrix ρ := ⟨PosSemidef.one, by simp [ρ]⟩
  have h1 : (1 - ρ).PosSemidef := by simp [ρ, PosSemidef.zero]
  have htr : (ρ * ρ).trace.re = 1 := by simp [ρ]
  exact ⟨traceNorm_sub_sqrt_mul_sqrt_le hρ PosSemidef.one h1 (by linarith),
    isDensityMatrix_postMeasurement hρ PosSemidef.one (by linarith),
    traceDistance_postMeasurement_le hρ PosSemidef.one h1 (by linarith) (by linarith)⟩

/-- Exact rank-2 trace-norm witness on `Bool`: orthogonal unit kets `|false⟩`, `|true⟩` have
`‖|false⟩⟨false| - |true⟩⟨true|‖₁ = 2`. -/
example :
    (pureState (ket false : EuclideanSpace ℂ Bool) -
      pureState (ket true : EuclideanSpace ℂ Bool)).traceNorm = 2 := by
  rw [traceNorm_pureState_sub_pureState, norm_ket false, norm_ket true]
  have hip :
      inner ℂ (ket false : EuclideanSpace ℂ Bool) (ket true : EuclideanSpace ℂ Bool) = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket]
  rw [hip]
  have h4 : (1 ^ 2 + 1 ^ 2 : ℝ) ^ 2 - 4 * ‖(0 : ℂ)‖ ^ 2 = 2 ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num)]

/-- Concrete unnormalized and normalized Gentle Measurement witnesses on a single qubit (`Bool`),
with `ρ = |0⟩⟨0|` and `Λ = |+⟩⟨+|` (`Re Tr(Λ ρ) = 1 / 2`, `ε = 1 / 2`), where the normalized
bound `traceDistance ρ ρ' ≤ √(1 / 2)` is attained with exact equality. -/
example :
    let ρ : Matrix Bool Bool ℂ := pureState (ket false)
    let Λ : Matrix Bool Bool ℂ := pureState plusKet
    (ρ - CFC.sqrt Λ * ρ * CFC.sqrt Λ).traceNorm ≤ 2 * Real.sqrt (1 / 2) ∧
      IsDensityMatrix (normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ)) ∧
      traceDistance ρ (normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ)) ≤ Real.sqrt (1 / 2) ∧
      traceDistance ρ Λ = Real.sqrt (1 / 2) := by
  intro ρ Λ
  have hρ : IsDensityMatrix ρ := isDensityMatrix_pureState (norm_ket false)
  have hΛ_pos : Λ.PosSemidef := posSemidef_pureState plusKet
  have hΛ_idem : Λ * Λ = Λ := pureState_mul_self_of_norm_eq_one plusKet norm_plusKet
  have hΛ1 : (1 - Λ).PosSemidef := by
    have h1H : (1 - Λ)ᴴ = 1 - Λ := by
      rw [conjTranspose_sub, conjTranspose_one, hΛ_pos.isHermitian.eq]
    have hidem : (1 - Λ)ᴴ * (1 - Λ) = 1 - Λ := by
      rw [h1H, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hΛ_idem]
      abel
    rw [← hidem]; exact posSemidef_conjTranspose_mul_self (1 - Λ)
  have h2 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  have htr : (Λ * ρ).trace.re = 1 / 2 := by
    have hmul : (Λ * ρ).trace = ((2⁻¹ : ℝ) : ℂ) := by
      simp only [Λ, ρ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
        Fintype.sum_bool, plusKet, ket, Complex.star_def, Complex.conj_ofReal]
      simpa using h2
    rw [hmul, Complex.ofReal_re]; norm_num
  have htd_eq : traceDistance ρ Λ = Real.sqrt (1 / 2) := by
    unfold traceDistance
    rw [traceNorm_pureState_sub_pureState, norm_ket false, norm_plusKet]
    have hip : ‖inner ℂ (ket false : EuclideanSpace ℂ Bool) plusKet‖ ^ 2 = 1 / 2 := by
      have hi : inner ℂ (ket false : EuclideanSpace ℂ Bool) plusKet =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket, plusKet]
      rw [hi, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hip]
    have h4 : (1 ^ 2 + 1 ^ 2 : ℝ) ^ 2 - 4 * (1 / 2 : ℝ) = 4 * (1 / 2) := by norm_num
    rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  exact ⟨traceNorm_sub_sqrt_mul_sqrt_le hρ hΛ_pos hΛ1 (by linarith),
    isDensityMatrix_postMeasurement hρ hΛ_pos (by linarith),
    traceDistance_postMeasurement_le hρ hΛ_pos hΛ1 (by linarith) (by linarith),
    htd_eq⟩

/-- Concrete non-commuting 2-projector Gao Quantum Union Bound witness on `Bool`:
`P₀ = |0⟩⟨0|` and `P₁ = |+⟩⟨+|` applied sequentially to `ρ = |0⟩⟨0|`. -/
example :
    let P0 : Matrix Bool Bool ℂ := pureState (ket false)
    let P1 : Matrix Bool Bool ℂ := pureState plusKet
    let Ps : List (Matrix Bool Bool ℂ) := [P1, P0]
    1 - (Ps.prod * P0 * Ps.prodᴴ).trace.re ≤
      4 * (Ps.map fun P => ((1 - P) * P0).trace.re).sum := by
  intro P0 P1 Ps
  refine quantumUnionBound_projector_le (isDensityMatrix_pureState (norm_ket false)) Ps
    fun P hP => ?_
  simp only [Ps, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl
  · exact ⟨(posSemidef_pureState plusKet).isHermitian,
      pureState_mul_self_of_norm_eq_one plusKet norm_plusKet⟩
  · exact ⟨(posSemidef_pureState _).isHermitian,
      pureState_mul_self_of_norm_eq_one (ket false) (norm_ket false)⟩

/-- Concrete non-projective POVM witness of `quantumUnionBound_sqrt_le` and
`quantumUnionBound_le`: `Λ = (1 / 2) • 1` on `ρ = |0⟩⟨0|`. -/
example :
    let ρ : Matrix Bool Bool ℂ := pureState (ket false)
    let Λ : Matrix Bool Bool ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ)
    let M := ([Λ].map CFC.sqrt).prod
    1 - (M * ρ * Mᴴ).trace.re ≤
        4 * ([Λ].map fun L => ((1 - CFC.sqrt L) * ρ).trace.re).sum ∧
      1 - (M * ρ * Mᴴ).trace.re ≤
        4 * ([Λ].map fun L => ((1 - L) * ρ).trace.re).sum := by
  intro ρ Λ M
  have hρ : IsDensityMatrix ρ := isDensityMatrix_pureState (norm_ket false)
  have hΛ : Λ.PosSemidef :=
    PosSemidef.one.smul (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hΛ1 : (1 - Λ).PosSemidef := by
    have heq : 1 - Λ = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
      ext a b; by_cases h : a = b <;> simp [Λ, h]; norm_num
    rw [heq]; exact hΛ
  have hmem : ∀ L ∈ [Λ], L.PosSemidef ∧ (1 - L).PosSemidef := by
    intro L hL; simp only [List.mem_singleton] at hL; subst hL; exact ⟨hΛ, hΛ1⟩
  exact ⟨quantumUnionBound_sqrt_le hρ [Λ] hmem, quantumUnionBound_le hρ [Λ] hmem⟩

/-- Concrete pure-vector telescoping witness of `norm_sub_prod_sqrt_mulVec_sq_add_half_le`. -/
example :
    let ψ : EuclideanSpace ℂ Bool := ket false
    let Λs : List (Matrix Bool Bool ℂ) := [1]
    let ψ_out : EuclideanSpace ℂ Bool :=
      WithLp.toLp 2 (((Λs.map CFC.sqrt).prod).mulVec ψ.ofLp)
    ‖ψ - ψ_out‖ ^ 2 + (1 / 2 : ℝ) * (‖ψ‖ ^ 2 - ‖ψ_out‖ ^ 2) ≤
      2 * (Λs.map fun Λ =>
        (inner ℂ ψ (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec ψ.ofLp))).re).sum := by
  refine norm_sub_prod_sqrt_mulVec_sq_add_half_le [1] (fun L hL => ?_) (ket false)
  simp only [List.mem_singleton] at hL; subst hL
  exact ⟨PosSemidef.one, by simp [PosSemidef.zero]⟩

end CslibFrontierTests.Foundations.Quantum.DensityMatrix.GentleMeasurement
