/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.StateExtraction

/-! # Concrete witnesses for `StateExtraction` -/

namespace CslibFrontierTests.StateExtraction

open Cslib.Analysis.Grothendieck Cslib.Quantum Matrix Finset
open scoped BigOperators MatrixOrder ComplexOrder

/-- The maximally mixed state on `M₂(ℂ)` is a density matrix with diagonal entry `1 / 2`. -/
example : IsDensityMatrix (maxMixedState (Fin 2)) ∧ maxMixedState (Fin 2) 0 0 = (1 / 2 : ℂ) := by
  refine ⟨isDensityMatrix_maxMixedState, ?_⟩
  simp [maxMixedState]

/-- Positive-semidefinite self-duality distinguishes PSD `diag(1, 2)` from indefinite
`diag(1, -1)` on `M₂(ℂ)`. -/
example :
    (Matrix.diagonal ![((1 : ℝ) : ℂ), ((2 : ℝ) : ℂ)]).PosSemidef ∧
      ¬ (Matrix.diagonal ![((1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ)]).PosSemidef := by
  have h1 : (Matrix.diagonal ![((1 : ℝ) : ℂ), ((2 : ℝ) : ℂ)]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h2 : (Matrix.diagonal ![((1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ)]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨(hermTraceFunctional_posSemidef_iff h1).mpr fun H hH => ?_, fun hpsd => ?_⟩
  · have hd0 : 0 ≤ (H.val 0 0).re :=
      (Complex.nonneg_iff.mp (hH.diag_nonneg (i := 0))).1
    have hd1 : 0 ≤ (H.val 1 1).re :=
      (Complex.nonneg_iff.mp (hH.diag_nonneg (i := 1))).1
    simp only [hermTraceFunctional, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue]
    simp only [↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, add_zero, zero_add,
      Complex.add_re, Complex.re_ofReal_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith
  · have h := (hermTraceFunctional_posSemidef_iff h2).mp hpsd
      ⟨pureState (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)),
        (posSemidef_pureState _).isHermitian⟩
      (posSemidef_pureState _)
    simp only [hermTraceFunctional, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, pureState_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue] at h
    norm_num [EuclideanSpace.single, Pi.single_apply] at h

/-- Non-trivial Hahn–Banach state extraction witness on `M₂(ℂ)`: the rank-1 Hermitian bilinear form
`W A B = (A 0 0).re * (B 0 0).re` satisfies `|∑ W(A_k, B_k)| ≤ 1` whenever `∑ A_k² ≤ 1` and
`∑ B_k² ≤ 1`, hence admits dominating density matrices `ρ, σ`. -/
example :
    let W : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ]
        selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ :=
      { toFun := fun A =>
          { toFun := fun B => (A.val 0 0).re * (B.val 0 0).re
            map_add' := fun B₁ B₂ => by simp [mul_add]
            map_smul' := fun r B => by
              change (A.val 0 0).re * (((r : ℝ) : ℂ) * B.val 0 0).re = _
              rw [Complex.re_ofReal_mul]
              simp only [RingHom.id_apply, smul_eq_mul]
              ring }
        map_add' := fun A₁ A₂ => by ext; simp [add_mul]
        map_smul' := fun r A => by
          ext B
          change (((r : ℝ) : ℂ) * A.val 0 0).re * (B.val 0 0).re = _
          rw [Complex.re_ofReal_mul]
          simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
            smul_eq_mul]
          ring }
    ∃ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ),
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      ∀ (A B : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
        |W A B| ≤ 1 * √((ρ * (A.val * A.val)).trace.re) *
          √((σ * (B.val * B.val)).trace.re) := by
  intro W
  refine exists_density_dominance_of_sum_sq_le W zero_le_one fun r A B hA hB => ?_
  have hsq_le (C : Fin r → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
      (hC : ∑ k : Fin r, (C k).val * (C k).val ≤ 1) :
      ∑ k : Fin r, ((C k).val 0 0).re ^ 2 ≤ 1 := by
    have hdiag : (∑ k : Fin r, ((C k).val * (C k).val) 0 0).re ≤ 1 := by
      have h0 := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hC).diag_nonneg (i := 0))).1
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.sum_apply, Complex.sub_re,
        Complex.one_re] at h0
      linarith
    refine le_trans ?_ hdiag
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : (((C k).val * (C k).val) 0 0).re =
        ((C k).val 0 0).re ^ 2 + ((C k).val 0 0).im ^ 2 +
        ((C k).val 0 1).re ^ 2 + ((C k).val 0 1).im ^ 2 := by
      have h00 : (C k).val 0 0 = star ((C k).val 0 0) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (C k).property 0) 0).symm
      have h10 : (C k).val 1 0 = star ((C k).val 0 1) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (C k).property 1) 0).symm
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, Complex.add_re, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      have him0 : ((C k).val 0 0).im = 0 := by
        have := congrArg Complex.im h00
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      rw [him0]
      ring
    rw [h1]
    nlinarith [sq_nonneg ((C k).val 0 0).im, sq_nonneg ((C k).val 0 1).re,
      sq_nonneg ((C k).val 0 1).im]
  calc |∑ k : Fin r, W (A k) (B k)|
      ≤ ∑ k : Fin r, |((A k).val 0 0).re| * |((B k).val 0 0).re| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        simp [W, abs_mul]
    _ ≤ √(∑ k : Fin r, |((A k).val 0 0).re| ^ 2) *
          √(∑ k : Fin r, |((B k).val 0 0).re| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt univ _ _
    _ ≤ √1 * √1 := by
        simp_rw [sq_abs]
        exact mul_le_mul (Real.sqrt_le_sqrt (hsq_le A hA)) (Real.sqrt_le_sqrt (hsq_le B hB))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 1 := by norm_num

end CslibFrontierTests.StateExtraction
