/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SL2F4
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit faithful 3D icosahedral representation of `A₅` and `SL₂(𝔽₄)`

This module constructs the classical faithful 3-dimensional icosahedral representation
`A₅ ↪ SO(3, ℝ)` (`Cslib.icosahedralRep`) and transports it across
`Cslib.GF4.sl2GF4EquivAlternatingGroup` to obtain `SL₂(𝔽₄) ↪ SO(3, ℝ)`
(`Cslib.GF4.icosahedralRepSL2`).

The construction works algebraically over `ℚ(φ) = QuadraticAlgebra ℚ 1 1` (with `ω² = 1 + ω`),
using three explicit orthogonal determinant-1 generators `g₂, g₃, R₅`:
* `g₂ = diag(1, -1, -1)` and the cyclic permutation `g₃` generate the 12-element tetrahedral
  subgroup `A₄` (purely rational signed even permutation matrices),
* `R₅ = (1/2) • !![ω - 1, -ω, 1; ω, 1, ω - 1; -1, ω - 1, ω]` has order 5,
* Five explicit commutation identities (`g₂ * R₅ = R₅⁴ * g₂` and `g₃ * R₅^j ∈ C₅ * A₄` for
  `j = 1, 2, 3, 4`) show that the subgroup `I = ⟨g₂, g₃, R₅⟩` equals the 60-element product
  `C₅ * A₄`,
* The left action of `I` on the 5 left cosets `I / A₄ ≃ Fin 5` induces a group isomorphism
  `I ≃* alternatingGroup (Fin 5)`,
* Lifting `QuadraticAlgebra ℚ 1 1 →+* ℝ` via `ω ↦ Real.goldenRatio` (injective by
  `Real.goldenRatio_irrational`) yields an injective orthogonal representation into
  `Matrix.SpecialLinearGroup (Fin 3) ℝ`.

Because `det (c • 1) = c ^ 3` and `c ^ 3 = 1 ↔ c = 1` in `ℝ`, every nontrivial element maps to a
non-scalar matrix (`icosahedralRep_not_scalar`, `icosahedralRepSL2_not_scalar`). Moreover, every
involution in `A₅` is conjugate to `g₂`, so its image has trace `-1`
(`trace_icosahedralRep_of_involution`, `trace_icosahedralRepSL2_involutionT0`).

## Main definitions

* `Cslib.icosahedralRep`: faithful 3D orthogonal representation
  `alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ`.
* `Cslib.GF4.icosahedralRepSL2`: faithful 3D orthogonal representation
  `GF4.SL2 →* Matrix.SpecialLinearGroup (Fin 3) ℝ`.

## Main results

* `Cslib.icosahedralRep_injective`: `icosahedralRep` is injective.
* `Cslib.icosahedralRep_orthogonal`: every matrix in the image of `icosahedralRep` is orthogonal.
* `Cslib.icosahedralRep_not_scalar`: every nontrivial element of `A₅` maps to a non-scalar matrix.
* `Cslib.trace_icosahedralRep_of_involution`: every involution in `A₅` has image trace `-1`.
* `Cslib.GF4.icosahedralRepSL2_injective`: `icosahedralRepSL2` is injective.
* `Cslib.GF4.icosahedralRepSL2_orthogonal`: every matrix in the image of `icosahedralRepSL2` is
  orthogonal.
* `Cslib.GF4.icosahedralRepSL2_not_scalar`: every nontrivial element of `SL₂(𝔽₄)` maps to a
  non-scalar matrix.
* `Cslib.GF4.trace_icosahedralRepSL2_involutionT0`: `(icosahedralRepSL2 involutionT0).1.trace = -1`.
-/

public section

namespace Cslib

open Equiv Equiv.Perm Matrix Finset
open scoped QuadraticAlgebra

/-! ### Algebraic icosahedral group over `ℚ(φ)` -/

/-- `ℚ(φ)` represented as `QuadraticAlgebra ℚ 1 1` (`ω² = 1 + ω`). -/
abbrev QPhi : Type := QuadraticAlgebra ℚ 1 1

private abbrev SL3QPhi : Type := Matrix.SpecialLinearGroup (Fin 3) QPhi

/-- Embed `ℚ(φ) →+* ℝ` by sending `ω ↦ Real.goldenRatio`. -/
noncomputable def liftQPhiToReal : QPhi →+* ℝ :=
  (QuadraticAlgebra.lift (R := ℚ) (a := (1 : ℚ)) (b := (1 : ℚ)) (A := ℝ)
    ⟨Real.goldenRatio, by
      have hsq : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
        simpa only [sq] using Real.goldenRatio_sq
      simp only [one_smul, hsq, add_comm]⟩).toRingHom

private theorem liftQPhiToReal_apply (z : QPhi) :
    liftQPhiToReal z = (z.re : ℝ) + (z.im : ℝ) * Real.goldenRatio := by
  change z.re • (1 : ℝ) + z.im • Real.goldenRatio = _
  simp only [Rat.smul_def, mul_one]

/-- `liftQPhiToReal` is injective (since `Real.goldenRatio` is irrational). -/
theorem liftQPhiToReal_injective : Function.Injective liftQPhiToReal := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [liftQPhiToReal_apply] at hz
  by_cases him : z.im = 0
  · have hre : (z.re : ℝ) = 0 := by
      rw [him, Rat.cast_zero, zero_mul, add_zero] at hz
      exact hz
    exact QuadraticAlgebra.ext (Rat.cast_eq_zero.mp hre) him
  · exfalso
    have himR : (z.im : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr him
    have hphi : ((-z.re / z.im : ℚ) : ℝ) = Real.goldenRatio := by
      push_cast
      rw [div_eq_iff himR]
      linarith
    exact Real.goldenRatio_irrational ⟨-z.re / z.im, hphi⟩

/-- The order-2 diagonal generator `diag(1, -1, -1)`. -/
private def g2Mat : Matrix (Fin 3) (Fin 3) QPhi :=
  !![1, 0, 0; 0, -1, 0; 0, 0, -1]

/-- The order-3 cyclic permutation generator. -/
private def g3Mat : Matrix (Fin 3) (Fin 3) QPhi :=
  !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- The order-5 icosahedral rotation generator
`(1/2) • !![ω - 1, -ω, 1; ω, 1, ω - 1; -1, ω - 1, ω]`. -/
private def r5Mat : Matrix (Fin 3) (Fin 3) QPhi :=
  !![⟨-1 / 2, 1 / 2⟩, ⟨0, -1 / 2⟩, ⟨1 / 2, 0⟩;
     ⟨0, 1 / 2⟩, ⟨1 / 2, 0⟩, ⟨-1 / 2, 1 / 2⟩;
     ⟨-1 / 2, 0⟩, ⟨-1 / 2, 1 / 2⟩, ⟨0, 1 / 2⟩]

/-- Explicit form of `r5Mat ^ 2`. -/
private def r5SqMat : Matrix (Fin 3) (Fin 3) QPhi :=
  !![⟨0, -1 / 2⟩, ⟨-1 / 2, 0⟩, ⟨-1 / 2, 1 / 2⟩;
     ⟨1 / 2, 0⟩, ⟨1 / 2, -1 / 2⟩, ⟨0, 1 / 2⟩;
     ⟨1 / 2, -1 / 2⟩, ⟨0, 1 / 2⟩, ⟨1 / 2, 0⟩]

/-- The four signed diagonal matrices of the Klein four-subgroup `V₄ ≤ A₄`. -/
private def vMat : Fin 4 → Matrix (Fin 3) (Fin 3) QPhi
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => g2Mat
  | ⟨2, _⟩ => !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
  | ⟨3, _⟩ => !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

private theorem det_g2Mat : g2Mat.det = 1 := by
  rw [Matrix.det_fin_three]
  apply QuadraticAlgebra.ext <;> simp [g2Mat]

private theorem det_g3Mat : g3Mat.det = 1 := by
  rw [Matrix.det_fin_three]
  apply QuadraticAlgebra.ext <;> simp [g3Mat]

private theorem det_r5Mat : r5Mat.det = 1 := by
  rw [Matrix.det_fin_three]
  apply QuadraticAlgebra.ext <;> (simp [r5Mat]; norm_num)

private theorem g2Mat_orth : g2Matᵀ * g2Mat = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;> simp [g2Mat, Matrix.mul_apply, Fin.sum_univ_three])

private theorem g3Mat_orth : g3Matᵀ * g3Mat = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;> simp [g3Mat, Matrix.mul_apply, Fin.sum_univ_three])

private theorem r5Mat_orth : r5Matᵀ * r5Mat = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;> (simp [r5Mat, Matrix.mul_apply, Fin.sum_univ_three]; norm_num))

private theorem det_vMat (i : Fin 4) : (vMat i).det = 1 := by
  fin_cases i <;>
    (rw [Matrix.det_fin_three]; apply QuadraticAlgebra.ext <;> simp [vMat, g2Mat])

private def g2SL : SL3QPhi := ⟨g2Mat, det_g2Mat⟩
private def g3SL : SL3QPhi := ⟨g3Mat, det_g3Mat⟩
private def r5SL : SL3QPhi := ⟨r5Mat, det_r5Mat⟩
private def vSL (i : Fin 4) : SL3QPhi := ⟨vMat i, det_vMat i⟩

private theorem g2SL_sq : g2SL ^ 2 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, sq]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;> simp [g2SL, g2Mat, Matrix.mul_apply, Fin.sum_univ_three])

private theorem g3Mat_sq_eq_transpose : g3Mat * g3Mat = g3Matᵀ := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;> simp [g3Mat, Matrix.mul_apply, Fin.sum_univ_three])

private theorem g3SL_cube : g3SL ^ 3 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, pow_succ, sq]
  change (g3Mat * g3Mat) * g3Mat = 1
  rw [g3Mat_sq_eq_transpose, g3Mat_orth]

private theorem r5Mat_mul_self : r5Mat * r5Mat = r5SqMat := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp [r5Mat, r5SqMat, Matrix.mul_apply, Fin.sum_univ_three]; norm_num))

private theorem r5SqMat_mul_r5Mat : r5SqMat * r5Mat = r5SqMatᵀ := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp [r5Mat, r5SqMat, Matrix.mul_apply, Fin.sum_univ_three]; norm_num))

private theorem r5SqMat_orth : r5SqMatᵀ * r5SqMat = 1 := by
  rw [← r5Mat_mul_self, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc r5Matᵀ r5Mat,
    r5Mat_orth, Matrix.one_mul, r5Mat_orth]

private theorem r5SL_pow_five : r5SL ^ 5 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
  have h5 : r5Mat ^ 5 = (r5Mat * r5Mat * r5Mat) * (r5Mat * r5Mat) := by
    simp [pow_succ, Matrix.mul_assoc]
  change r5Mat ^ 5 = 1
  rw [h5, r5Mat_mul_self, r5SqMat_mul_r5Mat, r5SqMat_orth]

private theorem r5SL_pow_two_val : (r5SL ^ 2).val = r5SqMat := by
  rw [Matrix.SpecialLinearGroup.coe_pow, sq]
  exact r5Mat_mul_self

private theorem r5SL_pow_three_val : (r5SL ^ 3).val = r5SqMatᵀ := by
  rw [Matrix.SpecialLinearGroup.coe_pow, pow_succ, sq]
  change r5Mat * r5Mat * r5Mat = r5SqMatᵀ
  rw [r5Mat_mul_self, r5SqMat_mul_r5Mat]

private theorem r5SL_pow_four_val : (r5SL ^ 4).val = r5Matᵀ := by
  have hinv_eq : (r5SL⁻¹).val = r5Matᵀ := by
    have hmul : r5Mat * (r5SL⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel r5SL)
    calc (r5SL⁻¹).val = (r5Matᵀ * r5Mat) * (r5SL⁻¹).val := by rw [r5Mat_orth, Matrix.one_mul]
      _ = r5Matᵀ * (r5Mat * (r5SL⁻¹).val) := Matrix.mul_assoc _ _ _
      _ = r5Matᵀ := by rw [hmul, Matrix.mul_one]
  have h4 : r5SL ^ 4 = r5SL⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact r5SL_pow_five
  rw [h4, hinv_eq]

/-! ### The 12-element tetrahedral subgroup `A₄ = ⟨g₂, g₃⟩ ≤ SL₃(ℚ(φ))` -/

private theorem vSL_eq_zero : vSL 0 = 1 := rfl
private theorem vSL_eq_one : vSL 1 = g2SL := rfl

private theorem vSL_eq_two : vSL 2 = g3SL * g2SL * g3SL ^ 2 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_pow, sq]
  change vMat 2 = g3Mat * g2Mat * (g3Mat * g3Mat)
  rw [g3Mat_sq_eq_transpose]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;> simp [vMat, g2Mat, g3Mat, Matrix.mul_apply, Fin.sum_univ_three])

private theorem vSL_eq_three : vSL 3 = g3SL ^ 2 * g2SL * g3SL := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_pow, sq]
  change vMat 3 = (g3Mat * g3Mat) * g2Mat * g3Mat
  rw [g3Mat_sq_eq_transpose]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;> simp [vMat, g2Mat, g3Mat, Matrix.mul_apply, Fin.sum_univ_three])

private theorem vSL_mul_mem (i j : Fin 4) : ∃ k : Fin 4, vSL i * vSL j = vSL k := by
  have hmul : ∀ a b c : Fin 4, vMat a * vMat b = vMat c → vSL a * vSL b = vSL c :=
    fun _ _ _ h => Subtype.ext h
  rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> try omega
  · exact ⟨j, by rw [show (⟨0, hi⟩ : Fin 4) = 0 from rfl, vSL_eq_zero, one_mul]⟩
  · rcases j with ⟨_ | _ | _ | _ | _, hj⟩ <;> try omega
    · exact ⟨1, by rw [show (⟨0, hj⟩ : Fin 4) = 0 from rfl, vSL_eq_zero, mul_one]; rfl⟩
    · exact ⟨0, hmul 1 1 0 (Matrix.ext fun r s => by
        fin_cases r <;> fin_cases s <;>
          (apply QuadraticAlgebra.ext <;>
            simp [vMat, g2Mat, Matrix.mul_apply, Fin.sum_univ_three]))⟩
    · exact ⟨3, hmul 1 2 3 (Matrix.ext fun r s => by
        fin_cases r <;> fin_cases s <;>
          (apply QuadraticAlgebra.ext <;>
            simp [vMat, g2Mat, Matrix.mul_apply, Fin.sum_univ_three]))⟩
    · exact ⟨2, hmul 1 3 2 (Matrix.ext fun r s => by
        fin_cases r <;> fin_cases s <;>
          (apply QuadraticAlgebra.ext <;>
            simp [vMat, g2Mat, Matrix.mul_apply, Fin.sum_univ_three]))⟩
  · rcases j with ⟨_ | _ | _ | _ | _, hj⟩ <;> try omega
    · exact ⟨2, by rw [show (⟨0, hj⟩ : Fin 4) = 0 from rfl, vSL_eq_zero, mul_one]; rfl⟩
    · exact ⟨3, hmul 2 1 3 (Matrix.ext fun r s => by
        fin_cases r <;> fin_cases s <;>
          (apply QuadraticAlgebra.ext <;>
            simp [vMat, g2Mat, Matrix.mul_apply, Fin.sum_univ_three]))⟩
    · exact ⟨0, hmul 2 2 0 (Matrix.ext fun r s => by
        fin_cases r <;> fin_cases s <;>
          (apply QuadraticAlgebra.ext <;>
            simp [vMat, Matrix.mul_apply, Fin.sum_univ_three]))⟩
    · exact ⟨1, hmul 2 3 1 (Matrix.ext fun r s => by
        fin_cases r <;> fin_cases s <;>
          (apply QuadraticAlgebra.ext <;>
            simp [vMat, g2Mat, Matrix.mul_apply, Fin.sum_univ_three]))⟩
  · rcases j with ⟨_ | _ | _ | _ | _, hj⟩ <;> try omega
    · exact ⟨3, by rw [show (⟨0, hj⟩ : Fin 4) = 0 from rfl, vSL_eq_zero, mul_one]; rfl⟩
    · exact ⟨2, hmul 3 1 2 (Matrix.ext fun r s => by
        fin_cases r <;> fin_cases s <;>
          (apply QuadraticAlgebra.ext <;>
            simp [vMat, g2Mat, Matrix.mul_apply, Fin.sum_univ_three]))⟩
    · exact ⟨1, hmul 3 2 1 (Matrix.ext fun r s => by
        fin_cases r <;> fin_cases s <;>
          (apply QuadraticAlgebra.ext <;>
            simp [vMat, g2Mat, Matrix.mul_apply, Fin.sum_univ_three]))⟩
    · exact ⟨0, hmul 3 3 0 (Matrix.ext fun r s => by
        fin_cases r <;> fin_cases s <;>
          (apply QuadraticAlgebra.ext <;>
            simp [vMat, Matrix.mul_apply, Fin.sum_univ_three]))⟩

private theorem g3SL_mul_vSL (i : Fin 4) : ∃ k : Fin 4, g3SL * vSL i = vSL k * g3SL := by
  rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> try omega
  · exact ⟨0, by rw [show (⟨0, hi⟩ : Fin 4) = 0 from rfl, vSL_eq_zero, mul_one, one_mul]⟩
  · refine ⟨2, Subtype.ext ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    refine Matrix.ext fun r s => ?_
    fin_cases r <;> fin_cases s <;>
      (apply QuadraticAlgebra.ext <;>
        simp [g3SL, vSL, vMat, g2Mat, g3Mat, Matrix.mul_apply, Fin.sum_univ_three])
  · refine ⟨3, Subtype.ext ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    refine Matrix.ext fun r s => ?_
    fin_cases r <;> fin_cases s <;>
      (apply QuadraticAlgebra.ext <;>
        simp [g3SL, vSL, vMat, g3Mat, Matrix.mul_apply, Fin.sum_univ_three])
  · refine ⟨1, Subtype.ext ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    refine Matrix.ext fun r s => ?_
    fin_cases r <;> fin_cases s <;>
      (apply QuadraticAlgebra.ext <;>
        simp [g3SL, vSL, vMat, g2Mat, g3Mat, Matrix.mul_apply, Fin.sum_univ_three])

private theorem g3SL_pow_mul_vSL (n : ℕ) (i : Fin 4) :
    ∃ k : Fin 4, g3SL ^ n * vSL i = vSL k * g3SL ^ n := by
  induction n generalizing i with
  | zero => exact ⟨i, by simp⟩
  | succ n ih =>
    obtain ⟨k₁, hk₁⟩ := g3SL_mul_vSL i
    obtain ⟨k₂, hk₂⟩ := ih k₁
    refine ⟨k₂, ?_⟩
    calc g3SL ^ (n + 1) * vSL i = g3SL ^ n * (g3SL * vSL i) := by rw [pow_succ, mul_assoc]
      _ = (g3SL ^ n * vSL k₁) * g3SL := by rw [hk₁, mul_assoc]
      _ = vSL k₂ * g3SL ^ (n + 1) := by rw [hk₂, mul_assoc, ← pow_succ]

private theorem g3SL_pow_mod (n : ℕ) : g3SL ^ n = g3SL ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, g3SL_cube, one_pow, one_mul]

private theorem r5SL_pow_mod (n : ℕ) : r5SL ^ n = r5SL ^ (n % 5) := by
  conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, r5SL_pow_five, one_pow, one_mul]

/-- The 12-element tetrahedral subgroup `A₄` inside `SL₃(ℚ(φ))`. -/
private def a4Subgroup : Subgroup SL3QPhi where
  carrier := {x | ∃ (i : Fin 4) (c : Fin 3), x = vSL i * g3SL ^ c.val}
  one_mem' := ⟨0, 0, by simp [vSL_eq_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨i₁, c₁, rfl⟩ ⟨i₂, c₂, rfl⟩
    obtain ⟨j, hj⟩ := g3SL_pow_mul_vSL c₁.val i₂
    obtain ⟨k, hk⟩ := vSL_mul_mem i₁ j
    refine ⟨k, ⟨(c₁.val + c₂.val) % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
    calc (vSL i₁ * g3SL ^ c₁.val) * (vSL i₂ * g3SL ^ c₂.val)
        = vSL i₁ * (g3SL ^ c₁.val * vSL i₂) * g3SL ^ c₂.val := by group
      _ = (vSL i₁ * vSL j) * (g3SL ^ c₁.val * g3SL ^ c₂.val) := by rw [hj]; group
      _ = vSL k * g3SL ^ ((c₁.val + c₂.val) % 3) := by rw [hk, ← pow_add, g3SL_pow_mod]
  inv_mem' := by
    rintro _ ⟨i, c, rfl⟩
    have hv_inv : (vSL i)⁻¹ = vSL i := by
      apply inv_eq_of_mul_eq_one_left
      rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> try omega
      · rw [show (⟨0, hi⟩ : Fin 4) = 0 from rfl, vSL_eq_zero, one_mul]
      · rw [show (⟨1, hi⟩ : Fin 4) = 1 from rfl, vSL_eq_one, ← sq, g2SL_sq]
      · refine Subtype.ext ?_
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
        refine Matrix.ext fun r s => ?_
        fin_cases r <;> fin_cases s <;>
          (apply QuadraticAlgebra.ext <;> simp [vSL, vMat, Matrix.mul_apply, Fin.sum_univ_three])
      · refine Subtype.ext ?_
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
        refine Matrix.ext fun r s => ?_
        fin_cases r <;> fin_cases s <;>
          (apply QuadraticAlgebra.ext <;> simp [vSL, vMat, Matrix.mul_apply, Fin.sum_univ_three])
    have hg3_inv : (g3SL ^ c.val)⁻¹ = g3SL ^ ((3 - c.val) % 3) := by
      apply inv_eq_of_mul_eq_one_left
      rw [← pow_add, g3SL_pow_mod]
      have hmod : ((3 - c.val) % 3 + c.val) % 3 = 0 := by
        have := c.isLt
        omega
      rw [hmod, pow_zero]
    obtain ⟨k, hk⟩ := g3SL_pow_mul_vSL ((3 - c.val) % 3) i
    refine ⟨k, ⟨(3 - c.val) % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
    rw [mul_inv_rev, hv_inv, hg3_inv, hk]

private theorem g2SL_mem_a4 : g2SL ∈ a4Subgroup :=
  ⟨1, 0, by simp [vSL_eq_one]⟩

private theorem g3SL_mem_a4 : g3SL ∈ a4Subgroup :=
  ⟨0, 1, by simp [vSL_eq_zero]⟩

private theorem im_eq_zero_of_mem_a4 {a : SL3QPhi} (ha : a ∈ a4Subgroup) :
    (a.val 0 0).im = 0 := by
  obtain ⟨i, c, rfl⟩ := ha
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_pow]
  rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> (try omega) <;>
    (rcases c with ⟨_ | _ | _ | _, hc⟩ <;> (try omega) <;>
      simp [vSL, vMat, g2Mat, g3SL, g3Mat, pow_succ, Matrix.mul_apply, Fin.sum_univ_three])

private theorem r5SL_pow_mem_a4_iff (j : Fin 5) : r5SL ^ j.val ∈ a4Subgroup ↔ j = 0 := by
  constructor
  · intro hmem
    have him := im_eq_zero_of_mem_a4 hmem
    rcases j with ⟨_ | _ | _ | _ | _ | _, hj⟩ <;> try omega
    · rfl
    · rw [pow_one] at him; simp [r5SL, r5Mat] at him
    · rw [r5SL_pow_two_val] at him; simp [r5SqMat] at him
    · rw [r5SL_pow_three_val] at him; simp [r5SqMat] at him
    · rw [r5SL_pow_four_val] at him; simp [r5Mat] at him
  · rintro rfl
    simpa only [Fin.val_zero, pow_zero] using a4Subgroup.one_mem

/-! ### Explicit commutation relations between `{g₂, g₃}` and `C₅ = ⟨R₅⟩` -/

private theorem g2SL_mul_r5SL : g2SL * r5SL = r5SL ^ 4 * g2SL := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, r5SL_pow_four_val]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      simp [g2SL, r5SL, g2Mat, r5Mat, Matrix.mul_apply, Fin.sum_univ_three, neg_div])

private theorem g2SL_mul_r5SL_pow (j : Fin 5) :
    g2SL * r5SL ^ j.val = r5SL ^ ((5 - j.val) % 5) * g2SL := by
  have hstep : ∀ n : ℕ, g2SL * r5SL ^ n = r5SL ^ (4 * n) * g2SL := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc g2SL * r5SL ^ (n + 1) = (g2SL * r5SL ^ n) * r5SL := by rw [pow_succ, mul_assoc]
        _ = r5SL ^ (4 * n) * (g2SL * r5SL) := by rw [ih, mul_assoc]
        _ = r5SL ^ (4 * n) * (r5SL ^ 4 * g2SL) := by rw [g2SL_mul_r5SL]
        _ = r5SL ^ (4 * (n + 1)) * g2SL := by
            rw [← mul_assoc, ← pow_add]
            ring_nf
  rw [hstep, r5SL_pow_mod (4 * j.val)]
  have hmod : 4 * j.val % 5 = (5 - j.val) % 5 := by
    have := j.isLt
    omega
  rw [hmod]

private theorem g3SL_mul_r5SL_one : g3SL * r5SL ^ 1 = r5SL ^ 4 * (vSL 0 * g3SL ^ 2) := by
  apply Subtype.ext
  rw [pow_one, vSL_eq_zero, one_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, r5SL_pow_four_val, Matrix.SpecialLinearGroup.coe_pow, sq]
  change g3Mat * r5Mat = r5Matᵀ * (g3Mat * g3Mat)
  rw [g3Mat_sq_eq_transpose]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      simp [g3Mat, r5Mat, Matrix.mul_apply, Fin.sum_univ_three])

private theorem g3SL_mul_r5SL_two : g3SL * r5SL ^ 2 = r5SL ^ 1 * (vSL 3 * g3SL ^ 0) := by
  apply Subtype.ext
  rw [pow_one, pow_zero, mul_one, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, r5SL_pow_two_val]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      simp [g3SL, r5SL, vSL, g3Mat, r5Mat, r5SqMat, vMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
        norm_num)

private theorem g3SL_mul_r5SL_three : g3SL * r5SL ^ 3 = r5SL ^ 3 * (vSL 2 * g3SL ^ 2) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, r5SL_pow_three_val, Matrix.SpecialLinearGroup.coe_pow, sq]
  change g3Mat * r5SqMatᵀ = r5SqMatᵀ * (vMat 2 * (g3Mat * g3Mat))
  have hg3sq : g3Mat * g3Mat = !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      (apply QuadraticAlgebra.ext <;> simp [g3Mat, Matrix.mul_apply, Fin.sum_univ_three])
  rw [hg3sq]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      simp [g3Mat, r5SqMat, vMat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)

private theorem g3SL_mul_r5SL_four : g3SL * r5SL ^ 4 = r5SL ^ 2 * (vSL 3 * g3SL ^ 1) := by
  apply Subtype.ext
  rw [pow_one, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, r5SL_pow_four_val, r5SL_pow_two_val]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      simp [g3SL, vSL, g3Mat, r5Mat, r5SqMat, vMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
        norm_num)

/-- The 60-element icosahedral subgroup `I = ⟨g₂, g₃, R₅⟩ ≤ SL₃(ℚ(φ))`. -/
private def icoSubgroup : Subgroup SL3QPhi :=
  Subgroup.closure ({g2SL, g3SL, r5SL} : Set SL3QPhi)

private theorem g2SL_mem_ico : g2SL ∈ icoSubgroup :=
  Subgroup.subset_closure (by simp)

private theorem g3SL_mem_ico : g3SL ∈ icoSubgroup :=
  Subgroup.subset_closure (by simp)

private theorem r5SL_mem_ico : r5SL ∈ icoSubgroup :=
  Subgroup.subset_closure (by simp)

private theorem a4Subgroup_le_ico : a4Subgroup ≤ icoSubgroup := by
  rintro _ ⟨i, c, rfl⟩
  have hv : vSL i ∈ icoSubgroup := by
    rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> try omega
    · exact icoSubgroup.one_mem
    · exact g2SL_mem_ico
    · rw [show (⟨2, hi⟩ : Fin 4) = 2 from rfl, vSL_eq_two]
      exact mul_mem (mul_mem g3SL_mem_ico g2SL_mem_ico) (pow_mem g3SL_mem_ico 2)
    · rw [show (⟨3, hi⟩ : Fin 4) = 3 from rfl, vSL_eq_three]
      exact mul_mem (mul_mem (pow_mem g3SL_mem_ico 2) g2SL_mem_ico) g3SL_mem_ico
  exact mul_mem hv (pow_mem g3SL_mem_ico c.val)

/-- Every element of `icoSubgroup` factors as `R₅^j * a` with `j : Fin 5` and `a ∈ a4Subgroup`. -/
private theorem mem_ico_factor {x : SL3QPhi} (hx : x ∈ icoSubgroup) :
    ∃ (j : Fin 5) (a : SL3QPhi), a ∈ a4Subgroup ∧ x = r5SL ^ j.val * a := by
  let S : Set SL3QPhi :=
    {y | ∃ (j : Fin 5) (a : SL3QPhi), a ∈ a4Subgroup ∧ y = r5SL ^ j.val * a}
  have h1S : (1 : SL3QPhi) ∈ S := ⟨0, 1, a4Subgroup.one_mem, by simp⟩
  have hmul_g2 : ∀ y ∈ S, g2SL * y ∈ S := by
    rintro _ ⟨j, a, ha, rfl⟩
    refine ⟨⟨(5 - j.val) % 5, Nat.mod_lt _ (by decide)⟩, g2SL * a,
      mul_mem g2SL_mem_a4 ha, ?_⟩
    rw [← mul_assoc, g2SL_mul_r5SL_pow j, mul_assoc]
  have hmul_g3 : ∀ y ∈ S, g3SL * y ∈ S := by
    rintro _ ⟨j, a, ha, rfl⟩
    rcases j with ⟨_ | _ | _ | _ | _ | _, hj⟩ <;> try omega
    · refine ⟨0, g3SL * a, mul_mem g3SL_mem_a4 ha, by simp⟩
    · refine ⟨4, (vSL 0 * g3SL ^ 2) * a, mul_mem ⟨0, 2, rfl⟩ ha, ?_⟩
      rw [← mul_assoc, g3SL_mul_r5SL_one, mul_assoc]; rfl
    · refine ⟨1, (vSL 3 * g3SL ^ 0) * a, mul_mem ⟨3, 0, rfl⟩ ha, ?_⟩
      rw [← mul_assoc, g3SL_mul_r5SL_two, mul_assoc]; rfl
    · refine ⟨3, (vSL 2 * g3SL ^ 2) * a, mul_mem ⟨2, 2, rfl⟩ ha, ?_⟩
      rw [← mul_assoc, g3SL_mul_r5SL_three, mul_assoc]; rfl
    · refine ⟨2, (vSL 3 * g3SL ^ 1) * a, mul_mem ⟨3, 1, rfl⟩ ha, ?_⟩
      rw [← mul_assoc, g3SL_mul_r5SL_four, mul_assoc]; rfl
  have hmul_r5 : ∀ y ∈ S, r5SL * y ∈ S := by
    rintro _ ⟨j, a, ha, rfl⟩
    refine ⟨⟨(j.val + 1) % 5, Nat.mod_lt _ (by decide)⟩, a, ha, ?_⟩
    rw [← mul_assoc, ← pow_succ', r5SL_pow_mod]
  have hpow : ∀ (g : SL3QPhi), (∀ y ∈ S, g * y ∈ S) → ∀ n : ℕ, ∀ y ∈ S, g ^ n * y ∈ S := by
    intro g hg n
    induction n with
    | zero => intro y hy; simpa only [pow_zero, one_mul] using hy
    | succ n ih =>
      intro y hy
      rw [pow_succ', mul_assoc]
      exact hg _ (ih y hy)
  have hP : (∀ y ∈ S, x * y ∈ S) ∧ (∀ y ∈ S, x⁻¹ * y ∈ S) := by
    refine Subgroup.closure_induction
      (p := fun z _ => (∀ y ∈ S, z * y ∈ S) ∧ (∀ y ∈ S, z⁻¹ * y ∈ S)) ?_ ?_ ?_ ?_ hx
    · intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · have hinv : g2SL⁻¹ = g2SL := inv_eq_of_mul_eq_one_left (by simpa only [sq] using g2SL_sq)
        exact ⟨hmul_g2, fun y hy => by rw [hinv]; exact hmul_g2 y hy⟩
      · have hinv : g3SL⁻¹ = g3SL ^ 2 := inv_eq_of_mul_eq_one_left (by
          rw [← pow_succ]; exact g3SL_cube)
        exact ⟨hmul_g3, fun y hy => by rw [hinv]; exact hpow g3SL hmul_g3 2 y hy⟩
      · have hinv : r5SL⁻¹ = r5SL ^ 4 := inv_eq_of_mul_eq_one_left (by
          rw [← pow_succ]; exact r5SL_pow_five)
        exact ⟨hmul_r5, fun y hy => by rw [hinv]; exact hpow r5SL hmul_r5 4 y hy⟩
    · exact ⟨fun y hy => by simpa only [one_mul] using hy,
        fun y hy => by simpa only [inv_one, one_mul] using hy⟩
    · rintro a b _ _ ⟨ha, hai⟩ ⟨hb, hbi⟩
      exact ⟨fun y hy => by rw [mul_assoc]; exact ha _ (hb y hy),
        fun y hy => by rw [mul_inv_rev, mul_assoc]; exact hbi _ (hai y hy)⟩
    · rintro a _ ⟨ha, hai⟩
      exact ⟨hai, fun y hy => by rw [inv_inv]; exact ha y hy⟩
  have hxS : x * 1 ∈ S := hP.1 1 h1S
  rw [mul_one] at hxS
  exact hxS

/-- Every element of `icoSubgroup` is orthogonal (`Mᵀ * M = 1`). -/
private theorem icoSubgroup_orthogonal {x : SL3QPhi} (hx : x ∈ icoSubgroup) :
    x.valᵀ * x.val = 1 := by
  refine Subgroup.closure_induction (p := fun z _ => z.valᵀ * z.val = 1) ?_ ?_ ?_ ?_ hx
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact g2Mat_orth
    · exact g3Mat_orth
    · exact r5Mat_orth
  · change (1 : Matrix (Fin 3) (Fin 3) QPhi)ᵀ * 1 = 1
    simp
  · intro a b _ _ ha hb
    change (a.val * b.val)ᵀ * (a.val * b.val) = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc a.valᵀ a.val, ha, Matrix.one_mul,
      hb]
  · intro a _ ha
    have hmul : a.val * (a⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel a)
    have hinv_eq : (a⁻¹).val = a.valᵀ := by
      calc (a⁻¹).val = (a.valᵀ * a.val) * (a⁻¹).val := by rw [ha, Matrix.one_mul]
        _ = a.valᵀ * (a.val * (a⁻¹).val) := Matrix.mul_assoc _ _ _
        _ = a.valᵀ := by rw [hmul, Matrix.mul_one]
    conv_lhs => arg 1; rw [hinv_eq]
    rw [Matrix.transpose_transpose]
    exact hmul

/-! ### Left coset action `icoSubgroup ≃* alternatingGroup (Fin 5)` -/

private def g2Ico : icoSubgroup := ⟨g2SL, g2SL_mem_ico⟩
private def g3Ico : icoSubgroup := ⟨g3SL, g3SL_mem_ico⟩
private def r5Ico : icoSubgroup := ⟨r5SL, r5SL_mem_ico⟩

private def a4InIco : Subgroup icoSubgroup :=
  a4Subgroup.subgroupOf icoSubgroup

/-- Canonical bijection between `Fin 5` and the left cosets `icoSubgroup ⧸ a4InIco`. -/
private noncomputable def cosetEquiv : Fin 5 ≃ icoSubgroup ⧸ a4InIco :=
  Equiv.ofBijective (fun j : Fin 5 => (QuotientGroup.mk (r5Ico ^ j.val) : icoSubgroup ⧸ a4InIco))
    ⟨by
      intro j k hjk
      rw [QuotientGroup.eq] at hjk
      change ((r5Ico ^ j.val)⁻¹ * r5Ico ^ k.val).val ∈ a4Subgroup at hjk
      have hval : ((r5Ico ^ j.val)⁻¹ * r5Ico ^ k.val).val =
          r5SL ^ ((5 - j.val + k.val) % 5) := by
        change (r5SL ^ j.val)⁻¹ * r5SL ^ k.val = _
        have hj_inv : (r5SL ^ j.val)⁻¹ = r5SL ^ (5 - j.val) := by
          apply inv_eq_of_mul_eq_one_left
          rw [← pow_add, Nat.sub_add_cancel j.isLt.le, r5SL_pow_five]
        rw [hj_inv, ← pow_add, r5SL_pow_mod]
      rw [hval] at hjk
      have hzero :=
        (r5SL_pow_mem_a4_iff ⟨(5 - j.val + k.val) % 5, Nat.mod_lt _ (by decide)⟩).mp hjk
      have hmod : (5 - j.val + k.val) % 5 = 0 := congrArg Fin.val hzero
      exact Fin.ext (by have := j.isLt; have := k.isLt; omega),
    by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨j, a, ha, hx⟩ := mem_ico_factor x.property
      refine ⟨j, ?_⟩
      rw [QuotientGroup.eq]
      change ((r5Ico ^ j.val)⁻¹ * x).val ∈ a4Subgroup
      have heq : ((r5Ico ^ j.val)⁻¹ * x).val = a := by
        change (r5SL ^ j.val)⁻¹ * x.val = a
        rw [hx, inv_mul_cancel_left]
      rwa [heq]⟩

/-- Left multiplication action of `icoSubgroup` on the 5 cosets `Fin 5`. -/
private noncomputable def actIcoPerm : icoSubgroup →* Perm (Fin 5) where
  toFun g := Equiv.permCongr cosetEquiv.symm (MulAction.toPerm g)
  map_one' := by
    refine Perm.ext fun j => ?_
    simp [Equiv.permCongr_apply]
  map_mul' a b := by
    refine Perm.ext fun j => ?_
    simp [Equiv.permCongr_apply, mul_smul]

private theorem actIcoPerm_apply_eq (g : icoSubgroup) (j k : Fin 5)
    (h : ∃ a ∈ a4Subgroup, g.val * r5SL ^ j.val = r5SL ^ k.val * a) :
    actIcoPerm g j = k := by
  obtain ⟨a, ha, hga⟩ := h
  change cosetEquiv.symm (g • cosetEquiv j) = k
  apply cosetEquiv.symm_apply_eq.mpr
  change (QuotientGroup.mk (g * r5Ico ^ j.val) : icoSubgroup ⧸ a4InIco) =
    QuotientGroup.mk (r5Ico ^ k.val)
  rw [QuotientGroup.eq]
  change ((g * r5Ico ^ j.val)⁻¹ * r5Ico ^ k.val).val ∈ a4Subgroup
  have heq : ((g * r5Ico ^ j.val)⁻¹ * r5Ico ^ k.val).val = a⁻¹ := by
    change (g.val * r5SL ^ j.val)⁻¹ * r5SL ^ k.val = a⁻¹
    rw [hga, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [heq]
  exact inv_mem ha

private def p2Perm : Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 2 3
private def p3Perm : Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 4 2
private def p5Perm : Perm (Fin 5) := Equiv.addRight (1 : Fin 5)

private theorem actIcoPerm_g2 : actIcoPerm g2Ico = p2Perm := by
  refine Perm.ext fun j => ?_
  have h := actIcoPerm_apply_eq g2Ico j ⟨(5 - j.val) % 5, Nat.mod_lt _ (by decide)⟩
    ⟨g2SL, g2SL_mem_a4, g2SL_mul_r5SL_pow j⟩
  rw [h]
  fin_cases j <;> decide

private theorem actIcoPerm_g3 : actIcoPerm g3Ico = p3Perm := by
  refine Perm.ext fun j => ?_
  rcases j with ⟨_ | _ | _ | _ | _ | _, hj⟩ <;> try omega
  · rw [show (⟨0, hj⟩ : Fin 5) = 0 from rfl,
      actIcoPerm_apply_eq g3Ico 0 0 ⟨g3SL, g3SL_mem_a4, by simp [g3Ico]⟩]
    decide
  · rw [show (⟨1, hj⟩ : Fin 5) = 1 from rfl,
      actIcoPerm_apply_eq g3Ico 1 4 ⟨vSL 0 * g3SL ^ 2, ⟨0, 2, rfl⟩, g3SL_mul_r5SL_one⟩]
    decide
  · rw [show (⟨2, hj⟩ : Fin 5) = 2 from rfl,
      actIcoPerm_apply_eq g3Ico 2 1 ⟨vSL 3 * g3SL ^ 0, ⟨3, 0, rfl⟩, g3SL_mul_r5SL_two⟩]
    decide
  · rw [show (⟨3, hj⟩ : Fin 5) = 3 from rfl,
      actIcoPerm_apply_eq g3Ico 3 3 ⟨vSL 2 * g3SL ^ 2, ⟨2, 2, rfl⟩, g3SL_mul_r5SL_three⟩]
    decide
  · rw [show (⟨4, hj⟩ : Fin 5) = 4 from rfl,
      actIcoPerm_apply_eq g3Ico 4 2 ⟨vSL 3 * g3SL ^ 1, ⟨3, 1, rfl⟩, g3SL_mul_r5SL_four⟩]
    decide

private theorem actIcoPerm_r5 : actIcoPerm r5Ico = p5Perm := by
  refine Perm.ext fun j => ?_
  have h := actIcoPerm_apply_eq r5Ico j ⟨(j.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
    ⟨1, a4Subgroup.one_mem, by
      change r5SL * r5SL ^ j.val = r5SL ^ ((j.val + 1) % 5) * 1
      rw [mul_one, ← pow_succ', r5SL_pow_mod]⟩
  rw [h]
  fin_cases j <;> decide

private theorem p2Perm_mem_alt : p2Perm ∈ alternatingGroup (Fin 5) :=
  Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 4, by decide, rfl⟩ ⟨2, 3, by decide, rfl⟩

private theorem p3Perm_mem_alt : p3Perm ∈ alternatingGroup (Fin 5) :=
  Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 4, by decide, rfl⟩ ⟨4, 2, by decide, rfl⟩

private theorem p5Perm_mem_alt : p5Perm ∈ alternatingGroup (Fin 5) := by
  have heq : p5Perm =
      (Equiv.swap (0 : Fin 5) 4 * Equiv.swap 0 3) * (Equiv.swap 0 2 * Equiv.swap 0 1) := by
    refine Perm.ext fun i => ?_
    fin_cases i <;> decide
  rw [heq]
  exact mul_mem
    (Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 4, by decide, rfl⟩ ⟨0, 3, by decide, rfl⟩)
    (Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 2, by decide, rfl⟩ ⟨0, 1, by decide, rfl⟩)

private theorem actIcoPerm_mem_alt (g : icoSubgroup) : actIcoPerm g ∈ alternatingGroup (Fin 5) := by
  refine Subgroup.closure_induction
    (p := fun x hx => actIcoPerm ⟨x, hx⟩ ∈ alternatingGroup (Fin 5)) ?_ ?_ ?_ ?_ g.property
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact actIcoPerm_g2 ▸ p2Perm_mem_alt
    · exact actIcoPerm_g3 ▸ p3Perm_mem_alt
    · exact actIcoPerm_r5 ▸ p5Perm_mem_alt
  · exact (map_one actIcoPerm).symm ▸ one_mem _
  · intro a b ha hb hpa hpb
    have hmul : (⟨a * b, mul_mem ha hb⟩ : icoSubgroup) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [hmul, map_mul]
    exact mul_mem hpa hpb
  · intro a ha hpa
    have hinv : (⟨a⁻¹, inv_mem ha⟩ : icoSubgroup) = (⟨a, ha⟩ : icoSubgroup)⁻¹ := rfl
    rw [hinv, map_inv]
    exact inv_mem hpa

private noncomputable def actIcoAlt : icoSubgroup →* alternatingGroup (Fin 5) :=
  actIcoPerm.codRestrict (alternatingGroup (Fin 5)) actIcoPerm_mem_alt

/-- Surjective parameterization `Fin 5 × Fin 4 × Fin 3 → icoSubgroup`. -/
private def icoParam : Fin 5 × Fin 4 × Fin 3 → icoSubgroup
  | (j, i, c) =>
    ⟨r5SL ^ j.val * (vSL i * g3SL ^ c.val),
      mul_mem (pow_mem r5SL_mem_ico _) (a4Subgroup_le_ico ⟨i, c, rfl⟩)⟩

private theorem icoParam_surjective : Function.Surjective icoParam := by
  intro x
  obtain ⟨j, a, ⟨i, c, rfl⟩, hx⟩ := mem_ico_factor x.property
  exact ⟨(j, i, c), Subtype.ext hx.symm⟩

private def pvPerm : Fin 4 → Perm (Fin 5)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => p2Perm
  | ⟨2, _⟩ => p3Perm * p2Perm * p3Perm ^ 2
  | ⟨3, _⟩ => p3Perm ^ 2 * p2Perm * p3Perm

private theorem actIcoPerm_icoParam (j : Fin 5) (i : Fin 4) (c : Fin 3) :
    actIcoPerm (icoParam (j, i, c)) = p5Perm ^ j.val * (pvPerm i * p3Perm ^ c.val) := by
  have hv : actIcoPerm ⟨vSL i, a4Subgroup_le_ico ⟨i, 0, by simp⟩⟩ = pvPerm i := by
    rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> try omega
    · exact map_one actIcoPerm
    · exact actIcoPerm_g2
    · have h2 : (⟨vSL 2, a4Subgroup_le_ico ⟨2, 0, by simp⟩⟩ : icoSubgroup) =
          g3Ico * g2Ico * g3Ico ^ 2 := Subtype.ext vSL_eq_two
      rw [show (⟨2, hi⟩ : Fin 4) = 2 from rfl, h2, map_mul, map_mul, map_pow,
        actIcoPerm_g3, actIcoPerm_g2]
      rfl
    · have h3 : (⟨vSL 3, a4Subgroup_le_ico ⟨3, 0, by simp⟩⟩ : icoSubgroup) =
          g3Ico ^ 2 * g2Ico * g3Ico := Subtype.ext vSL_eq_three
      rw [show (⟨3, hi⟩ : Fin 4) = 3 from rfl, h3, map_mul, map_mul, map_pow,
        actIcoPerm_g3, actIcoPerm_g2]
      rfl
  have hfac : icoParam (j, i, c) =
      r5Ico ^ j.val * (⟨vSL i, a4Subgroup_le_ico ⟨i, 0, by simp⟩⟩ * g3Ico ^ c.val) :=
    Subtype.ext rfl
  rw [hfac, map_mul, map_mul, map_pow, map_pow, actIcoPerm_r5, actIcoPerm_g3, hv]

private theorem actIcoPerm_icoParam_injective :
    Function.Injective (fun p => actIcoPerm (icoParam p)) := by
  rintro ⟨j₁, i₁, c₁⟩ ⟨j₂, i₂, c₂⟩ h
  dsimp only at h
  rw [actIcoPerm_icoParam, actIcoPerm_icoParam] at h
  have h0 : ∀ (j : Fin 5) (i : Fin 4) (c : Fin 3),
      (p5Perm ^ j.val * (pvPerm i * p3Perm ^ c.val)) 0 = j := by
    intro j i c
    have hfix : (pvPerm i * p3Perm ^ c.val) 0 = 0 := by
      fin_cases i <;> fin_cases c <;> decide
    rw [Perm.mul_apply, hfix]
    fin_cases j <;> decide
  have hj : j₁ = j₂ := by
    have := congrFun (congrArg DFunLike.coe h) 0
    rwa [h0, h0] at this
  subst hj
  have ha : pvPerm i₁ * p3Perm ^ c₁.val = pvPerm i₂ * p3Perm ^ c₂.val :=
    mul_left_cancel h
  have ha_inj : ∀ a₁ a₂ : Fin 4, ∀ b₁ b₂ : Fin 3,
      (∀ x : Fin 5, (pvPerm a₁ * p3Perm ^ b₁.val) x = (pvPerm a₂ * p3Perm ^ b₂.val) x) →
      a₁ = a₂ ∧ b₁ = b₂ := by
    decide
  obtain ⟨hi, hc⟩ := ha_inj i₁ i₂ c₁ c₂ (fun x => congrFun (congrArg DFunLike.coe ha) x)
  subst hi; subst hc; rfl

private theorem actIcoAlt_bijective : Function.Bijective actIcoAlt := by
  have : Finite icoSubgroup := Finite.of_surjective icoParam icoParam_surjective
  let _ : Fintype icoSubgroup := Fintype.ofFinite icoSubgroup
  have hcomp_inj : Function.Injective (actIcoAlt ∘ icoParam) :=
    fun p₁ p₂ h => actIcoPerm_icoParam_injective (congrArg Subtype.val h)
  have hcardA5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
    rw [card_alternatingGroup, Fintype.card_fin]; rfl
  have hcardP : Fintype.card (Fin 5 × Fin 4 × Fin 3) = 60 := by decide
  have hcomp_bij : Function.Bijective (actIcoAlt ∘ icoParam) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hcomp_inj, by rw [hcardP, hcardA5]⟩
  have hsurj : Function.Surjective actIcoAlt := hcomp_bij.2.of_comp
  have hle : Fintype.card icoSubgroup ≤ 60 :=
    (Fintype.card_le_of_surjective icoParam icoParam_surjective).trans_eq hcardP
  have hge : 60 ≤ Fintype.card icoSubgroup :=
    hcardA5 ▸ Fintype.card_le_of_surjective actIcoAlt hsurj
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, by omega⟩

/-- The group isomorphism `icoSubgroup ≃* alternatingGroup (Fin 5)`. -/
private noncomputable def icoEquivAlternatingGroup :
    icoSubgroup ≃* alternatingGroup (Fin 5) :=
  MulEquiv.ofBijective actIcoAlt actIcoAlt_bijective

/-! ### Public 3D icosahedral representations of `A₅` and `SL₂(𝔽₄)` -/

/-- **Algebraic 3D icosahedral representation `A₅ ↪ SO(3, ℚ(φ))`** over
`QPhi = QuadraticAlgebra ℚ 1 1` (with `ω² = 1 + ω`). -/
noncomputable def icosahedralRepQPhi :
    alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) QPhi :=
  icoSubgroup.subtype.comp icoEquivAlternatingGroup.symm.toMonoidHom

/-- `icosahedralRepQPhi` is injective. -/
theorem icosahedralRepQPhi_injective : Function.Injective icosahedralRepQPhi :=
  Subtype.val_injective.comp icoEquivAlternatingGroup.symm.injective

/-- Every matrix in the image of `icosahedralRepQPhi` is orthogonal (`Mᵀ * M = 1`). -/
theorem icosahedralRepQPhi_orthogonal (g : alternatingGroup (Fin 5)) :
    (icosahedralRepQPhi g).valᵀ * (icosahedralRepQPhi g).val = 1 :=
  icoSubgroup_orthogonal (icoEquivAlternatingGroup.symm g).property

/-- Canonical order-2 generator `(1 4)(2 3)` of `alternatingGroup (Fin 5)`. -/
def p2Alt : alternatingGroup (Fin 5) := ⟨p2Perm, p2Perm_mem_alt⟩

/-- Canonical order-3 generator `(1 4 2)` of `alternatingGroup (Fin 5)`. -/
def p3Alt : alternatingGroup (Fin 5) := ⟨p3Perm, p3Perm_mem_alt⟩

/-- Canonical order-5 generator `(0 1 2 3 4)` (`Equiv.addRight 1`) of `alternatingGroup (Fin 5)`. -/
def p5Alt : alternatingGroup (Fin 5) := ⟨p5Perm, p5Perm_mem_alt⟩

/-- Explicit underlying permutation of `p2Alt`. -/
theorem p2Alt_val : p2Alt.val = Equiv.swap 1 4 * Equiv.swap 2 3 := by rfl

/-- Explicit underlying permutation of `p3Alt`. -/
theorem p3Alt_val : p3Alt.val = Equiv.swap 1 4 * Equiv.swap 4 2 := by rfl

/-- Explicit underlying permutation of `p5Alt`. -/
theorem p5Alt_val : p5Alt.val = Equiv.addRight (1 : Fin 5) := by rfl

/-- Exact matrix of `icosahedralRepQPhi` on `p2Alt`. -/
theorem icosahedralRepQPhi_p2Alt :
    (icosahedralRepQPhi p2Alt).val = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
  have h : icoEquivAlternatingGroup g2Ico = p2Alt := Subtype.ext actIcoPerm_g2
  have hs : icoEquivAlternatingGroup.symm p2Alt = g2Ico :=
    icoEquivAlternatingGroup.symm_apply_eq.mpr h.symm
  change ((icoEquivAlternatingGroup.symm p2Alt).val).val = g2Mat
  rw [hs]; rfl

/-- Exact matrix of `icosahedralRepQPhi` on `p3Alt`. -/
theorem icosahedralRepQPhi_p3Alt :
    (icosahedralRepQPhi p3Alt).val = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
  have h : icoEquivAlternatingGroup g3Ico = p3Alt := Subtype.ext actIcoPerm_g3
  have hs : icoEquivAlternatingGroup.symm p3Alt = g3Ico :=
    icoEquivAlternatingGroup.symm_apply_eq.mpr h.symm
  change ((icoEquivAlternatingGroup.symm p3Alt).val).val = g3Mat
  rw [hs]; rfl

/-- Exact matrix of `icosahedralRepQPhi` on `p5Alt`. -/
theorem icosahedralRepQPhi_p5Alt :
    (icosahedralRepQPhi p5Alt).val =
      !![⟨-1 / 2, 1 / 2⟩, ⟨0, -1 / 2⟩, ⟨1 / 2, 0⟩;
         ⟨0, 1 / 2⟩, ⟨1 / 2, 0⟩, ⟨-1 / 2, 1 / 2⟩;
         ⟨-1 / 2, 0⟩, ⟨-1 / 2, 1 / 2⟩, ⟨0, 1 / 2⟩] := by
  have h : icoEquivAlternatingGroup r5Ico = p5Alt := Subtype.ext actIcoPerm_r5
  have hs : icoEquivAlternatingGroup.symm p5Alt = r5Ico :=
    icoEquivAlternatingGroup.symm_apply_eq.mpr h.symm
  change ((icoEquivAlternatingGroup.symm p5Alt).val).val = r5Mat
  rw [hs]; rfl

/-- The three generators `p2Alt`, `p3Alt`, `p5Alt` generate all of `alternatingGroup (Fin 5)`. -/
theorem closure_p2Alt_p3Alt_p5Alt :
    Subgroup.closure ({p2Alt, p3Alt, p5Alt} : Set (alternatingGroup (Fin 5))) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hmem : (icoEquivAlternatingGroup.symm g).val ∈
      Subgroup.closure ({g2SL, g3SL, r5SL} : Set SL3QPhi) :=
    (icoEquivAlternatingGroup.symm g).property
  have hgen : ∀ (x : SL3QPhi) (hx : x ∈ icoSubgroup),
      icoEquivAlternatingGroup ⟨x, hx⟩ ∈
        Subgroup.closure ({p2Alt, p3Alt, p5Alt} : Set (alternatingGroup (Fin 5))) := by
    intro x hx
    refine Subgroup.closure_induction (k := {g2SL, g3SL, r5SL})
      (p := fun y hy => icoEquivAlternatingGroup ⟨y, hy⟩ ∈
        Subgroup.closure ({p2Alt, p3Alt, p5Alt} : Set (alternatingGroup (Fin 5))))
      ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with rfl | rfl | rfl
      · have h : icoEquivAlternatingGroup ⟨g2SL, g2SL_mem_ico⟩ = p2Alt :=
          Subtype.ext actIcoPerm_g2
        rw [h]; exact Subgroup.subset_closure (Or.inl rfl)
      · have h : icoEquivAlternatingGroup ⟨g3SL, g3SL_mem_ico⟩ = p3Alt :=
          Subtype.ext actIcoPerm_g3
        rw [h]; exact Subgroup.subset_closure (Or.inr (Or.inl rfl))
      · have h : icoEquivAlternatingGroup ⟨r5SL, r5SL_mem_ico⟩ = p5Alt :=
          Subtype.ext actIcoPerm_r5
        rw [h]; exact Subgroup.subset_closure (Or.inr (Or.inr rfl))
    · simpa only [show (⟨1, icoSubgroup.one_mem⟩ : icoSubgroup) = 1 from rfl, map_one] using
        Subgroup.one_mem _
    · intro a b ha hb iha ihb
      simpa only [show (⟨a * b, icoSubgroup.mul_mem ha hb⟩ : icoSubgroup) =
        ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul] using Subgroup.mul_mem _ iha ihb
    · intro a ha iha
      simpa only [show (⟨a⁻¹, icoSubgroup.inv_mem ha⟩ : icoSubgroup) = ⟨a, ha⟩⁻¹ from rfl,
        map_inv] using Subgroup.inv_mem _ iha
  have hres := hgen (icoEquivAlternatingGroup.symm g).val hmem
  have heq : (⟨(icoEquivAlternatingGroup.symm g).val, hmem⟩ : icoSubgroup) =
      icoEquivAlternatingGroup.symm g := Subtype.ext rfl
  rwa [heq, MulEquiv.apply_symm_apply] at hres

/-- **Faithful 3D icosahedral representation `A₅ ↪ SO(3, ℝ)`** constructed algebraically over
`ℚ(φ)` and embedded into `Matrix.SpecialLinearGroup (Fin 3) ℝ`. -/
noncomputable def icosahedralRep :
    alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  (Matrix.SpecialLinearGroup.map liftQPhiToReal).comp icosahedralRepQPhi

/-- `icosahedralRep` is the entrywise `liftQPhiToReal` image of `icosahedralRepQPhi`. -/
theorem icosahedralRep_val_eq_map (g : alternatingGroup (Fin 5)) :
    (icosahedralRep g).val = (icosahedralRepQPhi g).val.map liftQPhiToReal := by rfl

/-- `icosahedralRep` is injective. -/
theorem icosahedralRep_injective : Function.Injective icosahedralRep := by
  have hmap : Function.Injective
      (Matrix.SpecialLinearGroup.map (n := Fin 3) liftQPhiToReal) := by
    intro A B h
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    exact liftQPhiToReal_injective (congrFun (congrFun (congrArg Subtype.val h) i) j)
  exact hmap.comp (Subtype.val_injective.comp icoEquivAlternatingGroup.symm.injective)

/-- Every matrix in the image of `icosahedralRep` is orthogonal (`Mᵀ * M = 1`). -/
theorem icosahedralRep_orthogonal (g : alternatingGroup (Fin 5)) :
    (icosahedralRep g).valᵀ * (icosahedralRep g).val = 1 := by
  rcases h : icoEquivAlternatingGroup.symm g with ⟨x, hx⟩
  have horth : x.valᵀ * x.val = 1 := icoSubgroup_orthogonal hx
  have hcoe : (icosahedralRep g).val = x.val.map liftQPhiToReal := by
    change liftQPhiToReal.mapMatrix ((icoEquivAlternatingGroup.symm g : icoSubgroup).val).val = _
    rw [h]
    rfl
  rw [hcoe, ← Matrix.transpose_map, ← Matrix.map_mul, horth,
    Matrix.map_one _ liftQPhiToReal.map_zero liftQPhiToReal.map_one]

/-- Every nontrivial element of `A₅` maps under `icosahedralRep` to a non-scalar matrix
(since `det (c • 1) = c ^ 3 = 1` forces `c = 1` in `ℝ`). -/
theorem icosahedralRep_not_scalar {g : alternatingGroup (Fin 5)} (hg : g ≠ 1) (c : ℝ) :
    (icosahedralRep g).val ≠ c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro h
  have hdet : (icosahedralRep g).val.det = 1 := (icosahedralRep g).property
  rw [h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
  have hc : c = 1 := by
    have hfac : (c - 1) * ((c + 1 / 2) ^ 2 + 3 / 4) = 0 := by
      have : (c - 1) * ((c + 1 / 2) ^ 2 + 3 / 4) = c ^ 3 - 1 := by ring
      linarith
    have hpos : (c + 1 / 2) ^ 2 + 3 / 4 ≠ 0 := by nlinarith
    have hsub : c - 1 = 0 := (mul_eq_zero.mp hfac).resolve_right hpos
    linarith
  rw [hc, one_smul] at h
  apply hg
  apply icosahedralRep_injective
  rw [map_one]
  exact Subtype.ext h

/-- Every involution in `Perm (Fin 5)` has a fixed point (since `5` is odd). -/
private theorem exists_fixed_of_involution_fin5 {τ : Perm (Fin 5)} (hτ : τ * τ = 1) :
    ∃ e : Fin 5, τ e = e := by
  by_contra hno
  push Not at hno
  have hinv : ∀ x : Fin 5, τ (τ x) = x := fun x =>
    congrFun (congrArg DFunLike.coe hτ) x
  let sLt := (Finset.univ : Finset (Fin 5)).filter (fun x => x < τ x)
  let sGt := (Finset.univ : Finset (Fin 5)).filter (fun x => ¬ x < τ x)
  have hcard_eq : sLt.card = sGt.card := by
    refine Finset.card_bij (fun x _ => τ x) ?_ ?_ ?_
    · intro x hx
      simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hinv x]
      exact not_lt.mpr hx.le
    · intro x _ y _ hxy
      exact τ.injective hxy
    · intro y hy
      simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy ⊢
      refine ⟨τ y, ?_, hinv y⟩
      rw [hinv y]
      exact lt_of_le_of_ne hy (hno y)
  have hsum : sLt.card + sGt.card = 5 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
      (fun x => x < τ x)
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  omega

/-- Every involution in `A₅` has trace `-1` under `icosahedralRep` (since all involutions in `A₅`
are conjugate to the diagonal rotation `g₂ = diag(1, -1, -1)`). -/
theorem trace_icosahedralRep_of_involution {g : alternatingGroup (Fin 5)}
    (hg : g ≠ 1) (hsq : g * g = 1) :
    (icosahedralRep g).val.trace = -1 := by
  have hconj : ∃ h : alternatingGroup (Fin 5), g = h * actIcoAlt g2Ico * h⁻¹ := by
    obtain ⟨e, he⟩ := exists_fixed_of_involution_fin5 (congrArg Subtype.val hsq)
    let r5e : alternatingGroup (Fin 5) := actIcoAlt (r5Ico ^ e.val)
    let g' : alternatingGroup (Fin 5) := r5e⁻¹ * g * r5e
    have hg'_ne : g' ≠ 1 := by
      intro h1
      apply hg
      calc g = r5e * g' * r5e⁻¹ := by simp only [g']; group
        _ = 1 := by rw [h1]; group
    have hg'_sq : g' * g' = 1 := by
      calc g' * g' = r5e⁻¹ * (g * g) * r5e := by simp only [g']; group
        _ = 1 := by rw [hsq]; group
    have hg'_fix : (g' : Perm (Fin 5)) 0 = 0 := by
      have hr5e : (r5e : Perm (Fin 5)) 0 = e := by
        change actIcoPerm (r5Ico ^ e.val) 0 = e
        rw [map_pow, actIcoPerm_r5]
        fin_cases e <;> decide
      change ((r5e : Perm (Fin 5))⁻¹ * (g : Perm (Fin 5)) * (r5e : Perm (Fin 5))) 0 = 0
      rw [Perm.mul_apply, Perm.mul_apply, hr5e, he, ← hr5e, ← Perm.mul_apply, inv_mul_cancel]
      rfl
    obtain ⟨p, hp⟩ := icoParam_surjective (icoEquivAlternatingGroup.symm g')
    have hgp : actIcoAlt (icoParam p) = g' := by
      rw [hp]
      exact icoEquivAlternatingGroup.apply_symm_apply g'
    obtain ⟨j, i, c⟩ := p
    have hperm : (g' : Perm (Fin 5)) = p5Perm ^ j.val * (pvPerm i * p3Perm ^ c.val) := by
      rw [← hgp]
      exact actIcoPerm_icoParam j i c
    have hj : j = 0 := by
      have h0 : (p5Perm ^ j.val * (pvPerm i * p3Perm ^ c.val)) 0 = j := by
        have hfix : (pvPerm i * p3Perm ^ c.val) 0 = 0 := by
          fin_cases i <;> fin_cases c <;> decide
        rw [Perm.mul_apply, hfix]
        fin_cases j <;> decide
      rw [← h0, ← hperm, hg'_fix]
    subst hj
    have hg'_eq : g' = actIcoAlt (icoParam (0, i, c)) := hgp.symm
    have hperm_sq : (pvPerm i * p3Perm ^ c.val) * (pvPerm i * p3Perm ^ c.val) = 1 := by
      have h := congrArg Subtype.val hg'_sq
      rw [Subgroup.coe_mul, Subgroup.coe_one, hperm, Fin.val_zero, pow_zero, one_mul] at h
      exact h
    have hperm_ne : pvPerm i * p3Perm ^ c.val ≠ 1 := by
      intro h1
      apply hg'_ne
      apply Subtype.ext
      rw [Subgroup.coe_one, hperm, Fin.val_zero, pow_zero, one_mul]
      exact h1
    have hc0 : c = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3) := by
      have hcheck : ∀ a : Fin 4, ∀ b : Fin 3,
          (∀ x : Fin 5, ((pvPerm a * p3Perm ^ b.val) * (pvPerm a * p3Perm ^ b.val)) x = x) →
          (∃ x : Fin 5, (pvPerm a * p3Perm ^ b.val) x ≠ x) →
          b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3) := by
        decide
      have hex : ∃ x : Fin 5, (pvPerm i * p3Perm ^ c.val) x ≠ x := by
        by_contra hall
        push Not at hall
        exact hperm_ne (Perm.ext hall)
      exact hcheck i c (fun x => congrFun (congrArg DFunLike.coe hperm_sq) x) hex
    obtain ⟨rfl, hi⟩ := hc0
    have hconj' : ∃ h' : alternatingGroup (Fin 5), g' = h' * actIcoAlt g2Ico * h'⁻¹ := by
      rcases hi with rfl | rfl | rfl
      · refine ⟨1, ?_⟩
        rw [one_mul, inv_one, mul_one, hg'_eq]
        exact congrArg actIcoAlt (Subtype.ext (by simp [icoParam, vSL_eq_one, g2Ico]))
      · refine ⟨actIcoAlt g3Ico, ?_⟩
        rw [hg'_eq, ← map_inv, ← map_mul, ← map_mul]
        refine congrArg actIcoAlt (Subtype.ext ?_)
        change 1 * (vSL 2 * 1) = g3SL * g2SL * g3SL⁻¹
        have hg3_inv : g3SL⁻¹ = g3SL ^ 2 := inv_eq_of_mul_eq_one_left (by
          rw [← pow_succ]; exact g3SL_cube)
        rw [one_mul, mul_one, hg3_inv, vSL_eq_two]
      · refine ⟨actIcoAlt (g3Ico ^ 2), ?_⟩
        rw [hg'_eq, ← map_inv, ← map_mul, ← map_mul]
        refine congrArg actIcoAlt (Subtype.ext ?_)
        change 1 * (vSL 3 * 1) = g3SL ^ 2 * g2SL * (g3SL ^ 2)⁻¹
        have hg3_inv : (g3SL ^ 2)⁻¹ = g3SL := inv_eq_of_mul_eq_one_left (by
          rw [← pow_succ']; exact g3SL_cube)
        rw [one_mul, mul_one, hg3_inv, vSL_eq_three]
    obtain ⟨h', hh'⟩ := hconj'
    refine ⟨r5e * h', ?_⟩
    calc g = r5e * g' * r5e⁻¹ := by simp only [g']; group
      _ = r5e * (h' * actIcoAlt g2Ico * h'⁻¹) * r5e⁻¹ := by rw [hh']
      _ = (r5e * h') * actIcoAlt g2Ico * (r5e * h')⁻¹ := by group
  obtain ⟨h, rfl⟩ := hconj
  rw [map_mul, map_mul, map_inv]
  have htr_conj :
      ((icosahedralRep h * icosahedralRep (actIcoAlt g2Ico) * (icosahedralRep h)⁻¹).val).trace =
      (icosahedralRep (actIcoAlt g2Ico)).val.trace := by
    change ((icosahedralRep h).val * (icosahedralRep (actIcoAlt g2Ico)).val *
      ((icosahedralRep h)⁻¹).val).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hinv : ((icosahedralRep h)⁻¹).val * (icosahedralRep h).val = 1 :=
      congrArg Subtype.val (inv_mul_cancel (icosahedralRep h))
    rw [hinv, Matrix.one_mul]
  rw [htr_conj]
  have hg2 : (icosahedralRep (actIcoAlt g2Ico)).val = liftQPhiToReal.mapMatrix g2Mat := by
    change liftQPhiToReal.mapMatrix
      (Subtype.val (icoEquivAlternatingGroup.symm (icoEquivAlternatingGroup g2Ico))).val = _
    rw [icoEquivAlternatingGroup.symm_apply_apply]
    rfl
  rw [hg2, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, RingHom.mapMatrix_apply, Matrix.map_apply, g2Mat, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, map_one, map_neg]
  norm_num

namespace GF4

/-- **Faithful 3D icosahedral representation `SL₂(𝔽₄) ↪ SO(3, ℝ)`**, obtained by composing
`Cslib.icosahedralRep` with `Cslib.GF4.sl2GF4EquivAlternatingGroup`. Its Lean codomain is
`Matrix.SpecialLinearGroup (Fin 3) ℝ`, with orthogonality proved in
`Cslib.GF4.icosahedralRepSL2_orthogonal`. -/
@[expose] noncomputable def icosahedralRepSL2 :
    GF4.SL2 →* Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  icosahedralRep.comp sl2GF4EquivAlternatingGroup.toMonoidHom

/-- `icosahedralRepSL2` is injective. -/
theorem icosahedralRepSL2_injective : Function.Injective icosahedralRepSL2 :=
  icosahedralRep_injective.comp sl2GF4EquivAlternatingGroup.injective

/-- Every matrix in the image of `icosahedralRepSL2` is orthogonal (`Mᵀ * M = 1`). -/
theorem icosahedralRepSL2_orthogonal (g : GF4.SL2) :
    (icosahedralRepSL2 g).valᵀ * (icosahedralRepSL2 g).val = 1 :=
  icosahedralRep_orthogonal _

/-- Every nontrivial element of `SL₂(𝔽₄)` maps under `icosahedralRepSL2` to a non-scalar matrix. -/
theorem icosahedralRepSL2_not_scalar {g : GF4.SL2} (hg : g ≠ 1) (c : ℝ) :
    (icosahedralRepSL2 g).val ≠ c • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  icosahedralRep_not_scalar (fun h => hg (sl2GF4EquivAlternatingGroup.injective (by
    simpa only [MulEquiv.coe_toMonoidHom, map_one] using h))) c

/-- The canonical involution `involutionT0 ∈ SL₂(𝔽₄)` has trace `-1` under `icosahedralRepSL2`. -/
theorem trace_icosahedralRepSL2_involutionT0 :
    (icosahedralRepSL2 involutionT0).val.trace = -1 := by
  refine trace_icosahedralRep_of_involution ?_ ?_
  · intro h
    exact involutionT0_ne_one (sl2GF4EquivAlternatingGroup.injective (by
      simpa only [MulEquiv.coe_toMonoidHom, map_one] using h))
  · rw [← map_mul, involutionT0_mul_self, map_one]

end GF4

end Cslib
