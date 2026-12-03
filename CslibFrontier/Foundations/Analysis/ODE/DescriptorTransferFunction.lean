/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, with `Mathlib/Analysis/ODE/Descriptor.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Descriptor
public import CslibFrontier.Foundations.Analysis.ODE.TransferFunction

/-!
# Transfer functions of descriptor systems

For a descriptor system `E ż = F z + G u + b` (`DescriptorSystem`), the **pencil** at a complex
number `s` is the matrix `s E - F` over `ℂ` (`DescriptorSystem.pencil`). Where the pencil is
invertible, the transfer function of the system from `u` to an output `H z` is
`H (s E - F)⁻¹ G`, the same algebraic formula as `C (s I - A)⁻¹ B + D` for a state-space system,
with no decoupling chosen.

The proper realization `ẋ = A x + B u`, `y = (H Q₁) x - (H Q₂ P₂ G) u` of an index-one decoupling
(`DescriptorSystem.IndexOneDecoupling.realization`) has this transfer function wherever the
pencil is invertible (`DescriptorSystem.IndexOneDecoupling.transferFunction_realization`): the
decoupling only changes coordinates, so all decouplings of a system have the same transfer
function there. Invertibility of the pencil at `s` implies that `s` is not an eigenvalue of the
reduced state matrix `A` (`DescriptorSystem.IndexOneDecoupling.isUnit_smul_one_sub_A`).

## Main definitions

* `DescriptorSystem.pencil`: the matrix `s E - F` over `ℂ`.

## Main results

* `DescriptorSystem.IndexOneDecoupling.isUnit_smul_one_sub_A`: an invertible pencil at `s` makes
  `s I - A` invertible.
* `DescriptorSystem.IndexOneDecoupling.transferFunction_realization`: the transfer function of
  the realization is `H (s E - F)⁻¹ G` wherever the pencil is invertible.
-/

public section

open Matrix

namespace DescriptorSystem

variable {ι m : Type*} [Fintype ι] (S : DescriptorSystem ι m)

/-- The **pencil** `s E - F` of the descriptor system, a complex matrix, with the real matrices
`E` and `F` read over `ℂ`. -/
@[expose] noncomputable def pencil (s : ℂ) : Matrix ι ι ℂ :=
  s • S.E.map (algebraMap ℝ ℂ) - S.F.map (algebraMap ℝ ℂ)

namespace IndexOneDecoupling

variable {S} [DecidableEq ι] {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq κ]
  [DecidableEq ρ] (D : S.IndexOneDecoupling κ ρ)

/-- A real matrix read over `ℂ`. -/
private noncomputable abbrev cx {a b : Type*} (X : Matrix a b ℝ) : Matrix a b ℂ :=
  X.map (algebraMap ℝ ℂ)

private theorem cx_mul {a b c : Type*} [Fintype b] (X : Matrix a b ℝ) (Y : Matrix b c ℝ) :
    cx (X * Y) = cx X * cx Y :=
  Matrix.map_mul

private theorem cx_mul₃ {a b c d : Type*} [Fintype b] [Fintype c] (X : Matrix a b ℝ)
    (Y : Matrix b c ℝ) (Z : Matrix c d ℝ) : cx X * cx Y * cx Z = cx (X * Y * Z) := by
  rw [cx_mul, cx_mul]

private theorem cx_one {a : Type*} [DecidableEq a] : cx (1 : Matrix a a ℝ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

private theorem cx_zero {a b : Type*} : cx (0 : Matrix a b ℝ) = 0 :=
  Matrix.map_zero _ (map_zero _)

/-- The pencil in the coordinates of the decoupling: `P₁ (s E - F) Q₁ = s I - A`. -/
private theorem P₁_pencil_Q₁ (s : ℂ) :
    cx D.P₁ * S.pencil s * cx D.Q₁ = s • 1 - cx D.A := by
  rw [pencil, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, cx_mul₃,
    cx_mul₃, D.E₁₁, cx_one, A]

private theorem P₁_pencil_Q₂ (s : ℂ) : cx D.P₁ * S.pencil s * cx D.Q₂ = 0 := by
  rw [pencil, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, cx_mul₃,
    cx_mul₃, D.E₁₂, D.F₁₂, cx_zero, smul_zero, sub_zero]

private theorem P₂_pencil_Q₁ (s : ℂ) : cx D.P₂ * S.pencil s * cx D.Q₁ = 0 := by
  rw [pencil, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, cx_mul₃,
    cx_mul₃, D.E₂₁, D.F₂₁, cx_zero, smul_zero, sub_zero]

private theorem P₂_pencil_Q₂ (s : ℂ) : cx D.P₂ * S.pencil s * cx D.Q₂ = -1 := by
  rw [pencil, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, cx_mul₃,
    cx_mul₃, D.E₂₂, D.F₂₂, cx_zero, cx_one, smul_zero, zero_sub]

private theorem P_inv_cx : cx D.P₁' * cx D.P₁ + cx D.P₂' * cx D.P₂ = 1 := by
  rw [← cx_mul, ← cx_mul, ← Matrix.map_add _ (map_add _), D.P_inv]
  exact cx_one

private theorem Q_inv_cx : cx D.Q₁ * cx D.Q₁' + cx D.Q₂ * cx D.Q₂' = 1 := by
  rw [← cx_mul, ← cx_mul, ← Matrix.map_add _ (map_add _), D.Q_inv]
  exact cx_one

private theorem Q₁'_Q₁_cx : cx D.Q₁' * cx D.Q₁ = 1 := by
  rw [← cx_mul, D.Q₁'_Q₁, cx_one]

/-- **An invertible pencil gives an invertible `s I - A`.** If `s E - F` is invertible over `ℂ`,
then `s` is not an eigenvalue of the reduced state matrix `A` of an index-one decoupling: the
matrix `Q₁' (s E - F)⁻¹ P₁'` is an inverse of `s I - A`. -/
theorem isUnit_smul_one_sub_A {s : ℂ} (h : IsUnit (S.pencil s)) :
    IsUnit (s • (1 : Matrix κ κ ℂ) - D.A.map (algebraMap ℝ ℂ)) := by
  have hM : (S.pencil s)⁻¹ * S.pencil s = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h)
  have hP : cx D.P₁' * cx D.P₁ = 1 - cx D.P₂' * cx D.P₂ := eq_sub_of_add_eq (P_inv_cx D)
  have hL : cx D.Q₁' * (S.pencil s)⁻¹ * cx D.P₁' * (s • 1 - cx D.A) = 1 := calc
    _ = cx D.Q₁' * (S.pencil s)⁻¹ * (cx D.P₁' * cx D.P₁) * S.pencil s * cx D.Q₁ := by
        rw [← P₁_pencil_Q₁]; simp only [Matrix.mul_assoc]
    _ = cx D.Q₁' * ((S.pencil s)⁻¹ * S.pencil s) * cx D.Q₁ -
          cx D.Q₁' * (S.pencil s)⁻¹ * cx D.P₂' * (cx D.P₂ * S.pencil s * cx D.Q₁) := by
        rw [hP]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 := by rw [hM, P₂_pencil_Q₁, Matrix.mul_one, Q₁'_Q₁_cx, Matrix.mul_zero, sub_zero]
  exact ⟨⟨_, _, mul_eq_one_comm.1 hL, hL⟩, rfl⟩

/-- `G = (s E - F) W`, split along the coordinates of the decoupling. -/
private theorem mul_G_eq {a : Type*} (X : Matrix a ι ℂ) {s : ℂ} {W : Matrix ι m ℂ}
    (hMW : S.pencil s * W = cx S.G) :
    X * cx S.G = X * S.pencil s * cx D.Q₁ * (cx D.Q₁' * W) +
      X * S.pencil s * cx D.Q₂ * (cx D.Q₂' * W) := by
  rw [← hMW]
  conv_lhs => rw [show W = (cx D.Q₁ * cx D.Q₁' + cx D.Q₂ * cx D.Q₂') * W by
    rw [Q_inv_cx, Matrix.one_mul]]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- **The transfer function of a decoupled descriptor system.** Wherever the pencil `s E - F`
is invertible, the realization of an index-one decoupling with output map `H` has the transfer
function `H (s E - F)⁻¹ G`. -/
theorem transferFunction_realization {p : Type*} (H : Matrix p ι ℝ) {s : ℂ}
    (h : IsUnit (S.pencil s)) :
    (D.realization H).transferFunction s =
      H.map (algebraMap ℝ ℂ) * (S.pencil s)⁻¹ * S.G.map (algebraMap ℝ ℂ) := by
  have hMW : S.pencil s * ((S.pencil s)⁻¹ * cx S.G) = cx S.G := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h),
      Matrix.one_mul]
  have hA : IsUnit (s • 1 - cx D.A) := isUnit_smul_one_sub_A D h
  -- the differential coordinates of `W = (s E - F)⁻¹ G`
  have h₁ : cx D.Q₁' * ((S.pencil s)⁻¹ * cx S.G) =
      (s • 1 - cx D.A)⁻¹ * (cx D.P₁ * cx S.G) := by
    have e := mul_G_eq D (cx D.P₁) hMW
    rw [P₁_pencil_Q₁, P₁_pencil_Q₂, Matrix.zero_mul, add_zero] at e
    rw [e, ← Matrix.mul_assoc (s • 1 - cx D.A)⁻¹,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hA),
      Matrix.one_mul]
  -- the algebraic coordinates of `W`
  have h₂ : cx D.Q₂' * ((S.pencil s)⁻¹ * cx S.G) = -(cx D.P₂ * cx S.G) := by
    have e := mul_G_eq D (cx D.P₂) hMW
    rw [P₂_pencil_Q₁, P₂_pencil_Q₂, Matrix.zero_mul, zero_add, Matrix.neg_mul,
      Matrix.one_mul] at e
    rw [e, neg_neg]
  have hW : (S.pencil s)⁻¹ * cx S.G = cx D.Q₁ * (cx D.Q₁' * ((S.pencil s)⁻¹ * cx S.G)) +
      cx D.Q₂ * (cx D.Q₂' * ((S.pencil s)⁻¹ * cx S.G)) := by
    rw [← Matrix.mul_assoc (cx D.Q₁) (cx D.Q₁'), ← Matrix.mul_assoc (cx D.Q₂) (cx D.Q₂'),
      ← Matrix.add_mul, Q_inv_cx, Matrix.one_mul]
  rw [Matrix.mul_assoc, hW, h₁, h₂]
  simp only [LTISystem.transferFunction, realization, B]
  rw [Matrix.map_neg _ (map_neg _)]
  simp only [cx_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]

end IndexOneDecoupling

end DescriptorSystem
