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
function there. The pencil at `s` is invertible exactly when `s` is not an eigenvalue of the
reduced state matrix `A` (`DescriptorSystem.IndexOneDecoupling.isUnit_pencil_iff`), so this holds
at every `s` off the spectrum of `A`.

## Main definitions

* `DescriptorSystem.pencil`: the matrix `s E - F` over `ℂ`.

## Main results

* `DescriptorSystem.IndexOneDecoupling.isUnit_smul_one_sub_A`,
  `DescriptorSystem.IndexOneDecoupling.isUnit_pencil`,
  `DescriptorSystem.IndexOneDecoupling.isUnit_pencil_iff`: the pencil at `s` is invertible exactly
  when `s I - A` is.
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
local notation "cx " X:max => Matrix.map X (algebraMap ℝ ℂ)

/-- The differential rows of the pencil, from `P₁ E = Q₁'` and `P₁ F = A Q₁'`:
`P₁ (s E - F) = (s I - A) Q₁'`. -/
private theorem P₁_mul_pencil (s : ℂ) :
    cx D.P₁ * S.pencil s = (s • 1 - cx D.A) * cx D.Q₁' := by
  rw [pencil, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul, P₁_mul_E,
    P₁_mul_F, Matrix.map_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]

/-- The algebraic rows of the pencil, from `P₂ E = 0` and `P₂ F = Q₂'`:
`P₂ (s E - F) = -Q₂'`. -/
private theorem P₂_mul_pencil (s : ℂ) : cx D.P₂ * S.pencil s = -cx D.Q₂' := by
  rw [pencil, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul, P₂_mul_E,
    P₂_mul_F, Matrix.map_zero _ (map_zero _), smul_zero, zero_sub]

/-- **An invertible pencil gives an invertible `s I - A`.** If `s E - F` is invertible over `ℂ`,
then `s` is not an eigenvalue of the reduced state matrix `A` of an index-one decoupling: the
matrix `Q₁' (s E - F)⁻¹ E Q₁` is an inverse of `s I - A`. -/
theorem isUnit_smul_one_sub_A {s : ℂ} (h : IsUnit (S.pencil s)) :
    IsUnit (s • (1 : Matrix κ κ ℂ) - D.A.map (algebraMap ℝ ℂ)) := by
  have hR : (s • 1 - cx D.A) * (cx D.Q₁' * (S.pencil s)⁻¹ * cx (S.E * D.Q₁)) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← P₁_mul_pencil,
      Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).1 h),
      ← Matrix.map_mul, ← Matrix.mul_assoc, D.E₁₁, Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨⟨_, _, hR, mul_eq_one_comm.1 hR⟩, rfl⟩

/-- **An invertible `s I - A` gives an invertible pencil**, the converse of
`isUnit_smul_one_sub_A`: `Q₁ (s I - A)⁻¹ P₁ - Q₂ P₂` is a right inverse of `s E - F`, since its
products with the differential and algebraic rows give `P₁` and `P₂`, and `P₁' P₁ + P₂' P₂ = 1`. -/
theorem isUnit_pencil {s : ℂ} (h : IsUnit (s • (1 : Matrix κ κ ℂ) - D.A.map (algebraMap ℝ ℂ))) :
    IsUnit (S.pencil s) := by
  set R := (s • (1 : Matrix κ κ ℂ) - cx D.A)⁻¹
  have hR : (s • 1 - cx D.A) * R = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h)
  have h₁₁ : cx D.Q₁' * cx D.Q₁ = 1 := by
    rw [← Matrix.map_mul, D.Q₁'_Q₁, Matrix.map_one _ (map_zero _) (map_one _)]
  have h₁₂ : cx D.Q₁' * cx D.Q₂ = 0 := by
    rw [← Matrix.map_mul, D.Q₁'_Q₂, Matrix.map_zero _ (map_zero _)]
  have h₂₁ : cx D.Q₂' * cx D.Q₁ = 0 := by
    rw [← Matrix.map_mul, ← P₂_mul_F, D.F₂₁, Matrix.map_zero _ (map_zero _)]
  have h₂₂ : cx D.Q₂' * cx D.Q₂ = 1 := by
    rw [← Matrix.map_mul, ← P₂_mul_F, D.F₂₂, Matrix.map_one _ (map_zero _) (map_one _)]
  set W := cx D.Q₁ * R * cx D.P₁ - cx D.Q₂ * cx D.P₂
  have e₁ : cx D.P₁ * S.pencil s * W = cx D.P₁ := by
    rw [P₁_mul_pencil, Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc (cx D.Q₁'),
      ← Matrix.mul_assoc (cx D.Q₁'), ← Matrix.mul_assoc (cx D.Q₁'), h₁₁, h₁₂, Matrix.one_mul,
      Matrix.zero_mul, sub_zero, ← Matrix.mul_assoc, hR, Matrix.one_mul]
  have e₂ : cx D.P₂ * S.pencil s * W = cx D.P₂ := by
    rw [P₂_mul_pencil, Matrix.neg_mul, Matrix.mul_sub, ← Matrix.mul_assoc (cx D.Q₂'),
      ← Matrix.mul_assoc (cx D.Q₂'), ← Matrix.mul_assoc (cx D.Q₂'), h₂₁, h₂₂, Matrix.zero_mul,
      Matrix.zero_mul, Matrix.one_mul, zero_sub, neg_neg]
  have hP : cx D.P₁' * cx D.P₁ + cx D.P₂' * cx D.P₂ = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), D.P_inv,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hW : S.pencil s * W = 1 := by
    rw [← Matrix.one_mul (S.pencil s * W), ← hP, Matrix.add_mul, Matrix.mul_assoc (cx D.P₁'),
      Matrix.mul_assoc (cx D.P₂'), ← Matrix.mul_assoc (cx D.P₁), ← Matrix.mul_assoc (cx D.P₂),
      e₁, e₂]
  exact ⟨⟨_, _, hW, mul_eq_one_comm.1 hW⟩, rfl⟩

/-- **The pencil is invertible exactly where `s I - A` is**, for every index-one decoupling: the
finite eigenvalues of the pencil `s E - F` are the eigenvalues of the reduced state matrix. -/
theorem isUnit_pencil_iff {s : ℂ} :
    IsUnit (S.pencil s) ↔ IsUnit (s • (1 : Matrix κ κ ℂ) - D.A.map (algebraMap ℝ ℂ)) :=
  ⟨D.isUnit_smul_one_sub_A, D.isUnit_pencil⟩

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
  -- the differential coordinates of `W = (s E - F)⁻¹ G`, from the differential rows
  have h₁ : cx D.Q₁' * ((S.pencil s)⁻¹ * cx S.G) =
      (s • 1 - cx D.A)⁻¹ * (cx D.P₁ * cx S.G) := by
    have e := congrArg (cx D.P₁ * ·) hMW
    simp only [← Matrix.mul_assoc, P₁_mul_pencil] at e
    rw [← e]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (s • 1 - cx D.A)⁻¹,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hA), Matrix.one_mul]
  -- the algebraic coordinates of `W`, from the algebraic rows
  have h₂ : cx D.Q₂' * ((S.pencil s)⁻¹ * cx S.G) = -(cx D.P₂ * cx S.G) := by
    have e := congrArg (cx D.P₂ * ·) hMW
    simp only [← Matrix.mul_assoc, P₂_mul_pencil, Matrix.neg_mul] at e
    rw [← e, neg_neg, Matrix.mul_assoc]
  have hW : (S.pencil s)⁻¹ * cx S.G = cx D.Q₁ * (cx D.Q₁' * ((S.pencil s)⁻¹ * cx S.G)) +
      cx D.Q₂ * (cx D.Q₂' * ((S.pencil s)⁻¹ * cx S.G)) := by
    rw [← Matrix.mul_assoc (cx D.Q₁) (cx D.Q₁'), ← Matrix.mul_assoc (cx D.Q₂) (cx D.Q₂'),
      ← Matrix.add_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _),
      D.Q_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  rw [Matrix.mul_assoc, hW, h₁, h₂]
  simp only [LTISystem.transferFunction, realization, B]
  rw [Matrix.map_neg _ (map_neg _)]
  simp only [Matrix.map_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]

end IndexOneDecoupling

end DescriptorSystem
