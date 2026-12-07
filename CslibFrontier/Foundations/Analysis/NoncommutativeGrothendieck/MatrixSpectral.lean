/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Spectral calculus, threshold truncation, and noncommutative 4th-moment Khintchine inequality

This module provides the operator-norm, Hermitian spectral-truncation, and matrix Rademacher moment
machinery for finite-dimensional complex matrix C*-algebras `Matrix m m ℂ` consumed by the
noncommutative Grothendieck inequality in `StateExtraction.lean` and `MatrixForms.lean`:

1. **Bilinear operator norm (`bilinOpNorm`)**: supremum of `‖B X Y‖` over `‖X‖ ≤ 1, ‖Y‖ ≤ 1` in
   the `ℓ²` (C*-algebra) matrix operator norm, with finiteness and homogeneity.
2. **Hermitian spectral calculus and clamp decomposition**: for any Hermitian matrix `H` and
   threshold `a > 0`, `H = hermitianClamp a hH + hermitianTail a hH` with
   `‖hermitianClamp a hH‖ ≤ a`, `(hermitianClamp a hH)^2 ≤ H^2`, and
   `(hermitianTail a hH)^2 ≤ (16 a²)⁻¹ • H^4` in the Loewner positive-semidefinite order.
3. **Noncommutative 4th-moment Khintchine inequality**: for Hermitian matrices `A_1, ..., A_r` with
   `∑ k, A_k * A_k ≤ 1`, the Rademacher average of `(∑ k, ε_k A_k)^4` is bounded by `3 • 1` in the
   Loewner order (`Cslib.Analysis.Grothendieck.rademacher_fourth_moment_le_three`).

## Main definitions

* `Cslib.Analysis.Grothendieck.bilinOpNorm`: operator norm of a complex bilinear form on matrix
  algebras.
* `Cslib.Analysis.Grothendieck.hermitianSpectralMap`,
  `Cslib.Analysis.Grothendieck.hermitianClamp`, `Cslib.Analysis.Grothendieck.hermitianTail`:
  Hermitian spectral calculus and threshold truncation.
* `Cslib.Analysis.Grothendieck.radSum`: Rademacher signed sum of a finite family of matrices.

## Main results

* `Cslib.Analysis.Grothendieck.norm_bilin_le_bilinOpNorm_of_norm_le_one`,
  `Cslib.Analysis.Grothendieck.bilinOpNorm_nonneg`, `Cslib.Analysis.Grothendieck.bilinOpNorm_le`,
  `Cslib.Analysis.Grothendieck.norm_bilin_le_bilinOpNorm`: basic properties of `bilinOpNorm`.
* `Cslib.Analysis.Grothendieck.abs_eigenvalues_le_opNorm`,
  `Cslib.Analysis.Grothendieck.hermitian_sq_le_one_of_norm_le_one`,
  `Cslib.Analysis.Grothendieck.norm_sq_le_trace_sq_herm`: eigenvalue, Loewner, and trace bounds.
* `Cslib.Analysis.Grothendieck.hermitianClamp_add_tail`,
  `Cslib.Analysis.Grothendieck.norm_hermitianClamp_le`,
  `Cslib.Analysis.Grothendieck.hermitianClamp_sq_le`,
  `Cslib.Analysis.Grothendieck.hermitianTail_sq_le`: spectral clamp and tail inequalities.
* `Cslib.Analysis.Grothendieck.rademacher_second_moment_eq`,
  `Cslib.Analysis.Grothendieck.rademacher_fourth_moment_le_three`: operator-valued Rademacher 2nd-
  and 4th-moment inequalities in the Loewner order.

## References

* [G. Pisier, *Grothendieck's Theorem for Noncommutative C*-Algebras, with an Appendix on
  Grothendieck's Constants*][Pisier1978].
* [G. Pisier, *Probabilistic Methods in the Geometry of Banach Spaces*][Pisier1986].
* [G. Pisier, *Grothendieck's Theorem, Past and Present*][Pisier2012] (Section 9).
-/

public section

namespace Cslib.Analysis.Grothendieck

open Finset Matrix
open Cslib.BitString (signVal)
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-! ### Bilinear operator norm on complex matrix algebras -/

section BilinOpNorm

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Operator norm of a complex bilinear form `B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ`
with respect to the `ℓ²` (C*-algebra) matrix operator norm. -/
@[expose] noncomputable def bilinOpNorm (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) : ℝ :=
  ⨆ (X : {X : Matrix m m ℂ // ‖X‖ ≤ 1}) (Y : {Y : Matrix n n ℂ // ‖Y‖ ≤ 1}), ‖B X.val Y.val‖

private theorem norm_entry_le_l2_opNorm {p : Type*} [Fintype p] [DecidableEq p]
    (X : Matrix p p ℂ) (i j : p) : ‖X i j‖ ≤ ‖X‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ)
    (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ p)
    (Matrix.toEuclideanCLM (𝕜 := ℂ) X (EuclideanSpace.single j (1 : ℂ)))
  have h1 : ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ p)‖ = 1 := by
    simp [PiLp.norm_single]
  have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X (EuclideanSpace.single j (1 : ℂ))‖ ≤ ‖X‖ := by
    have hop := (Matrix.toEuclideanCLM (𝕜 := ℂ) X).le_opNorm (EuclideanSpace.single j (1 : ℂ))
    simpa [PiLp.norm_single, Matrix.l2_opNorm_toEuclideanCLM] using hop
  have hinn : inner ℂ (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ p)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) X (EuclideanSpace.single j (1 : ℂ))) = X i j := by
    rw [EuclideanSpace.inner_single_left]
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  rw [hinn, h1, one_mul] at h
  exact h.trans h2

private theorem matrix_eq_sum_single {p : Type*} [Fintype p] [DecidableEq p] (X : Matrix p p ℂ) :
    X = ∑ i : p, ∑ j : p, X i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single a (fun i _ hia => sum_eq_zero fun j _ => by simp [hia])
    (fun h => absurd (mem_univ a) h)]
  rw [Finset.sum_eq_single b (fun j _ hjb => by simp [hjb]) (fun h => absurd (mem_univ b) h)]
  simp

private theorem norm_bilin_le_sum_basis (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ)
    (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    ‖B X Y‖ ≤ (∑ i : m, ∑ j : m, ∑ k : n, ∑ l : n,
        ‖B (Matrix.single i j (1 : ℂ)) (Matrix.single k l (1 : ℂ))‖) * ‖X‖ * ‖Y‖ := by
  have hB : B X Y = ∑ i : m, ∑ j : m, ∑ k : n, ∑ l : n,
      X i j * Y k l * B (Matrix.single i j (1 : ℂ)) (Matrix.single k l (1 : ℂ)) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    conv_lhs => rw [matrix_eq_sum_single Y]
    simp only [map_sum, map_smul, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rw [hB]
  calc ‖∑ i : m, ∑ j : m, ∑ k : n, ∑ l : n,
          X i j * Y k l * B (Matrix.single i j 1) (Matrix.single k l 1)‖
      ≤ ∑ i : m, ∑ j : m, ∑ k : n, ∑ l : n,
          ‖X i j‖ * ‖Y k l‖ * ‖B (Matrix.single i j 1) (Matrix.single k l 1)‖ := by
        refine (norm_sum_le _ _).trans <| sum_le_sum fun i _ => (norm_sum_le _ _).trans <|
          sum_le_sum fun j _ => (norm_sum_le _ _).trans <| sum_le_sum fun k _ =>
            (norm_sum_le _ _).trans <| sum_le_sum fun l _ => ?_
        rw [norm_mul, norm_mul]
    _ ≤ ∑ i : m, ∑ j : m, ∑ k : n, ∑ l : n,
          ‖X‖ * ‖Y‖ * ‖B (Matrix.single i j 1) (Matrix.single k l 1)‖ := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
          sum_le_sum fun l _ => ?_
        gcongr
        · exact norm_entry_le_l2_opNorm X i j
        · exact norm_entry_le_l2_opNorm Y k l
    _ = (∑ i : m, ∑ j : m, ∑ k : n, ∑ l : n,
          ‖B (Matrix.single i j 1) (Matrix.single k l 1)‖) * ‖X‖ * ‖Y‖ := by
        simp only [sum_mul]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
          sum_congr rfl fun l _ => by ring

private theorem norm_bilin_unit_le_sum_basis (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ)
    (X : {X : Matrix m m ℂ // ‖X‖ ≤ 1}) (Y : {Y : Matrix n n ℂ // ‖Y‖ ≤ 1}) :
    ‖B X.val Y.val‖ ≤ ∑ i : m, ∑ j : m, ∑ k : n, ∑ l : n,
      ‖B (Matrix.single i j (1 : ℂ)) (Matrix.single k l (1 : ℂ))‖ := by
  set C : ℝ := ∑ i : m, ∑ j : m, ∑ k : n, ∑ l : n,
    ‖B (Matrix.single i j (1 : ℂ)) (Matrix.single k l (1 : ℂ))‖
  have hC : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  refine (norm_bilin_le_sum_basis B X.val Y.val).trans ?_
  calc C * ‖X.val‖ * ‖Y.val‖ ≤ C * 1 * 1 := by gcongr; exacts [X.property, Y.property]
    _ = C := by ring

private theorem bddAbove_bilinOpNorm_inner (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ)
    (X : {X : Matrix m m ℂ // ‖X‖ ≤ 1}) :
    BddAbove (Set.range fun Y : {Y : Matrix n n ℂ // ‖Y‖ ≤ 1} => ‖B X.val Y.val‖) :=
  ⟨_, by rintro _ ⟨Y, rfl⟩; exact norm_bilin_unit_le_sum_basis B X Y⟩

private theorem bddAbove_bilinOpNorm_outer (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) :
    BddAbove (Set.range fun X : {X : Matrix m m ℂ // ‖X‖ ≤ 1} =>
      ⨆ Y : {Y : Matrix n n ℂ // ‖Y‖ ≤ 1}, ‖B X.val Y.val‖) := by
  have : Nonempty {Y : Matrix n n ℂ // ‖Y‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  exact ⟨_, by rintro _ ⟨X, rfl⟩; exact ciSup_le fun Y => norm_bilin_unit_le_sum_basis B X Y⟩
theorem norm_bilin_le_bilinOpNorm_of_norm_le_one (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ)
    {X : Matrix m m ℂ} {Y : Matrix n n ℂ} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ‖B X Y‖ ≤ bilinOpNorm B :=
  (le_ciSup (bddAbove_bilinOpNorm_inner B ⟨X, hX⟩) ⟨Y, hY⟩).trans
    (le_ciSup (bddAbove_bilinOpNorm_outer B) ⟨X, hX⟩)

theorem bilinOpNorm_nonneg (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) : 0 ≤ bilinOpNorm B :=
  (norm_nonneg (B 0 0)).trans (norm_bilin_le_bilinOpNorm_of_norm_le_one B (by simp) (by simp))

theorem bilinOpNorm_le (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ X : Matrix m m ℂ, ∀ Y : Matrix n n ℂ, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ‖B X Y‖ ≤ C) :
    bilinOpNorm B ≤ C := by
  have : Nonempty {X : Matrix m m ℂ // ‖X‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  have : Nonempty {Y : Matrix n n ℂ // ‖Y‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  exact ciSup_le fun X => ciSup_le fun Y => h X.val Y.val X.property Y.property

/-- Homogeneity bound for `bilinOpNorm`: `‖B X Y‖ ≤ bilinOpNorm B * ‖X‖ * ‖Y‖`. -/
theorem norm_bilin_le_bilinOpNorm (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ)
    (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    ‖B X Y‖ ≤ bilinOpNorm B * ‖X‖ * ‖Y‖ := by
  by_cases hX : X = 0
  · simp [hX]
  by_cases hY : Y = 0
  · simp [hY]
  have hXp : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hYp : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  let X' : Matrix m m ℂ := ((‖X‖⁻¹ : ℝ) : ℂ) • X
  let Y' : Matrix n n ℂ := ((‖Y‖⁻¹ : ℝ) : ℂ) • Y
  have hX' : ‖X'‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hXp),
      inv_mul_cancel₀ hXp.ne']
  have hY' : ‖Y'‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hYp),
      inv_mul_cancel₀ hYp.ne']
  have hbd := norm_bilin_le_bilinOpNorm_of_norm_le_one B hX' hY'
  have hscale : B X' Y' = (((‖X‖⁻¹ * ‖Y‖⁻¹ : ℝ) : ℂ)) * B X Y := by
    simp only [X', Y', map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (inv_pos.mpr hXp) (inv_pos.mpr hYp))] at hbd
  have hmul := mul_le_mul_of_nonneg_left hbd (mul_pos hXp hYp).le
  have hcancel : (‖X‖ * ‖Y‖) * (‖X‖⁻¹ * ‖Y‖⁻¹) = 1 := by field_simp [hXp.ne', hYp.ne']
  rw [← mul_assoc, hcancel, one_mul] at hmul
  linarith

end BilinOpNorm

/-! ### Spectral calculus and threshold clamp for Hermitian matrices -/

section SpectralClamp

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Explicit spectral functional calculus for a Hermitian matrix `H` via its eigenvector unitary. -/
@[expose] noncomputable def hermitianSpectralMap (f : ℝ → ℝ) {H : Matrix m m ℂ}
    (hH : H.IsHermitian) :
    Matrix m m ℂ :=
  (hH.eigenvectorUnitary : Matrix m m ℂ) *
    Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) *
    (star (hH.eigenvectorUnitary : Matrix m m ℂ))

theorem hermitianSpectralMap_id {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    hermitianSpectralMap id hH = H := by
  have h := hH.spectral_theorem.symm
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem hermitianSpectralMap_isHermitian (f : ℝ → ℝ) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    (hermitianSpectralMap f hH).IsHermitian := by
  unfold hermitianSpectralMap Matrix.IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
    diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem hermitianSpectralMap_add (f g : ℝ → ℝ) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    hermitianSpectralMap f hH + hermitianSpectralMap g hH =
      hermitianSpectralMap (fun t => f t + g t) hH := by
  unfold hermitianSpectralMap
  rw [← add_mul, ← mul_add]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem hermitianSpectralMap_sub (f g : ℝ → ℝ) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    hermitianSpectralMap f hH - hermitianSpectralMap g hH =
      hermitianSpectralMap (fun t => f t - g t) hH := by
  have h := hermitianSpectralMap_add g (fun t => f t - g t) hH
  have heq : (fun t => g t + (f t - g t)) = f := funext fun t => by ring
  rw [heq] at h
  exact (eq_sub_of_add_eq' h).symm

theorem hermitianSpectralMap_mul (f g : ℝ → ℝ) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    hermitianSpectralMap f hH * hermitianSpectralMap g hH =
      hermitianSpectralMap (fun t => f t * g t) hH := by
  unfold hermitianSpectralMap
  have hu : (star (hH.eigenvectorUnitary : Matrix m m ℂ)) *
      (hH.eigenvectorUnitary : Matrix m m ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property
  calc ((hH.eigenvectorUnitary : Matrix m m ℂ) *
          diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) *
          star (hH.eigenvectorUnitary : Matrix m m ℂ)) *
        ((hH.eigenvectorUnitary : Matrix m m ℂ) *
          diagonal (fun i => (g (hH.eigenvalues i) : ℂ)) *
          star (hH.eigenvectorUnitary : Matrix m m ℂ))
      = (hH.eigenvectorUnitary : Matrix m m ℂ) *
          diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) *
          ((star (hH.eigenvectorUnitary : Matrix m m ℂ)) *
            (hH.eigenvectorUnitary : Matrix m m ℂ)) *
          diagonal (fun i => (g (hH.eigenvalues i) : ℂ)) *
          star (hH.eigenvectorUnitary : Matrix m m ℂ) := by simp only [Matrix.mul_assoc]
    _ = (hH.eigenvectorUnitary : Matrix m m ℂ) *
          (diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) *
            diagonal (fun i => (g (hH.eigenvalues i) : ℂ))) *
          star (hH.eigenvectorUnitary : Matrix m m ℂ) := by
          rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by
          rw [diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [Matrix.diagonal_apply_ne _ hij]

theorem hermitianSpectralMap_smul (c : ℝ) (f : ℝ → ℝ) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    (c : ℂ) • hermitianSpectralMap f hH = hermitianSpectralMap (fun t => c * f t) hH := by
  unfold hermitianSpectralMap
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem hermitianSpectralMap_const_one {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    hermitianSpectralMap (fun _ => 1) hH = 1 := by
  unfold hermitianSpectralMap
  have h1 : diagonal (fun _ : m => ((1 : ℝ) : ℂ)) = (1 : Matrix m m ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, hij]
  rw [h1, Matrix.mul_one]
  exact Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.property

theorem hermitianSpectralMap_pow (k : ℕ) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    hermitianSpectralMap (fun t => t ^ k) hH = H ^ k := by
  induction k with
  | zero =>
    simpa [pow_zero] using hermitianSpectralMap_const_one hH
  | succ k ih =>
    have hmul := hermitianSpectralMap_mul (fun t => t ^ k) id hH
    rw [ih, hermitianSpectralMap_id hH] at hmul
    simpa [pow_succ] using hmul.symm

theorem hermitianSpectralMap_le_of_le {f g : ℝ → ℝ} (hfg : ∀ t, f t ≤ g t)
    {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    hermitianSpectralMap f hH ≤ hermitianSpectralMap g hH := by
  rw [Matrix.le_iff, hermitianSpectralMap_sub]
  unfold hermitianSpectralMap
  rw [star_eq_conjTranspose]
  have hdiag : (diagonal (fun i =>
      ((g (hH.eigenvalues i) - f (hH.eigenvalues i) : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hfg (hH.eigenvalues i)))
  exact hdiag.mul_mul_conjTranspose_same _

private theorem l2_opNorm_unitary_le_one {U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ) :
    ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ = ‖Uᴴ * U‖ := (Matrix.l2_opNorm_conjTranspose_mul_self U).symm
  have h1 : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  rw [h1] at hsq
  have hone : ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by
    by_cases hne : Nonempty m
    · exact le_of_eq (norm_one (α := Matrix m m ℂ))
    · have : IsEmpty m := not_nonempty_iff.mp hne
      have h0 : (1 : Matrix m m ℂ) = 0 := Subsingleton.elim _ _
      simp [h0]
  nlinarith [norm_nonneg U]

theorem norm_hermitianSpectralMap_le {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ t, |f t| ≤ C)
    {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    ‖hermitianSpectralMap f hH‖ ≤ C := by
  unfold hermitianSpectralMap
  have hU1 : ‖(hH.eigenvectorUnitary : Matrix m m ℂ)‖ ≤ 1 :=
    l2_opNorm_unitary_le_one hH.eigenvectorUnitary.property
  have hU2 : ‖star (hH.eigenvectorUnitary : Matrix m m ℂ)‖ ≤ 1 := by
    rw [star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    exact hU1
  have hD : ‖(diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) : Matrix m m ℂ)‖ ≤ C := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hC]
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hf (hH.eigenvalues i)
  calc ‖(hH.eigenvectorUnitary : Matrix m m ℂ) *
          diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) *
          star (hH.eigenvectorUnitary : Matrix m m ℂ)‖
      ≤ ‖(hH.eigenvectorUnitary : Matrix m m ℂ) *
          diagonal (fun i => (f (hH.eigenvalues i) : ℂ))‖ *
          ‖star (hH.eigenvectorUnitary : Matrix m m ℂ)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(hH.eigenvectorUnitary : Matrix m m ℂ)‖ *
          ‖(diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) : Matrix m m ℂ)‖) *
          ‖star (hH.eigenvectorUnitary : Matrix m m ℂ)‖ := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * C) * 1 := by gcongr
    _ = C := by ring

/-- Constant spectral map: `hermitianSpectralMap (fun _ => c) hH = (c : ℂ) • 1`. -/
theorem hermitianSpectralMap_const (c : ℝ) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    hermitianSpectralMap (fun _ => c) hH = (c : ℂ) • 1 := by
  simpa only [mul_one, hermitianSpectralMap_const_one] using
    (hermitianSpectralMap_smul c (fun _ => 1) hH).symm

/-- Every eigenvalue of a Hermitian matrix has absolute value at most its `ℓ²` operator norm. -/
theorem abs_eigenvalues_le_opNorm {H : Matrix m m ℂ} (hH : H.IsHermitian) (i : m) :
    |hH.eigenvalues i| ≤ ‖H‖ := by
  have hv : H *ᵥ (hH.eigenvectorBasis i).ofLp =
      (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp := by
    simpa using hH.mulVec_eigenvectorBasis i
  have hnorm_v : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hop := Matrix.l2_opNorm_mulVec H (hH.eigenvectorBasis i)
  have hlhs : ‖(EuclideanSpace.equiv m ℂ).symm (H *ᵥ (hH.eigenvectorBasis i).ofLp)‖ =
      |hH.eigenvalues i| := by
    rw [hv]
    change ‖(hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i‖ = |hH.eigenvalues i|
    rw [norm_smul, hnorm_v, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rwa [hlhs, hnorm_v, mul_one] at hop

/-- For a Hermitian matrix `H`, `‖H‖² ≤ Re Tr(H²)`. -/
theorem norm_sq_le_trace_sq_herm {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    ‖H‖ ^ 2 ≤ (H * H).trace.re := by
  have htr : (H * H).trace.re = ∑ j : m, hH.eigenvalues j ^ 2 := by
    have hsq : H * H = hermitianSpectralMap (fun t => t ^ 2) hH := by
      rw [← sq, hermitianSpectralMap_pow]
    rw [hsq, hermitianSpectralMap, Matrix.trace_mul_cycle,
      Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hnn : 0 ≤ (H * H).trace.re := by
    rw [htr]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hle : ‖H‖ ≤ √((H * H).trace.re) := by
    have hU1 : ‖(hH.eigenvectorUnitary : Matrix m m ℂ)‖ ≤ 1 :=
      l2_opNorm_unitary_le_one hH.eigenvectorUnitary.property
    have hU2 : ‖star (hH.eigenvectorUnitary : Matrix m m ℂ)‖ ≤ 1 := by
      rw [star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]; exact hU1
    have hD : ‖(diagonal (fun i => (hH.eigenvalues i : ℂ)) : Matrix m m ℂ)‖ ≤
        √((H * H).trace.re) := by
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [htr]
      exact Finset.single_le_sum (fun j _ => sq_nonneg _) (mem_univ i)
    calc ‖H‖
        = ‖hermitianSpectralMap id hH‖ := by rw [hermitianSpectralMap_id hH]
      _ = ‖(hH.eigenvectorUnitary : Matrix m m ℂ) *
            diagonal (fun i => (hH.eigenvalues i : ℂ)) *
            star (hH.eigenvectorUnitary : Matrix m m ℂ)‖ := rfl
      _ ≤ (‖(hH.eigenvectorUnitary : Matrix m m ℂ)‖ *
            ‖(diagonal (fun i => (hH.eigenvalues i : ℂ)) : Matrix m m ℂ)‖) *
            ‖star (hH.eigenvectorUnitary : Matrix m m ℂ)‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (1 * √((H * H).trace.re)) * 1 := by gcongr
      _ = √((H * H).trace.re) := by ring
  calc ‖H‖ ^ 2 ≤ (√((H * H).trace.re)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (H * H).trace.re := Real.sq_sqrt hnn

/-- For a Hermitian matrix `H` with `‖H‖ ≤ 1`, `H * H ≤ 1` in the Loewner order. -/
theorem hermitian_sq_le_one_of_norm_le_one {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (hnorm : ‖H‖ ≤ 1) : H * H ≤ 1 := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub (by
    rw [Matrix.IsHermitian, conjTranspose_mul, hH.eq]), fun x => ?_⟩
  let v : EuclideanSpace ℂ m := WithLp.toLp 2 x
  have hop := Matrix.l2_opNorm_mulVec H v
  have h1 : ‖(EuclideanSpace.equiv m ℂ).symm (H *ᵥ x)‖ ≤ ‖v‖ := by
    calc ‖(EuclideanSpace.equiv m ℂ).symm (H *ᵥ x)‖ ≤ ‖H‖ * ‖v‖ := hop
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  have hsq : ‖(EuclideanSpace.equiv m ℂ).symm (H *ᵥ x)‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hlhs : star x ⬝ᵥ ((1 - H * H) *ᵥ x) =
      ((‖v‖ ^ 2 - ‖(EuclideanSpace.equiv m ℂ).symm (H *ᵥ x)‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_mulVec, one_mulVec, dotProduct_sub]
    have hx : star x ⬝ᵥ x = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      have h := EuclideanSpace.inner_eq_star_dotProduct v v
      rw [inner_self_eq_norm_sq_to_K, dotProduct_comm] at h
      simpa [v] using h.symm
    have hHx : star x ⬝ᵥ ((H * H) *ᵥ x) =
        ((‖(EuclideanSpace.equiv m ℂ).symm (H *ᵥ x)‖ ^ 2 : ℝ) : ℂ) := by
      have h := EuclideanSpace.inner_eq_star_dotProduct
        ((EuclideanSpace.equiv m ℂ).symm (H *ᵥ x)) ((EuclideanSpace.equiv m ℂ).symm (H *ᵥ x))
      rw [inner_self_eq_norm_sq_to_K, dotProduct_comm] at h
      have h2 : star (H *ᵥ x) ⬝ᵥ (H *ᵥ x) = star x ⬝ᵥ ((H * H) *ᵥ x) := by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hH.eq]
      rw [← h2]
      simpa using h.symm
    rw [hx, hHx, Complex.ofReal_sub]
  rw [hlhs]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr hsq)

/-- For positive semidefinite `S ≤ 1`, `S * S ≤ S`. -/
private theorem posSemidef_sq_le_self {S : Matrix m m ℂ} (hS0 : S.PosSemidef) (hS1 : S ≤ 1) :
    S * S ≤ S := by
  have hH : S.IsHermitian := hS0.isHermitian
  have hle1 : ∀ i : m, hH.eigenvalues i ≤ 1 := by
    intro i
    have h1sub : (1 - S).PosSemidef := Matrix.le_iff.mp hS1
    have hdiag : 1 - S = hermitianSpectralMap (fun t => 1 - t) hH := by
      have hsub := hermitianSpectralMap_sub (fun _ => 1) id hH
      rw [hermitianSpectralMap_const_one hH, hermitianSpectralMap_id hH] at hsub
      exact hsub
    have hnonneg : (diagonal (fun j => ((1 - hH.eigenvalues j : ℝ) : ℂ))).PosSemidef := by
      have hU := h1sub.mul_mul_conjTranspose_same (star (hH.eigenvectorUnitary : Matrix m m ℂ))
      rw [hdiag, hermitianSpectralMap] at hU
      have hmul1 : (star (hH.eigenvectorUnitary : Matrix m m ℂ)) *
          (hH.eigenvectorUnitary : Matrix m m ℂ) = 1 :=
        Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property
      have heq : (star (hH.eigenvectorUnitary : Matrix m m ℂ)) *
          ((hH.eigenvectorUnitary : Matrix m m ℂ) *
            diagonal (fun j => ((1 - hH.eigenvalues j : ℝ) : ℂ)) *
            star (hH.eigenvectorUnitary : Matrix m m ℂ)) *
          (star (hH.eigenvectorUnitary : Matrix m m ℂ))ᴴ =
          diagonal (fun j => ((1 - hH.eigenvalues j : ℝ) : ℂ)) := by
        rw [star_eq_conjTranspose, conjTranspose_conjTranspose]
        calc (hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
              ((hH.eigenvectorUnitary : Matrix m m ℂ) *
                diagonal (fun j => ((1 - hH.eigenvalues j : ℝ) : ℂ)) *
                (hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ) *
              (hH.eigenvectorUnitary : Matrix m m ℂ)
            = ((hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
                (hH.eigenvectorUnitary : Matrix m m ℂ)) *
              diagonal (fun j => ((1 - hH.eigenvalues j : ℝ) : ℂ)) *
              ((hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
                (hH.eigenvectorUnitary : Matrix m m ℂ)) := by
              simp only [Matrix.mul_assoc]
          _ = diagonal (fun j => ((1 - hH.eigenvalues j : ℝ) : ℂ)) := by
              rw [← star_eq_conjTranspose, hmul1, Matrix.one_mul, Matrix.mul_one]
      rwa [heq] at hU
    have hi := (Matrix.posSemidef_diagonal_iff.mp hnonneg) i
    linarith [Complex.zero_le_real.mp hi]
  rw [Matrix.le_iff]
  have hdiff : S - S * S = hermitianSpectralMap (fun t => t - t ^ 2) hH := by
    have hsub := hermitianSpectralMap_sub id (fun t => t ^ 2) hH
    rw [hermitianSpectralMap_id hH, hermitianSpectralMap_pow 2 hH, sq] at hsub
    exact hsub
  rw [hdiff]
  unfold hermitianSpectralMap
  rw [star_eq_conjTranspose]
  have hdiag : (diagonal (fun i =>
      ((hH.eigenvalues i - hH.eigenvalues i ^ 2 : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have h0 : 0 ≤ hH.eigenvalues i := hS0.eigenvalues_nonneg i
    have h1 : hH.eigenvalues i ≤ 1 := hle1 i
    exact Complex.zero_le_real.mpr (by nlinarith)
  exact hdiag.mul_mul_conjTranspose_same _

/-- Scalar threshold clamp function `max (-a) (min a t)`. -/
private def clampFun (a t : ℝ) : ℝ := max (-a) (min a t)

/-- Scalar tail remainder `t - clampFun a t`. -/
private def tailFun (a t : ℝ) : ℝ := t - clampFun a t

private theorem abs_clampFun_le {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : |clampFun a t| ≤ a := by
  unfold clampFun
  rw [abs_le]
  constructor
  · exact le_max_left (-a) _
  · exact max_le (by linarith) (min_le_left a t)

private theorem clampFun_sq_le {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : clampFun a t ^ 2 ≤ t ^ 2 := by
  have habs : |clampFun a t| ≤ |t| := by
    unfold clampFun
    rw [abs_le]
    constructor
    · by_cases h : -a ≤ t
      · rcases le_total a t with hat | hat
        · rw [min_eq_left hat, max_eq_right (by linarith)]; linarith [le_abs_self t, neg_abs_le t]
        · rw [min_eq_right hat, max_eq_right h]; exact neg_abs_le t
      · push Not at h
        rw [min_eq_right (by linarith), max_eq_left h.le]
        linarith [neg_abs_le t]
    · by_cases h : t ≤ a
      · rcases le_total (-a) t with hat | hat
        · rw [min_eq_right h, max_eq_right hat]; exact le_abs_self t
        · rw [min_eq_right h, max_eq_left hat]; linarith [le_abs_self t, neg_abs_le t]
      · push Not at h
        rw [min_eq_left h.le, max_eq_right (by linarith)]
        linarith [le_abs_self t]
  nlinarith [sq_abs (clampFun a t), sq_abs t, abs_nonneg (clampFun a t), abs_nonneg t]

private theorem tailFun_sq_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    tailFun a t ^ 2 ≤ (16 * a ^ 2)⁻¹ * t ^ 4 := by
  have hmain : |tailFun a t| ≤ t ^ 2 / (4 * a) := by
    unfold tailFun clampFun
    by_cases h1 : t < -a
    · rw [min_eq_right (by linarith), max_eq_left h1.le, abs_of_neg (by linarith)]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (t + 2 * a)]
    · by_cases h2 : a < t
      · rw [min_eq_left h2.le, max_eq_right (by linarith), abs_of_pos (by linarith)]
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (t - 2 * a)]
      · push Not at h1 h2
        rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]
        positivity
  have hsq : tailFun a t ^ 2 ≤ (t ^ 2 / (4 * a)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hmain 2
  refine hsq.trans_eq ?_
  field_simp [ha.ne']
  ring

/-- Spectral clamp of a Hermitian matrix `H` at threshold `a`. -/
noncomputable def hermitianClamp (a : ℝ) {H : Matrix m m ℂ} (hH : H.IsHermitian) : Matrix m m ℂ :=
  hermitianSpectralMap (clampFun a) hH

/-- Spectral tail `H - hermitianClamp a hH` of a Hermitian matrix `H` at threshold `a`. -/
noncomputable def hermitianTail (a : ℝ) {H : Matrix m m ℂ} (hH : H.IsHermitian) : Matrix m m ℂ :=
  hermitianSpectralMap (tailFun a) hH

theorem hermitianClamp_add_tail (a : ℝ) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    hermitianClamp a hH + hermitianTail a hH = H := by
  unfold hermitianClamp hermitianTail
  rw [hermitianSpectralMap_add]
  have heq : (fun t => clampFun a t + tailFun a t) = id :=
    funext fun t => by unfold tailFun; dsimp only [id]; ring
  rw [heq, hermitianSpectralMap_id]

theorem hermitianClamp_isHermitian (a : ℝ) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    (hermitianClamp a hH).IsHermitian :=
  hermitianSpectralMap_isHermitian _ hH

theorem hermitianTail_isHermitian (a : ℝ) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    (hermitianTail a hH).IsHermitian :=
  hermitianSpectralMap_isHermitian _ hH

theorem norm_hermitianClamp_le {a : ℝ} (ha : 0 ≤ a) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    ‖hermitianClamp a hH‖ ≤ a :=
  norm_hermitianSpectralMap_le ha (abs_clampFun_le ha) hH

theorem hermitianClamp_sq_le {a : ℝ} (ha : 0 ≤ a) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    hermitianClamp a hH * hermitianClamp a hH ≤ H * H := by
  unfold hermitianClamp
  rw [hermitianSpectralMap_mul, ← sq, ← hermitianSpectralMap_pow 2 hH]
  exact hermitianSpectralMap_le_of_le (fun t => by simpa [sq] using clampFun_sq_le ha t) hH

theorem hermitianTail_sq_le {a : ℝ} (ha : 0 < a) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    hermitianTail a hH * hermitianTail a hH ≤ (((16 * a ^ 2)⁻¹ : ℝ) : ℂ) • (H ^ 4) := by
  unfold hermitianTail
  rw [hermitianSpectralMap_mul, ← hermitianSpectralMap_pow 4 hH, hermitianSpectralMap_smul]
  exact hermitianSpectralMap_le_of_le (fun t => by simpa [sq] using tailFun_sq_le ha t) hH

end SpectralClamp

/-! ### Noncommutative 4th-moment Khintchine inequality -/

section Khintchine

/-- Rademacher signed sum `∑ k, signVal (ε k) • A k` of a finite family of complex matrices. -/
@[expose] noncomputable def radSum {m : Type*} {r : ℕ} (A : Fin r → Matrix m m ℂ)
    (ε : Fin r → Bool) :
    Matrix m m ℂ :=
  ∑ k : Fin r, ((signVal (ε k) : ℝ) : ℂ) • A k

theorem radSum_isHermitian {m : Type*} {r : ℕ} {A : Fin r → Matrix m m ℂ}
    (hA : ∀ k, (A k).IsHermitian) (ε : Fin r → Bool) :
    (radSum A ε).IsHermitian := by
  unfold radSum Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hA k).eq]

theorem sum_signVal_pair_eq {r : ℕ} (i j : Fin r) :
    (∑ ε : Fin r → Bool, signVal (ε i) * signVal (ε j)) = if i = j then (2 ^ r : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Cslib.BitString.signVal_mul_self, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hij]
    let flip : (Fin r → Bool) → (Fin r → Bool) := fun ε => Function.update ε i (!ε i)
    have hinv : Function.Involutive flip := fun ε => by
      ext k
      by_cases hki : k = i
      · subst hki; simp [flip]
      · simp [flip, hki]
    have hneg : ∀ ε : Fin r → Bool,
        signVal (flip ε i) * signVal (flip ε j) = -(signVal (ε i) * signVal (ε j)) := fun ε => by
      have hji : j ≠ i := Ne.symm hij
      simp [flip, hji]
    have hsum : (∑ ε : Fin r → Bool, signVal (ε i) * signVal (ε j)) =
        ∑ ε : Fin r → Bool, signVal (flip ε i) * signVal (flip ε j) :=
      (Fintype.sum_equiv hinv.toPerm _ _ fun _ => rfl).symm
    simp_rw [hneg, sum_neg_distrib] at hsum
    linarith

private theorem sum_signVal_quad_eq_zero_of_odd {r : ℕ} {i j k l : Fin r} (p : Fin r)
    (hodd : Odd ((if i = p then 1 else 0) + (if j = p then 1 else 0) +
      (if k = p then 1 else 0) + (if l = p then 1 else 0))) :
    (∑ ε : Fin r → Bool, signVal (ε i) * signVal (ε j) * signVal (ε k) * signVal (ε l)) = 0 := by
  let flip : (Fin r → Bool) → (Fin r → Bool) := fun ε => Function.update ε p (!ε p)
  have hinv : Function.Involutive flip := fun ε => by
    ext q
    by_cases hqp : q = p
    · subst hqp; simp [flip]
    · simp [flip, hqp]
  have hfac (q : Fin r) (ε : Fin r → Bool) :
      signVal (flip ε q) = (-1 : ℝ) ^ (if q = p then 1 else 0) * signVal (ε q) := by
    by_cases hqp : q = p
    · subst hqp; simp [flip]
    · simp [flip, hqp]
  have hneg (ε : Fin r → Bool) :
      signVal (flip ε i) * signVal (flip ε j) * signVal (flip ε k) * signVal (flip ε l) =
      -(signVal (ε i) * signVal (ε j) * signVal (ε k) * signVal (ε l)) := by
    rw [hfac i, hfac j, hfac k, hfac l]
    have hp : (-1 : ℝ) ^ (if i = p then 1 else 0) * (-1 : ℝ) ^ (if j = p then 1 else 0) *
        (-1 : ℝ) ^ (if k = p then 1 else 0) * (-1 : ℝ) ^ (if l = p then 1 else 0) = -1 := by
      rw [← pow_add, ← pow_add, ← pow_add]
      exact Odd.neg_one_pow hodd
    linear_combination (signVal (ε i) * signVal (ε j) * signVal (ε k) * signVal (ε l)) * hp
  have hsum : (∑ ε : Fin r → Bool,
        signVal (ε i) * signVal (ε j) * signVal (ε k) * signVal (ε l)) =
      ∑ ε : Fin r → Bool,
        signVal (flip ε i) * signVal (flip ε j) * signVal (flip ε k) * signVal (flip ε l) :=
    (Fintype.sum_equiv hinv.toPerm _ _ fun _ => rfl).symm
  simp_rw [hneg, sum_neg_distrib] at hsum
  linarith

private theorem avg_signVal_pair_sq {r : ℕ} (a b : Fin r) :
    (2 ^ r : ℝ)⁻¹ * (∑ _ε : Fin r → Bool, (1 : ℝ)) = 1 ∧
      ∀ ε : Fin r → Bool, (signVal (ε a) * signVal (ε a)) * (signVal (ε b) * signVal (ε b)) = 1 :=
  ⟨by simp [Fintype.card_bool, Fintype.card_fin],
   fun ε => by rw [Cslib.BitString.signVal_mul_self, Cslib.BitString.signVal_mul_self, one_mul]⟩

private theorem sum_signVal_quad_eq {r : ℕ} (i j k l : Fin r) :
    ((2 ^ r : ℝ)⁻¹ : ℝ) *
      (∑ ε : Fin r → Bool, signVal (ε i) * signVal (ε j) * signVal (ε k) * signVal (ε l)) =
      (if i = j ∧ k = l then (1 : ℝ) else 0) +
      (if i = k ∧ j = l then 1 else 0) +
      (if i = l ∧ j = k then 1 else 0) -
      2 * (if i = j ∧ j = k ∧ k = l then 1 else 0) := by
  obtain ⟨hcard, hpair⟩ := avg_signVal_pair_sq (r := r) i k
  have hunit (h1 : ∀ ε : Fin r → Bool,
      signVal (ε i) * signVal (ε j) * signVal (ε k) * signVal (ε l) = 1) :
      (2 ^ r : ℝ)⁻¹ * (∑ ε : Fin r → Bool,
        signVal (ε i) * signVal (ε j) * signVal (ε k) * signVal (ε l)) = 1 := by
    simp_rw [h1]; exact hcard
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · subst hkl
      rw [hunit fun ε => by linear_combination hpair ε]
      by_cases hik : i = k
      · subst hik; norm_num
      · simp [hik]
    · rw [sum_signVal_quad_eq_zero_of_odd k (by
        by_cases hik : i = k
        · subst hik; simp only [Ne.symm hkl, ↓reduceIte, Nat.reduceAdd]; exact ⟨1, by omega⟩
        · simp [hik, Ne.symm hkl]), mul_zero]
      simp [hkl, show ¬(i = k ∧ i = l) from fun h => hkl (h.1.symm.trans h.2),
        show ¬(i = l ∧ i = k) from fun h => hkl (h.2.symm.trans h.1)]
  · by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        rw [hunit fun ε => by linear_combination (avg_signVal_pair_sq i j).2 ε]
        simp [hij]
      · rw [sum_signVal_quad_eq_zero_of_odd j (by simp [hij, Ne.symm hjl]), mul_zero]
        simp [hij, hjl, show ¬(i = l ∧ j = i) from fun h => hij h.2.symm]
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk
          rw [hunit fun ε => by linear_combination (avg_signVal_pair_sq i j).2 ε]
          simp [hij]
        · rw [sum_signVal_quad_eq_zero_of_odd j (by simp [hij, Ne.symm hjk]), mul_zero]
          simp [hij, hik, hjk]
      · rw [sum_signVal_quad_eq_zero_of_odd i (by simp [Ne.symm hij, Ne.symm hik, Ne.symm hil]),
          mul_zero]
        simp [hij, hik, hil]

private theorem radSum_mul_self {m : Type*} [Fintype m] {r : ℕ}
    (A : Fin r → Matrix m m ℂ) (ε : Fin r → Bool) :
    radSum A ε * radSum A ε =
      ∑ i : Fin r, ∑ j : Fin r,
        (((signVal (ε i) * signVal (ε j) : ℝ) : ℂ)) • (A i * A j) := by
  rw [radSum, sum_mul]
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]

/-- Second-moment Rademacher identity:
`(2^r)⁻¹ • ∑ ε, (radSum A ε) * (radSum A ε) = ∑ k, A k * A k`. -/
theorem rademacher_second_moment_eq {m : Type*} [Fintype m] {r : ℕ}
    (A : Fin r → Matrix m m ℂ) :
    (((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) • (∑ ε : Fin r → Bool, radSum A ε * radSum A ε) =
      ∑ k : Fin r, A k * A k := by
  have h2pos : (2 ^ r : ℝ) ≠ 0 := by positivity
  simp_rw [radSum_mul_self]
  rw [sum_comm, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, smul_sum, Finset.sum_eq_single i]
  · rw [← sum_smul, smul_smul, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
      sum_signVal_pair_eq i i]
    simp only [↓reduceIte, inv_mul_cancel₀ h2pos, Complex.ofReal_one, one_smul]
  · intro j _ hji
    rw [← sum_smul, smul_smul, ← Complex.ofReal_sum, sum_signVal_pair_eq i j,
      ite_eq_right_iff.mpr fun h => absurd h.symm hji]
    simp
  · exact fun hi => absurd (mem_univ i) hi

private theorem sum_pair_delta {α : Type*} [AddCommMonoid α] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (F : ι → ι → α) :
    (∑ k : ι, ∑ l : ι, if a = k ∧ b = l then F k l else 0) = F a b := by
  rw [Finset.sum_eq_single a (fun k _ hka => sum_eq_zero fun l _ => by simp [Ne.symm hka])
    (fun h => absurd (mem_univ a) h)]
  rw [Finset.sum_eq_single b (fun l _ hlb => by simp [Ne.symm hlb])
    (fun h => absurd (mem_univ b) h)]
  simp

private theorem rademacher_fourth_moment_expand {m : Type*} [Fintype m] [DecidableEq m] {r : ℕ}
    (A : Fin r → Matrix m m ℂ) :
    let S : Matrix m m ℂ := ∑ k : Fin r, A k * A k
    (((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) • (∑ ε : Fin r → Bool, radSum A ε ^ 4) =
      S * S + (∑ i : Fin r, ∑ j : Fin r, A i * A j * A i * A j) +
      (∑ i : Fin r, ∑ j : Fin r, A i * A j * A j * A i) -
      (2 : ℂ) • ∑ i : Fin r, A i * A i * A i * A i := by
  intro S
  have h4 (ε : Fin r → Bool) : radSum A ε ^ 4 =
      ∑ i, ∑ j, ∑ k, ∑ l, (((signVal (ε i) * signVal (ε j) * signVal (ε k) *
        signVal (ε l) : ℝ) : ℂ)) • (A i * A j * A k * A l) := by
    rw [show radSum A ε ^ 4 = (radSum A ε * radSum A ε) * (radSum A ε * radSum A ε) by
      simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc], radSum_mul_self, sum_mul]
    refine sum_congr rfl fun i _ => by
      rw [sum_mul]; refine sum_congr rfl fun j _ => ?_
      simp only [mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul,
        Matrix.mul_assoc]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by congr 1; ring
  have hswap (i : Fin r) : (((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) • ∑ ε : Fin r → Bool, ∑ j, ∑ k, ∑ l,
        (((signVal (ε i) * signVal (ε j) * signVal (ε k) * signVal (ε l) : ℝ) : ℂ)) •
          (A i * A j * A k * A l) =
      ∑ j, ∑ k, ∑ l, ((((2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool,
        signVal (ε i) * signVal (ε j) * signVal (ε k) * signVal (ε l)) : ℝ) : ℂ) •
          (A i * A j * A k * A l) := by
    rw [sum_comm, smul_sum]; refine sum_congr rfl fun j _ => ?_
    rw [sum_comm, smul_sum]; refine sum_congr rfl fun k _ => ?_
    rw [sum_comm, smul_sum]; refine sum_congr rfl fun l _ => ?_
    rw [← sum_smul, smul_smul, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
  simp_rw [h4]; rw [sum_comm, smul_sum]; simp_rw [hswap, sum_signVal_quad_eq]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_ofNat,
    sub_smul, add_smul, sum_sub_distrib, sum_add_distrib, apply_ite (Complex.ofReal),
    Complex.ofReal_one, Complex.ofReal_zero, ite_smul, one_smul, zero_smul, mul_ite, mul_one,
    mul_zero]
  have ht1 : (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
      if i = j ∧ k = l then A i * A j * A k * A l else 0) = S * S := by
    dsimp only [S]; rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, Finset.sum_eq_single i
      (fun j _ hji => sum_eq_zero fun k _ => sum_eq_zero fun l _ => by simp [Ne.symm hji])
      (fun h => absurd (mem_univ i) h)]
    exact sum_congr rfl fun k _ => by simp [Matrix.mul_assoc]
  have ht2 : (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
      if i = k ∧ j = l then A i * A j * A k * A l else 0) =
      ∑ i : Fin r, ∑ j : Fin r, A i * A j * A i * A j :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_pair_delta i j fun k l => A i * A j * A k * A l
  have ht3 : (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
      if i = l ∧ j = k then A i * A j * A k * A l else 0) =
      ∑ i : Fin r, ∑ j : Fin r, A i * A j * A j * A i :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simpa only [and_comm (a := j = _)] using
        sum_pair_delta j i fun k l => A i * A j * A k * A l
  have ht4 : (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
      if i = j ∧ j = k ∧ k = l then (2 : ℂ) • (A i * A j * A k * A l) else 0) =
      (2 : ℂ) • ∑ i : Fin r, A i * A i * A i * A i := by
    rw [smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i
      (fun j _ hji => sum_eq_zero fun k _ => sum_eq_zero fun l _ => by simp [Ne.symm hji])
      (fun h => absurd (mem_univ i) h)]
    have heq (k l : Fin r) : (i = k ∧ k = l) ↔ (i = k ∧ i = l) := by
      constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
    simpa only [true_and, heq] using
      sum_pair_delta i i fun k l => (2 : ℂ) • (A i * A i * A k * A l)
  rw [ht1, ht2, ht3, ht4]

private theorem sum_alternating_le_sum_nested {m : Type*} [Fintype m] {r : ℕ}
    {A : Fin r → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian) :
    ∑ i : Fin r, ∑ j : Fin r, A i * A j * A i * A j ≤
      ∑ i : Fin r, ∑ j : Fin r, A i * A j * A j * A i := by
  rw [Matrix.le_iff]
  have hpsd : (∑ i : Fin r, ∑ j : Fin r,
      (A i * A j - A j * A i)ᴴ * (A i * A j - A j * A i)).PosSemidef :=
    Matrix.posSemidef_sum univ fun i _ => Matrix.posSemidef_sum univ fun j _ =>
      posSemidef_conjTranspose_mul_self _
  have hterm (i j : Fin r) : (A i * A j - A j * A i)ᴴ * (A i * A j - A j * A i) =
      (A j * A i * A i * A j + A i * A j * A j * A i) -
      (A j * A i * A j * A i + A i * A j * A i * A j) := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, (hA i).eq, (hA j).eq]
    noncomm_ring
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib] at hpsd
  rw [sum_comm (f := fun i j => A j * A i * A i * A j),
    sum_comm (f := fun i j => A j * A i * A j * A i)] at hpsd
  have heq : (∑ x : Fin r, ∑ y : Fin r, A x * A y * A y * A x +
        ∑ i : Fin r, ∑ j : Fin r, A i * A j * A j * A i) -
      (∑ x : Fin r, ∑ y : Fin r, A x * A y * A x * A y +
        ∑ i : Fin r, ∑ j : Fin r, A i * A j * A i * A j) =
      (2 : ℂ) • ((∑ i : Fin r, ∑ j : Fin r, A i * A j * A j * A i) -
        ∑ i : Fin r, ∑ j : Fin r, A i * A j * A i * A j) := by
    rw [two_smul]; abel
  rw [heq] at hpsd
  simpa [smul_smul] using
    hpsd.smul (a := ((1 / 2 : ℝ) : ℂ)) (Complex.zero_le_real.mpr (by norm_num))

/-- **Noncommutative 4th-moment Khintchine inequality** in the Loewner order:
if `A_1, ..., A_r` are Hermitian matrices with `∑ k, A_k * A_k ≤ 1`, then
`(2^r)⁻¹ • ∑ ε, (∑ k, ε_k A_k)^4 ≤ 3 • 1`. -/
theorem rademacher_fourth_moment_le_three {m : Type*} [Fintype m] [DecidableEq m] {r : ℕ}
    {A : Fin r → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian)
    (hsum : ∑ k : Fin r, A k * A k ≤ 1) :
    (((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) • (∑ ε : Fin r → Bool, radSum A ε ^ 4) ≤ (3 : ℂ) • 1 := by
  let S : Matrix m m ℂ := ∑ k : Fin r, A k * A k
  have hS_psd : S.PosSemidef := Matrix.posSemidef_sum univ fun k _ => by
    simpa only [(hA k).eq] using posSemidef_conjTranspose_mul_self (A k)
  rw [rademacher_fourth_moment_expand A]
  have h1 : S * S ≤ 1 := (posSemidef_sq_le_self hS_psd hsum).trans hsum
  have h2 : ∑ i : Fin r, ∑ j : Fin r, A i * A j * A j * A i ≤ 1 := by
    have heq : ∑ i : Fin r, ∑ j : Fin r, A i * A j * A j * A i = ∑ i : Fin r, A i * S * A i :=
      sum_congr rfl fun i _ => by simp only [S, mul_sum, sum_mul, Matrix.mul_assoc]
    have hleS : ∑ i : Fin r, A i * S * A i ≤ S := by
      rw [Matrix.le_iff, show S - ∑ i : Fin r, A i * S * A i =
        ∑ i : Fin r, A i * (1 - S) * (A i)ᴴ by
          simp only [S, ← sum_sub_distrib, mul_sub, sub_mul, Matrix.mul_one]
          exact sum_congr rfl fun i _ => by rw [(hA i).eq]]
      exact Matrix.posSemidef_sum univ fun i _ =>
        (Matrix.le_iff.mp hsum).mul_mul_conjTranspose_same (A i)
    exact heq ▸ hleS.trans hsum
  have h4 : ((2 : ℂ) • ∑ i : Fin r, A i * A i * A i * A i).PosSemidef :=
    (Matrix.posSemidef_sum univ fun i _ => by
      rw [show A i * A i * A i * A i = (A i * A i)ᴴ * (A i * A i) by
        rw [conjTranspose_mul, (hA i).eq, Matrix.mul_assoc]]
      exact posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.mpr (by norm_num))
  have hsub : S * S + (∑ i : Fin r, ∑ j : Fin r, A i * A j * A i * A j) +
      (∑ i : Fin r, ∑ j : Fin r, A i * A j * A j * A i) -
      (2 : ℂ) • ∑ i : Fin r, A i * A i * A i * A i ≤
      S * S + (∑ i : Fin r, ∑ j : Fin r, A i * A j * A i * A j) +
      (∑ i : Fin r, ∑ j : Fin r, A i * A j * A j * A i) := by
    rw [Matrix.le_iff]; simpa [sub_sub_cancel] using h4
  rw [show (3 : ℂ) • (1 : Matrix m m ℂ) = 1 + 1 + 1 by
    rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]]
  exact hsub.trans (add_le_add (add_le_add h1 ((sum_alternating_le_sum_nested hA).trans h2)) h2)

end Khintchine

end Cslib.Analysis.Grothendieck
