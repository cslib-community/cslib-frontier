/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.QuaternionicMatrix
public import Mathlib.Analysis.Matrix.PosDef

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Loewner Comparison and Quaternionic Inverse-Square-Root Whitening

Provides the spectral-domain comparison criteria (`sub_posSemidef_of_eigenvalues_le_complex`,
`sub_posDef_of_eigenvalues_lt_complex`, `sub_posDef_of_eigenvalues_lt_real`) and the polynomial
Lagrange-interpolated quaternionic inverse square root `exists_quat_inv_sqrt` closing `χ(R)`
under the symplectic embedding `chiMat`.

## Main results

* `Cslib.RealMatrixSigning.sub_posSemidef_of_eigenvalues_le_complex`,
  `Cslib.RealMatrixSigning.sub_posDef_of_eigenvalues_lt_complex`,
  `Cslib.RealMatrixSigning.sub_posDef_of_eigenvalues_lt_real`: `(μ • 1 - B)` Loewner criteria.
* `Cslib.RealMatrixSigning.exists_quat_inv_sqrt`: existence of quaternionic Hermitian `R` with
  `χ(R) ≻ 0`, `χ(R) χ(H_q) χ(R) = 1`, and trace-contraction `Re Tr(χ(R) A χ(R)) ≤ c⁻¹ Re Tr A`.
-/

public section

namespace Cslib.RealMatrixSigning

open _root_.Matrix Finset Cslib.QuatMatrix
open scoped BigOperators Matrix ComplexOrder

section SpectralSubCriteria

private theorem sub_spectral_diff {K : Type*} [RCLike K] {N : Type*} [Fintype N] [DecidableEq N]
    {B : Matrix N N K} (hB : B.IsHermitian) (μ : ℝ) :
    let U : Matrix N N K := (hB.eigenvectorUnitary : Matrix N N K)
    (RCLike.ofReal (K := K) μ) • (1 : Matrix N N K) - B =
      U * diagonal (fun j => RCLike.ofReal (K := K) (μ - hB.eigenvalues j)) * Uᴴ ∧
      Function.Injective (fun v : N → K => v ᵥ* U) := by
  intro U
  have hUstar : star U = Uᴴ := rfl
  have hUUt : U * Uᴴ = 1 := hUstar ▸ Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hsp : B = U * diagonal (RCLike.ofReal ∘ hB.eigenvalues) * Uᴴ := by
    simpa [U, hUstar, Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  refine ⟨?_, fun v w h => ?_⟩
  · conv_lhs => rhs; rw [hsp]
    calc (RCLike.ofReal (K := K) μ) • (1 : Matrix N N K) -
          U * diagonal (RCLike.ofReal ∘ hB.eigenvalues) * Uᴴ
        = U * ((RCLike.ofReal (K := K) μ) • (1 : Matrix N N K) -
            diagonal (RCLike.ofReal ∘ hB.eigenvalues)) * Uᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            hUUt]
      _ = _ := by
          congr 2; ext a b
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
            smul_eq_mul, Function.comp_apply]
          split_ifs <;> simp [map_sub]
  · have := congrArg (· ᵥ* Uᴴ) h; simpa [Matrix.vecMul_vecMul, hUUt] using this

/-- If every eigenvalue of a complex Hermitian matrix `B` is at most `μ`, then `μ • 1 - B ⪰ 0`. -/
theorem sub_posSemidef_of_eigenvalues_le_complex {N : Type*} [Fintype N] [DecidableEq N]
    {B : Matrix N N ℂ} (hB : B.IsHermitian) {μ : ℝ} (hle : ∀ k : N, hB.eigenvalues k ≤ μ) :
    ((μ : ℂ) • (1 : Matrix N N ℂ) - B).PosSemidef := by
  have hd : (diagonal fun j : N => ((μ - hB.eigenvalues j : ℝ) : ℂ)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun j => by
      rw [Complex.le_def]; simp [sub_nonneg.mpr (hle j)]
  have hdiff := (sub_spectral_diff hB μ).1
  change ((μ : ℂ) • (1 : Matrix N N ℂ) - B) = _ at hdiff
  rw [hdiff]; simpa [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same _

/-- If every eigenvalue of a complex Hermitian matrix `B` is strictly less than `μ`, then
`μ • 1 - B ≻ 0`. -/
theorem sub_posDef_of_eigenvalues_lt_complex {N : Type*} [Fintype N] [DecidableEq N]
    {B : Matrix N N ℂ} (hB : B.IsHermitian) {μ : ℝ} (hlt : ∀ k : N, hB.eigenvalues k < μ) :
    ((μ : ℂ) • (1 : Matrix N N ℂ) - B).PosDef := by
  have hd : (diagonal fun j : N => ((μ - hB.eigenvalues j : ℝ) : ℂ)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun j => by rw [Complex.lt_def]; simp [sub_pos.mpr (hlt j)]
  have hdiff := (sub_spectral_diff hB μ).1
  change ((μ : ℂ) • (1 : Matrix N N ℂ) - B) = _ at hdiff
  rw [hdiff]
  simpa [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same (sub_spectral_diff hB μ).2

/-- If every eigenvalue of a real symmetric matrix `B` is strictly less than `μ`, then
`μ • 1 - B ≻ 0`. -/
theorem sub_posDef_of_eigenvalues_lt_real {N : Type*} [Fintype N] [DecidableEq N]
    {B : Matrix N N ℝ} (hB : B.IsHermitian) {μ : ℝ} (hlt : ∀ k : N, hB.eigenvalues k < μ) :
    (μ • (1 : Matrix N N ℝ) - B).PosDef := by
  have hd : (diagonal fun j : N => μ - hB.eigenvalues j).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun j => sub_pos.mpr (hlt j)
  have hdiff := (sub_spectral_diff hB μ).1
  dsimp only [RCLike.ofReal_real_eq_id, id_eq] at hdiff
  rw [hdiff]
  simpa [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same (sub_spectral_diff hB μ).2

end SpectralSubCriteria

section QuatInvSqrtWhitening

private def evalRealPoly {D : ℕ} (p : Polynomial ℝ)
    (A : Matrix (Fin D) (Fin D) (Quaternion ℝ)) : Matrix (Fin D) (Fin D) (Quaternion ℝ) :=
  ∑ k ∈ p.support, p.coeff k • A ^ k

private theorem quatConjTrans_mul {D : ℕ} (A B : Matrix (Fin D) (Fin D) (Quaternion ℝ)) :
    quatConjTrans (A * B) = quatConjTrans B * quatConjTrans A := by
  ext1 i j
  simp only [quatConjTrans, Matrix.map_apply, Matrix.transpose_apply, Matrix.mul_apply,
    star_sum, star_mul]

private theorem isQuatHerm_pow {D : ℕ} {A : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hA : IsQuatHerm A) : ∀ k : ℕ, IsQuatHerm (A ^ k)
  | 0 => by simpa using isQuatHerm_one D
  | k + 1 => by
    rw [pow_succ, IsQuatHerm, quatConjTrans_mul, (isQuatHerm_pow hA k), hA, ← pow_succ']
    rfl

private theorem isQuatHerm_evalRealPoly {D : ℕ} (p : Polynomial ℝ)
    {A : Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hA : IsQuatHerm A) :
    IsQuatHerm (evalRealPoly p A) :=
  isQuatHerm_sum _ fun _ _ => isQuatHerm_smul _ (isQuatHerm_pow hA _)

private theorem chiMat_pow {D : ℕ} (A : Matrix (Fin D) (Fin D) (Quaternion ℝ)) :
    ∀ k : ℕ, chiMat (A ^ k) = chiMat A ^ k
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_succ, chiMat_mul, chiMat_pow A k]

private theorem chiMat_spectral {D : ℕ} {H_q : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hH : IsQuatHerm H_q) :
    let U : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ :=
      (hH.isHermitian.eigenvectorUnitary : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      chiMat H_q = U * diagonal (Complex.ofReal ∘ hH.isHermitian.eigenvalues) * Uᴴ ∧
      Function.Injective (fun v : Fin (2 * D) → ℂ => v ᵥ* U) := by
  intro U
  have hUstar : star U = Uᴴ := rfl
  have hUtU : Uᴴ * U = 1 := hUstar ▸ Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  have hUUt : U * Uᴴ = 1 := hUstar ▸ Unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary
  have hsp : chiMat H_q = U * diagonal (Complex.ofReal ∘ hH.isHermitian.eigenvalues) * Uᴴ := by
    simpa [U, hUstar, Unitary.conjStarAlgAut_apply] using hH.isHermitian.spectral_theorem
  exact ⟨hUtU, hUUt, hsp, fun v w h => by
    have := congrArg (· ᵥ* Uᴴ) h; simpa [Matrix.vecMul_vecMul, hUUt] using this⟩

private theorem chiMat_pow_spectral {D : ℕ} {H_q : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hH : IsQuatHerm H_q) (k : ℕ) :
    let U : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ :=
      (hH.isHermitian.eigenvectorUnitary : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ)
    chiMat H_q ^ k =
      U * diagonal (fun j => ((hH.isHermitian.eigenvalues j : ℂ) ^ k)) * Uᴴ := by
  intro U; obtain ⟨hUtU, hUUt, hsp, _⟩ := chiMat_spectral hH
  change Uᴴ * U = 1 at hUtU; change U * Uᴴ = 1 at hUUt
  change chiMat H_q = U * diagonal (Complex.ofReal ∘ hH.isHermitian.eigenvalues) * Uᴴ at hsp
  induction k with | zero => rw [pow_zero, ← hUUt]; simp | succ k ih =>
    rw [pow_succ, ih]
    calc U * diagonal (fun j => (hH.isHermitian.eigenvalues j : ℂ) ^ k) * Uᴴ * chiMat H_q
        = U * diagonal (fun j => (hH.isHermitian.eigenvalues j : ℂ) ^ k) * (Uᴴ * U) *
            diagonal (Complex.ofReal ∘ hH.isHermitian.eigenvalues) * Uᴴ := by
          conv_lhs => rhs; rw [hsp]
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun j => (hH.isHermitian.eigenvalues j : ℂ) ^ k) *
            diagonal (Complex.ofReal ∘ hH.isHermitian.eigenvalues)) * Uᴴ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun j => (hH.isHermitian.eigenvalues j : ℂ) ^ (k + 1)) * Uᴴ := by
          rw [diagonal_mul_diagonal]; congr 2

private theorem chiMat_evalRealPoly_eq {D : ℕ} {H_q : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hH : IsQuatHerm H_q) (p : Polynomial ℝ) :
    let U : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ :=
      (hH.isHermitian.eigenvectorUnitary : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ)
    chiMat (evalRealPoly p H_q) =
      U * diagonal (fun j => ((p.eval (hH.isHermitian.eigenvalues j) : ℝ) : ℂ)) * Uᴴ := by
  intro U; rw [evalRealPoly, chiMat_sum]
  have hterm (k : ℕ) : chiMat (p.coeff k • H_q ^ k) =
      U * ((p.coeff k : ℂ) • diagonal (fun j => (hH.isHermitian.eigenvalues j : ℂ) ^ k)) *
        Uᴴ := by
    rw [chiMat_smul, chiMat_pow, chiMat_pow_spectral hH k]; dsimp only [U]
    ext a b; simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]; exact sum_congr rfl fun c _ => sum_congr rfl fun x _ => by ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Matrix.sum_mul, ← Matrix.mul_sum]
  have hdiag : (∑ k ∈ p.support, (p.coeff k : ℂ) •
      diagonal (fun j => (hH.isHermitian.eigenvalues j : ℂ) ^ k)) =
      diagonal (fun j => ((p.eval (hH.isHermitian.eigenvalues j) : ℝ) : ℂ)) := by
    ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp only [ite_true, Polynomial.eval_eq_sum, Polynomial.sum_def,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    · simp [hab]
  rw [hdiag]

private theorem invSqrt_conj_mul_eq {D : ℕ} {H_q : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hH : IsQuatHerm H_q) {c : ℝ} (hc : 0 < c)
    (heig : ∀ k : Fin (2 * D), c < hH.isHermitian.eigenvalues k)
    {R : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hR_spec : chiMat R =
      (hH.isHermitian.eigenvectorUnitary : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ) *
        diagonal (fun j => (((Real.sqrt (hH.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ)) *
        (hH.isHermitian.eigenvectorUnitary : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ)ᴴ) :
    let U : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ :=
      (hH.isHermitian.eigenvectorUnitary : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ)
    chiMat R * chiMat H_q * chiMat R = 1 ∧
      chiMat R * chiMat R = U * diagonal (fun j => (((hH.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ)) *
        Uᴴ := by
  intro U
  obtain ⟨hUtU, hUUt, hsp, _⟩ := chiMat_spectral hH
  change Uᴴ * U = 1 at hUtU; change U * Uᴴ = 1 at hUUt
  change chiMat H_q = U * diagonal (Complex.ofReal ∘ hH.isHermitian.eigenvalues) * Uᴴ at hsp
  let D1 : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ :=
    diagonal (fun j => (((Real.sqrt (hH.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ))
  let D2 : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ :=
    diagonal (Complex.ofReal ∘ hH.isHermitian.eigenvalues)
  have hR_d : chiMat R = U * D1 * Uᴴ := hR_spec
  constructor
  · rw [hR_d, hsp]
    calc U * D1 * Uᴴ * (U * D2 * Uᴴ) * (U * D1 * Uᴴ)
        = U * (D1 * (Uᴴ * U) * D2 * (Uᴴ * U) * D1) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D1 * D2 * D1) * Uᴴ := by simp only [hUtU, Matrix.mul_one]
      _ = U * (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ) * Uᴴ := by
          congr 2; simp only [D1, D2, diagonal_mul_diagonal, Function.comp_apply]
          ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with h
          · subst h; have hl := (hc.trans (heig i)).ne'
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc,
              mul_left_comm ((Real.sqrt (hH.isHermitian.eigenvalues i))⁻¹), ← mul_inv,
              Real.mul_self_sqrt (hc.trans (heig i)).le, mul_inv_cancel₀ hl]; simp
          · rfl
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  · rw [hR_spec]
    calc U * D1 * Uᴴ * (U * D1 * Uᴴ)
        = U * (D1 * (Uᴴ * U) * D1) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D1 * D1) * Uᴴ := by rw [hUtU, Matrix.mul_one]
      _ = U * diagonal (fun j => (((hH.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
          congr 2; simp only [D1, diagonal_mul_diagonal]; ext i j; simp only [Matrix.diagonal_apply]
          split_ifs with h
          · subst h; rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (hc.trans (heig i)).le]
          · rfl

private theorem invSqrt_trace_le {D : ℕ} {H_q : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hH : IsQuatHerm H_q) {c : ℝ} (hc : 0 < c)
    (heig : ∀ k : Fin (2 * D), c < hH.isHermitian.eigenvalues k)
    {R : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hR2 : chiMat R * chiMat R =
      (hH.isHermitian.eigenvectorUnitary : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ) *
        diagonal (fun j => (((hH.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ)) *
        (hH.isHermitian.eigenvectorUnitary : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ)ᴴ)
    {A : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ} (hA : A.PosSemidef) :
    (chiMat R * A * chiMat R).trace.re ≤ c⁻¹ * A.trace.re := by
  let U : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ :=
    (hH.isHermitian.eigenvectorUnitary : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ)
  obtain ⟨_, hUUt, _, _⟩ := chiMat_spectral hH
  have hdiff :
      (((c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ) - chiMat R * chiMat R) =
      U * diagonal (fun j => (((c⁻¹ - (hH.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
    rw [hR2]
    conv_lhs => rw [show (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ) = U * diagonal (fun _ => 1) * Uᴴ
      from by rw [diagonal_one, Matrix.mul_one, hUUt]]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun j _ => by push_cast; ring
  have hpsd_diff : (((c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ) -
      chiMat R * chiMat R).PosSemidef := by
    rw [hdiff]
    have hd : (diagonal fun j : Fin (2 * D) =>
        ((c⁻¹ - (hH.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun j => by
        rw [Complex.le_def]; simp [(inv_lt_inv₀ (hc.trans (heig j)) hc).mpr (heig j) |>.le]
    simpa [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same U
  have htr_nn := hA.trace_mul_nonneg hpsd_diff
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_one, ← Matrix.mul_assoc, Complex.le_def] at htr_nn
  simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at htr_nn
  have hcyc : (chiMat R * A * chiMat R).trace = (A * chiMat R * chiMat R).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm (chiMat R) (A * chiMat R), Matrix.mul_assoc]
  rw [hcyc]; linarith [htr_nn.1]

/-- Polynomial Lagrange-interpolated quaternionic inverse square root: given `IsQuatHerm H_q`
with all symplectic eigenvalues exceeding `c > 0`, produces `R` with `IsQuatHerm R`, `χ(R) ≻ 0`,
`χ(R) χ(H_q) χ(R) = 1`, and trace-contraction `Re Tr(χ(R) A χ(R)) ≤ c⁻¹ Re Tr A`. -/
theorem exists_quat_inv_sqrt {D : ℕ} {H_q : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hH : IsQuatHerm H_q) {c : ℝ} (hc : 0 < c)
    (heig : ∀ k : Fin (2 * D), c < hH.isHermitian.eigenvalues k) :
    ∃ R : Matrix (Fin D) (Fin D) (Quaternion ℝ),
      IsQuatHerm R ∧ (chiMat R).PosDef ∧ chiMat R * chiMat H_q * chiMat R = 1 ∧
      ∀ A : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ, A.PosSemidef →
        (chiMat R * A * chiMat R).trace.re ≤ c⁻¹ * A.trace.re := by
  classical
  let S_lam : Finset ℝ := Finset.image hH.isHermitian.eigenvalues Finset.univ
  let p : Polynomial ℝ := Lagrange.interpolate S_lam id (fun val => (Real.sqrt val)⁻¹)
  let R := evalRealPoly p H_q
  let U : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ :=
    (hH.isHermitian.eigenvectorUnitary : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ)
  obtain ⟨_, _, _, hinj⟩ := chiMat_spectral hH
  have hp_val (j : Fin (2 * D)) :
      p.eval (hH.isHermitian.eigenvalues j) = (Real.sqrt (hH.isHermitian.eigenvalues j))⁻¹ :=
    Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (mem_image_of_mem _ (mem_univ j))
  have hR_spec : chiMat R =
      U * diagonal (fun j => (((Real.sqrt (hH.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    rw [chiMat_evalRealPoly_eq hH p]
    congr 2; ext a b; simp only [Matrix.diagonal_apply]; split_ifs with h
    · subst h; rw [hp_val a]
    · rfl
  have hR_pd : (chiMat R).PosDef := by
    rw [hR_spec]
    have hd : (diagonal fun j : Fin (2 * D) =>
        (((Real.sqrt (hH.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ)).PosDef :=
      Matrix.posDef_diagonal_iff.mpr fun j => by
        rw [Complex.lt_def]; simp [Real.sqrt_pos.mpr (hc.trans (heig j))]
    simpa [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same hinj
  obtain ⟨hR_sq, hR2⟩ := invSqrt_conj_mul_eq hH hc heig hR_spec
  exact ⟨R, isQuatHerm_evalRealPoly p hH, hR_pd, hR_sq, fun _ hA =>
    invSqrt_trace_le hH hc heig hR2 hA⟩

end QuatInvSqrtWhitening

end Cslib.RealMatrixSigning
