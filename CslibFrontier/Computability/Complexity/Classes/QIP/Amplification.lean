/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Parallel Repetition and Error Reduction for 3-Message QIP

This module proves exact parallel repetition for arbitrary 3-message finite-dimensional quantum
interactive proof verifiers ([KitaevWatrous2000], [Watrous2008]):
running `k` independent copies of a 3-message verifier `V` in parallel and accepting iff all `k`
copies accept (`Cslib.Quantum.parallelRepeatVerifier`) remains strictly a 3-message protocol,
preserves perfect completeness `1`, and drives soundness exponentially to `s ^ k` against
arbitrary entangled provers.

## Main definitions

* `Cslib.Quantum.kronPow`: `k`-fold Kronecker power of a square matrix on `Fin k → ι`.
* `Cslib.Quantum.parallelRepeatVerifier`: `k`-fold parallel AND repetition of a 3-message verifier.
* `Cslib.Quantum.parallelRepeatProver`: `k`-fold tensor product of a 3-message unitary prover.

## Main results

* `Cslib.Quantum.qip3_parallel_completeness`: `k`-fold parallel repetition achieves completeness
  at least `c ^ k` (preserving perfect completeness `1`).
* `Cslib.Quantum.qip3_parallel_soundness`: `k`-fold parallel repetition achieves soundness at most
  `s ^ k` against arbitrary entangled provers.
* `Cslib.Quantum.qip3_parallel_amplification`: combined completeness-1 and exponential soundness
  amplification theorem in 3 messages.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
-/

public section

namespace Cslib.Quantum

open Finset Matrix
open scoped Kronecker InnerProductSpace ComplexOrder

section MatrixSpectralHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem hermitian_dotProduct_im_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x : ι → ℂ) : (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
  have hconj : (starRingEnd ℂ) (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, map_sum, map_mul, Complex.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hij := congrFun (congrFun hA.eq i) j
    simp only [conjTranspose_apply, Complex.star_def] at hij
    rw [hij]
    ring
  exact Complex.conj_eq_iff_im.mp hconj

omit [DecidableEq ι] in
private theorem hermitian_star_mulVec_dotProduct {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (x y : ι → ℂ) : star (H *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (H *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hij := congrFun (congrFun hH.eq i) j
  simp only [conjTranspose_apply] at hij
  rw [hij]
  ring

omit [DecidableEq ι] in
private theorem posSemidef_of_re_dotProduct_nonneg {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hquad : ∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) : A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA, fun x => Complex.nonneg_iff.mpr ⟨hquad x, (hermitian_dotProduct_im_zero hA x).symm⟩⟩

omit [DecidableEq ι] in
private theorem posDef_of_re_dotProduct_pos {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hquad : ∀ x : ι → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ (A *ᵥ x)).re) : A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA, fun x hx =>
    Complex.pos_iff.mpr ⟨hquad x hx, (hermitian_dotProduct_im_zero hA x).symm⟩⟩

omit [DecidableEq ι] in
private theorem re_dotProduct_self_nonneg (x : ι → ℂ) : 0 ≤ (star x ⬝ᵥ x).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact sq_nonneg _

omit [DecidableEq ι] in
private theorem re_dotProduct_self_pos {x : ι → ℂ} (hx : x ≠ 0) : 0 < (star x ⬝ᵥ x).re := by
  have hex : ∃ i, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  obtain ⟨i, hi⟩ := hex
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, mem_univ i, ?_⟩
  · rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact sq_nonneg _
  · rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr hi)

/-- Functional calculus `f(A) = U diag(f(λ_i)) Uᴴ` of a Hermitian matrix `A`. -/
private noncomputable def spectralMap {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    Matrix ι ι ℂ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
    diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
    (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ

private theorem spectralMap_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (spectralMap hA f).IsHermitian := by
  unfold spectralMap
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  congr 2
  ext i j
  simp only [conjTranspose_apply, diagonal_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Ne.symm h]

private theorem spectralMap_mul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    spectralMap hA f * spectralMap hA g = spectralMap hA (fun x => f x * g x) := by
  unfold spectralMap
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hU1 : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  calc U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ *
        (U * diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) * Uᴴ)
      = U * (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
          diagonal (fun i => (g (hA.eigenvalues i) : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
    _ = U * diagonal (fun i => ((f (hA.eigenvalues i) * g (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
        rw [diagonal_mul_diagonal]
        congr 2
        congr 1
        ext i
        rw [Complex.ofReal_mul]

private theorem spectralMap_id {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    spectralMap hA id = A := by
  unfold spectralMap
  conv_rhs => rw [hA.spectral_theorem]
  simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]

private theorem spectralMap_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    spectralMap hA (fun _ => 1) = 1 := by
  unfold spectralMap
  dsimp only
  have hd : diagonal (fun _ : ι => (1 : ℂ)) = 1 := by
    ext i j
    simp [diagonal_apply, Matrix.one_apply]
  rw [Complex.ofReal_one, hd, Matrix.mul_one, ← star_eq_conjTranspose]
  exact Unitary.coe_mul_star_self hA.eigenvectorUnitary

private theorem spectralMap_congr {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    spectralMap hA f = spectralMap hA g := by
  unfold spectralMap
  congr 2
  congr 1
  ext i
  rw [h i]

/-- Positive semidefinite square root of a PSD matrix via spectral diagonalization. -/
private noncomputable def psdSqrt {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : Matrix ι ι ℂ :=
  spectralMap hA.isHermitian Real.sqrt

private theorem psdSqrt_isHermitian {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (psdSqrt hA).IsHermitian :=
  spectralMap_isHermitian hA.isHermitian Real.sqrt

private theorem psdSqrt_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    psdSqrt hA * psdSqrt hA = A := by
  rw [psdSqrt, spectralMap_mul,
    spectralMap_congr hA.isHermitian (g := id)
      (fun i => Real.mul_self_sqrt (hA.eigenvalues_nonneg i)),
    spectralMap_id]

omit [Fintype ι] [DecidableEq ι] in
/-- Entrywise Cauchy–Schwarz bound for any PSD matrix: `‖A i j‖ ≤ √(A i i).re * √(A j j).re`. -/
private theorem psd_entry_norm_le [Finite ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i j : ι) :
    ‖A i j‖ ≤ Real.sqrt (A i i).re * Real.sqrt (A j j).re := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let R := psdSqrt hA
  have hRR : Rᴴ * R = A := by
    rw [(psdSqrt_isHermitian hA).eq, psdSqrt_mul_self]
  let col (idx : ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 fun k => R k idx
  have hinner : ⟪col i, col j⟫_ℂ = A i j := by
    have h := congrFun (congrFun hRR i) j
    rw [← h]
    simp only [PiLp.inner_apply, RCLike.inner_apply, col, Matrix.mul_apply, conjTranspose_apply,
      Complex.star_def, mul_comm]
  have hnorm_sq (idx : ι) : ‖col idx‖ ^ 2 = (A idx idx).re := by
    have h := congrArg Complex.re (congrFun (congrFun hRR idx) idx)
    rw [EuclideanSpace.norm_sq_eq, ← h, Matrix.mul_apply, Complex.re_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [col, conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  calc ‖A i j‖ = ‖⟪col i, col j⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖col i‖ * ‖col j‖ := norm_inner_le_norm (col i) (col j)
    _ = Real.sqrt (A i i).re * Real.sqrt (A j j).re := by
      rw [← hnorm_sq i, ← hnorm_sq j, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Inverse of a positive definite matrix via spectral diagonalization. -/
private noncomputable def posDefInv {A : Matrix ι ι ℂ} (hA : A.PosDef) : Matrix ι ι ℂ :=
  spectralMap hA.isHermitian (·⁻¹)

/-- Inverse square root of a positive definite matrix via spectral diagonalization. -/
private noncomputable def posDefInvSqrt {A : Matrix ι ι ℂ} (hA : A.PosDef) : Matrix ι ι ℂ :=
  spectralMap hA.isHermitian (fun x => (Real.sqrt x)⁻¹)

private theorem posDefInvSqrt_isHermitian {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    (posDefInvSqrt hA).IsHermitian :=
  spectralMap_isHermitian hA.isHermitian _

private theorem posDefInv_isHermitian {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    (posDefInv hA).IsHermitian :=
  spectralMap_isHermitian hA.isHermitian _

private theorem posDefInv_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    (posDefInv hA).PosDef := by
  let U : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  refine posDef_of_re_dotProduct_pos (posDefInv_isHermitian hA) fun x hx => ?_
  let y : ι → ℂ := Uᴴ *ᵥ x
  have hy_ne : y ≠ 0 := by
    intro h0
    apply hx
    have h1 := congrArg (U *ᵥ ·) h0
    simp only [y, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have hquad :
      star x ⬝ᵥ (posDefInv hA *ᵥ x) =
        ∑ i : ι, (((hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ) * (star (y i) * y i) := by
    have h1 : star x ⬝ᵥ (posDefInv hA *ᵥ x) =
        star y ⬝ᵥ (diagonal (fun i => (((hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) *ᵥ y) := by
      unfold posDefInv spectralMap
      change star x ⬝ᵥ ((U * diagonal _ * Uᴴ) *ᵥ x) = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      dsimp only [y]
      rw [dotProduct_mulVec, show star x ᵥ* U = star (Uᴴ *ᵥ x) by
        ext i
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, conjTranspose_apply, star_sum,
          star_mul', mul_comm]]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    refine sum_congr rfl fun i _ => by ring
  rw [hquad, Complex.re_sum]
  have hex : ∃ i, y i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy_ne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, mem_univ i₀, ?_⟩
  · rw [Complex.star_def, mul_comm (starRingEnd ℂ (y i)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.mpr (hA.eigenvalues_pos i).le) (sq_nonneg _)
  · rw [Complex.star_def, mul_comm (starRingEnd ℂ (y i₀)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (inv_pos.mpr (hA.eigenvalues_pos i₀)) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))

private theorem posDefInv_mul_self {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    posDefInv hA * A = 1 := by
  conv_lhs => arg 2; rw [← spectralMap_id hA.isHermitian]
  rw [posDefInv, spectralMap_mul,
    spectralMap_congr hA.isHermitian (g := fun _ => 1)
      (fun i => inv_mul_cancel₀ (hA.eigenvalues_pos i).ne'),
    spectralMap_one]

private theorem posDefInvSqrt_mul_self {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    posDefInvSqrt hA * posDefInvSqrt hA = posDefInv hA := by
  rw [posDefInvSqrt, posDefInv, spectralMap_mul]
  exact spectralMap_congr hA.isHermitian (g := (·⁻¹)) fun i => by
    rw [← mul_inv, Real.mul_self_sqrt (hA.eigenvalues_pos i).le]

private theorem psdSqrt_mul_posDefInvSqrt {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    psdSqrt hA.posSemidef * posDefInvSqrt hA = 1 := by
  rw [psdSqrt, posDefInvSqrt, spectralMap_mul,
    spectralMap_congr hA.isHermitian (g := fun _ => 1)
      (fun i => mul_inv_cancel₀ (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne'),
    spectralMap_one]

omit [Fintype ι] in
/-- `A + ε • 1` is positive definite whenever `A` is positive semidefinite and `0 < ε`. -/
private theorem posDef_add_smul_one [Finite ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    (A + (ε : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  have : Fintype ι := Fintype.ofFinite ι
  have hherm : (A + (ε : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
    refine hA.isHermitian.add ?_
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  refine posDef_of_re_dotProduct_pos hherm fun x hx => ?_
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  have hAnn : 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re :=
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x)).1
  have hxpos : 0 < (star x ⬝ᵥ x).re := re_dotProduct_self_pos hx
  nlinarith

omit [DecidableEq ι] in
/-- Trace of the product of two PSD matrices has nonnegative real part. -/
private theorem re_trace_mul_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  let SA := psdSqrt hA
  let SB := psdSqrt hB
  have hAB : (A * B).trace = ((SA * SB)ᴴ * (SA * SB)).trace := by
    calc (A * B).trace = (A * (SB * SB)).trace := by rw [psdSqrt_mul_self hB]
      _ = (SB * (A * SB)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (SB * ((SA * SA) * SB)).trace := by rw [psdSqrt_mul_self hA]
      _ = ((SB * SA) * (SA * SB)).trace := by simp only [Matrix.mul_assoc]
      _ = ((SA * SB)ᴴ * (SA * SB)).trace := by
          rw [conjTranspose_mul, (psdSqrt_isHermitian hA).eq, (psdSqrt_isHermitian hB).eq]
  rw [hAB, Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have h0 := (Matrix.posSemidef_conjTranspose_mul_self (SA * SB)).diag_nonneg (i := i)
  exact (Complex.nonneg_iff.mp h0).1

end MatrixSpectralHelpers

section KronPow

/-- The `k`-fold Kronecker power `A^{⊗ k}` acting on `Fin k → ι`. -/
@[expose] def kronPow {ι : Type*} (A : Matrix ι ι ℂ) (k : ℕ) :
    Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  fun x y => ∏ i : Fin k, A (x i) (y i)

@[simp] theorem kronPow_apply {ι : Type*} (A : Matrix ι ι ℂ) (k : ℕ) (x y : Fin k → ι) :
    kronPow A k x y = ∏ i : Fin k, A (x i) (y i) := rfl

theorem kronPow_one {ι : Type*} [DecidableEq ι] (k : ℕ) :
    kronPow (1 : Matrix ι ι ℂ) k = 1 := by
  ext x y
  simp only [kronPow_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ i, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

theorem kronPow_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (k : ℕ) :
    kronPow (A * B) k = kronPow A k * kronPow B k := by
  ext x y
  simp only [kronPow_apply, Matrix.mul_apply, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

theorem kronPow_conjTranspose {ι : Type*} (A : Matrix ι ι ℂ) (k : ℕ) :
    (kronPow A k)ᴴ = kronPow Aᴴ k := by
  ext x y
  simp only [conjTranspose_apply, kronPow_apply, star_prod]

theorem kronPow_smul {ι : Type*} (c : ℂ) (A : Matrix ι ι ℂ) (k : ℕ) :
    kronPow (c • A) k = c ^ k • kronPow A k := by
  ext x y
  simp only [kronPow_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem kronPow_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (k : ℕ) :
    kronPow U k ∈ unitaryGroup (Fin k → ι) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, kronPow_conjTranspose, ← kronPow_mul]
  have h1 : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  rw [h1, kronPow_one]

/-- The `k`-fold Kronecker power of a unitary matrix. -/
@[expose] def kronPowUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (k : ℕ) : unitaryGroup (Fin k → ι) ℂ :=
  ⟨kronPow (U : Matrix ι ι ℂ) k, kronPow_mem_unitaryGroup U.property k⟩

theorem kronPow_posSemidef {ι : Type*} [Finite ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (k : ℕ) :
    (kronPow A k).PosSemidef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hsq : kronPow A k = (kronPow (psdSqrt hA) k)ᴴ * kronPow (psdSqrt hA) k := by
    rw [kronPow_conjTranspose, (psdSqrt_isHermitian hA).eq, ← kronPow_mul, psdSqrt_mul_self]
  rw [hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Operator monotonicity of `k`-fold Kronecker power on positive semidefinite matrices:
if `0 ≤ A` and `0 ≤ B - A`, then `0 ≤ B^{⊗ k} - A^{⊗ k}`. -/
theorem kronPow_sub_posSemidef {ι : Type*} [Finite ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) (k : ℕ) :
    (kronPow B k - kronPow A k).PosSemidef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hB : B.PosSemidef := by
    have : B = A + (B - A) := by abel
    rw [this]
    exact hA.add hBA
  let factor (j : Fin k) (i : Fin k) : Matrix ι ι ℂ :=
    if i.val < j.val then A else if i = j then B - A else B
  let term (j : Fin k) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
    fun x y => ∏ i : Fin k, factor j i (x i) (y i)
  have hterm_psd (j : Fin k) : (term j).PosSemidef := by
    let sfactor (i : Fin k) : Matrix ι ι ℂ :=
      if i.val < j.val then psdSqrt hA else if i = j then psdSqrt hBA else psdSqrt hB
    let S : Matrix (Fin k → ι) (Fin k → ι) ℂ := fun x y => ∏ i : Fin k, sfactor i (x i) (y i)
    have hS : term j = Sᴴ * S := by
      ext x y
      change (∏ i, factor j i (x i) (y i)) = (Sᴴ * S) x y
      rw [Matrix.mul_apply]
      have hS_conj (a b : Fin k → ι) : Sᴴ a b = ∏ i : Fin k, star (sfactor i (b i) (a i)) := by
        rw [conjTranspose_apply]
        exact star_prod _ _
      have hprod :
          (∑ z : Fin k → ι, Sᴴ x z * S z y) =
          ∏ i : Fin k, ∑ w : ι, star (sfactor i w (x i)) * sfactor i w (y i) := by
        simp_rw [hS_conj]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
      rw [hprod]
      refine Finset.prod_congr rfl fun i _ => ?_
      change factor j i (x i) (y i) = ((sfactor i)ᴴ * sfactor i) (x i) (y i)
      dsimp only [factor, sfactor]
      split_ifs
      · rw [(psdSqrt_isHermitian hA).eq, psdSqrt_mul_self]
      · rw [(psdSqrt_isHermitian hBA).eq, psdSqrt_mul_self]
      · rw [(psdSqrt_isHermitian hB).eq, psdSqrt_mul_self]
    rw [hS]
    exact Matrix.posSemidef_conjTranspose_mul_self S
  have htele : kronPow B k - kronPow A k = ∑ j : Fin k, term j := by
    ext x y
    have hsum_apply : (∑ j : Fin k, term j) x y = ∑ j : Fin k, term j x y := by
      simp only [Matrix.sum_apply]
    rw [Matrix.sub_apply, kronPow_apply, kronPow_apply, hsum_apply]
    let a : Fin k → ℂ := fun i => A (x i) (y i)
    let b : Fin k → ℂ := fun i => B (x i) (y i)
    have hterm_eq (j : Fin k) :
        term j x y =
          ∏ i : Fin k, if i.val < j.val then a i else if i = j then b i - a i else b i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [factor, a, b]
      split_ifs <;> rfl
    simp_rw [hterm_eq]
    have hgen : ∀ (n : ℕ) (a b : Fin n → ℂ),
        (∏ i : Fin n, b i) - (∏ i : Fin n, a i) =
          ∑ j : Fin n, ∏ i : Fin n,
            if i.val < j.val then a i else if i = j then b i - a i else b i := by
      intro n
      induction n with
      | zero => intro a b; simp
      | succ n ih =>
        intro a b
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
        have hhead :
            (∏ i : Fin (n + 1),
              if i.val < (0 : Fin (n + 1)).val then a i
              else if i = 0 then b i - a i else b i) =
            (b 0 - a 0) * ∏ i : Fin n, b i.succ := by
          rw [Fin.prod_univ_succ]
          simp [Fin.succ_ne_zero]
        have htail (j : Fin n) :
            (∏ i : Fin (n + 1),
              if i.val < j.succ.val then a i
              else if i = j.succ then b i - a i else b i) =
            a 0 * ∏ i : Fin n,
              if i.val < j.val then a i.succ
              else if i = j then b i.succ - a i.succ else b i.succ := by
          rw [Fin.prod_univ_succ]
          simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte,
            Nat.add_lt_add_iff_right, Fin.succ_inj]
        rw [hhead]
        simp_rw [htail, ← Finset.mul_sum, ← ih (fun i => a i.succ) (fun i => b i.succ)]
        ring
    exact hgen k a b
  rw [htele]
  exact posSemidef_sum _ fun j _ => hterm_psd j

/-- `k`-fold tensor product of a state vector `ψ : EuclideanSpace ℂ ι`. -/
@[expose] noncomputable def tensorPowVec {ι : Type*} (k : ℕ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin k → ι) :=
  WithLp.toLp 2 fun x => ∏ i : Fin k, ψ.ofLp (x i)

@[simp] theorem tensorPowVec_apply {ι : Type*} (k : ℕ) (ψ : EuclideanSpace ℂ ι) (x : Fin k → ι) :
    (tensorPowVec k ψ).ofLp x = ∏ i : Fin k, ψ.ofLp (x i) := rfl

theorem norm_sq_tensorPowVec {ι : Type*} [Fintype ι] (k : ℕ) (ψ : EuclideanSpace ℂ ι) :
    ‖tensorPowVec k ψ‖ ^ 2 = (‖ψ‖ ^ 2) ^ k := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [tensorPowVec_apply, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (x : ι) => ‖ψ.ofLp x‖ ^ 2), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem norm_tensorPowVec {ι : Type*} [Fintype ι] (k : ℕ) (ψ : EuclideanSpace ℂ ι) :
    ‖tensorPowVec k ψ‖ = ‖ψ‖ ^ k := by
  have h := norm_sq_tensorPowVec k ψ
  rw [← pow_mul, mul_comm 2 k, pow_mul] at h
  exact (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) k) two_ne_zero).mp h

end KronPow

section ParallelRepeatDefinition

variable {VReg MReg PReg : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  [Fintype PReg] [DecidableEq PReg]

/-- Canonical equivalence `(Fin k → α × β) ≃ (Fin k → α) × (Fin k → β)`. -/
@[expose] def zipEquiv (α β : Type*) (k : ℕ) :
    (Fin k → α × β) ≃ (Fin k → α) × (Fin k → β) where
  toFun f := (fun i => (f i).fst, fun i => (f i).snd)
  invFun p i := (p.fst i, p.snd i)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem zipEquiv_apply (α β : Type*) (k : ℕ) (f : Fin k → α × β) :
    zipEquiv α β k f = (fun i => (f i).fst, fun i => (f i).snd) := rfl

@[simp] theorem zipEquiv_symm_apply (α β : Type*) (k : ℕ)
    (p : (Fin k → α) × (Fin k → β)) (i : Fin k) :
    (zipEquiv α β k).symm p i = (p.fst i, p.snd i) := rfl

/-- The `k`-fold parallel AND repetition of a 3-message verifier `V`. It stays strictly in
3 messages (`m = 3`) and accepts iff all `k` copies simultaneously accept. -/
@[expose] noncomputable def parallelRepeatVerifier (V : QIPVerifier 3 VReg MReg) (k : ℕ) :
    QIPVerifier 3 (Fin k → VReg) (Fin k → MReg) where
  v0 := fun _ => V.v0
  m0 := fun _ => V.m0
  acc := univ.filter fun v => ∀ i : Fin k, v i ∈ V.acc
  step j := reindexUnitary (zipEquiv VReg MReg k) (kronPowUnitary (V.step j) k)

/-- The `k`-fold tensor-product unitary prover for `parallelRepeatVerifier V k`. -/
@[expose] noncomputable def parallelRepeatProver {V : QIPVerifier 3 VReg MReg}
    (P : UnitaryProver V PReg) (k : ℕ) :
    UnitaryProver (parallelRepeatVerifier V k) (Fin k → PReg) where
  p0 := fun _ => P.p0
  initState := reindexVec (zipEquiv MReg PReg k) (tensorPowVec k P.initState)
  norm_initState := by
    rw [LinearIsometryEquiv.norm_map, norm_tensorPowVec, P.norm_initState, one_pow]
  turn j := reindexUnitary (zipEquiv MReg PReg k) (kronPowUnitary (P.turn j) k)

private theorem sum_prod_zipEquiv {α β : Type*} [Fintype α] [Fintype β] (k : ℕ)
    (f g : Fin k → α × β → ℂ) :
    (∑ x : (Fin k → α) × (Fin k → β),
      (∏ i : Fin k, f i (x.fst i, x.snd i)) * (∏ i : Fin k, g i (x.fst i, x.snd i))) =
    ∏ i : Fin k, ∑ ab : α × β, f i ab * g i ab := by
  rw [Fintype.prod_sum]
  refine ((zipEquiv α β k).sum_comp fun x =>
    (∏ i : Fin k, f i (x.fst i, x.snd i)) * (∏ i : Fin k, g i (x.fst i, x.snd i))).symm.trans ?_
  refine sum_congr rfl fun y _ => ?_
  rw [zipEquiv_apply, Finset.prod_mul_distrib]

private theorem unitaryLeft_kronPow_apply (U : unitaryGroup (VReg × MReg) ℂ) (k : ℕ)
    (ψ : EuclideanSpace ℂ (((Fin k → VReg) × (Fin k → MReg)) × (Fin k → PReg)))
    (φ : EuclideanSpace ℂ ((VReg × MReg) × PReg))
    (hψ : ∀ v m p, ψ.ofLp ((v, m), p) = ∏ i : Fin k, φ.ofLp ((v i, m i), p i))
    (v : Fin k → VReg) (m : Fin k → MReg) (p : Fin k → PReg) :
    (unitaryEquiv (unitaryLeft (τ := Fin k → PReg)
        (reindexUnitary (zipEquiv VReg MReg k) (kronPowUnitary U k))) ψ).ofLp ((v, m), p) =
      ∏ i : Fin k, (unitaryEquiv (unitaryLeft (τ := PReg) U) φ).ofLp ((v i, m i), p i) := by
  have hsingle (i : Fin k) :
      (unitaryEquiv (unitaryLeft (τ := PReg) U) φ).ofLp ((v i, m i), p i) =
        ∑ vm : VReg × MReg, (U : Matrix _ _ ℂ) (v i, m i) vm * φ.ofLp (vm, p i) := by
    simp only [unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
      Matrix.mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun vm _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [hsingle, ← sum_prod_zipEquiv k (fun i vm => (U : Matrix _ _ ℂ) (v i, m i) vm)
    (fun i vm => φ.ofLp (vm, p i))]
  simp only [unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
    Matrix.mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, reindexUnitary_coe, kronPowUnitary, submatrix_apply, kronPow_apply,
    zipEquiv_symm_apply]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun vm _ => ?_
  rw [Finset.sum_ite_eq, hψ]
  simp

private theorem unitaryRight_kronPow_apply (U : unitaryGroup (MReg × PReg) ℂ) (k : ℕ)
    (ψ : EuclideanSpace ℂ (((Fin k → VReg) × (Fin k → MReg)) × (Fin k → PReg)))
    (φ : EuclideanSpace ℂ ((VReg × MReg) × PReg))
    (hψ : ∀ v m p, ψ.ofLp ((v, m), p) = ∏ i : Fin k, φ.ofLp ((v i, m i), p i))
    (v : Fin k → VReg) (m : Fin k → MReg) (p : Fin k → PReg) :
    (unitaryEquiv (unitaryRight (ι := Fin k → VReg)
        (reindexUnitary (zipEquiv MReg PReg k) (kronPowUnitary U k))) ψ).ofLp ((v, m), p) =
      ∏ i : Fin k, (unitaryEquiv (unitaryRight (ι := VReg) U) φ).ofLp ((v i, m i), p i) := by
  have hsingle (i : Fin k) :
      (unitaryEquiv (unitaryRight (ι := VReg) U) φ).ofLp ((v i, m i), p i) =
        ∑ mp : MReg × PReg, (U : Matrix _ _ ℂ) (m i, p i) mp * φ.ofLp ((v i, mp.fst), mp.snd) := by
    simp only [unitaryEquiv_apply, unitaryRight, reindexUnitary_coe, kronUnitary_coe,
      OneMemClass.coe_one, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, submatrix_apply,
      kroneckerMap_apply, Matrix.one_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, mem_univ,
      ite_true]
  simp_rw [hsingle, ← sum_prod_zipEquiv k (fun i mp => (U : Matrix _ _ ℂ) (m i, p i) mp)
    (fun i mp => φ.ofLp ((v i, mp.fst), mp.snd))]
  simp only [unitaryEquiv_apply, unitaryRight, reindexUnitary_coe, kronUnitary_coe,
    OneMemClass.coe_one, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, submatrix_apply,
    kroneckerMap_apply, Matrix.one_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, mem_univ,
    ite_true, kronPowUnitary, kronPow_apply, zipEquiv_symm_apply]
  refine sum_congr rfl fun mp _ => sum_congr rfl fun p' _ => ?_
  rw [hψ]

private theorem parallelRepeatProver_finalState_apply {V : QIPVerifier 3 VReg MReg}
    (P : UnitaryProver V PReg) (k : ℕ)
    (v : Fin k → VReg) (m : Fin k → MReg) (p : Fin k → PReg) :
    (parallelRepeatProver P k).finalState.ofLp ((v, m), p) =
      ∏ i : Fin k, P.finalState.ofLp ((v i, m i), p i) := by
  have hinit (v' : Fin k → VReg) (m' : Fin k → MReg) (p' : Fin k → PReg) :
      (parallelRepeatProver P k).initVec.ofLp ((v', m'), p') =
        ∏ i : Fin k, P.initVec.ofLp ((v' i, m' i), p' i) := by
    simp only [UnitaryProver.initVec, show (3 : ℕ) % 2 = 1 by decide, ↓reduceIte,
      reindexVec_apply, prodState_apply, parallelRepeatProver, parallelRepeatVerifier,
      tensorPowVec_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, zipEquiv_symm_apply, ket_apply]
    have hket :
        (if v' = fun _ => V.v0 then (1 : ℂ) else 0) =
          ∏ i : Fin k, if v' i = V.v0 then (1 : ℂ) else 0 := by
      by_cases hv : v' = fun _ => V.v0
      · subst hv
        simp
      · rw [ite_eq_right hv]
        have hex : ∃ i, v' i ≠ V.v0 := by
          by_contra hall
          push Not at hall
          exact hv (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact (Finset.prod_eq_zero (mem_univ i) (by simp [hi])).symm
    rw [hket, ← Finset.prod_mul_distrib]
  have hstep0 (v' : Fin k → VReg) (m' : Fin k → MReg) (p' : Fin k → PReg) :
      ((parallelRepeatProver P k).stateAfter 0 (by decide)).ofLp ((v', m'), p') =
        ∏ i : Fin k, (P.stateAfter 0 (by decide)).ofLp ((v' i, m' i), p' i) :=
    unitaryLeft_kronPow_apply (V.step ⟨0, by decide⟩) k _ _ hinit v' m' p'
  have hturn (v' : Fin k → VReg) (m' : Fin k → MReg) (p' : Fin k → PReg) :
      (unitaryEquiv (unitaryRight ((parallelRepeatProver P k).turn ⟨0, by decide⟩))
          ((parallelRepeatProver P k).stateAfter 0 (by decide))).ofLp ((v', m'), p') =
        ∏ i : Fin k,
          (unitaryEquiv (unitaryRight (P.turn ⟨0, by decide⟩))
            (P.stateAfter 0 (by decide))).ofLp ((v' i, m' i), p' i) :=
    unitaryRight_kronPow_apply (P.turn ⟨0, by decide⟩) k _ _ hstep0 v' m' p'
  exact unitaryLeft_kronPow_apply (V.step ⟨1, by decide⟩) k _ _ hturn v m p

/-- Exact completeness of the `k`-fold tensor-product prover: its acceptance probability is
`P.acceptProb ^ k`. -/
theorem acceptProb_parallelRepeatProver {V : QIPVerifier 3 VReg MReg}
    (P : UnitaryProver V PReg) (k : ℕ) :
    (parallelRepeatProver P k).acceptProb = P.acceptProb ^ k := by
  unfold UnitaryProver.acceptProb acceptProbVec measureProb
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  have hlhs :
      (∑ v : Fin k → VReg, ∑ m : Fin k → MReg, ∑ p : Fin k → PReg,
        if v ∈ (parallelRepeatVerifier V k).acc then
          ‖(parallelRepeatProver P k).finalState.ofLp ((v, m), p)‖ ^ 2
        else 0) =
      ∑ v : Fin k → VReg, ∑ m : Fin k → MReg, ∑ p : Fin k → PReg,
        ∏ i : Fin k, if v i ∈ V.acc then ‖P.finalState.ofLp ((v i, m i), p i)‖ ^ 2 else 0 := by
    refine sum_congr rfl fun v _ => sum_congr rfl fun m _ => sum_congr rfl fun p _ => ?_
    rw [parallelRepeatProver_finalState_apply, norm_prod, ← Finset.prod_pow]
    by_cases hv : ∀ i : Fin k, v i ∈ V.acc
    · simp only [parallelRepeatVerifier, mem_filter, mem_univ, true_and, hv, ↓reduceIte,
        implies_true]
    · simp only [parallelRepeatVerifier, mem_filter, mem_univ, true_and, hv, ↓reduceIte]
      push Not at hv
      obtain ⟨i, hi⟩ := hv
      exact (Finset.prod_eq_zero (mem_univ i) (by simp [hi])).symm
  rw [hlhs]
  have hprod :
      (∑ v : Fin k → VReg, ∑ m : Fin k → MReg, ∑ p : Fin k → PReg,
        ∏ i : Fin k, if v i ∈ V.acc then ‖P.finalState.ofLp ((v i, m i), p i)‖ ^ 2 else 0) =
      ∏ _i : Fin k, ∑ v : VReg, ∑ m : MReg, ∑ p : PReg,
        if v ∈ V.acc then ‖P.finalState.ofLp ((v, m), p)‖ ^ 2 else 0 := by
    let f : ((VReg × MReg) × PReg) → ℝ :=
      fun x => if x.fst.fst ∈ V.acc then ‖P.finalState.ofLp x‖ ^ 2 else 0
    have hrhs : (∏ _i : Fin k, ∑ x : (VReg × MReg) × PReg, f x) =
        ∑ g : Fin k → (VReg × MReg) × PReg, ∏ i : Fin k, f (g i) :=
      Fintype.prod_sum (fun (_ : Fin k) x => f x)
    let e : (Fin k → (VReg × MReg) × PReg) ≃
        ((Fin k → VReg) × (Fin k → MReg)) × (Fin k → PReg) :=
      (zipEquiv (VReg × MReg) PReg k).trans
        (Equiv.prodCongr (zipEquiv VReg MReg k) (Equiv.refl (Fin k → PReg)))
    have h1 :
        (∑ v : Fin k → VReg, ∑ m : Fin k → MReg, ∑ p : Fin k → PReg,
          ∏ i : Fin k, if v i ∈ V.acc then ‖P.finalState.ofLp ((v i, m i), p i)‖ ^ 2 else 0) =
        ∑ y : ((Fin k → VReg) × (Fin k → MReg)) × (Fin k → PReg),
          ∏ i : Fin k, f (e.symm y i) := by
      symm
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rfl
    rw [h1, e.symm.sum_comp (fun g => ∏ i : Fin k, f (g i)), ← hrhs]
    refine Finset.prod_congr rfl fun _ _ => ?_
    simp only [Fintype.sum_prod_type, f]
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Completeness of `k`-fold parallel repetition for 3-message QIP**: if `P` achieves acceptance
probability `c ≥ 0`, then `parallelRepeatProver P k` achieves at least `c ^ k`. -/
theorem qip3_parallel_completeness {V : QIPVerifier 3 VReg MReg} [Nonempty PReg]
    {P : UnitaryProver V PReg} {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ P.acceptProb) (k : ℕ) :
    c ^ k ≤ qipUnitaryValue (parallelRepeatVerifier V k) := by
  calc c ^ k ≤ P.acceptProb ^ k := pow_le_pow_left₀ hc0 hc k
    _ = (parallelRepeatProver P k).acceptProb := (acceptProb_parallelRepeatProver P k).symm
    _ ≤ qipUnitaryValue (parallelRepeatVerifier V k) :=
      acceptProb_le_qipUnitaryValue _ (parallelRepeatProver P k)

/-- Perfect completeness `1` is preserved by `k`-fold parallel repetition. -/
theorem qip3_parallel_perfect_completeness {V : QIPVerifier 3 VReg MReg} [Nonempty PReg]
    {P : UnitaryProver V PReg} (hP : P.acceptProb = 1) (k : ℕ) :
    (parallelRepeatProver P k).acceptProb = 1 ∧
      qipUnitaryValue (parallelRepeatVerifier V k) = 1 := by
  have h1 : (parallelRepeatProver P k).acceptProb = 1 := by
    rw [acceptProb_parallelRepeatProver, hP, one_pow]
  refine ⟨h1, le_antisymm (qipUnitaryValue_le_one _) ?_⟩
  rw [← h1]
  exact acceptProb_le_qipUnitaryValue _ (parallelRepeatProver P k)

end ParallelRepeatDefinition

/-! ### SDP duality via Hahn–Banach and exact `s ^ k` parallel soundness -/

section ParallelSoundness

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- The 2×2 block matrix `[[A₁, X], [Xᴴ, A₂]]` indexed by `Bool × VReg`. -/
private def block2x2 {ι : Type*} (A₁ A₂ X : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ
  | (false, i), (false, j) => A₁ i j
  | (false, i), (true, j) => X i j
  | (true, i), (false, j) => Xᴴ i j
  | (true, i), (true, j) => A₂ i j

private theorem block2x2_add {ι : Type*} (A₁ A₂ X B₁ B₂ Y : Matrix ι ι ℂ) :
    block2x2 (A₁ + B₁) (A₂ + B₂) (X + Y) = block2x2 A₁ A₂ X + block2x2 B₁ B₂ Y := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [block2x2]

private theorem block2x2_smul {ι : Type*} (r : ℝ) (A₁ A₂ X : Matrix ι ι ℂ) :
    block2x2 ((r : ℂ) • A₁) ((r : ℂ) • A₂) ((r : ℂ) • X) = (r : ℂ) • block2x2 A₁ A₂ X := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [block2x2]

/-- For vectors `v, w : ι → ℂ`, `[[v vᴴ, v wᴴ], [w vᴴ, w wᴴ]]` is positive semidefinite. -/
private theorem posSemidef_block2x2_outer {ι : Type*} (v w : ι → ℂ) :
    (block2x2 (vecMulVec v (star v)) (vecMulVec w (star w)) (vecMulVec v (star w))).PosSemidef := by
  let z : Bool × ι → ℂ := fun p => if p.fst then w p.snd else v p.snd
  have heq : block2x2 (vecMulVec v (star v)) (vecMulVec w (star w)) (vecMulVec v (star w)) =
      vecMulVec z (star z) := by
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    cases b₁ <;> cases b₂ <;> simp [block2x2, vecMulVec_apply, conjTranspose_apply, z, mul_comm]
  rw [heq]
  exact posSemidef_vecMulVec_self_star z

/-- The channel `Φ₁(σ) = Tr_M(V_0 (|v0⟩⟨v0| ⊗ σ) V_0ᴴ)` for a 3-message verifier `V`. -/
private noncomputable def qip3Channel1 (V : QIPVerifier 3 VReg MReg)
    (σ : Matrix MReg MReg ℂ) : Matrix VReg VReg ℂ :=
  partialTraceRight
    ((V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ) *
      (pureState (ket V.v0) ⊗ₖ σ) *
      (V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ)

/-- The channel `Φ₂(τ) = Tr_M(V_1ᴴ τ V_1)` for a 3-message verifier `V`. -/
private noncomputable def qip3Channel2 (V : QIPVerifier 3 VReg MReg)
    (τ : Matrix (VReg × MReg) (VReg × MReg) ℂ) : Matrix VReg VReg ℂ :=
  partialTraceRight
    ((V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ *
      τ *
      (V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ))

private theorem isDensityMatrix_qip3Channel1 (V : QIPVerifier 3 VReg MReg)
    {σ : Matrix MReg MReg ℂ} (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (qip3Channel1 V σ) :=
  (IsDensityMatrix.conj_unitary
    ⟨(posSemidef_pureState _).kronecker hσ.posSemidef, by
      rw [Matrix.trace_kronecker, trace_pureState, norm_ket, one_pow, Complex.ofReal_one,
        one_mul, hσ.trace_eq_one]⟩
    (V.step ⟨0, by decide⟩).property).partialTraceRight

private theorem isDensityMatrix_qip3Channel2 (V : QIPVerifier 3 VReg MReg)
    {τ : Matrix (VReg × MReg) (VReg × MReg) ℂ} (hτ : IsDensityMatrix τ) :
    IsDensityMatrix (qip3Channel2 V τ) := by
  have h := hτ.conj_unitary (star (V.step ⟨1, by decide⟩)).property
  have hst : ((star (V.step ⟨1, by decide⟩) : unitaryGroup (VReg × MReg) ℂ) :
      Matrix (VReg × MReg) (VReg × MReg) ℂ) =
      (V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ :=
    star_eq_conjTranspose (V.step ⟨1, by decide⟩).val
  rw [hst, conjTranspose_conjTranspose] at h
  exact h.partialTraceRight

/-- Density matrices on `VReg × MReg` supported on `V.acc × MReg`. -/
private def IsAcceptingDensity (V : QIPVerifier 3 VReg MReg)
    (τ : Matrix (VReg × MReg) (VReg × MReg) ℂ) : Prop :=
  IsDensityMatrix τ ∧
    (projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)) * τ *
      (projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)) = τ

/-- Image `K₁` of `Φ₁` on density matrices of `MReg`. -/
private def qip3StateSet1 (V : QIPVerifier 3 VReg MReg) : Set (Matrix VReg VReg ℂ) :=
  {ρ | ∃ σ : Matrix MReg MReg ℂ, IsDensityMatrix σ ∧ qip3Channel1 V σ = ρ}

/-- Image `K₂` of `Φ₂` on accepting density matrices of `VReg × MReg`. -/
private def qip3StateSet2 (V : QIPVerifier 3 VReg MReg) : Set (Matrix VReg VReg ℂ) :=
  {ρ | ∃ τ : Matrix (VReg × MReg) (VReg × MReg) ℂ, IsAcceptingDensity V τ ∧ qip3Channel2 V τ = ρ}

/-- Canonical purification of a density matrix `ρ` on `ℂ^ι` into a unit vector on `ℂ^{ι × ι}`
whose right partial trace equals `ρ`. -/
private theorem density_purification {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ ψ : EuclideanSpace ℂ (ι × ι), ‖ψ‖ = 1 ∧ partialTraceRight (pureState ψ) = ρ := by
  classical
  let S := psdSqrt hρ.posSemidef
  have hSS : S * Sᴴ = ρ := by
    rw [(psdSqrt_isHermitian hρ.posSemidef).eq, psdSqrt_mul_self]
  let ψ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun p => S p.fst p.snd
  have hpt : partialTraceRight (pureState ψ) = ρ := by
    ext i j
    have h := congrFun (congrFun hSS i) j
    simpa [partialTraceRight_apply, pureState_apply, ψ, Matrix.mul_apply,
      conjTranspose_apply] using h
  have hnorm : ‖ψ‖ = 1 := by
    have htr : (pureState ψ).trace = 1 := by
      rw [← trace_partialTraceRight, hpt, hρ.trace_eq_one]
    rw [trace_pureState] at htr
    have hsq : ‖ψ‖ ^ 2 = (1 : ℝ) ^ 2 := by
      simpa only [one_pow] using Complex.ofReal_eq_one.mp htr
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp hsq
  exact ⟨ψ, hnorm, hpt⟩

/-- Embed a bipartite vector `u` on `ι × α` into `ι × β` by padding an ancilla `γ` in basis state
`c` along an equivalence `e : β ≃ α × γ`. -/
private noncomputable def padRightAncilla {ι α β γ : Type*} [DecidableEq γ]
    (e : β ≃ α × γ) (c : γ) (u : EuclideanSpace ℂ (ι × α)) : EuclideanSpace ℂ (ι × β) :=
  WithLp.toLp 2 fun x => if (e x.snd).snd = c then u.ofLp (x.fst, (e x.snd).fst) else 0

private theorem sum_padRightAncilla_eq {α β γ : Type*}
    [Fintype α] [Fintype β] [Finite γ] [DecidableEq γ]
    (e : β ≃ α × γ) (c : γ) (f : α → ℂ) :
    (∑ b : β, if (e b).snd = c then f (e b).fst else 0) = ∑ a : α, f a := by
  have : Fintype γ := Fintype.ofFinite γ
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single c]
  · refine sum_congr rfl fun a _ => by simp
  · intro g _ hg
    exact Finset.sum_eq_zero fun a _ => by simp [hg]
  · exact fun h => absurd (mem_univ _) h

private theorem partialTraceRight_padRightAncilla {ι α β γ : Type*}
    [Fintype α] [Fintype β] [Finite γ] [DecidableEq γ]
    (e : β ≃ α × γ) (c : γ) (u : EuclideanSpace ℂ (ι × α)) :
    partialTraceRight (pureState (padRightAncilla e c u)) = partialTraceRight (pureState u) := by
  ext v₁ v₂
  simp only [partialTraceRight_apply, pureState_apply, padRightAncilla]
  have hmul (b : β) :
      (if (e b).snd = c then u.ofLp (v₁, (e b).fst) else 0) *
        star (if (e b).snd = c then u.ofLp (v₂, (e b).fst) else 0) =
      if (e b).snd = c then u.ofLp (v₁, (e b).fst) * star (u.ofLp (v₂, (e b).fst)) else 0 := by
    split_ifs <;> simp
  simp_rw [hmul]
  exact sum_padRightAncilla_eq e c fun a => u.ofLp (v₁, a) * star (u.ofLp (v₂, a))

private theorem inner_padRightAncilla {ι α β γ : Type*}
    [Fintype ι] [Fintype α] [Fintype β] [Finite γ] [DecidableEq γ]
    (e : β ≃ α × γ) (c : γ) (u₁ u₂ : EuclideanSpace ℂ (ι × α)) :
    ⟪padRightAncilla e c u₁, padRightAncilla e c u₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp only [RCLike.inner_apply, padRightAncilla]
  have hmul (b : β) :
      (if (e b).snd = c then u₂.ofLp (v, (e b).fst) else 0) *
        (starRingEnd ℂ) (if (e b).snd = c then u₁.ofLp (v, (e b).fst) else 0) =
      if (e b).snd = c then u₂.ofLp (v, (e b).fst) * (starRingEnd ℂ) (u₁.ofLp (v, (e b).fst))
        else 0 := by
    split_ifs <;> simp
  simp_rw [hmul]
  exact sum_padRightAncilla_eq e c fun a =>
    u₂.ofLp (v, a) * (starRingEnd ℂ) (u₁.ofLp (v, a))

private theorem norm_padRightAncilla {ι α β γ : Type*}
    [Fintype ι] [Fintype α] [Fintype β] [Finite γ] [DecidableEq γ]
    (e : β ≃ α × γ) (c : γ) (u : EuclideanSpace ℂ (ι × α)) :
    ‖padRightAncilla e c u‖ = ‖u‖ := by
  have h := inner_padRightAncilla e c u u
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖padRightAncilla e c u‖ ^ 2 = ‖u‖ ^ 2 := by
    exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

private theorem partialTraceRight_qip3_initStep {Anc : Type*} [Fintype Anc] [DecidableEq Anc]
    (V : QIPVerifier 3 VReg MReg) (σ : Matrix MReg MReg ℂ)
    (init : EuclideanSpace ℂ (MReg × Anc))
    (hinit : partialTraceRight (pureState init) = σ) :
    let φ_joint : EuclideanSpace ℂ ((VReg × MReg) × Anc) :=
      unitaryEquiv (unitaryLeft (V.step ⟨0, by decide⟩))
        (reindexVec (Equiv.prodAssoc VReg MReg _).symm (prodState (ket V.v0) init))
    partialTraceRight (pureState (reindexVec (Equiv.prodAssoc VReg MReg _) φ_joint)) =
      qip3Channel1 V σ := by
  intro φ_joint
  have hpt : partialTraceRight (pureState φ_joint) =
      (V.step ⟨0, by decide⟩ : Matrix _ _ ℂ) * (pureState (ket V.v0) ⊗ₖ σ) *
        (V.step ⟨0, by decide⟩ : Matrix _ _ ℂ)ᴴ := by
    rw [show pureState φ_joint =
        (unitaryLeft (τ := Anc) (V.step ⟨0, by decide⟩) : Matrix _ _ ℂ) *
          pureState (reindexVec (Equiv.prodAssoc VReg MReg _).symm (prodState (ket V.v0) init)) *
          (unitaryLeft (τ := Anc) (V.step ⟨0, by decide⟩) : Matrix _ _ ℂ)ᴴ from
      unitaryEquiv_pureState _ _]
    rw [unitaryLeft, kronUnitary_coe, OneMemClass.coe_one, conjTranspose_kronecker,
      conjTranspose_one, partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul]
    congr 2
    ext ⟨v₁, m₁⟩ ⟨v₂, m₂⟩
    have hpt_init := congrFun (congrFun hinit m₁) m₂
    simp only [partialTraceRight_apply, pureState_apply, reindexVec_apply, prodState_apply,
      kroneckerMap_apply, Equiv.symm_symm, Equiv.prodAssoc_apply] at hpt_init ⊢
    rw [← hpt_init, Finset.mul_sum]
    exact sum_congr rfl fun r _ => by
      simp only [star_mul']
      ring
  ext v₁ v₂
  have hre :
      partialTraceRight (pureState (reindexVec (Equiv.prodAssoc VReg MReg _) φ_joint)) v₁ v₂ =
      partialTraceRight (partialTraceRight (pureState φ_joint)) v₁ v₂ := by
    simp only [partialTraceRight_apply, pureState_apply, reindexVec_apply,
      Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type]
  rw [hre, hpt]
  rfl

private theorem partialTraceRight_qip3_finalInvStep {Anc : Type*} [Fintype Anc] [DecidableEq Anc]
    (V : QIPVerifier 3 VReg MReg) (τ : Matrix (VReg × MReg) (VReg × MReg) ℂ)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × Anc))
    (hψ : partialTraceRight (pureState ψ) = τ) :
    let φ_joint : EuclideanSpace ℂ ((VReg × MReg) × Anc) :=
      unitaryEquiv (unitaryLeft (star (V.step ⟨1, by decide⟩))) ψ
    partialTraceRight (pureState (reindexVec (Equiv.prodAssoc VReg MReg _) φ_joint)) =
      qip3Channel2 V τ := by
  intro φ_joint
  have hpt : partialTraceRight (pureState φ_joint) =
      (V.step ⟨1, by decide⟩ : Matrix _ _ ℂ)ᴴ * τ * (V.step ⟨1, by decide⟩ : Matrix _ _ ℂ) := by
    rw [show pureState φ_joint =
        (unitaryLeft (τ := Anc) (star (V.step ⟨1, by decide⟩)) : Matrix _ _ ℂ) *
          pureState ψ *
          (unitaryLeft (τ := Anc) (star (V.step ⟨1, by decide⟩)) : Matrix _ _ ℂ)ᴴ from
      unitaryEquiv_pureState _ _]
    have hstar : ((star (V.step ⟨1, by decide⟩) : unitaryGroup (VReg × MReg) ℂ) :
        Matrix (VReg × MReg) (VReg × MReg) ℂ) =
        (V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ :=
      star_eq_conjTranspose (V.step ⟨1, by decide⟩).val
    rw [unitaryLeft, kronUnitary_coe, OneMemClass.coe_one, conjTranspose_kronecker,
      conjTranspose_one, partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul,
      hstar, conjTranspose_conjTranspose, hψ]
  ext v₁ v₂
  have hre : partialTraceRight
        (pureState (reindexVec (Equiv.prodAssoc VReg MReg _) φ_joint)) v₁ v₂ =
      partialTraceRight (partialTraceRight (pureState φ_joint)) v₁ v₂ := by
    simp only [partialTraceRight_apply, pureState_apply, reindexVec_apply,
      Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type]
  rw [hre, hpt]
  rfl

/-- Extract coupled purifications `(u₁, u₂)` with marginals `(ρ₁, ρ₂)` and overlap
`⟪u₂, u₁⟫ = Tr(X)` from a PSD 2×2 block matrix `[[ρ₁, X], [Xᴴ, ρ₂]]`. -/
private theorem block2x2_purification {ι : Type*} [Fintype ι]
    {ρ₁ ρ₂ X : Matrix ι ι ℂ} (hblk : (block2x2 ρ₁ ρ₂ X).PosSemidef) :
    ∃ u₁ u₂ : EuclideanSpace ℂ (ι × (Bool × ι)),
      partialTraceRight (pureState u₁) = ρ₁ ∧
      partialTraceRight (pureState u₂) = ρ₂ ∧
      ⟪u₂, u₁⟫_ℂ = X.trace := by
  classical
  let R := psdSqrt hblk
  have hRR : R * Rᴴ = block2x2 ρ₁ ρ₂ X := by
    rw [(psdSqrt_isHermitian hblk).eq, psdSqrt_mul_self]
  refine ⟨WithLp.toLp 2 fun p => R (false, p.fst) p.snd,
    WithLp.toLp 2 fun p => R (true, p.fst) p.snd, ?_, ?_, ?_⟩
  · ext v₁ v₂
    simpa [partialTraceRight_apply, pureState_apply, Matrix.mul_apply, conjTranspose_apply,
      block2x2] using congrFun (congrFun hRR (false, v₁)) (false, v₂)
  · ext v₁ v₂
    simpa [partialTraceRight_apply, pureState_apply, Matrix.mul_apply, conjTranspose_apply,
      block2x2] using congrFun (congrFun hRR (true, v₁)) (true, v₂)
  · rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.trace]
    refine sum_congr rfl fun v _ => ?_
    simpa [RCLike.inner_apply, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      block2x2, Complex.star_def, mul_comm] using congrFun (congrFun hRR (false, v)) (true, v)

/-- If `ψτ` purifies a density `τ` supported on the accepting subspace `V.acc`, then the inner
product of `ψτ` with any prover's final state is bounded in norm by `√(P.acceptProb)`. -/
private theorem norm_inner_le_sqrt_acceptProb {Anc : Type*} [Fintype Anc] [DecidableEq Anc]
    (V : QIPVerifier 3 VReg MReg) (P : UnitaryProver V Anc)
    {τ : Matrix (VReg × MReg) (VReg × MReg) ℂ}
    (hτ_acc : (projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)) * τ *
        (projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)) = τ)
    {ψτ : EuclideanSpace ℂ ((VReg × MReg) × Anc)} (hψτ_norm : ‖ψτ‖ = 1)
    (hψτ_pt : partialTraceRight (pureState ψτ) = τ) :
    ‖⟪ψτ, P.finalState⟫_ℂ‖ ≤ Real.sqrt P.acceptProb := by
  let accVec : EuclideanSpace ℂ ((VReg × MReg) × Anc) :=
    WithLp.toLp 2 fun x => if x.fst.fst ∈ V.acc then P.finalState.ofLp x else 0
  have hacc_inner : ⟪ψτ, accVec⟫_ℂ = ⟪ψτ, P.finalState⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, accVec]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x.fst.fst ∈ V.acc
    · simp [hx]
    · simp only [hx, ↓reduceIte, zero_mul]
      have hdiag : τ x.fst x.fst = 0 := by
        have h := congrFun (congrFun hτ_acc x.fst) x.fst
        simp only [Matrix.mul_apply, kroneckerMap_apply, projSubset, diagonal_apply,
          Matrix.one_apply, hx, ↓reduceIte, zero_mul, ite_self, Finset.sum_const_zero] at h
        exact h.symm
      have hsum0 : ∑ r : Anc, ‖ψτ.ofLp (x.fst, r)‖ ^ 2 = 0 := by
        have h := congrFun (congrFun hψτ_pt x.fst) x.fst
        rw [hdiag] at h
        simp only [partialTraceRight_apply, pureState_apply, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum] at h
        exact Complex.ofReal_eq_zero.mp h
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0
        x.snd (mem_univ _)
      simp [norm_eq_zero.mp (sq_eq_zero_iff.mp h0)]
  have hacc_norm_sq : ‖accVec‖ ^ 2 = P.acceptProb := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold UnitaryProver.acceptProb acceptProbVec measureProb
    rw [Finset.sum_filter]
    refine sum_congr rfl fun x _ => by
      dsimp only [accVec]
      split_ifs <;> simp
  have hcs := norm_inner_le_norm (𝕜 := ℂ) ψτ accVec
  rw [hacc_inner, hψτ_norm, one_mul] at hcs
  exact hcs.trans (by rw [← Real.sqrt_sq (norm_nonneg accVec), hacc_norm_sq])

/-- **Primal feasibility bound**: if `qipUnitaryValue V ≤ s`, then any PSD block matrix
`[[ρ₁, X], [Xᴴ, ρ₂]]` with `ρ₁ ∈ K₁` and `ρ₂ ∈ K₂` satisfies `Re Tr(X) ≤ √s`. -/
private theorem re_trace_le_sqrt_of_block_posSemidef (V : QIPVerifier 3 VReg MReg)
    {s : ℝ} (hs : qipUnitaryValue V ≤ s)
    {ρ₁ ρ₂ X : Matrix VReg VReg ℂ}
    (hρ₁ : ρ₁ ∈ qip3StateSet1 V) (hρ₂ : ρ₂ ∈ qip3StateSet2 V)
    (hblk : (block2x2 ρ₁ ρ₂ X).PosSemidef) :
    X.trace.re ≤ Real.sqrt s := by
  obtain ⟨σ, hσ, rfl⟩ := hρ₁
  obtain ⟨τ, ⟨hτ, hτ_acc⟩, rfl⟩ := hρ₂
  obtain ⟨u₁, u₂, hu₁_pt, hu₂_pt, hu_inner⟩ := block2x2_purification hblk
  obtain ⟨ψσ, hψσ_norm, hψσ_pt⟩ := density_purification hσ
  obtain ⟨ψτ, hψτ_norm, hψτ_pt⟩ := density_purification hτ
  let Anc := (Bool × VReg) × MReg × (VReg × MReg)
  let q0 : Bool × VReg := (false, V.v0)
  let p0 : Anc := (q0, V.m0, (V.v0, V.m0))
  have : Nonempty Anc := ⟨p0⟩
  let eU : MReg × Anc ≃ (Bool × VReg) × (MReg × MReg × (VReg × MReg)) :=
    { toFun := fun x => (x.snd.fst, (x.fst, x.snd.snd))
      invFun := fun y => (y.snd.fst, (y.fst, y.snd.snd))
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e1 : Anc ≃ MReg × ((Bool × VReg) × (VReg × MReg)) :=
    { toFun := fun x => (x.snd.fst, (x.fst, x.snd.snd))
      invFun := fun y => (y.snd.fst, (y.fst, y.snd.snd))
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e2 : Anc ≃ (VReg × MReg) × ((Bool × VReg) × MReg) :=
    { toFun := fun x => (x.snd.snd, (x.fst, x.snd.fst))
      invFun := fun y => (y.snd.fst, (y.snd.snd, y.fst))
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let embedU := padRightAncilla (ι := VReg) eU (V.m0, V.m0, (V.v0, V.m0))
  let init₁ : EuclideanSpace ℂ (MReg × Anc) := padRightAncilla e1 (q0, (V.v0, V.m0)) ψσ
  let ψτ_emb : EuclideanSpace ℂ ((VReg × MReg) × Anc) := padRightAncilla e2 (q0, V.m0) ψτ
  let φ₁_joint : EuclideanSpace ℂ ((VReg × MReg) × Anc) :=
    unitaryEquiv (unitaryLeft (V.step ⟨0, by decide⟩))
      (reindexVec (Equiv.prodAssoc VReg MReg _).symm (prodState (ket V.v0) init₁))
  let φ₁ := reindexVec (Equiv.prodAssoc VReg MReg _) φ₁_joint
  let φ₂_joint : EuclideanSpace ℂ ((VReg × MReg) × Anc) :=
    unitaryEquiv (unitaryLeft (star (V.step ⟨1, by decide⟩))) ψτ_emb
  let φ₂ := reindexVec (Equiv.prodAssoc VReg MReg _) φ₂_joint
  have hφ₁_pt := partialTraceRight_qip3_initStep V σ init₁
    (by rw [partialTraceRight_padRightAncilla, hψσ_pt])
  have hφ₂_pt := partialTraceRight_qip3_finalInvStep V τ ψτ_emb
    (by rw [partialTraceRight_padRightAncilla, hψτ_pt])
  obtain ⟨U₁m, hU₁m, hU₁⟩ := exists_localUnitary_of_partialTraceRight_eq φ₁ (embedU u₁)
    (by rw [hφ₁_pt, partialTraceRight_padRightAncilla, hu₁_pt])
  obtain ⟨U₂m, hU₂m, hU₂⟩ := exists_localUnitary_of_partialTraceRight_eq (embedU u₂) φ₂
    (by rw [partialTraceRight_padRightAncilla, hu₂_pt, hφ₂_pt])
  let U₁ : unitaryGroup (MReg × Anc) ℂ := ⟨U₁m, hU₁m⟩
  let U₂ : unitaryGroup (MReg × Anc) ℂ := ⟨U₂m, hU₂m⟩
  change unitaryEquiv (kronUnitary (1 : unitaryGroup VReg ℂ) U₁) φ₁ = embedU u₁ at hU₁
  change unitaryEquiv (kronUnitary (1 : unitaryGroup VReg ℂ) U₂) (embedU u₂) = φ₂ at hU₂
  let P : UnitaryProver V Anc :=
    { p0 := p0, initState := init₁, norm_initState := by rw [norm_padRightAncilla, hψσ_norm]
      turn := fun _ => U₂ * U₁ }
  have hP_inner : ⟪ψτ_emb, P.finalState⟫_ℂ = X.trace := by
    have hadj : ⟪ψτ_emb, P.finalState⟫_ℂ =
        ⟪φ₂_joint, unitaryEquiv (unitaryRight (U₂ * U₁)) φ₁_joint⟫_ℂ := by
      have h := (unitaryEquiv (unitaryLeft (τ := Anc) (V.step ⟨1, by decide⟩))).inner_map_map
        φ₂_joint (unitaryEquiv (unitaryRight (U₂ * U₁)) φ₁_joint)
      have hcancel : unitaryEquiv (unitaryLeft (τ := Anc) (V.step ⟨1, by decide⟩)) φ₂_joint =
          ψτ_emb := by
        dsimp only [φ₂_joint]
        rw [← unitaryLeft_star, unitaryEquiv_star_eq_symm, LinearIsometryEquiv.apply_symm_apply]
      rwa [hcancel] at h
    have hre_inner : ⟪φ₂_joint, unitaryEquiv (unitaryRight (U₂ * U₁)) φ₁_joint⟫_ℂ =
        ⟪φ₂, unitaryEquiv (kronUnitary (1 : unitaryGroup VReg ℂ) (U₂ * U₁)) φ₁⟫_ℂ := by
      rw [← (reindexVec (Equiv.prodAssoc VReg MReg Anc)).inner_map_map]
      congr 1
      dsimp only [φ₁, unitaryRight]
      rw [unitaryEquiv_reindexUnitary]
      ext ⟨v, mp⟩
      simp only [reindexVec_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
        Equiv.prodAssoc_symm_apply]
      congr 1
    rw [hadj, hre_inner, show kronUnitary (1 : unitaryGroup VReg ℂ) (U₂ * U₁) =
        kronUnitary (1 : unitaryGroup VReg ℂ) U₂ * kronUnitary 1 U₁ by
          rw [← kronUnitary_mul, mul_one]]
    change ⟪φ₂, unitaryEquiv (kronUnitary 1 U₂ * kronUnitary 1 U₁) φ₁⟫_ℂ = X.trace
    rw [unitaryEquiv_mul, hU₁, ← hU₂, LinearIsometryEquiv.inner_map_map, inner_padRightAncilla,
      hu_inner]
  have hle := norm_inner_le_sqrt_acceptProb V P hτ_acc (ψτ := ψτ_emb)
    (by rw [norm_padRightAncilla, hψτ_norm])
    (by rw [partialTraceRight_padRightAncilla, hψτ_pt])
  rw [hP_inner] at hle
  exact ((Complex.re_le_norm X.trace).trans hle).trans
    (Real.sqrt_le_sqrt ((acceptProb_le_qipUnitaryValue V P).trans hs))

/-- Continuity of a finite sum of continuous functions into a topological additive monoid. -/
private theorem continuous_finset_sum' {α β M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset β) {f : β → α → M}
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun a => ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert b s hb ih =>
    have heq : (fun a => ∑ x ∈ insert b s, f x a) = fun a => f b a + ∑ x ∈ s, f x a := by
      funext a; exact Finset.sum_insert hb
    rw [heq]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- Closedness of the set of PSD matrices in `ι → ι → ℂ`. -/
private theorem isClosed_posSemidef {ι : Type*} [Finite ι] :
    IsClosed {A : ι → ι → ℂ | (Matrix.of A).PosSemidef} := by
  have : Fintype ι := Fintype.ofFinite ι
  have hchar : {A : ι → ι → ℂ | (Matrix.of A).PosSemidef} =
      (⋂ (i : ι) (j : ι), {A : ι → ι → ℂ | star (A j i) = A i j}) ∩
      (⋂ (x : ι → ℂ),
        {A : ι → ι → ℂ | 0 ≤ (star x ⬝ᵥ (Matrix.of A *ᵥ x)).re} ∩
        {A : ι → ι → ℂ | 0 = (star x ⬝ᵥ (Matrix.of A *ᵥ x)).im}) := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨hherm, hquad⟩
      exact ⟨fun i j => congrFun (congrFun hherm.eq i) j,
        fun x => Complex.nonneg_iff.mp (hquad x)⟩
    · rintro ⟨hherm, hquad⟩
      exact ⟨by ext i j; exact hherm i j, fun x => Complex.nonneg_iff.mpr (hquad x)⟩
  rw [hchar]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact isClosed_eq (continuous_star.comp ((continuous_apply i).comp (continuous_apply j)))
      ((continuous_apply j).comp (continuous_apply i))
  · refine isClosed_iInter fun x => ?_
    have hquad_cont : Continuous (fun A : ι → ι → ℂ => star x ⬝ᵥ (Matrix.of A *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
      exact continuous_finset_sum' _ fun i _ =>
        continuous_const.mul <| continuous_finset_sum' _ fun j _ =>
          Continuous.mul (f := fun A : ι → ι → ℂ => A i j)
            ((continuous_apply j).comp (continuous_apply i)) continuous_const
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hquad_cont)).inter
      (isClosed_eq continuous_const (Complex.continuous_im.comp hquad_cont))

/-- Compactness of the set of density matrices in `ι → ι → ℂ`. -/
private theorem isCompact_densityMatrices {ι : Type*} [Fintype ι] :
    IsCompact {ρ : ι → ι → ℂ | IsDensityMatrix (Matrix.of ρ)} := by
  have htr : IsClosed {ρ : ι → ι → ℂ | (Matrix.of ρ).trace = 1} := by
    have hcont : Continuous (fun ρ : ι → ι → ℂ => (Matrix.of ρ).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      exact continuous_finset_sum' _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact isClosed_eq hcont continuous_const
  have hclosed : IsClosed {ρ : ι → ι → ℂ | IsDensityMatrix (Matrix.of ρ)} := by
    have heq : {ρ : ι → ι → ℂ | IsDensityMatrix (Matrix.of ρ)} =
        {ρ : ι → ι → ℂ | (Matrix.of ρ).PosSemidef} ∩
        {ρ : ι → ι → ℂ | (Matrix.of ρ).trace = 1} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h => ⟨h.posSemidef, h.trace_eq_one⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    rw [heq]
    exact isClosed_posSemidef.inter htr
  have hsub : {ρ : ι → ι → ℂ | IsDensityMatrix (Matrix.of ρ)} ⊆ Metric.closedBall 0 1 := by
    intro ρ hρ
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    have hdiag_nonneg (k : ι) : 0 ≤ (ρ k k).re :=
      (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := k))).1
    have hdiag_le (k : ι) : (ρ k k).re ≤ 1 := by
      have hsum : ∑ l : ι, (ρ l l).re = 1 := by
        have h1 := congrArg Complex.re hρ.trace_eq_one
        rw [Matrix.trace, Complex.re_sum, Complex.one_re] at h1
        exact h1
      calc (ρ k k).re ≤ ∑ l : ι, (ρ l l).re :=
            Finset.single_le_sum (fun l _ => hdiag_nonneg l) (mem_univ k)
        _ = 1 := hsum
    calc ‖ρ i j‖ ≤ Real.sqrt (ρ i i).re * Real.sqrt (ρ j j).re :=
          psd_entry_norm_le hρ.posSemidef i j
      _ ≤ 1 * 1 := mul_le_mul (Real.sqrt_le_one.mpr (hdiag_le i))
          (Real.sqrt_le_one.mpr (hdiag_le j)) (Real.sqrt_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  exact (isCompact_closedBall (0 : ι → ι → ℂ) 1).of_isClosed_subset hclosed hsub

/-- Real linear functional on `ι → ι → ℂ` represented as `Re Tr(Y * A)` on Hermitian matrices. -/
private noncomputable def rieszHermitian {ι : Type*} [DecidableEq ι]
    (g : (ι → ι → ℂ) →ₗ[ℝ] ℝ) : Matrix ι ι ℂ :=
  fun i j =>
    (((g (Matrix.single j i (1 : ℂ)) + g (Matrix.single i j (1 : ℂ))) / 2 : ℝ) : ℂ) +
      Complex.I *
        (((g (Matrix.single i j Complex.I) - g (Matrix.single j i Complex.I)) / 2 : ℝ) : ℂ)

private theorem rieszHermitian_isHermitian {ι : Type*} [DecidableEq ι]
    (g : (ι → ι → ℂ) →ₗ[ℝ] ℝ) : (rieszHermitian g).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, rieszHermitian, star_add, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem re_trace_rieszHermitian_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ι → ℂ) →ₗ[ℝ] ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (rieszHermitian g * A).trace.re = g (fun i j => A i j) := by
  have hdecomp : (fun i j => A i j) =
      ∑ i : ι, ∑ j : ι,
        ((A i j).re • (fun a b => Matrix.single i j (1 : ℂ) a b) +
         (A i j).im • (fun a b => Matrix.single i j Complex.I a b)) := by
    funext i j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [Matrix.single, Complex.re_add_im]
      · intro j' _ hj'
        simp [Matrix.single, hj']
      · intro h; exact absurd (mem_univ j) h
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun j' _ => by
        simp [Matrix.single, hi']
    · intro h; exact absurd (mem_univ i) h
  have hgA : g (fun i j => A i j) =
      ∑ i : ι, ∑ j : ι,
        ((A i j).re * g (fun a b => Matrix.single i j (1 : ℂ) a b) +
         (A i j).im * g (fun a b => Matrix.single i j Complex.I a b)) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
  have hsym (i j : ι) : (A j i).re = (A i j).re ∧ (A j i).im = -(A i j).im := by
    have h := congrFun (congrFun hA.eq j) i
    simp only [conjTranspose_apply, Complex.star_def] at h
    exact ⟨by rw [← h, Complex.conj_re], by rw [← h, Complex.conj_im]⟩
  rw [hgA, Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  have hterm (i j : ι) :
      (rieszHermitian g i j * A j i).re =
        ((g (Matrix.single j i 1) + g (Matrix.single i j 1)) / 2) * (A i j).re +
        ((g (Matrix.single i j Complex.I) - g (Matrix.single j i Complex.I)) / 2) * (A i j).im := by
    have hre_ji := (hsym i j).1
    have him_ji := (hsym i j).2
    simp only [rieszHermitian, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      add_zero, zero_add, one_mul, hre_ji, him_ji, sub_zero]
    ring
  simp_rw [hterm]
  have hswap1 :
      ∑ i : ι, ∑ j : ι, g (Matrix.single j i (1 : ℂ)) * (A i j).re =
      ∑ i : ι, ∑ j : ι, g (Matrix.single i j (1 : ℂ)) * (A i j).re := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [(hsym i j).1]
  have hswap2 :
      ∑ i : ι, ∑ j : ι, g (Matrix.single j i Complex.I) * (A i j).im =
      -(∑ i : ι, ∑ j : ι, g (Matrix.single i j Complex.I) * (A i j).im) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [(hsym i j).2]; ring
  have hsplit :
      (∑ i : ι, ∑ j : ι,
        ((g (Matrix.single j i 1) + g (Matrix.single i j 1)) / 2 * (A i j).re +
         (g (Matrix.single i j Complex.I) - g (Matrix.single j i Complex.I)) / 2 * (A i j).im)) =
      (∑ i : ι, ∑ j : ι, g (Matrix.single j i 1) * (A i j).re +
       ∑ i : ι, ∑ j : ι, g (Matrix.single i j 1) * (A i j).re) / 2 +
      (∑ i : ι, ∑ j : ι, g (Matrix.single i j Complex.I) * (A i j).im -
       ∑ i : ι, ∑ j : ι, g (Matrix.single j i Complex.I) * (A i j).im) / 2 := by
    simp only [Finset.sum_add_distrib, add_div, sub_div, add_mul, sub_mul, div_mul_eq_mul_div,
      Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [hsplit, hswap1, hswap2]
  have hrhs :
      (∑ i : ι, ∑ j : ι,
        ((A i j).re * g (fun a b => Matrix.single i j (1 : ℂ) a b) +
         (A i j).im * g (fun a b => Matrix.single i j Complex.I a b))) =
      (∑ i : ι, ∑ j : ι, g (Matrix.single i j 1) * (A i j).re) +
      (∑ i : ι, ∑ j : ι, g (Matrix.single i j Complex.I) * (A i j).im) := by
    simp only [Finset.sum_add_distrib, mul_comm]
  rw [hrhs]
  ring

/-- Cone of triples `(A₁, A₂, t)` admitting an off-diagonal block `X` with `[[A₁, X], [Xᴴ, A₂]] ≥ 0`
and `t ≤ Re Tr(X)`. -/
private def qip3BlockCone (VReg : Type*) [Fintype VReg] :
    Set ((VReg → VReg → ℂ) × (VReg → VReg → ℂ) × ℝ) :=
  {p | ∃ X : Matrix VReg VReg ℂ,
    (block2x2 (Matrix.of p.fst) (Matrix.of p.snd.fst) X).PosSemidef ∧ p.snd.snd ≤ X.trace.re}

omit [DecidableEq VReg] in
private theorem convex_qip3BlockCone : Convex ℝ (qip3BlockCone VReg) := by
  rintro ⟨A₁, A₂, t⟩ ⟨X, hX, ht⟩ ⟨B₁, B₂, u⟩ ⟨Y, hY, hu⟩ a b ha hb _
  refine ⟨(a : ℂ) • X + (b : ℂ) • Y, ?_, ?_⟩
  · change (block2x2 ((a : ℂ) • Matrix.of A₁ + (b : ℂ) • Matrix.of B₁)
      ((a : ℂ) • Matrix.of A₂ + (b : ℂ) • Matrix.of B₂)
      ((a : ℂ) • X + (b : ℂ) • Y)).PosSemidef
    rw [block2x2_add, block2x2_smul, block2x2_smul]
    exact (hX.smul (Complex.zero_le_real.mpr ha)).add (hY.smul (Complex.zero_le_real.mpr hb))
  · change a * t + b * u ≤ ((a : ℂ) • X + (b : ℂ) • Y).trace.re
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith

omit [DecidableEq VReg] in
private theorem isClosed_qip3BlockCone : IsClosed (qip3BlockCone VReg) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq p hseq htend
  choose Xseq hXpsd hXt using hseq
  have hA1_tend : Filter.Tendsto (fun n => (seq n).fst) Filter.atTop (nhds p.fst) :=
    continuous_fst.continuousAt.tendsto.comp htend
  have hA2_tend : Filter.Tendsto (fun n => (seq n).snd.fst) Filter.atTop (nhds p.snd.fst) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp htend
  have ht_tend : Filter.Tendsto (fun n => (seq n).snd.snd) Filter.atTop (nhds p.snd.snd) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp htend
  have hbdd {f : ℕ → VReg → VReg → ℂ} {y : VReg → VReg → ℂ}
      (hf : Filter.Tendsto f Filter.atTop (nhds y)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖f n‖ ≤ M := by
    obtain ⟨C', hC'⟩ := (hf.cauchySeq.isBounded_range).subset_closedBall 0
    refine ⟨max C' 0, le_max_right _ _, fun n => ?_⟩
    have hmem := hC' ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  obtain ⟨M₁, -, hM₁⟩ := hbdd hA1_tend
  obtain ⟨M₂, -, hM₂⟩ := hbdd hA2_tend
  let M : ℝ := Real.sqrt M₁ * Real.sqrt M₂
  have hM0 : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hX_mem (n : ℕ) : (fun i j => Xseq n i j) ∈ Metric.closedBall (0 : VReg → VReg → ℂ) M := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM0]
    intro i
    rw [pi_norm_le_iff_of_nonneg hM0]
    intro j
    have hle := psd_entry_norm_le (hXpsd n) (false, i) (true, j)
    simp only [block2x2, Matrix.of_apply] at hle
    have hi1 : ((seq n).fst i i).re ≤ M₁ :=
      (Complex.re_le_norm _).trans ((norm_le_pi_norm _ i).trans
        ((norm_le_pi_norm _ i).trans (hM₁ n)))
    have hj2 : ((seq n).snd.fst j j).re ≤ M₂ :=
      (Complex.re_le_norm _).trans ((norm_le_pi_norm _ j).trans
        ((norm_le_pi_norm _ j).trans (hM₂ n)))
    exact hle.trans (mul_le_mul (Real.sqrt_le_sqrt hi1) (Real.sqrt_le_sqrt hj2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  obtain ⟨Xlim, -, φ, hφ_mono, hX_tend⟩ :=
    (isCompact_closedBall (0 : VReg → VReg → ℂ) M).tendsto_subseq hX_mem
  refine ⟨Matrix.of Xlim, ?_, ?_⟩
  · have hblk_cont :
        Continuous (fun q : (VReg → VReg → ℂ) × (VReg → VReg → ℂ) × (VReg → VReg → ℂ) =>
          (fun (p₁ p₂ : Bool × VReg) =>
            block2x2 (Matrix.of q.fst) (Matrix.of q.snd.fst) (Matrix.of q.snd.snd) p₁ p₂)) := by
      refine continuous_pi fun ⟨b₁, i⟩ => continuous_pi fun ⟨b₂, j⟩ => ?_
      cases b₁ <;> cases b₂
      · exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
      · exact (continuous_apply j).comp
          ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
      · exact continuous_star.comp ((continuous_apply i).comp
          ((continuous_apply j).comp (continuous_snd.comp continuous_snd)))
      · exact (continuous_apply j).comp
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    have hsub_tend := (hA1_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds
      ((hA2_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds hX_tend)
    exact isClosed_posSemidef.mem_of_tendsto (hblk_cont.continuousAt.tendsto.comp hsub_tend)
      (Filter.Eventually.of_forall fun n => hXpsd (φ n))
  · have htr_cont : Continuous (fun X : VReg → VReg → ℂ => (Matrix.of X).trace.re) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.re_sum]
      exact continuous_finset_sum' _ fun i _ =>
        Complex.continuous_re.comp ((continuous_apply i).comp (continuous_apply i))
    exact le_of_tendsto_of_tendsto (ht_tend.comp hφ_mono.tendsto_atTop)
      (htr_cont.continuousAt.tendsto.comp hX_tend)
      (Filter.Eventually.of_forall fun n => hXt (φ n))

private theorem convex_qip3StateSet1 (V : QIPVerifier 3 VReg MReg) :
    Convex ℝ {ρ : VReg → VReg → ℂ | Matrix.of ρ ∈ qip3StateSet1 V} := by
  rintro ρ₁ ⟨σ₁, hσ₁, h1⟩ ρ₂ ⟨σ₂, hσ₂, h2⟩ a b ha hb hab
  refine ⟨(a : ℂ) • σ₁ + (b : ℂ) • σ₂,
    ⟨(hσ₁.posSemidef.smul (Complex.zero_le_real.mpr ha)).add
        (hσ₂.posSemidef.smul (Complex.zero_le_real.mpr hb)), by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hσ₁.trace_eq_one,
        hσ₂.trace_eq_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add,
        hab, Complex.ofReal_one]⟩, ?_⟩
  simp only [qip3Channel1, kronecker_add, kronecker_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, partialTraceRight_add, partialTraceRight_smul]
  rw [← qip3Channel1, ← qip3Channel1, h1, h2]
  rfl

private theorem convex_qip3StateSet2 (V : QIPVerifier 3 VReg MReg) :
    Convex ℝ {ρ : VReg → VReg → ℂ | Matrix.of ρ ∈ qip3StateSet2 V} := by
  rintro ρ₁ ⟨τ₁, ⟨hτ₁, hacc₁⟩, h1⟩ ρ₂ ⟨τ₂, ⟨hτ₂, hacc₂⟩, h2⟩ a b ha hb hab
  refine ⟨(a : ℂ) • τ₁ + (b : ℂ) • τ₂,
    ⟨⟨(hτ₁.posSemidef.smul (Complex.zero_le_real.mpr ha)).add
        (hτ₂.posSemidef.smul (Complex.zero_le_real.mpr hb)), by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hτ₁.trace_eq_one,
        hτ₂.trace_eq_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add,
        hab, Complex.ofReal_one]⟩, by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hacc₁, hacc₂]⟩,
    ?_⟩
  simp only [qip3Channel2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    partialTraceRight_add, partialTraceRight_smul]
  rw [← qip3Channel2, ← qip3Channel2, h1, h2]
  rfl

private theorem isCompact_qip3StateSet1 (V : QIPVerifier 3 VReg MReg) :
    IsCompact {ρ : VReg → VReg → ℂ | Matrix.of ρ ∈ qip3StateSet1 V} := by
  have himg : {ρ : VReg → VReg → ℂ | Matrix.of ρ ∈ qip3StateSet1 V} =
      (fun σ : MReg → MReg → ℂ => (qip3Channel1 V (Matrix.of σ) : VReg → VReg → ℂ)) ''
        {σ : MReg → MReg → ℂ | IsDensityMatrix (Matrix.of σ)} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, qip3StateSet1]
    exact ⟨fun ⟨σ, hσ, h⟩ => ⟨σ, hσ, h⟩, fun ⟨σ, hσ, h⟩ => ⟨Matrix.of σ, hσ, h⟩⟩
  rw [himg]
  refine isCompact_densityMatrices.image (continuous_pi fun v₁ => continuous_pi fun v₂ => ?_)
  simp only [qip3Channel1, partialTraceRight_apply, Matrix.mul_apply, kroneckerMap_apply,
    Matrix.of_apply]
  refine continuous_finset_sum' _ fun m _ => continuous_finset_sum' _ fun x₂ _ => ?_
  exact Continuous.mul (continuous_finset_sum' _ fun (x₁ : VReg × MReg) _ =>
    continuous_const.mul (continuous_const.mul
      ((continuous_apply x₂.snd).comp (continuous_apply x₁.snd)))) continuous_const

private theorem isCompact_qip3StateSet2 (V : QIPVerifier 3 VReg MReg) :
    IsCompact {ρ : VReg → VReg → ℂ | Matrix.of ρ ∈ qip3StateSet2 V} := by
  have hacc_closed :
      IsClosed {τ : (VReg × MReg) → (VReg × MReg) → ℂ |
        (projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)) * Matrix.of τ *
          (projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)) = Matrix.of τ} := by
    have hcont : Continuous (fun τ : (VReg × MReg) → (VReg × MReg) → ℂ =>
        (((projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)) * Matrix.of τ *
          (projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ))) :
            (VReg × MReg) → (VReg × MReg) → ℂ)) := by
      refine continuous_pi fun x₁ => continuous_pi fun x₂ => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply]
      refine continuous_finset_sum' _ fun y₂ _ => ?_
      exact Continuous.mul (continuous_finset_sum' _ fun y₁ _ =>
        continuous_const.mul ((continuous_apply y₂).comp (continuous_apply y₁))) continuous_const
    exact isClosed_eq hcont continuous_id
  have hdom_comp : IsCompact {τ : (VReg × MReg) → (VReg × MReg) → ℂ |
      IsAcceptingDensity V (Matrix.of τ)} :=
    isCompact_densityMatrices.inter_right hacc_closed
  have himg : {ρ : VReg → VReg → ℂ | Matrix.of ρ ∈ qip3StateSet2 V} =
      (fun τ : (VReg × MReg) → (VReg × MReg) → ℂ =>
        (qip3Channel2 V (Matrix.of τ) : VReg → VReg → ℂ)) ''
        {τ : (VReg × MReg) → (VReg × MReg) → ℂ | IsAcceptingDensity V (Matrix.of τ)} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, qip3StateSet2]
    exact ⟨fun ⟨τ, hτ, h⟩ => ⟨τ, hτ, h⟩, fun ⟨τ, hτ, h⟩ => ⟨Matrix.of τ, hτ, h⟩⟩
  rw [himg]
  refine hdom_comp.image (continuous_pi fun v₁ => continuous_pi fun v₂ => ?_)
  simp only [qip3Channel2, partialTraceRight_apply, Matrix.mul_apply, Matrix.of_apply]
  refine continuous_finset_sum' _ fun m _ => continuous_finset_sum' _ fun x₂ _ => ?_
  exact Continuous.mul (continuous_finset_sum' _ fun x₁ _ =>
    continuous_const.mul ((continuous_apply x₂).comp (continuous_apply x₁))) continuous_const

/-- Extract positive semidefinite Riesz weights `(W₁, W₂, α)` representing a real linear functional
that is nonpositive on `qip3BlockCone VReg`. -/
private theorem block2x2_zero {ι : Type*} :
    block2x2 (0 : Matrix ι ι ℂ) 0 0 = 0 := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [block2x2]

omit [DecidableEq VReg] in
private theorem riesz_of_blockCone_functional
    (f : ((VReg → VReg → ℂ) × (VReg → VReg → ℂ) × ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ a ∈ qip3BlockCone VReg, f a ≤ 0) :
    ∃ (W₁ W₂ : Matrix VReg VReg ℂ) (α : ℝ),
      W₁.PosSemidef ∧ W₂.PosSemidef ∧ 0 ≤ α ∧
      (∀ {A₁ A₂ : VReg → VReg → ℂ},
        (Matrix.of A₁).IsHermitian → (Matrix.of A₂).IsHermitian → ∀ t : ℝ,
        f (A₁, A₂, t) = α * t - (W₁ * Matrix.of A₁).trace.re - (W₂ * Matrix.of A₂).trace.re) ∧
      (∀ x y : VReg → ℂ,
        α * (star y ⬝ᵥ x).re ≤ (star x ⬝ᵥ (W₁ *ᵥ x)).re + (star y ⬝ᵥ (W₂ *ᵥ y)).re) := by
  classical
  let g₁ : (VReg → VReg → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun A => -f (A, 0, 0)
      map_add' := fun A B => by
        rw [show (A + B, (0 : VReg → VReg → ℂ), (0 : ℝ)) = (A, 0, 0) + (B, 0, 0) by ext <;> simp,
          map_add]
        ring
      map_smul' := fun r A => by
        rw [show (r • A, (0 : VReg → VReg → ℂ), (0 : ℝ)) = r • (A, 0, 0) by ext <;> simp,
          map_smul, smul_eq_mul]
        simp }
  let g₂ : (VReg → VReg → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun B => -f (0, B, 0)
      map_add' := fun A B => by
        rw [show ((0 : VReg → VReg → ℂ), A + B, (0 : ℝ)) = (0, A, 0) + (0, B, 0) by ext <;> simp,
          map_add]
        ring
      map_smul' := fun r A => by
        rw [show ((0 : VReg → VReg → ℂ), r • A, (0 : ℝ)) = r • (0, A, 0) by ext <;> simp,
          map_smul, smul_eq_mul]
        simp }
  let α : ℝ := f (0, 0, 1)
  let W₁ : Matrix VReg VReg ℂ := rieszHermitian g₁
  let W₂ : Matrix VReg VReg ℂ := rieszHermitian g₂
  have hf_eval {A₁ A₂ : VReg → VReg → ℂ} (hA₁ : (Matrix.of A₁).IsHermitian)
      (hA₂ : (Matrix.of A₂).IsHermitian) (t : ℝ) :
      f (A₁, A₂, t) = α * t - (W₁ * Matrix.of A₁).trace.re - (W₂ * Matrix.of A₂).trace.re := by
    have hsplit : (A₁, A₂, t) =
        (A₁, (0 : VReg → VReg → ℂ), (0 : ℝ)) + ((0 : VReg → VReg → ℂ), A₂, (0 : ℝ)) +
        t • ((0 : VReg → VReg → ℂ), (0 : VReg → VReg → ℂ), (1 : ℝ)) :=
      Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    rw [hsplit, map_add, map_add, map_smul, smul_eq_mul]
    have h1 : (W₁ * Matrix.of A₁).trace.re = -f (A₁, 0, 0) := re_trace_rieszHermitian_mul g₁ hA₁
    have h2 : (W₂ * Matrix.of A₂).trace.re = -f (0, A₂, 0) := re_trace_rieszHermitian_mul g₂ hA₂
    dsimp only [α]
    linarith [mul_comm t (f (0, 0, 1))]
  have htr_outer (W : Matrix VReg VReg ℂ) (x : VReg → ℂ) :
      (W * vecMulVec x (star x)).trace = star x ⬝ᵥ (W *ᵥ x) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => by ring
  have hquad (x y : VReg → ℂ) :
      α * (star y ⬝ᵥ x).re ≤ (star x ⬝ᵥ (W₁ *ᵥ x)).re + (star y ⬝ᵥ (W₂ *ᵥ y)).re := by
    have hmem : ((vecMulVec x (star x) : VReg → VReg → ℂ),
        (vecMulVec y (star y) : VReg → VReg → ℂ), (star y ⬝ᵥ x).re) ∈ qip3BlockCone VReg := by
      refine ⟨vecMulVec x (star y), posSemidef_block2x2_outer x y, ?_⟩
      have htr : (vecMulVec x (star y)).trace = star y ⬝ᵥ x := by
        simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, dotProduct, Pi.star_apply]
        exact sum_congr rfl fun i _ => mul_comm _ _
      rw [htr]
    have hle := hf _ hmem
    have hev := hf_eval (posSemidef_vecMulVec_self_star x).isHermitian
      (posSemidef_vecMulVec_self_star y).isHermitian (star y ⬝ᵥ x).re
    change f (vecMulVec x (star x), vecMulVec y (star y), (star y ⬝ᵥ x).re) =
      α * (star y ⬝ᵥ x).re - (W₁ * vecMulVec x (star x)).trace.re -
        (W₂ * vecMulVec y (star y)).trace.re at hev
    change f (vecMulVec x (star x), vecMulVec y (star y), (star y ⬝ᵥ x).re) ≤ 0 at hle
    rw [htr_outer, htr_outer] at hev
    linarith
  have hW1_psd : W₁.PosSemidef := posSemidef_of_re_dotProduct_nonneg (rieszHermitian_isHermitian g₁)
    fun x => by simpa using hquad x 0
  have hW2_psd : W₂.PosSemidef := posSemidef_of_re_dotProduct_nonneg (rieszHermitian_isHermitian g₂)
    fun y => by simpa using hquad 0 y
  have hα_nonneg : 0 ≤ α := by
    have hmem : ((0 : VReg → VReg → ℂ), (0 : VReg → VReg → ℂ), (-1 : ℝ)) ∈ qip3BlockCone VReg := by
      refine ⟨0, ?_, by simp⟩
      rw [show Matrix.of (0 : VReg → VReg → ℂ) = 0 from rfl, block2x2_zero]
      exact PosSemidef.zero
    have hle := hf _ hmem
    rw [show ((0 : VReg → VReg → ℂ), (0 : VReg → VReg → ℂ), (-1 : ℝ)) =
        (-1 : ℝ) • ((0 : VReg → VReg → ℂ), (0 : VReg → VReg → ℂ), (1 : ℝ)) from
        Prod.ext (by simp) (Prod.ext (by simp) (by simp)), map_smul, smul_eq_mul] at hle
    dsimp only [α]
    linarith
  exact ⟨W₁, W₂, α, hW1_psd, hW2_psd, hα_nonneg, fun h1 h2 t => hf_eval h1 h2 t, hquad⟩

/-- Schur-complement domination: if `Y₁, Y₂` are positive definite and
`Re⟨y, x⟩ ≤ Re⟨x, Y₁ x⟩ + Re⟨y, Y₂ y⟩` for all `x, y`, then `2 Y₁ - (2 Y₂)⁻¹ ≽ 0`. -/
private theorem posDef_double_sub_inv_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y₁ Y₂ : Matrix ι ι ℂ} (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef)
    (hquad : ∀ x y : ι → ℂ,
      (star y ⬝ᵥ x).re ≤ (star x ⬝ᵥ (Y₁ *ᵥ x)).re + (star y ⬝ᵥ (Y₂ *ᵥ y)).re) :
    ((2 : ℂ) • Y₁ - posDefInv (hY₂.smul (Complex.zero_lt_real.mpr (by norm_num : (0 : ℝ) < 2)))
      ).PosSemidef := by
  let hZ₁ : ((2 : ℂ) • Y₁).PosDef := hY₁.smul (Complex.zero_lt_real.mpr (by norm_num : (0 : ℝ) < 2))
  let hZ₂ : ((2 : ℂ) • Y₂).PosDef := hY₂.smul (Complex.zero_lt_real.mpr (by norm_num : (0 : ℝ) < 2))
  refine posSemidef_of_re_dotProduct_nonneg
    (hZ₁.isHermitian.sub (posDefInv_isHermitian hZ₂)) fun x => ?_
  let y : ι → ℂ := posDefInv hZ₂ *ᵥ x
  have hZ2y : ((2 : ℂ) • Y₂) *ᵥ y = x := by
    have hcomm : ((2 : ℂ) • Y₂) * posDefInv hZ₂ = 1 := by
      have h1 := congrArg Matrix.conjTranspose (posDefInv_mul_self hZ₂)
      rwa [conjTranspose_mul, conjTranspose_one, hZ₂.isHermitian.eq,
        (posDefInv_isHermitian hZ₂).eq] at h1
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, hcomm, Matrix.one_mulVec]
  have hY2y : (star y ⬝ᵥ (Y₂ *ᵥ y)).re = (1 / 2) * (star y ⬝ᵥ x).re := by
    have h1 : Y₂ *ᵥ y = ((1 / 2 : ℝ) : ℂ) • x := by
      have h2 : (2 : ℂ) • (Y₂ *ᵥ y) = x := by
        rw [← Matrix.smul_mulVec]
        exact hZ2y
      simpa [smul_smul] using congrArg (((1 / 2 : ℝ) : ℂ) • ·) h2
    rw [h1, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hZ1x : (star x ⬝ᵥ (((2 : ℂ) • Y₁) *ᵥ x)).re = 2 * (star x ⬝ᵥ (Y₁ *ᵥ x)).re := by
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hZ1x,
    ← hermitian_star_mulVec_dotProduct (posDefInv_isHermitian hZ₂) x x]
  linarith [hquad x y]

/-- Construct strictly positive definite dual witnesses `(Z₁, Z₂, μ₁, μ₂)` from separating
positive semidefinite weights `(W₁, W₂, α)` with `0 < α` and strict separation margin `0 < v`. -/
private theorem dualWitness_of_separating_weights (V : QIPVerifier 3 VReg MReg)
    {W₁ W₂ : Matrix VReg VReg ℂ} (hW1 : W₁.PosSemidef) (hW2 : W₂.PosSemidef)
    {α v lam : ℝ} (hα : 0 < α) (hv : 0 < v)
    {ρ₁₀ ρ₂₀ : Matrix VReg VReg ℂ} (h1₀ : ρ₁₀ ∈ qip3StateSet1 V) (h2₀ : ρ₂₀ ∈ qip3StateSet2 V)
    (hquad : ∀ x y : VReg → ℂ,
      α * (star y ⬝ᵥ x).re ≤ (star x ⬝ᵥ (W₁ *ᵥ x)).re + (star y ⬝ᵥ (W₂ *ᵥ y)).re)
    (hsep : ∀ ρ₁ ∈ qip3StateSet1 V, ∀ ρ₂ ∈ qip3StateSet2 V,
      v < α * lam - (W₁ * ρ₁).trace.re - (W₂ * ρ₂).trace.re) :
    ∃ (Z₁ Z₂ : Matrix VReg VReg ℂ) (_ : Z₁.PosDef) (hZ₂ : Z₂.PosDef) (μ₁ μ₂ : ℝ),
      0 < μ₁ ∧ 0 < μ₂ ∧ μ₁ * μ₂ ≤ lam ^ 2 ∧
      (Z₁ - posDefInv hZ₂).PosSemidef ∧
      (∀ ρ₁ ∈ qip3StateSet1 V, (Z₁ * ρ₁).trace.re ≤ μ₁) ∧
      (∀ ρ₂ ∈ qip3StateSet2 V, (Z₂ * ρ₂).trace.re ≤ μ₂) := by
  let ε : ℝ := (v / α) / 4
  have hε_pos : 0 < ε := by
    have : 0 < v / α := div_pos hv hα
    dsimp only [ε]
    linarith
  let Y₁ : Matrix VReg VReg ℂ := ((α⁻¹ : ℝ) : ℂ) • W₁ + (ε : ℂ) • 1
  let Y₂ : Matrix VReg VReg ℂ := ((α⁻¹ : ℝ) : ℂ) • W₂ + (ε : ℂ) • 1
  have hY₁_pd : Y₁.PosDef :=
    posDef_add_smul_one (hW1.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hα.le))) hε_pos
  have hY₂_pd : Y₂.PosDef :=
    posDef_add_smul_one (hW2.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hα.le))) hε_pos
  let Z₁ : Matrix VReg VReg ℂ := (2 : ℂ) • Y₁
  let Z₂ : Matrix VReg VReg ℂ := (2 : ℂ) • Y₂
  have hZ₁_pd : Z₁.PosDef := hY₁_pd.smul (Complex.zero_lt_real.mpr (by norm_num))
  have hZ₂_pd : Z₂.PosDef := hY₂_pd.smul (Complex.zero_lt_real.mpr (by norm_num))
  have hshift_quad (W : Matrix VReg VReg ℂ) (x : VReg → ℂ) :
      α⁻¹ * (star x ⬝ᵥ (W *ᵥ x)).re ≤
        (star x ⬝ᵥ ((((α⁻¹ : ℝ) : ℂ) • W + (ε : ℂ) • 1) *ᵥ x)).re := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [re_dotProduct_self_nonneg x]
  have hshift_tr (W ρ : Matrix VReg VReg ℂ) (hρ : IsDensityMatrix ρ) :
      ((((α⁻¹ : ℝ) : ℂ) • W + (ε : ℂ) • 1) * ρ).trace.re = α⁻¹ * (W * ρ).trace.re + ε := by
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, hρ.trace_eq_one, mul_one, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hZ_dom : (Z₁ - posDefInv hZ₂_pd).PosSemidef :=
    posDef_double_sub_inv_posSemidef hY₁_pd hY₂_pd fun x y => by
      have h1 := mul_le_mul_of_nonneg_left (hquad x y) (inv_nonneg.mpr hα.le)
      rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul, mul_add] at h1
      linarith [hshift_quad W₁ x, hshift_quad W₂ y]
  have hY_sum_le : ∀ ρ₁ ∈ qip3StateSet1 V, ∀ ρ₂ ∈ qip3StateSet2 V,
      (Y₁ * ρ₁).trace.re + (Y₂ * ρ₂).trace.re ≤ lam := by
    intro ρ₁ h1 ρ₂ h2
    obtain ⟨σ, hσ, rfl⟩ := h1
    obtain ⟨τ, ⟨hτ, hacc⟩, rfl⟩ := h2
    rw [hshift_tr W₁ _ (isDensityMatrix_qip3Channel1 V hσ),
      hshift_tr W₂ _ (isDensityMatrix_qip3Channel2 V hτ)]
    have hlt := hsep _ ⟨σ, hσ, rfl⟩ _ ⟨τ, ⟨hτ, hacc⟩, rfl⟩
    have h1 := mul_le_mul_of_nonneg_left (show (W₁ * qip3Channel1 V σ).trace.re +
        (W₂ * qip3Channel2 V τ).trace.re ≤ α * lam - v by linarith) (inv_nonneg.mpr hα.le)
    rw [mul_add, mul_sub, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at h1
    have hv_eq : v / α = α⁻¹ * v := div_eq_inv_mul v α
    have hpos : 0 < α⁻¹ * v := mul_pos (inv_pos.mpr hα) hv
    dsimp only [ε]
    rw [hv_eq]
    linarith
  have hdm1₀ : IsDensityMatrix ρ₁₀ := by
    obtain ⟨σ, hσ, rfl⟩ := h1₀
    exact isDensityMatrix_qip3Channel1 V hσ
  have hdm2₀ : IsDensityMatrix ρ₂₀ := by
    obtain ⟨τ, ⟨hτ, _⟩, rfl⟩ := h2₀
    exact isDensityMatrix_qip3Channel2 V hτ
  let S₁ : Set ℝ := (fun ρ₁ => (Y₁ * ρ₁).trace.re) '' qip3StateSet1 V
  have hS₁_bdd : BddAbove S₁ := ⟨lam, by
    rintro _ ⟨ρ₁, h1, rfl⟩
    linarith [hY_sum_le ρ₁ h1 ρ₂₀ h2₀, re_trace_mul_nonneg hY₂_pd.posSemidef hdm2₀.posSemidef]⟩
  let s₁ : ℝ := sSup S₁
  have hs₁_ge : ∀ ρ₁ ∈ qip3StateSet1 V, (Y₁ * ρ₁).trace.re ≤ s₁ :=
    fun ρ₁ h1 => le_csSup hS₁_bdd ⟨ρ₁, h1, rfl⟩
  let s₂ : ℝ := lam - s₁
  have hs₂_ge : ∀ ρ₂ ∈ qip3StateSet2 V, (Y₂ * ρ₂).trace.re ≤ s₂ := fun ρ₂ h2 => by
    have hle : s₁ ≤ lam - (Y₂ * ρ₂).trace.re :=
      csSup_le ⟨_, ρ₁₀, h1₀, rfl⟩ fun _ ⟨ρ₁, h1, hr⟩ => by
        rw [← hr]
        linarith [hY_sum_le ρ₁ h1 ρ₂ h2]
    dsimp only [s₂]
    linarith
  have hs₁_pos : 0 < s₁ := by
    have h1 := hs₁_ge ρ₁₀ h1₀
    rw [hshift_tr W₁ ρ₁₀ hdm1₀] at h1
    nlinarith [re_trace_mul_nonneg hW1 hdm1₀.posSemidef, inv_nonneg.mpr hα.le]
  have hs₂_pos : 0 < s₂ := by
    have h2 := hs₂_ge ρ₂₀ h2₀
    rw [hshift_tr W₂ ρ₂₀ hdm2₀] at h2
    nlinarith [re_trace_mul_nonneg hW2 hdm2₀.posSemidef, inv_nonneg.mpr hα.le]
  refine ⟨Z₁, Z₂, hZ₁_pd, hZ₂_pd, 2 * s₁, 2 * s₂, by linarith, by linarith, ?_, hZ_dom, ?_, ?_⟩
  · have hsum : s₁ + s₂ = lam := by
      dsimp only [s₂]
      ring
    nlinarith [sq_nonneg (s₁ - s₂)]
  · intro ρ₁ h1
    simp only [Z₁, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith [hs₁_ge ρ₁ h1]
  · intro ρ₂ h2
    simp only [Z₂, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith [hs₂_ge ρ₂ h2]

/-- **Hahn–Banach dual certificate for a 3-message QIP verifier**: if `qipUnitaryValue V ≤ s`
(`0 ≤ s`), then for every `λ > √s` there exist strictly positive definite matrices `Z₁, Z₂` and
positive reals `μ₁, μ₂` such that `Z₂⁻¹ ≤ Z₁`, `∀ ρ₁ ∈ K₁, Re Tr(Z₁ ρ₁) ≤ μ₁`,
`∀ ρ₂ ∈ K₂, Re Tr(Z₂ ρ₂) ≤ μ₂`, and `μ₁ * μ₂ ≤ λ ^ 2`. -/
private theorem exists_dual_witness (V : QIPVerifier 3 VReg MReg)
    {s lam : ℝ} (hs : qipUnitaryValue V ≤ s) (hlam : Real.sqrt s < lam) :
    ∃ (Z₁ Z₂ : Matrix VReg VReg ℂ) (_ : Z₁.PosDef) (hZ₂ : Z₂.PosDef) (μ₁ μ₂ : ℝ),
      0 < μ₁ ∧ 0 < μ₂ ∧ μ₁ * μ₂ ≤ lam ^ 2 ∧
      (Z₁ - posDefInv hZ₂).PosSemidef ∧
      (∀ ρ₁ ∈ qip3StateSet1 V, (Z₁ * ρ₁).trace.re ≤ μ₁) ∧
      (∀ ρ₂ ∈ qip3StateSet2 V, (Z₂ * ρ₂).trace.re ≤ μ₂) := by
  let E := (VReg → VReg → ℂ) × (VReg → VReg → ℂ) × ℝ
  let Bset : Set E :=
    {ρ : VReg → VReg → ℂ | Matrix.of ρ ∈ qip3StateSet1 V} ×ˢ
      ({ρ : VReg → VReg → ℂ | Matrix.of ρ ∈ qip3StateSet2 V} ×ˢ {lam})
  have hB_conv : Convex ℝ Bset :=
    (convex_qip3StateSet1 V).prod ((convex_qip3StateSet2 V).prod (convex_singleton lam))
  have hB_comp : IsCompact Bset :=
    (isCompact_qip3StateSet1 V).prod ((isCompact_qip3StateSet2 V).prod isCompact_singleton)
  have hdisj : Disjoint (qip3BlockCone VReg) Bset := by
    rw [Set.disjoint_left]
    rintro ⟨ρ₁, ρ₂, t⟩ ⟨X, hX, ht⟩ ⟨h1, h2, ht_eq⟩
    rw [Set.mem_singleton_iff] at ht_eq
    subst ht_eq
    linarith [re_trace_le_sqrt_of_block_posSemidef V hs h1 h2 hX]
  obtain ⟨f, u, v, hfA, huv, hfB⟩ :=
    geometric_hahn_banach_closed_compact (convex_qip3BlockCone (VReg := VReg))
      (isClosed_qip3BlockCone (VReg := VReg)) hB_conv hB_comp hdisj
  have hfA_le_zero : ∀ a ∈ qip3BlockCone VReg, f a ≤ 0 := by
    intro a ha
    by_contra hpos
    push Not at hpos
    let r : ℝ := max 1 ((|u| + 1) / f a)
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hra : r • a ∈ qip3BlockCone VReg := by
      obtain ⟨X, hX, ht⟩ := ha
      refine ⟨(r : ℂ) • X, ?_, ?_⟩
      · change (block2x2 ((r : ℂ) • Matrix.of a.fst) ((r : ℂ) • Matrix.of a.snd.fst)
          ((r : ℂ) • X)).PosSemidef
        rw [block2x2_smul]
        exact hX.smul (Complex.zero_le_real.mpr hr_pos.le)
      · change r * a.snd.snd ≤ ((r : ℂ) • X).trace.re
        simp only [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left ht hr_pos.le
    have hlt := hfA (r • a) hra
    rw [map_smul, smul_eq_mul] at hlt
    have hge : |u| + 1 ≤ r * f a := (div_le_iff₀ hpos).mp (le_max_right _ _)
    linarith [le_abs_self u]
  have hv_pos : 0 < v := by
    have h0_mem : (0 : E) ∈ qip3BlockCone VReg := by
      refine ⟨0, ?_, by simp⟩
      rw [show Matrix.of (0 : E).fst = 0 from rfl, show Matrix.of (0 : E).snd.fst = 0 from rfl,
        block2x2_zero]
      exact PosSemidef.zero
    have h0 := hfA 0 h0_mem
    rw [map_zero] at h0
    exact h0.trans huv
  obtain ⟨W₁, W₂, α, hW1, hW2, hα_nn, hf_eval, hquad⟩ :=
    riesz_of_blockCone_functional f.toLinearMap hfA_le_zero
  by_cases hBne : Bset.Nonempty
  · obtain ⟨⟨ρ₁₀, ρ₂₀, t₀⟩, h1₀, h2₀, ht₀⟩ := hBne
    have hsep : ∀ ρ₁ ∈ qip3StateSet1 V, ∀ ρ₂ ∈ qip3StateSet2 V,
        v < α * lam - (W₁ * ρ₁).trace.re - (W₂ * ρ₂).trace.re := by
      intro ρ₁ ⟨σ, hσ, h1⟩ ρ₂ ⟨τ, ⟨hτ, hacc⟩, h2⟩
      have hfb := hfB (ρ₁, ρ₂, lam) ⟨⟨σ, hσ, h1⟩, ⟨τ, ⟨hτ, hacc⟩, h2⟩, rfl⟩
      have hdm1 : IsDensityMatrix ρ₁ := h1 ▸ isDensityMatrix_qip3Channel1 V hσ
      have hdm2 : IsDensityMatrix ρ₂ := h2 ▸ isDensityMatrix_qip3Channel2 V hτ
      have hev := hf_eval hdm1.posSemidef.isHermitian hdm2.posSemidef.isHermitian lam
      change v < f (ρ₁, ρ₂, lam) at hfb
      change f (ρ₁, ρ₂, lam) = α * lam - (W₁ * ρ₁).trace.re - (W₂ * ρ₂).trace.re at hev
      linarith
    have hα_pos : 0 < α := by
      by_contra hle
      have hα0 : α = 0 := le_antisymm (not_lt.mp hle) hα_nn
      obtain ⟨σ, hσ, h1⟩ := h1₀
      obtain ⟨τ, ⟨hτ, hacc⟩, h2⟩ := h2₀
      have hdm1 : IsDensityMatrix (Matrix.of ρ₁₀) := h1 ▸ isDensityMatrix_qip3Channel1 V hσ
      have hdm2 : IsDensityMatrix (Matrix.of ρ₂₀) := h2 ▸ isDensityMatrix_qip3Channel2 V hτ
      have hlt := hsep _ ⟨σ, hσ, h1⟩ _ ⟨τ, ⟨hτ, hacc⟩, h2⟩
      rw [hα0, zero_mul] at hlt
      linarith [re_trace_mul_nonneg hW1 hdm1.posSemidef, re_trace_mul_nonneg hW2 hdm2.posSemidef]
    exact dualWitness_of_separating_weights V hW1 hW2 hα_pos hv_pos h1₀ h2₀ hquad hsep
  · have hK2_empty : qip3StateSet2 V = ∅ := by
      ext ρ₂
      simp only [Set.mem_empty_iff_false, iff_false]
      intro h2
      have h1 : qip3Channel1 V (pureState (ket V.m0)) ∈ qip3StateSet1 V :=
        ⟨pureState (ket V.m0), isDensityMatrix_pureState (norm_ket _), rfl⟩
      exact hBne ⟨(qip3Channel1 V (pureState (ket V.m0)), ρ₂, lam), h1, h2, rfl⟩
    have h1_pd : (1 : Matrix VReg VReg ℂ).PosDef := Matrix.PosDef.one
    refine ⟨1, 1, h1_pd, h1_pd, 1, lam ^ 2, zero_lt_one,
      sq_pos_of_pos (lt_of_le_of_lt (Real.sqrt_nonneg s) hlam), by rw [one_mul], ?_, ?_, ?_⟩
    · have hinv1 : posDefInv h1_pd = 1 := by
        have h := posDefInv_mul_self h1_pd
        rwa [Matrix.mul_one] at h
      rw [hinv1, sub_self]
      exact PosSemidef.zero
    · intro ρ₁ ⟨σ, hσ, h1⟩
      rw [← h1, Matrix.one_mul, (isDensityMatrix_qip3Channel1 V hσ).trace_eq_one, Complex.one_re]
    · intro ρ₂ h2
      rw [hK2_empty] at h2
      exact False.elim h2

/-- Scaling a Hermitian quadratic form bound from unit vectors to arbitrary nonzero vectors. -/
private theorem re_quad_le_of_unit_bound {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) {μ : ℝ} {y : ι → ℂ} (hy : y ≠ 0)
    (hunit : ∀ u : EuclideanSpace ℂ ι, ‖u‖ = 1 →
      (∃ c : ℝ, 0 < c ∧ u.ofLp = (c : ℂ) • y) → (star u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)).re ≤ μ) :
    (star y ⬝ᵥ (M *ᵥ y)).re ≤ μ * (star y ⬝ᵥ y).re := by
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 y
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h => hy (congrArg WithLp.ofLp h)
  let u : EuclideanSpace ℂ ι := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hle := hunit u hu_norm ⟨‖v‖⁻¹, inv_pos.mpr hv_pos, rfl⟩
  have hscale : (star y ⬝ᵥ (M *ᵥ y)).re = ‖v‖ ^ 2 * (star u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)).re := by
    have hyv : y = ((‖v‖ : ℝ) : ℂ) • u.ofLp := by
      ext p
      simp only [u, v, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hv_pos.ne', Complex.ofReal_one, one_mul]
    conv_lhs => rw [hyv]
    simp only [star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hyy : (star y ⬝ᵥ y).re = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, v]
    refine sum_congr rfl fun p _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hscale, hyy]
  nlinarith [sq_nonneg ‖v‖]

private theorem projSubset_kron_one_mulVec_apply {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : Finset ι) (x : ι × κ → ℂ) (p : ι × κ) :
    ((projSubset S ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ x) p = if p.fst ∈ S then x p else 0 := by
  simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, projSubset, diagonal_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, mem_univ, ite_true]
  split_ifs <;> simp

private theorem kronPow_channel1_adjoint_entry (V : QIPVerifier 3 VReg MReg)
    (Z₁ : Matrix VReg VReg ℂ) (k : ℕ) (m₁ m₂ : Fin k → MReg) :
    let U0 : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨0, by decide⟩
    let A₁ : Matrix MReg MReg ℂ :=
      fun a b => (U0ᴴ * (Z₁ ⊗ₖ (1 : Matrix MReg MReg ℂ)) * U0) (V.v0, a) (V.v0, b)
    let Uk : Matrix ((Fin k → VReg) × (Fin k → MReg)) ((Fin k → VReg) × (Fin k → MReg)) ℂ :=
      (parallelRepeatVerifier V k).step ⟨0, by decide⟩
    kronPow A₁ k m₁ m₂ =
      (Ukᴴ * (kronPow Z₁ k ⊗ₖ (1 : Matrix (Fin k → MReg) (Fin k → MReg) ℂ)) * Uk)
        ((fun _ => V.v0), m₁) ((fun _ => V.v0), m₂) := by
  intro U0 A₁ Uk
  simp only [kronPow_apply, A₁, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, Uk, parallelRepeatVerifier, reindexUnitary_coe, kronPowUnitary,
    submatrix_apply, zipEquiv_symm_apply]
  have hite (a b : Fin k → MReg) :
      (if a = b then (1 : ℂ) else 0) = ∏ i : Fin k, if a i = b i then (1 : ℂ) else 0 := by
    by_cases h : a = b
    · subst h
      simp
    · rw [ite_eq_right h]
      have hex : ∃ i, a i ≠ b i := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact (Finset.prod_eq_zero (mem_univ i) (by simp [hi])).symm
  symm
  simp_rw [hite, star_prod, ← Finset.prod_mul_distrib]
  have hinner (x : (Fin k → VReg) × (Fin k → MReg)) :
      (∑ y : (Fin k → VReg) × (Fin k → MReg),
        ∏ i : Fin k,
          star ((V.step ⟨0, by decide⟩ : Matrix _ _ ℂ) (y.fst i, y.snd i) (V.v0, m₁ i)) *
            (Z₁ (y.fst i) (x.fst i) * if y.snd i = x.snd i then 1 else 0)) =
      ∏ i : Fin k, ∑ y : VReg × MReg,
        star ((V.step ⟨0, by decide⟩ : Matrix _ _ ℂ) y (V.v0, m₁ i)) *
          (Z₁ y.fst (x.fst i) * if y.snd = x.snd i then 1 else 0) := by
    rw [Fintype.prod_sum]
    exact ((zipEquiv VReg MReg k).sum_comp fun y =>
      ∏ i : Fin k, star ((V.step ⟨0, by decide⟩ : Matrix _ _ ℂ) (y.fst i, y.snd i) (V.v0, m₁ i)) *
        (Z₁ (y.fst i) (x.fst i) * if y.snd i = x.snd i then 1 else 0)).symm
  simp_rw [hinner, ← Finset.prod_mul_distrib]
  dsimp only [kronPow, U0]
  rw [Fintype.prod_sum]
  exact ((zipEquiv VReg MReg k).sum_comp fun x =>
    ∏ i : Fin k, (∑ y : VReg × MReg,
      star ((V.step ⟨0, by decide⟩ : Matrix _ _ ℂ) y (V.v0, m₁ i)) *
        (Z₁ y.fst (x.fst i) * if y.snd = x.snd i then 1 else 0)) *
      (V.step ⟨0, by decide⟩ : Matrix _ _ ℂ) (x.fst i, x.snd i) (V.v0, m₂ i)).symm

private theorem isHermitian_realSmul_one_sub {ι : Type*} [DecidableEq ι]
    (μ : ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ((μ : ℂ) • (1 : Matrix ι ι ℂ) - A).IsHermitian := by
  refine IsHermitian.sub ?_ hA
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

/-- Operator bound `Tr(Z₁ Φ₁(σ)) ≤ μ₁` lifts to `k`-fold tensor power
`Tr(Z₁^{⊗ k} Φ₁^{(k)}(σ_k)) ≤ μ₁ ^ k`. -/
private theorem channel1_kronPow_bound (V : QIPVerifier 3 VReg MReg)
    {Z₁ : Matrix VReg VReg ℂ} (hZ₁ : Z₁.PosSemidef) {μ₁ : ℝ}
    (hbound : ∀ ρ₁ ∈ qip3StateSet1 V, (Z₁ * ρ₁).trace.re ≤ μ₁) (k : ℕ)
    (σk : Matrix (Fin k → MReg) (Fin k → MReg) ℂ) (hσk : IsDensityMatrix σk) :
    (kronPow Z₁ k * qip3Channel1 (parallelRepeatVerifier V k) σk).trace.re ≤ μ₁ ^ k := by
  let U0 : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨0, by decide⟩
  let A₁ : Matrix MReg MReg ℂ :=
    fun m₁ m₂ => (U0ᴴ * (Z₁ ⊗ₖ (1 : Matrix MReg MReg ℂ)) * U0) (V.v0, m₁) (V.v0, m₂)
  have hA₁_psd : A₁.PosSemidef :=
    ((hZ₁.kronecker Matrix.PosSemidef.one).conjTranspose_mul_mul_same U0).submatrix
      (fun m => (V.v0, m))
  have hA₁_le : ((μ₁ : ℂ) • (1 : Matrix MReg MReg ℂ) - A₁).PosSemidef := by
    refine posSemidef_of_re_dotProduct_nonneg
      (isHermitian_realSmul_one_sub μ₁ hA₁_psd.isHermitian) fun x => ?_
    by_cases hx : x = 0
    · subst hx
      simp
    · have hle := re_quad_le_of_unit_bound A₁ hx fun u hu_norm _ => by
        have htr_u := hbound _ ⟨pureState u, isDensityMatrix_pureState hu_norm, rfl⟩
        have htr_eq : (Z₁ * qip3Channel1 V (pureState u)).trace =
            star u.ofLp ⬝ᵥ (A₁ *ᵥ u.ofLp) := by
          unfold qip3Channel1
          rw [← trace_kronecker_one_mul]
          calc ((Z₁ ⊗ₖ (1 : Matrix MReg MReg ℂ)) *
                  (U0 * (pureState (ket V.v0) ⊗ₖ pureState u) * U0ᴴ)).trace
              = ((U0ᴴ * (Z₁ ⊗ₖ (1 : Matrix MReg MReg ℂ)) * U0) *
                  (pureState (ket V.v0) ⊗ₖ pureState u)).trace := by
                rw [← Matrix.mul_assoc (Z₁ ⊗ₖ 1), Matrix.trace_mul_comm]
                simp only [Matrix.mul_assoc]
            _ = star u.ofLp ⬝ᵥ (A₁ *ᵥ u.ofLp) := by
                simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
                  pureState_apply, ket_apply, dotProduct, Matrix.mulVec, Pi.star_apply, A₁,
                  Fintype.sum_prod_type]
                rw [Finset.sum_comm]
                conv_lhs =>
                  arg 2; ext m₁
                  rw [Finset.sum_eq_single V.v0 (fun v' _ hv' =>
                    Finset.sum_eq_zero fun v'' _ => Finset.sum_eq_zero fun m₂ _ => by simp [hv'])
                    (fun h => absurd (mem_univ _) h)]
                refine sum_congr rfl fun m₁ _ => ?_
                rw [Finset.sum_eq_single V.v0]
                · conv_rhs => rw [Finset.mul_sum]
                  refine sum_congr rfl fun m₂ _ => by
                    simp only [↓reduceIte, star_one, one_mul, mul_one]
                    ring
                · intro v' _ hv'
                  exact Finset.sum_eq_zero fun m₂ _ => by simp [hv']
                · exact fun h => absurd (mem_univ _) h
        rwa [← htr_eq]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      linarith
  have hAk_le :
      (((μ₁ ^ k : ℝ) : ℂ) • (1 : Matrix (Fin k → MReg) (Fin k → MReg) ℂ) -
        kronPow A₁ k).PosSemidef := by
    have hpow := kronPow_sub_posSemidef hA₁_psd hA₁_le k
    rwa [kronPow_smul, kronPow_one, ← Complex.ofReal_pow] at hpow
  have htr_k :
      (kronPow Z₁ k * qip3Channel1 (parallelRepeatVerifier V k) σk).trace =
        (kronPow A₁ k * σk).trace := by
    let Uk : Matrix ((Fin k → VReg) × (Fin k → MReg)) ((Fin k → VReg) × (Fin k → MReg)) ℂ :=
      (parallelRepeatVerifier V k).step ⟨0, by decide⟩
    unfold qip3Channel1
    rw [← trace_kronecker_one_mul]
    calc ((kronPow Z₁ k ⊗ₖ (1 : Matrix (Fin k → MReg) _ ℂ)) *
            (Uk * (pureState (ket (parallelRepeatVerifier V k).v0) ⊗ₖ σk) * Ukᴴ)).trace
        = ((Ukᴴ * (kronPow Z₁ k ⊗ₖ (1 : Matrix (Fin k → MReg) _ ℂ)) * Uk) *
            (pureState (ket (parallelRepeatVerifier V k).v0) ⊗ₖ σk)).trace := by
          rw [← Matrix.mul_assoc (kronPow Z₁ k ⊗ₖ 1), Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = (kronPow A₁ k * σk).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
            kroneckerMap_apply, pureState_apply, ket_apply, parallelRepeatVerifier]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext m₁
            rw [Finset.sum_eq_single (fun _ => V.v0) (fun v' _ hv' =>
              Finset.sum_eq_zero fun v'' _ => Finset.sum_eq_zero fun m₂ _ => by simp [hv'])
              (fun h => absurd (mem_univ _) h)]
          refine sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_eq_single (fun _ => V.v0)]
          · refine sum_congr rfl fun m₂ _ => ?_
            simp only [↓reduceIte, star_one, one_mul, mul_one]
            congr 1
            rw [kronPow_channel1_adjoint_entry V Z₁ k m₁ m₂]
            simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]
            rfl
          · intro v' _ hv'
            exact Finset.sum_eq_zero fun m₂ _ => by simp [hv']
          · exact fun h => absurd (mem_univ _) h
  rw [htr_k]
  have hnonneg := re_trace_mul_nonneg hAk_le hσk.posSemidef
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, hσk.trace_eq_one, mul_one, Complex.sub_re, Complex.ofReal_re] at hnonneg
  linarith

private theorem pureState_fixed_by_hermitian_proj {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hPherm : P.IsHermitian) {u : EuclideanSpace ℂ ι}
    (hPu : P *ᵥ u.ofLp = u.ofLp) :
    P * pureState u * P = pureState u := by
  have hleft : P * pureState u = pureState u := by
    ext a b
    have := congrFun hPu a
    simp only [Matrix.mul_apply, pureState_apply, Matrix.mulVec, dotProduct] at this ⊢
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, this]
  rw [hleft]
  ext a b
  have := congrArg star (congrFun hPu b)
  simp only [Matrix.mul_apply, pureState_apply, Matrix.mulVec, dotProduct, star_sum,
    star_mul'] at this ⊢
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← this]
  refine congrArg (u.ofLp a * ·) (sum_congr rfl fun c _ => ?_)
  have hcb := congrFun (congrFun hPherm.eq c) b
  simp only [conjTranspose_apply] at hcb
  rw [← hcb]
  ring

private theorem channel2_submatrix_identities (V : QIPVerifier 3 VReg MReg)
    (Z₂ : Matrix VReg VReg ℂ) (k : ℕ) :
    let e := zipEquiv VReg MReg k
    let Pacc : Matrix (VReg × MReg) (VReg × MReg) ℂ := projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)
    (projSubset (parallelRepeatVerifier V k).acc ⊗ₖ
      (1 : Matrix (Fin k → MReg) (Fin k → MReg) ℂ)).submatrix e e = kronPow Pacc k ∧
    (kronPow Z₂ k ⊗ₖ (1 : Matrix (Fin k → MReg) (Fin k → MReg) ℂ)).submatrix e e =
      kronPow (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) k := by
  intro e Pacc
  constructor
  · ext x y
    simp only [submatrix_apply, kroneckerMap_apply, projSubset, diagonal_apply, Matrix.one_apply,
      kronPow_apply, Pacc, e, zipEquiv_apply, parallelRepeatVerifier, mem_filter, mem_univ,
      true_and]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, mul_one]
      by_cases hacc : ∀ i : Fin k, (x i).fst ∈ V.acc
      · simp [hacc]
      · rw [ite_eq_right hacc]
        push Not at hacc
        obtain ⟨i, hi⟩ := hacc
        exact (Finset.prod_eq_zero (mem_univ i) (by simp [hi])).symm
    · have hex : ∃ i, x i ≠ y i := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hne : (fun j => (x j).fst) ≠ (fun j => (y j).fst) ∨
          (fun j => (x j).snd) ≠ (fun j => (y j).snd) := by
        by_contra hboth
        push Not at hboth
        exact hi (Prod.ext (congrFun hboth.1 i) (congrFun hboth.2 i))
      have hrhs : ∏ j : Fin k,
          (if (x j).fst = (y j).fst then if (x j).fst ∈ V.acc then (1 : ℂ) else 0 else 0) *
            (if (x j).snd = (y j).snd then 1 else 0) = 0 := by
        refine Finset.prod_eq_zero (mem_univ i) ?_
        by_cases hf : (x i).fst = (y i).fst
        · have hs : (x i).snd ≠ (y i).snd := fun hs => hi (Prod.ext hf hs)
          simp [hs]
        · simp [hf]
      rw [hrhs]
      rcases hne with hf' | hs'
      · simp [hf']
      · simp [hs']
  · ext x y
    simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply, kronPow_apply, e,
      zipEquiv_apply]
    by_cases hs : (fun i => (x i).snd) = (fun i => (y i).snd)
    · simp only [hs, ↓reduceIte, mul_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi := congrFun hs i
      simp [hi]
    · simp only [hs, ↓reduceIte, mul_zero]
      have hex : ∃ i, (x i).snd ≠ (y i).snd := by
        by_contra hall
        push Not at hall
        exact hs (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact (Finset.prod_eq_zero (mem_univ i) (by simp [hi])).symm

/-- Single-copy operator upper bound for the adjoint of `qip3Channel2` restricted to `V.acc`. -/
private theorem channel2_op_le_scalar (V : QIPVerifier 3 VReg MReg)
    {Z₂ : Matrix VReg VReg ℂ} (hZ₂ : Z₂.PosSemidef) {μ₂ : ℝ} (hμ₂ : 0 ≤ μ₂)
    (hbound : ∀ ρ₂ ∈ qip3StateSet2 V, (Z₂ * ρ₂).trace.re ≤ μ₂) :
    let U1 : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨1, by decide⟩
    let Pacc : Matrix (VReg × MReg) (VReg × MReg) ℂ := projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)
    let B₂ : Matrix (VReg × MReg) (VReg × MReg) ℂ :=
      Pacc * (U1 * (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) * U1ᴴ) * Pacc
    B₂.PosSemidef ∧ ((μ₂ : ℂ) • (1 : Matrix (VReg × MReg) (VReg × MReg) ℂ) - B₂).PosSemidef := by
  intro U1 Pacc B₂
  have hPacc_herm : Pacc.IsHermitian := by
    dsimp only [Pacc]
    rw [IsHermitian, conjTranspose_kronecker, (isHermitian_projSubset V.acc).eq, conjTranspose_one]
  have hB₂_psd : B₂.PosSemidef := by
    rw [show B₂ = Pacc * (U1 * (Z₂ ⊗ₖ 1) * U1ᴴ) * Paccᴴ by rw [hPacc_herm.eq]]
    exact ((hZ₂.kronecker Matrix.PosSemidef.one).mul_mul_conjTranspose_same U1
      ).mul_mul_conjTranspose_same Pacc
  refine ⟨hB₂_psd, posSemidef_of_re_dotProduct_nonneg
    (isHermitian_realSmul_one_sub μ₂ hB₂_psd.isHermitian) fun x => ?_⟩
  let y : VReg × MReg → ℂ := Pacc *ᵥ x
  have hxy : star x ⬝ᵥ (B₂ *ᵥ x) = star y ⬝ᵥ ((U1 * (Z₂ ⊗ₖ 1) * U1ᴴ) *ᵥ y) := by
    dsimp only [B₂, y]
    rw [Matrix.mul_assoc Pacc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact (hermitian_star_mulVec_dotProduct hPacc_herm x _).symm
  have hynorm_le : (star y ⬝ᵥ y).re ≤ (star x ⬝ᵥ x).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, y, Pacc,
      projSubset_kron_one_mulVec_apply]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs
    · exact le_rfl
    · simp only [star_zero, zero_mul, Complex.zero_re]
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
      exact sq_nonneg _
  have hre_bound : (star x ⬝ᵥ (B₂ *ᵥ x)).re ≤ μ₂ * (star x ⬝ᵥ x).re := by
    by_cases hy0 : y = 0
    · rw [hxy, hy0, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re]
      exact mul_nonneg hμ₂ (re_dotProduct_self_nonneg x)
    · have hle := re_quad_le_of_unit_bound (U1 * (Z₂ ⊗ₖ 1) * U1ᴴ) hy0
          fun u hu_norm ⟨c, _, hc⟩ => by
        have hPy : Pacc *ᵥ y = y := by
          dsimp only [y]
          rw [Matrix.mulVec_mulVec]
          have hP2 : Pacc * Pacc = Pacc := by
            dsimp only [Pacc]
            rw [← mul_kronecker_mul, projSubset_mul_self, Matrix.one_mul]
          rw [hP2]
        have hPu : Pacc *ᵥ u.ofLp = u.ofLp := by
          rw [hc, Matrix.mulVec_smul, hPy]
        have htr_u := hbound _ ⟨pureState u,
          ⟨isDensityMatrix_pureState hu_norm, pureState_fixed_by_hermitian_proj hPacc_herm hPu⟩,
          rfl⟩
        have htr_eq : (Z₂ * qip3Channel2 V (pureState u)).trace =
            star u.ofLp ⬝ᵥ ((U1 * (Z₂ ⊗ₖ 1) * U1ᴴ) *ᵥ u.ofLp) := by
          unfold qip3Channel2
          rw [← trace_kronecker_one_mul]
          calc ((Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) * (U1ᴴ * pureState u * U1)).trace
              = ((U1 * (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) * U1ᴴ) * pureState u).trace := by
                rw [← Matrix.mul_assoc (Z₂ ⊗ₖ 1), Matrix.trace_mul_comm]
                simp only [Matrix.mul_assoc]
            _ = star u.ofLp ⬝ᵥ ((U1 * (Z₂ ⊗ₖ 1) * U1ᴴ) *ᵥ u.ofLp) := by
                simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
                  dotProduct, Matrix.mulVec, Pi.star_apply]
                refine sum_congr rfl fun a _ => ?_
                conv_rhs => rw [Finset.mul_sum]
                exact sum_congr rfl fun b _ => by ring
        rwa [← htr_eq]
      rw [hxy]
      exact hle.trans (mul_le_mul_of_nonneg_left hynorm_le hμ₂)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  linarith

/-- Operator bound `Tr(Z₂ Φ₂(τ)) ≤ μ₂` lifts to `k`-fold tensor power
`Tr(Z₂^{⊗ k} Φ₂^{(k)}(τ_k)) ≤ μ₂ ^ k`. -/
private theorem channel2_kronPow_bound (V : QIPVerifier 3 VReg MReg)
    {Z₂ : Matrix VReg VReg ℂ} (hZ₂ : Z₂.PosSemidef) {μ₂ : ℝ} (hμ₂ : 0 ≤ μ₂)
    (hbound : ∀ ρ₂ ∈ qip3StateSet2 V, (Z₂ * ρ₂).trace.re ≤ μ₂) (k : ℕ)
    (τk : Matrix ((Fin k → VReg) × (Fin k → MReg)) ((Fin k → VReg) × (Fin k → MReg)) ℂ)
    (hτk : IsAcceptingDensity (parallelRepeatVerifier V k) τk) :
    (kronPow Z₂ k * qip3Channel2 (parallelRepeatVerifier V k) τk).trace.re ≤ μ₂ ^ k := by
  let U1 : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨1, by decide⟩
  let Pacc : Matrix (VReg × MReg) (VReg × MReg) ℂ := projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)
  let B₂ : Matrix (VReg × MReg) (VReg × MReg) ℂ :=
    Pacc * (U1 * (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) * U1ᴴ) * Pacc
  obtain ⟨hB₂_psd, hB₂_le⟩ := channel2_op_le_scalar V hZ₂ hμ₂ hbound
  have hBk_le :
      (((μ₂ ^ k : ℝ) : ℂ) • (1 : Matrix (Fin k → VReg × MReg) _ ℂ) - kronPow B₂ k).PosSemidef := by
    have hpow := kronPow_sub_posSemidef hB₂_psd hB₂_le k
    rwa [kronPow_smul, kronPow_one, ← Complex.ofReal_pow] at hpow
  let e := zipEquiv VReg MReg k
  let τk' : Matrix (Fin k → VReg × MReg) (Fin k → VReg × MReg) ℂ := τk.submatrix e e
  have hτk'_dm : IsDensityMatrix τk' :=
    ⟨hτk.1.posSemidef.submatrix e, by
      rw [Matrix.trace, ← hτk.1.trace_eq_one, Matrix.trace]
      exact e.sum_comp fun x => τk x x⟩
  have htr_k :
      (kronPow Z₂ k * qip3Channel2 (parallelRepeatVerifier V k) τk).trace =
        (kronPow B₂ k * τk').trace := by
    unfold qip3Channel2
    rw [← trace_kronecker_one_mul]
    obtain ⟨hPk_sub, hZ2k_sub⟩ := channel2_submatrix_identities V Z₂ k
    have hUk_sub :
        ((parallelRepeatVerifier V k).step ⟨1, by decide⟩ : Matrix _ _ ℂ).submatrix e e =
          kronPow U1 k := by
      ext x y
      simp [parallelRepeatVerifier, reindexUnitary_coe, kronPowUnitary, e, U1]
    have hτk'_acc : kronPow Pacc k * τk' * kronPow Pacc k = τk' := by
      rw [← hPk_sub]
      dsimp only [τk']
      rw [submatrix_mul_equiv, submatrix_mul_equiv, hτk.2]
    rw [show ∀ M : Matrix ((Fin k → VReg) × (Fin k → MReg)) _ ℂ, M.trace = (M.submatrix e e).trace
      from fun M => by
        rw [Matrix.trace, Matrix.trace]
        exact (e.sum_comp fun x => M x x).symm]
    have hH : (((parallelRepeatVerifier V k).step ⟨1, by decide⟩ : Matrix _ _ ℂ)ᴴ).submatrix e e =
        (kronPow U1 k)ᴴ := by
      rw [← hUk_sub]
      rfl
    rw [← submatrix_mul_equiv (e₂ := e), ← submatrix_mul_equiv (e₂ := e),
      ← submatrix_mul_equiv (e₂ := e), hZ2k_sub, hH, hUk_sub]
    change (kronPow (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) k *
      ((kronPow U1 k)ᴴ * τk' * kronPow U1 k)).trace = _
    conv_lhs => rw [← hτk'_acc]
    have hBk_eq : kronPow B₂ k =
        kronPow Pacc k * (kronPow U1 k * kronPow (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) k *
          (kronPow U1 k)ᴴ) * kronPow Pacc k := by
      dsimp only [B₂]
      rw [kronPow_mul, kronPow_mul, kronPow_mul, kronPow_mul, kronPow_conjTranspose]
    rw [hBk_eq]
    calc (kronPow (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) k *
            ((kronPow U1 k)ᴴ * (kronPow Pacc k * τk' * kronPow Pacc k) * kronPow U1 k)).trace
        = ((kronPow U1 k * kronPow (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) k * (kronPow U1 k)ᴴ) *
            (kronPow Pacc k * τk' * kronPow Pacc k)).trace := by
          rw [← Matrix.mul_assoc (kronPow (Z₂ ⊗ₖ 1) k), Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = ((kronPow Pacc k * (kronPow U1 k * kronPow (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) k *
            (kronPow U1 k)ᴴ) * kronPow Pacc k) * τk').trace := by
          rw [← Matrix.mul_assoc _ (kronPow Pacc k * τk'), Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
  rw [htr_k]
  have hnonneg := re_trace_mul_nonneg hBk_le hτk'_dm.posSemidef
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, hτk'_dm.trace_eq_one, mul_one, Complex.sub_re, Complex.ofReal_re] at hnonneg
  linarith

/-- Action of a verifier-register matrix `M` lifted to `(V × M_reg) × P`. -/
private noncomputable def liftVOp {ι κ τ : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) :
    EuclideanSpace ℂ ((ι × κ) × τ) :=
  WithLp.toLp 2 fun x => ∑ v' : ι, M x.fst.fst v' * ψ.ofLp ((v', x.fst.snd), x.snd)

private theorem inner_liftVOp {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (M₁ M₂ : Matrix ι ι ℂ) (ψ₁ ψ₂ : EuclideanSpace ℂ ((ι × κ) × τ)) :
    ⟪liftVOp M₂ ψ₂, liftVOp M₁ ψ₁⟫_ℂ =
      ∑ m : κ, ∑ p : τ, ∑ v₁ : ι, ∑ v₂ : ι,
        (M₂ᴴ * M₁) v₂ v₁ * (ψ₁.ofLp ((v₁, m), p) * star (ψ₂.ofLp ((v₂, m), p))) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, liftVOp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext m; rw [Finset.sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun p _ => ?_
  have hterm (v : ι) :
      (∑ v₁, M₁ v v₁ * ψ₁.ofLp ((v₁, m), p)) *
        (starRingEnd ℂ) (∑ v₂, M₂ v v₂ * ψ₂.ofLp ((v₂, m), p)) =
      ∑ v₁, ∑ v₂,
        (star (M₂ v v₂) * M₁ v v₁) * (ψ₁.ofLp ((v₁, m), p) * star (ψ₂.ofLp ((v₂, m), p))) := by
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, Complex.star_def]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun v₁ _ => sum_congr rfl fun v₂ _ => by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun v₁ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun v₂ _ => ?_
  rw [← Finset.sum_mul]
  have hmul : (∑ v : ι, star (M₂ v v₂) * M₁ v v₁) = (M₂ᴴ * M₁) v₂ v₁ := by
    rw [Matrix.mul_apply]
    rfl
  rw [hmul]

private theorem norm_sq_liftVOp {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) :
    ‖liftVOp M ψ‖ ^ 2 =
      ((Mᴴ * M) * partialTraceRight (partialTraceRight (pureState ψ))).trace.re := by
  have h1 : ((‖liftVOp M ψ‖ ^ 2 : ℝ) : ℂ) = ⟪liftVOp M ψ, liftVOp M ψ⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    exact Complex.ofReal_pow _ 2
  rw [inner_liftVOp] at h1
  have h2 :
      (∑ m : κ, ∑ p : τ, ∑ v₁ : ι, ∑ v₂ : ι,
        (Mᴴ * M) v₂ v₁ * (ψ.ofLp ((v₁, m), p) * star (ψ.ofLp ((v₂, m), p)))) =
      ((Mᴴ * M) * partialTraceRight (partialTraceRight (pureState ψ))).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceRight_apply,
      pureState_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext p
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext v₁
      rw [Finset.sum_comm]
      arg 2
      ext p
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext v₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [h2] at h1
  simpa only [Complex.ofReal_re] using congrArg Complex.re h1

private theorem partialTraceRight_qip3_afterP {V' M' P' : Type*}
    [Fintype V'] [DecidableEq V'] [Fintype M'] [DecidableEq M'] [Fintype P'] [DecidableEq P']
    (V : QIPVerifier 3 V' M') (P : UnitaryProver V P') :
    partialTraceRight (partialTraceRight (pureState
        (unitaryEquiv (unitaryRight (P.turn ⟨0, by decide⟩)) (P.stateAfter 0 (by decide))))) =
      qip3Channel1 V (partialTraceRight (pureState P.initState)) := by
  let φ₁_joint := P.stateAfter 0 (by decide)
  let φ₁_afterP := unitaryEquiv (unitaryRight (P.turn ⟨0, by decide⟩)) φ₁_joint
  have hno_sig :
      partialTraceRight (partialTraceRight (pureState φ₁_afterP)) =
        partialTraceRight (partialTraceRight (pureState φ₁_joint)) := by
    let eA := Equiv.prodAssoc V' M' P'
    let ρ₀ := pureState (reindexVec eA φ₁_joint)
    have h1 : pureState (reindexVec eA φ₁_afterP) =
        ((1 : Matrix V' _ ℂ) ⊗ₖ (P.turn ⟨0, by decide⟩ : Matrix _ _ ℂ)) * ρ₀ *
          ((1 : Matrix V' _ ℂ) ⊗ₖ (P.turn ⟨0, by decide⟩ : Matrix _ _ ℂ))ᴴ := by
      have hvec : reindexVec eA φ₁_afterP =
          unitaryEquiv (kronUnitary (1 : unitaryGroup V' ℂ) (P.turn ⟨0, by decide⟩))
            (reindexVec eA φ₁_joint) := by
        dsimp only [φ₁_afterP, unitaryRight]
        rw [unitaryEquiv_reindexUnitary]
        ext ⟨v, mp⟩
        simp only [reindexVec_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
          Equiv.prodAssoc_symm_apply, eA]
        congr 1
      rw [hvec, unitaryEquiv_pureState]
      rfl
    have hns := partialTraceRight_kraus (s := {()})
      (K := fun _ => (P.turn ⟨0, by decide⟩ : Matrix _ _ ℂ))
      (by rw [Finset.sum_singleton, ← star_eq_conjTranspose]
          exact mem_unitaryGroup_iff'.mp (P.turn ⟨0, by decide⟩).property) ρ₀
    rw [Finset.sum_singleton, ← h1] at hns
    ext v₁ v₂
    simpa only [partialTraceRight_apply, pureState_apply, reindexVec_apply,
      Fintype.sum_prod_type, ρ₀, eA, Equiv.prodAssoc_symm_apply] using
      congrFun (congrFun hns v₁) v₂
  rw [hno_sig]
  have hpt_joint :
      partialTraceRight (pureState φ₁_joint) =
        (V.step ⟨0, by decide⟩ : Matrix _ _ ℂ) *
          (pureState (ket V.v0) ⊗ₖ partialTraceRight (pureState P.initState)) *
          (V.step ⟨0, by decide⟩ : Matrix _ _ ℂ)ᴴ := by
    dsimp only [φ₁_joint, UnitaryProver.stateAfter]
    rw [unitaryEquiv_pureState, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
      conjTranspose_kronecker, conjTranspose_one, partialTraceRight_mul_kronecker_one,
      partialTraceRight_kronecker_one_mul]
    congr 2
    ext ⟨v₁, m₁⟩ ⟨v₂, m₂⟩
    simp only [UnitaryProver.initVec, show (3 : ℕ) % 2 = 1 by decide, ↓reduceIte,
      partialTraceRight_apply, pureState_apply, reindexVec_apply, prodState_apply,
      kroneckerMap_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, Finset.mul_sum]
    exact sum_congr rfl fun p _ => by
      simp only [star_mul']
      ring
  rw [hpt_joint]
  rfl

private theorem isAcceptingDensity_accVec {V' M' P' : Type*}
    [Fintype V'] [DecidableEq V'] [Fintype M'] [DecidableEq M'] [Fintype P'] [DecidableEq P']
    (V : QIPVerifier 3 V' M') (P : UnitaryProver V P') (hp_pos : 0 < P.acceptProb) :
    let accVec : EuclideanSpace ℂ ((V' × M') × P') :=
      WithLp.toLp 2 fun x => if x.fst.fst ∈ V.acc then P.finalState.ofLp x else 0
    ‖accVec‖ ^ 2 = P.acceptProb ∧
      IsAcceptingDensity V (((P.acceptProb⁻¹ : ℝ) : ℂ) • partialTraceRight (pureState accVec)) := by
  intro accVec
  have hnorm_sq : ‖accVec‖ ^ 2 = P.acceptProb := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold UnitaryProver.acceptProb acceptProbVec measureProb
    rw [Finset.sum_filter]
    refine sum_congr rfl fun x _ => by
      dsimp only [accVec]
      split_ifs <;> simp
  refine ⟨hnorm_sq, ⟨(posSemidef_partialTraceRight (posSemidef_pureState accVec)).smul
      (Complex.zero_le_real.mpr (inv_nonneg.mpr hp_pos.le)), ?_⟩, ?_⟩
  · rw [Matrix.trace_smul, trace_partialTraceRight, trace_pureState, hnorm_sq, smul_eq_mul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hp_pos.ne', Complex.ofReal_one]
  · ext ⟨v₁, m₁⟩ ⟨v₂, m₂⟩
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    congr 1
    have hmul (x y : V' × M') (M : Matrix (V' × M') (V' × M') ℂ) :
        ((projSubset V.acc ⊗ₖ (1 : Matrix M' M' ℂ)) * M *
          (projSubset V.acc ⊗ₖ (1 : Matrix M' M' ℂ))) x y =
        (if x.fst ∈ V.acc then (1 : ℂ) else 0) * M x y * (if y.fst ∈ V.acc then 1 else 0) := by
      simp only [Matrix.mul_apply, kroneckerMap_apply, projSubset, diagonal_apply,
        Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', mem_univ, ite_true]
    rw [hmul]
    simp only [partialTraceRight_apply, pureState_apply, accVec]
    by_cases hv₁ : v₁ ∈ V.acc <;> by_cases hv₂ : v₂ ∈ V.acc <;> simp [hv₁, hv₂]

/-- Marginal of the back-propagated accepting projection equals `P.acceptProb • qip3Channel2`. -/
private theorem partialTraceRight_qip3_accStep {V' M' P' : Type*}
    [Fintype V'] [DecidableEq V'] [Fintype M'] [DecidableEq M'] [Fintype P'] [DecidableEq P']
    (V : QIPVerifier 3 V' M') (P : UnitaryProver V P') (hp_pos : 0 < P.acceptProb) :
    let accVec : EuclideanSpace ℂ ((V' × M') × P') :=
      WithLp.toLp 2 fun x => if x.fst.fst ∈ V.acc then P.finalState.ofLp x else 0
    let τ := ((P.acceptProb⁻¹ : ℝ) : ℂ) • partialTraceRight (pureState accVec)
    partialTraceRight (partialTraceRight (pureState
        (unitaryEquiv (unitaryLeft (star (V.step ⟨1, by decide⟩))) accVec))) =
      (P.acceptProb : ℂ) • qip3Channel2 V τ := by
  intro accVec τ
  have hstar :
      ((star (V.step ⟨1, by decide⟩) : unitaryGroup (V' × M') ℂ) : Matrix (V' × M') (V' × M') ℂ) =
        (V.step ⟨1, by decide⟩ : Matrix (V' × M') (V' × M') ℂ)ᴴ :=
    star_eq_conjTranspose (V.step ⟨1, by decide⟩).val
  rw [unitaryEquiv_pureState, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
    conjTranspose_kronecker, conjTranspose_one, partialTraceRight_mul_kronecker_one,
    partialTraceRight_kronecker_one_mul, hstar, conjTranspose_conjTranspose,
    show partialTraceRight (pureState accVec) = (P.acceptProb : ℂ) • τ by
      dsimp only [τ]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hp_pos.ne', Complex.ofReal_one,
        one_smul],
    Matrix.mul_smul, Matrix.smul_mul, partialTraceRight_smul]
  rfl

/-- **Weak duality for `k`-fold parallel QIP(3)**: any single-copy dual certificate
`(Z₁, Z₂, μ₁, μ₂)` bounds the acceptance probability of every entangled prover on
`parallelRepeatVerifier V k` by `(μ₁ * μ₂) ^ k`. -/
private theorem acceptProb_le_of_dual_witness (V : QIPVerifier 3 VReg MReg) {k d : ℕ}
    (P : UnitaryProver (parallelRepeatVerifier V k) (Fin (d + 1))) (hp_pos : 0 < P.acceptProb)
    {Z₁ Z₂ : Matrix VReg VReg ℂ} (hZ₁_pd : Z₁.PosDef) (hZ₂_pd : Z₂.PosDef) {μ₁ μ₂ : ℝ}
    (hμ₂_pos : 0 < μ₂) (hZ_dom : (Z₁ - posDefInv hZ₂_pd).PosSemidef)
    (hK1_le : ∀ ρ₁ ∈ qip3StateSet1 V, (Z₁ * ρ₁).trace.re ≤ μ₁)
    (hK2_le : ∀ ρ₂ ∈ qip3StateSet2 V, (Z₂ * ρ₂).trace.re ≤ μ₂) :
    P.acceptProb ≤ (μ₁ * μ₂) ^ k := by
  let Vk := parallelRepeatVerifier V k
  let φ₁_afterP :=
    unitaryEquiv (unitaryRight (P.turn ⟨0, by decide⟩)) (P.stateAfter 0 (by decide))
  let accVec : EuclideanSpace ℂ (((Fin k → VReg) × (Fin k → MReg)) × Fin (d + 1)) :=
    WithLp.toLp 2 fun x => if x.fst.fst ∈ Vk.acc then P.finalState.ofLp x else 0
  obtain ⟨hacc_norm_sq, hτk_dm⟩ := isAcceptingDensity_accVec Vk P hp_pos
  let φ₂_joint := unitaryEquiv (unitaryLeft (star (Vk.step ⟨1, by decide⟩))) accVec
  have hinner_p : ⟪φ₂_joint, φ₁_afterP⟫_ℂ = (P.acceptProb : ℂ) := by
    have h1 :=
      (unitaryEquiv (unitaryLeft (τ := Fin (d + 1)) (Vk.step ⟨1, by decide⟩))).inner_map_map
        φ₂_joint φ₁_afterP
    have hcancel :
        unitaryEquiv (unitaryLeft (τ := Fin (d + 1)) (Vk.step ⟨1, by decide⟩)) φ₂_joint =
          accVec := by
      dsimp only [φ₂_joint]
      rw [← unitaryLeft_star, unitaryEquiv_star_eq_symm, LinearIsometryEquiv.apply_symm_apply]
    have hfinal :
        unitaryEquiv (unitaryLeft (τ := Fin (d + 1)) (Vk.step ⟨1, by decide⟩)) φ₁_afterP =
          P.finalState := rfl
    rw [hcancel, hfinal] at h1
    rw [← h1, ← hacc_norm_sq, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, accVec, Complex.ofReal_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x.fst.fst ∈ Vk.acc
    · simp only [hx, ↓reduceIte]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · simp [hx]
  let Aop : Matrix (Fin k → VReg) (Fin k → VReg) ℂ := kronPow (posDefInvSqrt hZ₂_pd) k
  let Bop : Matrix (Fin k → VReg) (Fin k → VReg) ℂ := kronPow (psdSqrt hZ₂_pd.posSemidef) k
  have hinner_lift :
      ⟪liftVOp Bop φ₂_joint, liftVOp Aop φ₁_afterP⟫_ℂ = ⟪φ₂_joint, φ₁_afterP⟫_ℂ := by
    have hBA : Bopᴴ * Aop = 1 := by
      dsimp only [Aop, Bop]
      rw [kronPow_conjTranspose, (psdSqrt_isHermitian hZ₂_pd.posSemidef).eq, ← kronPow_mul,
        psdSqrt_mul_posDefInvSqrt hZ₂_pd, kronPow_one]
    rw [inner_liftVOp, hBA]
    simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true, Complex.star_def]
    conv_lhs =>
      arg 2
      ext m
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hbound1 : ‖liftVOp Aop φ₁_afterP‖ ^ 2 ≤ μ₁ ^ k := by
    have hAA : Aopᴴ * Aop = kronPow (posDefInv hZ₂_pd) k := by
      dsimp only [Aop]
      rw [kronPow_conjTranspose, (posDefInvSqrt_isHermitian hZ₂_pd).eq, ← kronPow_mul,
        posDefInvSqrt_mul_self hZ₂_pd]
    rw [norm_sq_liftVOp, hAA, partialTraceRight_qip3_afterP]
    have hσk_dm := (isDensityMatrix_pureState P.norm_initState).partialTraceRight
    have hdiff_nn := re_trace_mul_nonneg
      (kronPow_sub_posSemidef (posDefInv_posDef hZ₂_pd).posSemidef hZ_dom k)
      (isDensityMatrix_qip3Channel1 Vk hσk_dm).posSemidef
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hdiff_nn
    linarith [channel1_kronPow_bound V hZ₁_pd.posSemidef hK1_le k _ hσk_dm]
  have hbound2 : ‖liftVOp Bop φ₂_joint‖ ^ 2 ≤ P.acceptProb * μ₂ ^ k := by
    have hBB : Bopᴴ * Bop = kronPow Z₂ k := by
      dsimp only [Bop]
      rw [kronPow_conjTranspose, (psdSqrt_isHermitian hZ₂_pd.posSemidef).eq, ← kronPow_mul,
        psdSqrt_mul_self hZ₂_pd.posSemidef]
    rw [norm_sq_liftVOp, hBB, partialTraceRight_qip3_accStep Vk P hp_pos, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left
      (channel2_kronPow_bound V hZ₂_pd.posSemidef hμ₂_pos.le hK2_le k _ hτk_dm) hp_pos.le
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (liftVOp Bop φ₂_joint) (liftVOp Aop φ₁_afterP)
  rw [hinner_lift, hinner_p, Complex.norm_real, Real.norm_of_nonneg hp_pos.le] at hcs
  have hsq_le : P.acceptProb * P.acceptProb ≤ P.acceptProb * (μ₁ * μ₂) ^ k :=
    calc P.acceptProb * P.acceptProb = P.acceptProb ^ 2 := (sq _).symm
      _ ≤ (‖liftVOp Bop φ₂_joint‖ * ‖liftVOp Aop φ₁_afterP‖) ^ 2 :=
        pow_le_pow_left₀ hp_pos.le hcs 2
      _ = ‖liftVOp Bop φ₂_joint‖ ^ 2 * ‖liftVOp Aop φ₁_afterP‖ ^ 2 := mul_pow _ _ 2
      _ ≤ (P.acceptProb * μ₂ ^ k) * μ₁ ^ k :=
        mul_le_mul hbound2 hbound1 (sq_nonneg _)
          (mul_nonneg hp_pos.le (pow_nonneg hμ₂_pos.le k))
      _ = P.acceptProb * (μ₁ * μ₂) ^ k := by
        rw [mul_pow]
        ring
  exact le_of_mul_le_mul_left hsq_le hp_pos

/-- **Exact parallel repetition soundness for 3-message QIP** ([KitaevWatrous2000], [Watrous2008]):
for any 3-message verifier `V` with `qipUnitaryValue V ≤ s` (`0 ≤ s`) and any `k : ℕ`, the `k`-fold
parallel AND verifier `parallelRepeatVerifier V k` has soundness at most `s ^ k` against arbitrary
entangled provers. -/
theorem qip3_parallel_soundness (V : QIPVerifier 3 VReg MReg) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : qipUnitaryValue V ≤ s) (k : ℕ) :
    qipUnitaryValue (parallelRepeatVerifier V k) ≤ s ^ k := by
  cases k with
  | zero => simpa only [pow_zero] using qipUnitaryValue_le_one (parallelRepeatVerifier V 0)
  | succ k' =>
    let k := k' + 1
    rw [qipUnitaryValue_le_iff]
    intro d P
    by_contra hgt
    push Not at hgt
    have hp_pos : 0 < P.acceptProb := lt_of_le_of_lt (pow_nonneg hs0 k) hgt
    have h2k_pos : (0 : ℝ) < 2 * k := by positivity
    have hrt : Real.sqrt s < (P.acceptProb) ^ ((1 : ℝ) / (2 * k)) := by
      rw [← Real.rpow_lt_rpow_iff (Real.sqrt_nonneg s) (Real.rpow_nonneg hp_pos.le _) h2k_pos,
        ← Real.rpow_mul hp_pos.le, one_div_mul_cancel h2k_pos.ne', Real.rpow_one,
        show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul,
        Real.sq_sqrt hs0]
      exact hgt
    let lam : ℝ := (Real.sqrt s + P.acceptProb ^ ((1 : ℝ) / (2 * k))) / 2
    have hlam_gt : Real.sqrt s < lam := by
      dsimp only [lam]
      linarith
    have hlam_pow_lt : (lam ^ 2) ^ k < P.acceptProb := by
      have h := Real.rpow_lt_rpow (lt_of_le_of_lt (Real.sqrt_nonneg s) hlam_gt).le
        (show lam < P.acceptProb ^ ((1 : ℝ) / (2 * k)) by dsimp only [lam]; linarith) h2k_pos
      rwa [← Real.rpow_mul hp_pos.le, one_div_mul_cancel h2k_pos.ne', Real.rpow_one,
        show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul] at h
    obtain ⟨Z₁, Z₂, hZ₁_pd, hZ₂_pd, μ₁, μ₂, hμ₁_pos, hμ₂_pos, hμ_prod, hZ_dom, hK1_le, hK2_le⟩ :=
      exists_dual_witness V hs hlam_gt
    have hle := acceptProb_le_of_dual_witness V P hp_pos hZ₁_pd hZ₂_pd hμ₂_pos hZ_dom
      hK1_le hK2_le
    have hprod_le := pow_le_pow_left₀ (mul_nonneg hμ₁_pos.le hμ₂_pos.le) hμ_prod k
    linarith [hle.trans hprod_le]

/-- **3-Message Parallel Amplification Theorem** ([KitaevWatrous2000], [Watrous2008]):
`k`-fold parallel AND repetition stays strictly in 3 messages, preserves perfect completeness `1`,
and reduces soundness error exponentially from `s` to `s ^ k` against arbitrary entangled
provers. -/
theorem qip3_parallel_amplification (V : QIPVerifier 3 VReg MReg) (k : ℕ) :
    ((∃ (d : ℕ) (P : UnitaryProver V (Fin (d + 1))), P.acceptProb = 1) →
      qipUnitaryValue (parallelRepeatVerifier V k) = 1) ∧
    (∀ {s : ℝ}, 0 ≤ s → qipUnitaryValue V ≤ s →
      qipUnitaryValue (parallelRepeatVerifier V k) ≤ s ^ k) := by
  refine ⟨?_, fun hs0 hs => qip3_parallel_soundness V hs0 hs k⟩
  rintro ⟨d, P, hP⟩
  exact (qip3_parallel_perfect_completeness hP k).2

end ParallelSoundness

universe u

/-- For any soundness threshold `s ∈ [0, 1)` and any target error `ε > 0`, there exists a single
repetition count `k` (depending only on `s` and `ε`) such that for every 3-message verifier `V`,
`parallelRepeatVerifier V k` preserves perfect completeness `1` and drives any soundness bound
`qipUnitaryValue V ≤ s` to at most `ε` against arbitrary entangled provers. -/
theorem qip3_parallel_amplification_arbitrary {s ε : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hε : 0 < ε) :
    ∃ k : ℕ,
      ∀ {VReg MReg : Type u} [Fintype VReg] [DecidableEq VReg]
        [Fintype MReg] [DecidableEq MReg] (V : QIPVerifier 3 VReg MReg),
        ((∃ (d : ℕ) (P : UnitaryProver V (Fin (d + 1))), P.acceptProb = 1) →
          qipUnitaryValue (parallelRepeatVerifier V k) = 1) ∧
        (qipUnitaryValue V ≤ s →
          qipUnitaryValue (parallelRepeatVerifier V k) ≤ ε) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hs1
  refine ⟨k, fun V => ⟨(qip3_parallel_amplification V k).1, fun hs =>
    ((qip3_parallel_amplification V k).2 hs0 hs).trans hk.le⟩⟩

end Cslib.Quantum
