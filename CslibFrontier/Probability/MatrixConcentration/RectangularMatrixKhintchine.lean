/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Block

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Contained Schatten-`2^m` Trace Hölder and Complex Rectangular Matrix Khintchine

This module gives an elementary, self-contained proof of Complex Rectangular Matrix Khintchine
without Lieb's concavity theorem, Golden–Thompson, or symmetrization:

1. **Reflection-Doubling Schatten-`2^m` Trace Hölder Inequality (`schatten_trace_holder`)**:
   for every `m ≥ 1` (`p = 2 ^ m`) and complex square matrices `M_1, ..., M_p`,
   `‖(M_1 * ... * M_p).trace‖ ≤ ∏ k, schattenNorm p (M_k)`.
2. **Scalar Binomial Smoothness (`scalar_binomial_smoothness`)**:
   for every `t ≥ 1` and `a, b ≥ 0`,
   `(a + b) ^ (2 * t) - 2 * t * a ^ (2 * t - 1) * b ≤ (a ^ 2 + 2 * (2 * t - 1) * b ^ 2) ^ t`.
3. **Complex Rectangular Matrix Khintchine (`complex_rectangular_matrix_khintchine`)**:
   for rectangular complex matrices `X_1, ..., X_k : Matrix ιL ιR ℂ` with
   `8 ≤ card ιL + card ιR` and mutually independent finite-support complex random variables
   `ζ_1, ..., ζ_k` with zero mean and modulus at most `1`,
   `𝔼[‖∑ i, ζ_i • X_i‖] ≤ √2 * e * √(log (|ιL| + |ιR|)) * (∑ i, ‖X_i‖ ^ 2) ^ (1 / 2)`.

## Main definitions

* `Cslib.Probability.MatrixConcentration.schattenPow`: the `2t`-th power of the
  Schatten-`2t` norm, `((Mᴴ * M) ^ t).trace.re`.
* `Cslib.Probability.MatrixConcentration.schattenNorm`: the Schatten-`p` norm for even `p`.
* `Cslib.Probability.MatrixConcentration.hermitianDilation`: Hermitian block dilation
  `fromBlocks 0 M Mᴴ 0` of a rectangular complex matrix `M`.

## Main results

* `Cslib.Probability.MatrixConcentration.schatten_trace_holder`: reflection-doubling
  Schatten-`2^m` trace Hölder inequality.
* `Cslib.Probability.MatrixConcentration.scalar_binomial_smoothness`: elementary scalar
  binomial smoothness inequality.
* `Cslib.Probability.MatrixConcentration.complex_rectangular_matrix_khintchine`:
  non-symmetrized complex rectangular Matrix Khintchine inequality.
-/

public section

namespace Cslib.Probability.MatrixConcentration

open Finset Matrix
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

/-! ### Schatten-`2t` norms and Hermitian spectral helpers -/

/-- The `2t`-th power of the Schatten-`2t` norm of a square complex matrix `M`:
`Tr((Mᴴ * M)^t).re`. -/
@[expose] noncomputable def schattenPow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℕ) (M : Matrix ι ι ℂ) : ℝ :=
  ((Mᴴ * M) ^ t).trace.re

/-- The Schatten-`p` norm of a square complex matrix `M` (used for even `p = 2t ≥ 2`). -/
@[expose] noncomputable def schattenNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (M : Matrix ι ι ℂ) : ℝ :=
  (schattenPow (p / 2) M) ^ ((1 : ℝ) / (p : ℝ))

private lemma two_pow_eq_two_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m = 2 * 2 ^ (m - 1) := by
  have h : m = (m - 1) + 1 := by omega
  conv_lhs => rw [h, pow_succ']

section SpectralHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isHermitian_pow_eq_conj_diagonal {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℕ) :
    H ^ t = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) ^ t) *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mul : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_star : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  induction t with
  | zero =>
    simp only [pow_zero]
    have hdiag1 : Matrix.diagonal (fun _ : ι => (1 : ℂ)) = (1 : Matrix ι ι ℂ) :=
      Matrix.diagonal_one
    rw [hdiag1, Matrix.mul_one, hU_mul]
  | succ t ih =>
    rw [pow_succ, ih]
    calc (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) ^ t) * Uᴴ) * H
        = (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) ^ t) * Uᴴ) *
          (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) :=
          congrArg (fun X => (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) ^ t) * Uᴴ) * X)
            hspec
      _ = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) ^ t) *
            ((Uᴴ * U) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) ^ t) *
            Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
          rw [hU_star, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) ^ (t + 1)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          rfl

private lemma isHermitian_trace_pow {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℕ) :
    (H ^ t).trace = ∑ i : ι, (hH.eigenvalues i : ℂ) ^ t := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_star : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  rw [isHermitian_pow_eq_conj_diagonal hH t, Matrix.trace_mul_cycle, hU_star, Matrix.one_mul,
    Matrix.trace_diagonal]

private lemma isHermitian_trace_pow_re {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℕ) :
    (H ^ t).trace.re = ∑ i : ι, (hH.eigenvalues i) ^ t := by
  rw [isHermitian_trace_pow hH t, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma isHermitian_trace_pow_eq_ofReal {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℕ) :
    (H ^ t).trace = ((H ^ t).trace.re : ℂ) := by
  rw [isHermitian_trace_pow_re hH t, isHermitian_trace_pow hH t, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_pow]

private lemma isHermitian_l2OpNorm_le_of_eigenvalues_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {R : ℝ} (hR : 0 ≤ R) (heig : ∀ i : ι, |hH.eigenvalues i| ≤ R) :
    ‖H‖ ≤ R := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU_le : ‖U‖ ≤ 1 := by
    have hU_mul : Uᴴ * U = 1 := by
      simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      simp
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      rwa [← Matrix.l2_opNorm_conjTranspose_mul_self, hU_mul]
    nlinarith [norm_nonneg U]
  have hspec : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hD : ‖Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))‖ ≤ R := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hR]
    intro i
    simpa [Complex.norm_real, Real.norm_eq_abs] using heig i
  calc ‖H‖ = ‖U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ‖ := congrArg norm hspec
    _ ≤ ‖U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))‖ * ‖Uᴴ‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U‖ * ‖Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))‖) * ‖U‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg U)
    _ ≤ (1 * R) * 1 := by gcongr
    _ = R := by ring

private lemma abs_eigenvalue_le_l2OpNorm {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    |hH.eigenvalues i| ≤ ‖H‖ := by
  let u := hH.eigenvectorBasis i
  have hu : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hHu : Matrix.toEuclideanLin H u = (hH.eigenvalues i : ℂ) • u := by
    ext r
    have hv := congrFun (hH.mulVec_eigenvectorBasis i) r
    simpa only [u, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Pi.smul_apply,
      WithLp.ofLp_smul, Complex.real_smul, smul_eq_mul] using hv
  have hle : ‖Matrix.toEuclideanLin H u‖ ≤ ‖H‖ * ‖u‖ :=
    ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := ι) (n := ι)).trans LinearMap.toContinuousLinearMap H) u
  rw [hHu, norm_smul, hu, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at hle
  exact hle

theorem schattenPow_nonneg (t : ℕ) (M : Matrix ι ι ℂ) : 0 ≤ schattenPow t M := by
  have hPSD := Matrix.posSemidef_conjTranspose_mul_self M
  rw [schattenPow, isHermitian_trace_pow_re hPSD.isHermitian t]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (hPSD.eigenvalues_nonneg i) t

theorem schattenNorm_nonneg (p : ℕ) (M : Matrix ι ι ℂ) : 0 ≤ schattenNorm p M :=
  Real.rpow_nonneg (schattenPow_nonneg (p / 2) M) _

theorem schattenNorm_pow_two_mul {t : ℕ} (ht : 1 ≤ t) (M : Matrix ι ι ℂ) :
    schattenNorm (2 * t) M ^ (2 * t) = schattenPow t M := by
  have hdiv : (2 * t) / 2 = t := Nat.mul_div_right t two_pos
  have h2t : (2 * t : ℝ) ≠ 0 := by positivity
  rw [schattenNorm, hdiv, ← Real.rpow_natCast, ← Real.rpow_mul (schattenPow_nonneg t M)]
  have hmul : (1 : ℝ) / ((2 * t : ℕ) : ℝ) * ((2 * t : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp [h2t]
  rw [hmul, Real.rpow_one]

theorem l2OpNorm_pow_le_schattenPow {t : ℕ} (ht : 1 ≤ t) (M : Matrix ι ι ℂ) :
    ‖M‖ ^ (2 * t) ≤ schattenPow t M := by
  have hPSD := Matrix.posSemidef_conjTranspose_mul_self M
  have hH := hPSD.isHermitian
  have hR_nn : 0 ≤ (schattenPow t M) ^ ((1 : ℝ) / (t : ℝ)) :=
    Real.rpow_nonneg (schattenPow_nonneg t M) _
  have heig : ∀ i : ι, |hH.eigenvalues i| ≤ (schattenPow t M) ^ ((1 : ℝ) / (t : ℝ)) := by
    intro i
    have hnn : 0 ≤ hH.eigenvalues i := hPSD.eigenvalues_nonneg i
    rw [abs_of_nonneg hnn]
    have hsingle : (hH.eigenvalues i) ^ t ≤ schattenPow t M := by
      rw [schattenPow, isHermitian_trace_pow_re hH t]
      exact Finset.single_le_sum (f := fun j => (hH.eigenvalues j) ^ t)
        (fun j _ => pow_nonneg (hPSD.eigenvalues_nonneg j) t) (Finset.mem_univ i)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hpow := Real.rpow_le_rpow (pow_nonneg hnn t) hsingle (by positivity : (0 : ℝ) ≤ 1 / t)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hnn, mul_one_div_cancel ht_pos.ne',
      Real.rpow_one] at hpow
  have hMsq : ‖M‖ ^ 2 ≤ (schattenPow t M) ^ ((1 : ℝ) / (t : ℝ)) := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
    exact isHermitian_l2OpNorm_le_of_eigenvalues_le hH hR_nn heig
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  calc ‖M‖ ^ (2 * t) = (‖M‖ ^ 2) ^ t := by rw [pow_mul]
    _ ≤ ((schattenPow t M) ^ ((1 : ℝ) / (t : ℝ))) ^ t :=
        pow_le_pow_left₀ (sq_nonneg _) hMsq t
    _ = schattenPow t M := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (schattenPow_nonneg t M),
          one_div_mul_cancel ht_pos.ne', Real.rpow_one]

/-- Operator norm is bounded by the Schatten-`2t` norm (`t ≥ 1`). -/
theorem l2OpNorm_le_schattenNorm {t : ℕ} (ht : 1 ≤ t) (M : Matrix ι ι ℂ) :
    ‖M‖ ≤ schattenNorm (2 * t) M := by
  have h2t : 2 * t ≠ 0 := by omega
  refine le_of_pow_le_pow_left₀ h2t (schattenNorm_nonneg (2 * t) M) ?_
  rw [schattenNorm_pow_two_mul ht]
  exact l2OpNorm_pow_le_schattenPow ht M

/-- For a Hermitian matrix `H`, `‖H‖_{S_{2t}} ≤ d^{1/(2t)} ‖H‖`. -/
theorem schattenNorm_le_of_isHermitian {t : ℕ} (ht : 1 ≤ t) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    schattenNorm (2 * t) H ≤ (Fintype.card ι : ℝ) ^ ((1 : ℝ) / ((2 * t : ℕ) : ℝ)) * ‖H‖ := by
  have h2t_ne : 2 * t ≠ 0 := by omega
  have h2t_pos : (0 : ℝ) < ((2 * t : ℕ) : ℝ) := by positivity
  refine le_of_pow_le_pow_left₀ h2t_ne (by positivity) ?_
  rw [schattenNorm_pow_two_mul ht, mul_pow]
  have hcard_pow : ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / ((2 * t : ℕ) : ℝ))) ^ (2 * t) =
      (Fintype.card ι : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel h2t_pos.ne', Real.rpow_one]
  rw [hcard_pow]
  have hHsq : (Hᴴ * H) ^ t = H ^ (2 * t) := by
    rw [hH.eq, ← sq, ← pow_mul]
  rw [schattenPow, hHsq, isHermitian_trace_pow_re hH (2 * t)]
  calc ∑ i : ι, (hH.eigenvalues i) ^ (2 * t)
      ≤ ∑ _i : ι, ‖H‖ ^ (2 * t) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have habs : (hH.eigenvalues i) ^ (2 * t) = |hH.eigenvalues i| ^ (2 * t) := by
          rw [pow_mul, pow_mul, sq_abs]
        rw [habs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_eigenvalue_le_l2OpNorm hH i) (2 * t)
    _ = (Fintype.card ι : ℝ) * ‖H‖ ^ (2 * t) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma mul_conjTranspose_pow {t : ℕ} (M : Matrix ι ι ℂ) :
    (M * Mᴴ) ^ (t + 1) = M * (Mᴴ * M) ^ t * Mᴴ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

/-- Adjoint invariance of `schattenPow` for `t ≥ 1`. -/
theorem schattenPow_conjTranspose {t : ℕ} (ht : 1 ≤ t) (M : Matrix ι ι ℂ) :
    schattenPow t Mᴴ = schattenPow t M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [schattenPow, Matrix.conjTranspose_conjTranspose]
  rw [mul_conjTranspose_pow M, Matrix.trace_mul_cycle, ← pow_succ']

/-- Adjoint invariance of `schattenNorm` for even `p = 2t ≥ 2`. -/
theorem schattenNorm_conjTranspose {t : ℕ} (ht : 1 ≤ t) (M : Matrix ι ι ℂ) :
    schattenNorm (2 * t) Mᴴ = schattenNorm (2 * t) M := by
  have hdiv : (2 * t) / 2 = t := Nat.mul_div_right t two_pos
  simp only [schattenNorm, hdiv, schattenPow_conjTranspose ht]

/-- Homogeneity of `schattenPow` under real scalar multiplication. -/
theorem schattenPow_smul_real (t : ℕ) (c : ℝ) (M : Matrix ι ι ℂ) :
    schattenPow t ((c : ℂ) • M) = c ^ (2 * t) * schattenPow t M := by
  have hmul : ((c : ℂ) • M)ᴴ * ((c : ℂ) • M) = ((c ^ 2 : ℝ) : ℂ) • (Mᴴ * M) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, sq, Complex.ofReal_mul]
  rw [schattenPow, hmul, smul_pow, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, ← pow_mul, schattenPow]

theorem schattenNorm_eq_zero_iff {t : ℕ} (ht : 1 ≤ t) (M : Matrix ι ι ℂ) :
    schattenNorm (2 * t) M = 0 ↔ M = 0 := by
  constructor
  · intro h
    have hnorm : ‖M‖ ≤ 0 := by
      rw [← h]
      exact l2OpNorm_le_schattenNorm ht M
    exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg M))
  · rintro rfl
    have h2t_pos : (0 : ℝ) < (1 : ℝ) / ((2 * t : ℕ) : ℝ) := by positivity
    have hdiv : (2 * t) / 2 = t := Nat.mul_div_right t two_pos
    have ht_ne : t ≠ 0 := by omega
    rw [schattenNorm, hdiv, schattenPow, Matrix.conjTranspose_zero, Matrix.zero_mul,
      zero_pow ht_ne, Matrix.trace_zero, Complex.zero_re, Real.zero_rpow h2t_pos.ne']

omit [DecidableEq ι] in
/-- Trace Cauchy–Schwarz inequality via Frobenius inner product:
`‖(X * Y).trace‖ ^ 2 ≤ (Xᴴ * X).trace.re * (Yᴴ * Y).trace.re`. -/
private lemma norm_trace_mul_sq_le (X Y : Matrix ι ι ℂ) :
    ‖(X * Y).trace‖ ^ 2 ≤ (Xᴴ * X).trace.re * (Yᴴ * Y).trace.re := by
  have hX : (Xᴴ * X).trace.re = ∑ i : ι, ∑ j : ι, ‖X i j‖ ^ 2 := by
    change (∑ j : ι, (Xᴴ * X) j j).re = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hY : (Yᴴ * Y).trace.re = ∑ i : ι, ∑ j : ι, ‖Y j i‖ ^ 2 := by
    change (∑ i : ι, (Yᴴ * Y) i i).re = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have htri : ‖(X * Y).trace‖ ≤ ∑ p : ι × ι, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by
    change ‖∑ i : ι, (X * Y) i i‖ ≤ _
    calc ‖∑ i : ι, (X * Y) i i‖
        = ‖∑ i : ι, ∑ j : ι, X i j * Y j i‖ := rfl
      _ = ‖∑ p : ι × ι, X p.1 p.2 * Y p.2 p.1‖ := by rw [Fintype.sum_prod_type]
      _ ≤ ∑ p : ι × ι, ‖X p.1 p.2 * Y p.2 p.1‖ := norm_sum_le _ _
      _ = ∑ p : ι × ι, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by
          refine Finset.sum_congr rfl fun p _ => norm_mul _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.2 p.1‖)
  have hX' : ∑ p : ι × ι, ‖X p.1 p.2‖ ^ 2 = (Xᴴ * X).trace.re := by
    rw [Fintype.sum_prod_type, hX]
  have hY' : ∑ p : ι × ι, ‖Y p.2 p.1‖ ^ 2 = (Yᴴ * Y).trace.re := by
    rw [Fintype.sum_prod_type, hY]
  rw [hX', hY'] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

private lemma conjTranspose_listProd (L : List (Matrix ι ι ℂ)) :
    L.prodᴴ = (L.reverse.map Matrix.conjTranspose).prod := by
  induction L with
  | nil => simp
  | cons A L ih =>
    simp only [List.prod_cons, Matrix.conjTranspose_mul, ih, List.reverse_cons,
      List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]

/-- Alternating sequence of `n` consecutive pairs `(Aᴴ, A)`. -/
private def altPairs (A : Matrix ι ι ℂ) : ℕ → List (Matrix ι ι ℂ)
  | 0 => []
  | n + 1 => Aᴴ :: A :: altPairs A n

omit [Fintype ι] [DecidableEq ι] in
private lemma altPairs_length (A : Matrix ι ι ℂ) (n : ℕ) :
    (altPairs A n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [altPairs, List.length_cons, ih]; omega

omit [Fintype ι] [DecidableEq ι] in
private lemma altPairs_append (A : Matrix ι ι ℂ) (a b : ℕ) :
    altPairs A a ++ altPairs A b = altPairs A (a + b) := by
  induction a with
  | zero => simp [altPairs]
  | succ a ih =>
    simp only [altPairs, List.cons_append, ih]
    rw [Nat.succ_add]
    rfl

omit [Fintype ι] [DecidableEq ι] in
private lemma altPairs_reverse_map (A : Matrix ι ι ℂ) (n : ℕ) :
    (altPairs A n).reverse.map Matrix.conjTranspose = altPairs A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [altPairs, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      Matrix.conjTranspose_conjTranspose, ih]
    have h1 : altPairs A n ++ [Aᴴ] ++ [A] = altPairs A n ++ altPairs A 1 := by
      simp [altPairs]
    rw [h1, altPairs_append]
    rfl

private lemma altPairs_prod (A : Matrix ι ι ℂ) (n : ℕ) :
    (altPairs A n).prod = (Aᴴ * A) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [altPairs, List.prod_cons, ih, pow_succ', Matrix.mul_assoc]

omit [DecidableEq ι] in
private lemma continuous_matrix_trace :
    Continuous (fun N : Matrix ι ι ℂ => N.trace) := by
  change Continuous (fun N : Matrix ι ι ℂ => ∑ i : ι, N i i)
  fun_prop

private lemma continuous_schattenPow (t : ℕ) :
    Continuous (schattenPow (ι := ι) t) := by
  unfold schattenPow
  have h1 : Continuous (fun M : Matrix ι ι ℂ => Mᴴ) := continuous_star
  exact Complex.continuous_re.comp
    (continuous_matrix_trace.comp ((h1.mul continuous_id).pow t))

private lemma continuous_listProd_trace (p : ℕ) :
    Continuous (fun M : Fin p → Matrix ι ι ℂ => ‖(List.ofFn M).prod.trace‖) := by
  have hprod : Continuous (fun M : Fin p → Matrix ι ι ℂ => (List.ofFn M).prod) := by
    induction p with
    | zero =>
      simp only [List.ofFn_zero, List.prod_nil]
      exact continuous_const
    | succ p ih =>
      have hrewrite : (fun M : Fin (p + 1) → Matrix ι ι ℂ => (List.ofFn M).prod) =
          fun M => M 0 * (List.ofFn (fun j : Fin p => M j.succ)).prod := by
        funext M
        rw [List.ofFn_succ, List.prod_cons]
      rw [hrewrite]
      exact (continuous_apply 0).mul
        (ih.comp (continuous_pi fun j => continuous_apply j.succ))
  exact continuous_norm.comp (continuous_matrix_trace.comp hprod)

private lemma list_trace_append_comm (L₁ L₂ : List (Matrix ι ι ℂ)) :
    (L₁ ++ L₂).prod.trace = (L₂ ++ L₁).prod.trace := by
  rw [List.prod_append, List.prod_append, Matrix.trace_mul_comm]

private lemma isCompact_schattenUnitBall {t : ℕ} (ht : 1 ≤ t) :
    IsCompact {A : Matrix ι ι ℂ | schattenPow t A ≤ 1} := by
  have hclosed : IsClosed {A : Matrix ι ι ℂ | schattenPow t A ≤ 1} :=
    isClosed_le (continuous_schattenPow t) continuous_const
  have hsub : {A : Matrix ι ι ℂ | schattenPow t A ≤ 1} ⊆
      Metric.closedBall (0 : Matrix ι ι ℂ) 1 := by
    intro A hA
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpow : ‖A‖ ^ (2 * t) ≤ 1 := (l2OpNorm_pow_le_schattenPow ht A).trans hA
    exact le_of_pow_le_pow_left₀ (by omega : 2 * t ≠ 0) zero_le_one
      (by simpa only [one_pow] using hpow)
  exact (isCompact_closedBall (0 : Matrix ι ι ℂ) 1).of_isClosed_subset hclosed hsub

private lemma schattenUnitBall_mem_ref {t : ℕ} (ht : 1 ≤ t) {K : List (Matrix ι ι ℂ)}
    (hK : ∀ A ∈ K, schattenPow t A ≤ 1) :
    ∀ A ∈ K.reverse.map Matrix.conjTranspose ++ K, schattenPow t A ≤ 1 := by
  intro A hA
  rcases List.mem_append.mp hA with hA1 | hA2
  · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hA1
    rw [schattenPow_conjTranspose ht]
    exact hK X (List.mem_reverse.mp hX)
  · exact hK A hA2

private lemma schattenUnitBall_reflect_max {m : ℕ} (hm : 1 ≤ m) {C : ℝ}
    (hmax : ∀ L' : List (Matrix ι ι ℂ), L'.length = 2 ^ m →
      (∀ A ∈ L', schattenPow (2 ^ (m - 1)) A ≤ 1) → ‖L'.prod.trace‖ ≤ C)
    {L' : List (Matrix ι ι ℂ)} (hlen : L'.length = 2 ^ m)
    (hmem : ∀ A ∈ L', schattenPow (2 ^ (m - 1)) A ≤ 1) (hF : ‖L'.prod.trace‖ = C) :
    let L₁ := L'.take (2 ^ (m - 1))
    let Lref := L₁.reverse.map Matrix.conjTranspose ++ L₁
    Lref.length = 2 ^ m ∧ (∀ A ∈ Lref, schattenPow (2 ^ (m - 1)) A ≤ 1) ∧
      ‖Lref.prod.trace‖ = C := by
  set t : ℕ := 2 ^ (m - 1)
  have ht_pos : 1 ≤ t := Nat.one_le_pow _ _ two_pos
  have hp_eq : 2 ^ m = 2 * t := two_pow_eq_two_mul_pred hm
  set L₁ := L'.take t
  set L₂ := L'.drop t
  have hL₁_len : L₁.length = t := by simp only [L₁, List.length_take, hlen, hp_eq]; omega
  have hL₂_len : L₂.length = t := by simp only [L₂, List.length_drop, hlen, hp_eq]; omega
  set LrefL := L₁.reverse.map Matrix.conjTranspose ++ L₁
  set LrefR := L₂.reverse.map Matrix.conjTranspose ++ L₂
  have hlenL : LrefL.length = 2 ^ m := by
    simp only [LrefL, List.length_append, List.length_map, List.length_reverse, hL₁_len, hp_eq]
    omega
  have hlenR : LrefR.length = 2 ^ m := by
    simp only [LrefR, List.length_append, List.length_map, List.length_reverse, hL₂_len, hp_eq]
    omega
  have hmemL : ∀ A ∈ LrefL, schattenPow t A ≤ 1 :=
    schattenUnitBall_mem_ref ht_pos fun A hA => hmem A (List.mem_of_mem_take hA)
  have hmemR : ∀ A ∈ LrefR, schattenPow t A ≤ 1 :=
    schattenUnitBall_mem_ref ht_pos fun A hA => hmem A (List.mem_of_mem_drop hA)
  have hcs : C ^ 2 ≤ ‖LrefL.prod.trace‖ * ‖LrefR.prod.trace‖ := by
    have hsplit : L'.prod = L₁.prod * L₂.prod := by
      rw [← List.prod_append, List.take_append_drop]
    rw [← hF, hsplit, List.prod_append, ← conjTranspose_listProd, List.prod_append,
      ← conjTranspose_listProd]
    have h1 := norm_trace_mul_sq_le L₁.prod L₂.prod
    have hnnR : 0 ≤ (L₂.prodᴴ * L₂.prod).trace.re := by
      simpa only [schattenPow, pow_one] using schattenPow_nonneg 1 L₂.prod
    exact h1.trans (mul_le_mul (Complex.re_le_norm _) (Complex.re_le_norm _) hnnR (norm_nonneg _))
  have hleL : ‖LrefL.prod.trace‖ ≤ C := hmax LrefL hlenL hmemL
  have hleR : ‖LrefR.prod.trace‖ ≤ C := hmax LrefR hlenR hmemR
  refine ⟨hlenL, hmemL, le_antisymm hleL ?_⟩
  by_cases hC0 : C = 0
  · rw [hC0]; exact norm_nonneg _
  · have hCpos : 0 < C := lt_of_le_of_ne (hF ▸ norm_nonneg _) (Ne.symm hC0)
    have hmul : C * C ≤ ‖LrefL.prod.trace‖ * C := by
      calc C * C = C ^ 2 := (sq C).symm
        _ ≤ ‖LrefL.prod.trace‖ * ‖LrefR.prod.trace‖ := hcs
        _ ≤ ‖LrefL.prod.trace‖ * C := mul_le_mul_of_nonneg_left hleR (norm_nonneg _)
    exact le_of_mul_le_mul_right hmul hCpos

private lemma cyclic_swap_preserves {P : Matrix ι ι ℂ → Prop} {len : ℕ} {C : ℝ}
    {A B : List (Matrix ι ι ℂ)}
    (hlen : (A ++ B).length = len) (hmem : ∀ X ∈ A ++ B, P X)
    (hC : ‖(A ++ B).prod.trace‖ = C) :
    (B ++ A).length = len ∧ (∀ X ∈ B ++ A, P X) ∧ ‖(B ++ A).prod.trace‖ = C := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [List.length_append, add_comm] using hlen
  · intro X hX
    apply hmem X
    simp only [List.mem_append] at hX ⊢
    exact hX.symm
  · rwa [list_trace_append_comm]

private lemma schattenUnitBall_double_altPairs {m : ℕ} (hm : 1 ≤ m) {C : ℝ}
    (hmax : ∀ L' : List (Matrix ι ι ℂ), L'.length = 2 ^ m →
      (∀ A ∈ L', schattenPow (2 ^ (m - 1)) A ≤ 1) → ‖L'.prod.trace‖ ≤ C)
    (M₀ : Fin (2 ^ m) → Matrix ι ι ℂ)
    (hM₀_mem : ∀ k, schattenPow (2 ^ (m - 1)) (M₀ k) ≤ 1)
    (hM₀_C : ‖(List.ofFn M₀).prod.trace‖ = C) :
    ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ∃ Lk : List (Matrix ι ι ℂ), Lk.length = 2 ^ m ∧
        (∀ X ∈ Lk, schattenPow (2 ^ (m - 1)) X ≤ 1) ∧ ‖Lk.prod.trace‖ = C ∧
        Lk.take (2 ^ k) = altPairs (M₀ ⟨0, Nat.two_pow_pos m⟩) (2 ^ (k - 1)) := by
  set t : ℕ := 2 ^ (m - 1)
  have ht_pos : 1 ≤ t := Nat.one_le_pow _ _ two_pos
  have hp_eq : 2 ^ m = 2 * t := two_pow_eq_two_mul_pred hm
  let A : Matrix ι ι ℂ := M₀ ⟨0, Nat.two_pow_pos m⟩
  intro k hk1 hkm
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hL0_mem : ∀ X ∈ List.ofFn M₀, schattenPow t X ≤ 1 := fun X hX => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hX; exact hM₀_mem j
      obtain ⟨href_len, href_mem, href_C⟩ :=
        schattenUnitBall_reflect_max hm hmax List.length_ofFn hL0_mem hM₀_C
      set T := (List.ofFn M₀).take t
      have hT_ne : T ≠ [] := by
        intro hnil
        have hlenT : T.length = t := by
          simp only [T, List.length_take, List.length_ofFn, hp_eq]; omega
        rw [hnil, List.length_nil] at hlenT; omega
      obtain ⟨hd, R, hT_eq⟩ := List.exists_cons_of_ne_nil hT_ne
      have hhd_eq : hd = A := by
        have h0 : T[0]'(by rw [hT_eq]; simp) = hd := by simp [hT_eq]
        exact h0.symm.trans (by simp [T, A])
      rw [hhd_eq] at hT_eq
      have href_eq : T.reverse.map Matrix.conjTranspose ++ T =
          R.reverse.map Matrix.conjTranspose ++ (altPairs A 1 ++ R) := by
        rw [hT_eq]; simp [altPairs, List.append_assoc]
      rw [href_eq] at href_len href_mem href_C
      obtain ⟨h1, h2, h3⟩ := cyclic_swap_preserves href_len href_mem href_C
      exact ⟨(altPairs A 1 ++ R) ++ R.reverse.map Matrix.conjTranspose, h1, h2, h3,
        by simp [altPairs]; rfl⟩
    · obtain ⟨Lk, hlen, hmem, hC_eq, htake⟩ := ih (by omega) (by omega)
      obtain ⟨href_len, href_mem, href_C⟩ :=
        schattenUnitBall_reflect_max hm hmax hlen hmem hC_eq
      set T := Lk.take t
      have hpow_le : 2 ^ k ≤ t := Nat.pow_le_pow_right two_pos (by omega)
      have hT_take : T.take (2 ^ k) = altPairs A (2 ^ (k - 1)) := by
        rw [List.take_take, Nat.min_eq_left hpow_le, htake]
      set R := T.drop (2 ^ k)
      have hT_split : T = altPairs A (2 ^ (k - 1)) ++ R := by
        rw [← hT_take, List.take_append_drop]
      have hpow_add : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
        have : k = (k - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ, mul_two]
      have href_eq : T.reverse.map Matrix.conjTranspose ++ T =
          R.reverse.map Matrix.conjTranspose ++ (altPairs A (2 ^ k) ++ R) := by
        conv_lhs => rw [hT_split]
        rw [List.reverse_append, List.map_append, altPairs_reverse_map, List.append_assoc,
          ← List.append_assoc (altPairs A (2 ^ (k - 1))), altPairs_append, hpow_add]
      rw [href_eq] at href_len href_mem href_C
      obtain ⟨h1, h2, h3⟩ := cyclic_swap_preserves href_len href_mem href_C
      refine ⟨(altPairs A (2 ^ k) ++ R) ++ R.reverse.map Matrix.conjTranspose, h1, h2, h3, ?_⟩
      have hlen_alt : (altPairs A (2 ^ k)).length = 2 ^ (k + 1) := by
        rw [altPairs_length, pow_succ']
      rw [Nat.add_sub_cancel, List.append_assoc, List.take_left' hlen_alt]

private lemma schatten_trace_holder_unitBall {m : ℕ} (hm : 1 ≤ m)
    {L : List (Matrix ι ι ℂ)} (hlen : L.length = 2 ^ m)
    (hmem : ∀ A ∈ L, schattenPow (2 ^ (m - 1)) A ≤ 1) :
    ‖L.prod.trace‖ ≤ 1 := by
  set t : ℕ := 2 ^ (m - 1)
  have ht_pos : 1 ≤ t := Nat.one_le_pow _ _ two_pos
  let B : Set (Matrix ι ι ℂ) := {A | schattenPow t A ≤ 1}
  let S : Set (Fin (2 ^ m) → Matrix ι ι ℂ) := Set.pi Set.univ fun _ => B
  have hS_compact : IsCompact S := isCompact_univ_pi fun _ => isCompact_schattenUnitBall ht_pos
  have h0B : (0 : Matrix ι ι ℂ) ∈ B := by
    change schattenPow t (0 : Matrix ι ι ℂ) ≤ 1
    rw [schattenPow, Matrix.conjTranspose_zero, Matrix.zero_mul, zero_pow (by omega),
      Matrix.trace_zero, Complex.zero_re]
    exact zero_le_one
  obtain ⟨M₀, hM₀_mem, hM₀_max⟩ :=
    hS_compact.exists_isMaxOn ⟨fun _ => 0, fun _ _ => h0B⟩
      (continuous_listProd_trace (2 ^ m)).continuousOn
  set C : ℝ := ‖(List.ofFn M₀).prod.trace‖
  have hmax_list : ∀ L' : List (Matrix ι ι ℂ), L'.length = 2 ^ m →
      (∀ A ∈ L', schattenPow t A ≤ 1) → ‖L'.prod.trace‖ ≤ C := by
    intro L' hlen' hmem'
    let f : Fin (2 ^ m) → Matrix ι ι ℂ := fun k => L'[k.val]'(by omega)
    have hf_list : List.ofFn f = L' :=
      List.ext_getElem (by simp [hlen']) fun i _ _ => by simp [f]
    have hle : ‖(List.ofFn f).prod.trace‖ ≤ C := hM₀_max fun k _ => hmem' _ (List.getElem_mem _)
    rwa [hf_list] at hle
  obtain ⟨Lm, hLm_len, _, hLm_C, hLm_take⟩ :=
    schattenUnitBall_double_altPairs hm hmax_list M₀ (fun k => hM₀_mem k (Set.mem_univ k)) rfl
      m hm le_rfl
  have hLm_eq : Lm = altPairs (M₀ ⟨0, Nat.two_pow_pos m⟩) t := by
    have htake_all : Lm.take Lm.length = Lm := List.take_length
    rw [hLm_len] at htake_all
    exact htake_all.symm.trans hLm_take
  have hC_le_one : C ≤ 1 := by
    rw [← hLm_C, hLm_eq, altPairs_prod]
    have hPSD := Matrix.posSemidef_conjTranspose_mul_self (M₀ ⟨0, Nat.two_pow_pos m⟩)
    rw [isHermitian_trace_pow_eq_ofReal hPSD.isHermitian t, Complex.norm_real]
    change ‖schattenPow t (M₀ ⟨0, Nat.two_pow_pos m⟩)‖ ≤ 1
    rw [Real.norm_of_nonneg (schattenPow_nonneg t _)]
    exact hM₀_mem _ (Set.mem_univ _)
  exact (hmax_list L hlen hmem).trans hC_le_one

private lemma listProd_ofFn_smul : ∀ (n : ℕ) (c : Fin n → ℂ) (F : Fin n → Matrix ι ι ℂ),
    (List.ofFn fun k => c k • F k).prod = (∏ k : Fin n, c k) • (List.ofFn F).prod
  | 0, _, _ => by simp
  | n + 1, c, F => by
    rw [List.ofFn_succ, List.prod_cons,
      listProd_ofFn_smul n (fun j => c j.succ) (fun j => F j.succ),
      List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]

/-- **Reflection-Doubling Schatten-`2^m` Trace Hölder Inequality:**
For every `m ≥ 1` (`p = 2 ^ m`) and every `p`-tuple of square complex matrices `M`,
`‖(M_0 * ... * M_{p-1}).trace‖ ≤ ∏ k, schattenNorm p (M k)`. -/
theorem schatten_trace_holder {m : ℕ} (hm : 1 ≤ m) (M : Fin (2 ^ m) → Matrix ι ι ℂ) :
    ‖(List.ofFn M).prod.trace‖ ≤ ∏ k : Fin (2 ^ m), schattenNorm (2 ^ m) (M k) := by
  by_cases hne : IsEmpty ι
  · simp only [trace_eq_zero_of_isEmpty, norm_zero]
    exact Finset.prod_nonneg fun k _ => schattenNorm_nonneg _ _
  set t : ℕ := 2 ^ (m - 1)
  have ht_pos : 1 ≤ t := Nat.one_le_pow _ _ two_pos
  have hp_eq : 2 ^ m = 2 * t := two_pow_eq_two_mul_pred hm
  by_cases hzero : ∃ k : Fin (2 ^ m), schattenNorm (2 ^ m) (M k) = 0
  · obtain ⟨k₀, hk₀⟩ := hzero
    have hMk0 : M k₀ = 0 := (schattenNorm_eq_zero_iff ht_pos (M k₀)).mp (hp_eq ▸ hk₀)
    have hmem0 : (0 : Matrix ι ι ℂ) ∈ List.ofFn M := hMk0 ▸ List.mem_ofFn.mpr ⟨k₀, rfl⟩
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem0
    rw [hl, List.prod_append, List.prod_cons, zero_mul, mul_zero, Matrix.trace_zero, norm_zero]
    exact Finset.prod_nonneg fun k _ => schattenNorm_nonneg _ _
  push Not at hzero
  have hpos : ∀ k : Fin (2 ^ m), 0 < schattenNorm (2 ^ m) (M k) := fun k =>
    lt_of_le_of_ne (schattenNorm_nonneg _ _) (Ne.symm (hzero k))
  let N : Fin (2 ^ m) → Matrix ι ι ℂ :=
    fun k => (((schattenNorm (2 ^ m) (M k))⁻¹ : ℝ) : ℂ) • M k
  have hN_mem : ∀ X ∈ List.ofFn N, schattenPow t X ≤ 1 := by
    intro X hX
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hX
    rw [schattenPow_smul_real, inv_pow, ← hp_eq]
    have hpow : schattenNorm (2 ^ m) (M k) ^ (2 ^ m) = schattenPow t (M k) := by
      rw [hp_eq, schattenNorm_pow_two_mul ht_pos]
    rw [hpow, inv_mul_cancel₀ (hpow ▸ pow_pos (hpos k) _).ne']
  have hscale : (List.ofFn N).prod =
      (((∏ k : Fin (2 ^ m), (schattenNorm (2 ^ m) (M k))⁻¹ : ℝ) : ℂ)) • (List.ofFn M).prod := by
    have h1 := listProd_ofFn_smul (2 ^ m) (fun k => (((schattenNorm (2 ^ m) (M k))⁻¹ : ℝ) : ℂ)) M
    rwa [← Complex.ofReal_prod] at h1
  have hbound := schatten_trace_holder_unitBall hm (L := List.ofFn N) List.length_ofFn hN_mem
  rw [hscale, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Finset.prod_nonneg fun k _ => inv_nonneg.mpr (hpos k).le),
    Finset.prod_inv_distrib] at hbound
  rwa [inv_mul_le_iff₀ (Finset.prod_pos fun k _ => hpos k), mul_one] at hbound

end SpectralHelpers

/-! ### Scalar Binomial Smoothness -/

private lemma choose_two_mul_le_choose_mul_pow (t j : ℕ) (ht : 1 ≤ t) (hj : j ≤ t) :
    (Nat.choose (2 * t) (2 * j) : ℝ) ≤ (Nat.choose t j : ℝ) * (2 * (t : ℝ) - 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_le : j ≤ t := by omega
    have hih := ih hj_le
    have hnat1 : Nat.choose (2 * t) (2 * (j + 1)) * ((2 * j + 2) * (2 * j + 1)) =
        Nat.choose (2 * t) (2 * j) * ((2 * t - 2 * j) * (2 * t - 2 * j - 1)) := by
      have h1 := Nat.choose_succ_right_eq (2 * t) (2 * j)
      have h2 := Nat.choose_succ_right_eq (2 * t) (2 * j + 1)
      have heq1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      have heq2 : 2 * t - (2 * j + 1) = 2 * t - 2 * j - 1 := by omega
      rw [heq1]
      rw [heq2] at h2
      nlinarith
    have hnat2 : Nat.choose t (j + 1) * (j + 1) = Nat.choose t j * (t - j) := by
      have := Nat.choose_succ_right_eq t j
      nlinarith
    have h2j1_pos : (0 : ℝ) < (2 * (j : ℝ) + 1) := by positivity
    have hj1_pos : (0 : ℝ) < ((j : ℝ) + 1) := by positivity
    have hreal1 : (Nat.choose (2 * t) (2 * (j + 1)) : ℝ) *
        ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1)) =
        (Nat.choose (2 * t) (2 * j) : ℝ) *
        ((2 * (t : ℝ) - 2 * (j : ℝ)) * (2 * (t : ℝ) - 2 * (j : ℝ) - 1)) := by
      have hsub1 : ((2 * t - 2 * j : ℕ) : ℝ) = 2 * (t : ℝ) - 2 * (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hsub2 : ((2 * t - 2 * j - 1 : ℕ) : ℝ) = 2 * (t : ℝ) - 2 * (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hcast : ((Nat.choose (2 * t) (2 * (j + 1)) * ((2 * j + 2) * (2 * j + 1)) : ℕ) : ℝ) =
          ((Nat.choose (2 * t) (2 * j) * ((2 * t - 2 * j) * (2 * t - 2 * j - 1)) : ℕ) : ℝ) := by
        exact_mod_cast hnat1
      push_cast at hcast
      rw [hsub1, hsub2] at hcast
      exact hcast
    have hreal2 : (Nat.choose t (j + 1) : ℝ) * ((j : ℝ) + 1) =
        (Nat.choose t j : ℝ) * ((t : ℝ) - (j : ℝ)) := by
      have hsub : ((t - j : ℕ) : ℝ) = (t : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      have hcast : ((Nat.choose t (j + 1) * (j + 1) : ℕ) : ℝ) =
          ((Nat.choose t j * (t - j) : ℕ) : ℝ) := by exact_mod_cast hnat2
      push_cast at hcast
      rw [hsub] at hcast
      exact hcast
    have hfac : (2 * (t : ℝ) - 2 * (j : ℝ) - 1) ≤ (2 * (j : ℝ) + 1) * (2 * (t : ℝ) - 1) := by
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
      nlinarith
    have hdenom_pos : (0 : ℝ) < (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) := by positivity
    refine le_of_mul_le_mul_right ?_ hdenom_pos
    rw [hreal1]
    have htj_nn : (0 : ℝ) ≤ (t : ℝ) - (j : ℝ) := by
      have : (j : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hj_le
      linarith
    have h2tj_nn : (0 : ℝ) ≤ 2 * (t : ℝ) - 2 * (j : ℝ) - 1 := by
      cast_linarith [hj]
    calc (Nat.choose (2 * t) (2 * j) : ℝ) *
          ((2 * (t : ℝ) - 2 * (j : ℝ)) * (2 * (t : ℝ) - 2 * (j : ℝ) - 1))
        ≤ ((Nat.choose t j : ℝ) * (2 * (t : ℝ) - 1) ^ j) *
          ((2 * (t : ℝ) - 2 * (j : ℝ)) * (2 * (t : ℝ) - 2 * (j : ℝ) - 1)) := by
          exact mul_le_mul_of_nonneg_right hih (mul_nonneg (by linarith) h2tj_nn)
      _ ≤ ((Nat.choose t j : ℝ) * (2 * (t : ℝ) - 1) ^ j) *
          ((2 * (t : ℝ) - 2 * (j : ℝ)) * ((2 * (j : ℝ) + 1) * (2 * (t : ℝ) - 1))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac (by linarith)) ?_
          have ht1 : (0 : ℝ) ≤ 2 * (t : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
            linarith
          positivity
      _ = ((Nat.choose t j : ℝ) * ((t : ℝ) - (j : ℝ))) *
          (2 * (2 * (j : ℝ) + 1) * (2 * (t : ℝ) - 1) ^ (j + 1)) := by
          rw [pow_succ]; ring
      _ = ((Nat.choose t (j + 1) : ℝ) * ((j : ℝ) + 1)) *
          (2 * (2 * (j : ℝ) + 1) * (2 * (t : ℝ) - 1) ^ (j + 1)) := by
          rw [hreal2]
      _ = (Nat.choose t (j + 1) : ℝ) * (2 * (t : ℝ) - 1) ^ (j + 1) *
          ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1)) := by
          ring

private lemma choose_odd_amgm {t m : ℕ} (hm1 : 1 ≤ m) (hmt : m + 1 ≤ t) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Nat.choose (2 * t) (2 * m + 1) : ℝ) * a ^ (2 * t - (2 * m + 1)) * b ^ (2 * m + 1) ≤
      (Nat.choose (2 * t) (2 * m) : ℝ) * a ^ (2 * t - 2 * m) * b ^ (2 * m) +
      (Nat.choose (2 * t) (2 * m + 2) : ℝ) * a ^ (2 * t - (2 * m + 2)) * b ^ (2 * m + 2) := by
  have h1 : Nat.choose (2 * t) (2 * m + 1) * (2 * m + 1) =
      Nat.choose (2 * t) (2 * m) * (2 * t - 2 * m) := by
    have := Nat.choose_succ_right_eq (2 * t) (2 * m)
    nlinarith
  have h2 : Nat.choose (2 * t) (2 * m + 2) * (2 * m + 2) =
      Nat.choose (2 * t) (2 * m + 1) * (2 * t - 2 * m - 1) := by
    have := Nat.choose_succ_right_eq (2 * t) (2 * m + 1)
    have hsub : 2 * t - (2 * m + 1) = 2 * t - 2 * m - 1 := by omega
    rw [hsub] at this
    nlinarith
  have hsq : (Nat.choose (2 * t) (2 * m + 1) : ℝ) ^ 2 ≤
      4 * (Nat.choose (2 * t) (2 * m) : ℝ) * (Nat.choose (2 * t) (2 * m + 2) : ℝ) := by
    have hnat_mul :
        (Nat.choose (2 * t) (2 * m + 1)) ^ 2 * ((2 * m + 1) * (2 * t - 2 * m - 1)) =
        Nat.choose (2 * t) (2 * m) * Nat.choose (2 * t) (2 * m + 2) *
          ((2 * t - 2 * m) * (2 * m + 2)) := by
      calc (Nat.choose (2 * t) (2 * m + 1)) ^ 2 * ((2 * m + 1) * (2 * t - 2 * m - 1))
          = (Nat.choose (2 * t) (2 * m + 1) * (2 * m + 1)) *
              (Nat.choose (2 * t) (2 * m + 1) * (2 * t - 2 * m - 1)) := by ring
        _ = (Nat.choose (2 * t) (2 * m) * (2 * t - 2 * m)) *
              (Nat.choose (2 * t) (2 * m + 2) * (2 * m + 2)) := by rw [h1, h2]
        _ = _ := by ring
    have hfactor : (2 * t - 2 * m) * (2 * m + 2) ≤ 4 * ((2 * m + 1) * (2 * t - 2 * m - 1)) := by
      have ha1 : 2 * t - 2 * m ≤ 2 * (2 * t - 2 * m - 1) := by omega
      have hb1 : 2 * m + 2 ≤ 2 * (2 * m + 1) := by omega
      nlinarith
    have hpos : 0 < (2 * m + 1) * (2 * t - 2 * m - 1) := by
      have : 1 ≤ 2 * t - 2 * m - 1 := by omega
      positivity
    have hnat_le : (Nat.choose (2 * t) (2 * m + 1)) ^ 2 ≤
        4 * Nat.choose (2 * t) (2 * m) * Nat.choose (2 * t) (2 * m + 2) := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc (Nat.choose (2 * t) (2 * m + 1)) ^ 2 * ((2 * m + 1) * (2 * t - 2 * m - 1))
          = Nat.choose (2 * t) (2 * m) * Nat.choose (2 * t) (2 * m + 2) *
              ((2 * t - 2 * m) * (2 * m + 2)) := hnat_mul
        _ ≤ Nat.choose (2 * t) (2 * m) * Nat.choose (2 * t) (2 * m + 2) *
              (4 * ((2 * m + 1) * (2 * t - 2 * m - 1))) :=
            Nat.mul_le_mul_left _ hfactor
        _ = 4 * Nat.choose (2 * t) (2 * m) * Nat.choose (2 * t) (2 * m + 2) *
              ((2 * m + 1) * (2 * t - 2 * m - 1)) := by ring
    exact_mod_cast hnat_le
  set u := (Nat.choose (2 * t) (2 * m) : ℝ) * a ^ (2 * t - 2 * m) * b ^ (2 * m)
  set v := (Nat.choose (2 * t) (2 * m + 2) : ℝ) * a ^ (2 * t - (2 * m + 2)) * b ^ (2 * m + 2)
  set w := (Nat.choose (2 * t) (2 * m + 1) : ℝ) * a ^ (2 * t - (2 * m + 1)) * b ^ (2 * m + 1)
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  have hw : 0 ≤ w := by positivity
  have hw_sq : w ^ 2 ≤ 4 * u * v := by
    have ha_exp : a ^ (2 * t - (2 * m + 1)) * a ^ (2 * t - (2 * m + 1)) =
        a ^ (2 * t - 2 * m) * a ^ (2 * t - (2 * m + 2)) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have hb_exp : b ^ (2 * m + 1) * b ^ (2 * m + 1) = b ^ (2 * m) * b ^ (2 * m + 2) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have hprod_eq : w ^ 2 = (Nat.choose (2 * t) (2 * m + 1) : ℝ) ^ 2 *
        (a ^ (2 * t - 2 * m) * a ^ (2 * t - (2 * m + 2)) * (b ^ (2 * m) * b ^ (2 * m + 2))) := by
      rw [← ha_exp, ← hb_exp]
      simp only [w]
      ring
    have huv_eq : 4 * u * v = (4 * (Nat.choose (2 * t) (2 * m) : ℝ) *
        (Nat.choose (2 * t) (2 * m + 2) : ℝ)) *
        (a ^ (2 * t - 2 * m) * a ^ (2 * t - (2 * m + 2)) * (b ^ (2 * m) * b ^ (2 * m + 2))) := by
      simp only [u, v]; ring
    rw [hprod_eq, huv_eq]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  nlinarith [sq_nonneg (u - v)]

private lemma sum_range_two_mul_add_one (n : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (2 * n + 1), f r =
      (∑ m ∈ Finset.range (n + 1), f (2 * m)) + (∑ m ∈ Finset.range n, f (2 * m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ (fun m => f (2 * m)) (n + 1),
      Finset.sum_range_succ (fun m => f (2 * m + 1)) n]
    have e1 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [e1]
    ring

private lemma binomial_even_odd_split {t : ℕ} (ht : 1 ≤ t) (a b : ℝ) :
    (a + b) ^ (2 * t) - 2 * (t : ℝ) * a ^ (2 * t - 1) * b =
      (∑ m ∈ Finset.range (t + 1),
        (Nat.choose (2 * t) (2 * m) : ℝ) * a ^ (2 * t - 2 * m) * b ^ (2 * m)) +
      (∑ m ∈ Finset.Ico 1 t,
        (Nat.choose (2 * t) (2 * m + 1) : ℝ) * a ^ (2 * t - (2 * m + 1)) * b ^ (2 * m + 1)) := by
  rw [add_pow]
  have hsplit : ∑ k ∈ Finset.range (2 * t + 1),
      a ^ k * b ^ (2 * t - k) * (Nat.choose (2 * t) k : ℝ) =
    ∑ r ∈ Finset.range (2 * t + 1),
      (Nat.choose (2 * t) r : ℝ) * a ^ (2 * t - r) * b ^ r := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hrle, Nat.choose_symm hrle]
    ring
  rw [hsplit, sum_range_two_mul_add_one t]
  have hIco : Finset.range t = insert 0 (Finset.Ico 1 t) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIco, Finset.sum_insert (by simp), mul_zero, zero_add, Nat.choose_one_right, pow_one]
  push_cast
  ring

private lemma even_term_multiplicity_sum {t : ℕ} (ht2 : 2 ≤ t) (E : ℕ → ℝ) :
    (∑ m ∈ Finset.range (t + 1), E m) +
      ((∑ m ∈ Finset.Ico 1 t, E m) + (∑ m ∈ Finset.Ico 1 t, E (m + 1))) =
    ∑ m ∈ Finset.range (t + 1),
      (if m = 0 then (1 : ℝ) else if m = 1 then 2 else if m = t then 2 else 3) * E m := by
  have hshift : ∑ m ∈ Finset.Ico 1 t, E (m + 1) = ∑ m ∈ Finset.Ico 2 (t + 1), E m := by
    refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
    · intro _ _ _ _ h; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm
      exact ⟨m - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have hI1 : ∑ m ∈ Finset.Ico 1 t, E m =
      ∑ m ∈ Finset.range (t + 1), if 1 ≤ m ∧ m < t then E m else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext x; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
  have hI2 : ∑ m ∈ Finset.Ico 2 (t + 1), E m =
      ∑ m ∈ Finset.range (t + 1), if 2 ≤ m then E m else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext x; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
  rw [hshift, hI1, hI2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  by_cases h0 : m = 0
  · subst h0; simp
  · by_cases h1 : m = 1
    · subst h1
      simp only [h0, ↓reduceIte, le_refl, show 1 < t by omega, and_self, show ¬(2 ≤ 1) by omega]
      ring
    · by_cases hmt : m = t
      · subst hmt
        simp only [h0, h1, ↓reduceIte, lt_self_iff_false, and_false, ht2]
        ring
      · simp only [h0, h1, hmt, ↓reduceIte, show 1 ≤ m by omega, show m < t by omega, and_self,
          show 2 ≤ m by omega]
        ring

/-- **Scalar Binomial Smoothness:**
For every `t ≥ 1` and all `a, b ≥ 0`,
`(a + b)^(2t) - 2t * a^(2t - 1) * b ≤ (a^2 + 2 * (2t - 1) * b^2)^t`. -/
theorem scalar_binomial_smoothness {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (2 * t) - 2 * (t : ℝ) * a ^ (2 * t - 1) * b ≤
      (a ^ 2 + 2 * (2 * (t : ℝ) - 1) * b ^ 2) ^ t := by
  by_cases ht1 : t = 1
  · subst ht1; norm_num; nlinarith
  have ht2 : 2 ≤ t := by omega
  rw [binomial_even_odd_split ht a b]
  let E : ℕ → ℝ := fun m =>
    (Nat.choose (2 * t) (2 * m) : ℝ) * a ^ (2 * t - 2 * m) * b ^ (2 * m)
  have hodd_le : ∑ m ∈ Finset.Ico 1 t,
      (Nat.choose (2 * t) (2 * m + 1) : ℝ) * a ^ (2 * t - (2 * m + 1)) * b ^ (2 * m + 1) ≤
      (∑ m ∈ Finset.Ico 1 t, E m) + (∑ m ∈ Finset.Ico 1 t, E (m + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m hm =>
      choose_odd_amgm (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2 ha hb
  have hrhs : (a ^ 2 + 2 * (2 * (t : ℝ) - 1) * b ^ 2) ^ t =
      ∑ m ∈ Finset.range (t + 1),
        (Nat.choose t m : ℝ) * (2 * (2 * (t : ℝ) - 1)) ^ m *
          a ^ (2 * t - 2 * m) * b ^ (2 * m) := by
    rw [add_pow, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hm_le, Nat.choose_symm hm_le, mul_pow, ← pow_mul,
      ← pow_mul, show 2 * (t - m) = 2 * t - 2 * m by omega]
    ring
  let mult : ℕ → ℝ := fun m =>
    if m = 0 then 1 else if m = 1 then 2 else if m = t then 2 else 3
  calc (∑ m ∈ Finset.range (t + 1), E m) +
        ∑ m ∈ Finset.Ico 1 t,
          (Nat.choose (2 * t) (2 * m + 1) : ℝ) * a ^ (2 * t - (2 * m + 1)) * b ^ (2 * m + 1)
      ≤ (∑ m ∈ Finset.range (t + 1), E m) +
        ((∑ m ∈ Finset.Ico 1 t, E m) + (∑ m ∈ Finset.Ico 1 t, E (m + 1))) := by linarith [hodd_le]
    _ = ∑ m ∈ Finset.range (t + 1), mult m * E m := even_term_multiplicity_sum ht2 E
    _ ≤ ∑ m ∈ Finset.range (t + 1),
          (Nat.choose t m : ℝ) * (2 * (2 * (t : ℝ) - 1)) ^ m *
            a ^ (2 * t - 2 * m) * b ^ (2 * m) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_le : m ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hmult_le : mult m ≤ (2 : ℝ) ^ m := by
          dsimp only [mult]
          split_ifs with h0 h1 hmt
          · subst h0; norm_num
          · subst h1; norm_num
          · have : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
              exact_mod_cast Nat.pow_le_pow_right two_pos (by omega : 2 ≤ m)
            linarith
          · have : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
              exact_mod_cast Nat.pow_le_pow_right two_pos (by omega : 2 ≤ m)
            linarith
        have hch := choose_two_mul_le_choose_mul_pow t m ht hm_le
        have hE_eq : mult m * E m =
            (mult m * (Nat.choose (2 * t) (2 * m) : ℝ)) *
              (a ^ (2 * t - 2 * m) * b ^ (2 * m)) := by simp only [E]; ring
        have hR_eq : (Nat.choose t m : ℝ) * (2 * (2 * (t : ℝ) - 1)) ^ m *
              a ^ (2 * t - 2 * m) * b ^ (2 * m) =
            ((2 : ℝ) ^ m * ((Nat.choose t m : ℝ) * (2 * (t : ℝ) - 1) ^ m)) *
              (a ^ (2 * t - 2 * m) * b ^ (2 * m)) := by rw [mul_pow]; ring
        rw [hE_eq, hR_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hmult_le hch (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = (a ^ 2 + 2 * (2 * (t : ℝ) - 1) * b ^ 2) ^ t := hrhs.symm

/-! ### Hermitian Dilation and Complex Rectangular Matrix Khintchine -/

/-- Hermitian block dilation `[[0, M], [Mᴴ, 0]]` of a rectangular complex matrix `M`. -/
@[expose] def hermitianDilation {ιL ιR : Type*} (M : Matrix ιL ιR ℂ) :
    Matrix (ιL ⊕ ιR) (ιL ⊕ ιR) ℂ :=
  Matrix.fromBlocks 0 M Mᴴ 0

section Dilation

variable {ιL ιR : Type*}

theorem isHermitian_hermitianDilation (M : Matrix ιL ιR ℂ) :
    (hermitianDilation M).IsHermitian := by
  simp only [Matrix.IsHermitian, hermitianDilation, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_conjTranspose]

theorem hermitianDilation_zero :
    hermitianDilation (0 : Matrix ιL ιR ℂ) = 0 := by
  ext (i | i) (j | j) <;> simp [hermitianDilation]

theorem hermitianDilation_add (M N : Matrix ιL ιR ℂ) :
    hermitianDilation (M + N) = hermitianDilation M + hermitianDilation N := by
  ext (i | i) (j | j) <;> simp [hermitianDilation]

theorem hermitianDilation_sum {κ : Type*} (s : Finset κ) (M : κ → Matrix ιL ιR ℂ) :
    hermitianDilation (∑ i ∈ s, M i) = ∑ i ∈ s, hermitianDilation (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermitianDilation_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hermitianDilation_add, ih]

theorem hermitianDilation_real_smul (c : ℝ) (M : Matrix ιL ιR ℂ) :
    hermitianDilation ((c : ℂ) • M) = c • hermitianDilation M := by
  ext (i | i) (j | j) <;> simp [hermitianDilation, Complex.real_smul]

theorem l2OpNorm_hermitianDilation [Fintype ιL] [Fintype ιR] [DecidableEq ιL] [DecidableEq ιR]
    (M : Matrix ιL ιR ℂ) :
    ‖hermitianDilation M‖ = ‖M‖ := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun w => ?_
    change ‖Matrix.toEuclideanLin (hermitianDilation M) w‖ ≤ ‖M‖ * ‖w‖
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg w)), mul_pow]
    let u : EuclideanSpace ℂ ιL := WithLp.toLp 2 (fun i => w (Sum.inl i))
    let v : EuclideanSpace ℂ ιR := WithLp.toLp 2 (fun j => w (Sum.inr j))
    have hw_sq : ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type]
    have hDw_sq : ‖Matrix.toEuclideanLin (hermitianDilation M) w‖ ^ 2 =
        ‖Matrix.toEuclideanLin M v‖ ^ 2 + ‖Matrix.toEuclideanLin Mᴴ u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (Matrix.toEuclideanLin (hermitianDilation M) w) (Sum.inl i) =
            (Matrix.toEuclideanLin M v) i := by
          simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, hermitianDilation,
            Fintype.sum_sum_type, v]
        rw [h1]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have h2 : (Matrix.toEuclideanLin (hermitianDilation M) w) (Sum.inr j) =
            (Matrix.toEuclideanLin Mᴴ u) j := by
          simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, hermitianDilation,
            Fintype.sum_sum_type, u]
        rw [h2]
    have hMv : ‖Matrix.toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm
        ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := ιL) (n := ιR)).trans
          LinearMap.toContinuousLinearMap M) v
    have hMu : ‖Matrix.toEuclideanLin Mᴴ u‖ ≤ ‖M‖ * ‖u‖ := by
      have := ContinuousLinearMap.le_opNorm
        ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := ιR) (n := ιL)).trans
          LinearMap.toContinuousLinearMap Mᴴ) u
      rwa [← Matrix.l2_opNorm_def, Matrix.l2_opNorm_conjTranspose] at this
    rw [hDw_sq, hw_sq]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hMv 2, pow_le_pow_left₀ (norm_nonneg _) hMu 2]
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    change ‖Matrix.toEuclideanLin M v‖ ≤ ‖hermitianDilation M‖ * ‖v‖
    let w : EuclideanSpace ℂ (ιL ⊕ ιR) :=
      WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun j => v j))
    have hw_norm : ‖w‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp [w]
    have hMv_le : ‖Matrix.toEuclideanLin M v‖ ≤
        ‖Matrix.toEuclideanLin (hermitianDilation M) w‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have hleft : ∑ i : ιL, ‖(Matrix.toEuclideanLin M v) i‖ ^ 2 =
          ∑ i : ιL, ‖(Matrix.toEuclideanLin (hermitianDilation M) w) (Sum.inl i)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (Matrix.toEuclideanLin (hermitianDilation M) w) (Sum.inl i) =
            (Matrix.toEuclideanLin M v) i := by
          simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, hermitianDilation,
            Fintype.sum_sum_type, w]
        rw [h1]
      rw [hleft]
      have hr : 0 ≤ ∑ j : ιR, ‖(Matrix.toEuclideanLin (hermitianDilation M) w) (Sum.inr j)‖ ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith
    have hle := ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := ιL ⊕ ιR) (n := ιL ⊕ ιR)).trans
        LinearMap.toContinuousLinearMap (hermitianDilation M)) w
    rw [← Matrix.l2_opNorm_def, hw_norm] at hle
    exact hMv_le.trans hle

end Dilation

/-! ### Schatten-`2^m` moment induction and parameter optimization -/

section KhintchineInduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma add_pow_eq_sum_words (A B : Matrix ι ι ℂ) (p : ℕ) :
    (A + B) ^ p = ∑ f : Fin p → Bool, (List.ofFn fun j : Fin p => if f j then B else A).prod := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    let e : (Fin (p + 1) → Bool) ≃ Bool × (Fin p → Bool) :=
      { toFun := fun f => (f 0, fun j => f j.succ)
        invFun := fun q => Fin.cons q.1 q.2
        left_inv := fun f => by ext j; refine Fin.cases rfl (fun _ => rfl) j
        right_inv := fun q => Prod.ext rfl (by ext _; rfl) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    have hcons : ∀ (b : Bool) (g : Fin p → Bool),
        (List.ofFn fun j : Fin (p + 1) => if (e.symm (b, g)) j then B else A).prod =
          (if b then B else A) * (List.ofFn fun j : Fin p => if g j then B else A).prod := by
      intro b g; rw [List.ofFn_succ, List.prod_cons]; rfl
    simp_rw [hcons]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [add_comm]

private lemma trace_word_single_true (A B : Matrix ι ι ℂ) (p : ℕ) (f : Fin p → Bool)
    (j₀ : Fin p) (hf : ∀ j : Fin p, f j = true ↔ j = j₀) :
    (List.ofFn fun j : Fin p => if f j then B else A).prod.trace =
      (A ^ (p - 1) * B).trace := by
  let L := List.ofFn fun j : Fin p => if f j then B else A
  have hL_len : L.length = p := List.length_ofFn
  have h1 : L.take j₀.val = List.replicate j₀.val A := by
    refine List.ext_getElem (by simp [hL_len]) fun i hi _ => ?_
    have hi' : i < j₀.val := by
      simp only [List.length_take, hL_len] at hi
      omega
    simp only [List.getElem_take, List.getElem_ofFn, List.getElem_replicate, L]
    have hne : (⟨i, by omega⟩ : Fin p) ≠ j₀ := by
      intro heq
      have : i = j₀.val := congrArg Fin.val heq
      omega
    have hfb : f ⟨i, by omega⟩ = false := Bool.eq_false_iff.mpr fun ht => hne ((hf _).mp ht)
    simp [hfb]
  have h2 : L.drop (j₀.val + 1) = List.replicate (p - 1 - j₀.val) A := by
    refine List.ext_getElem (by simp [hL_len]; omega) fun i hi _ => ?_
    have hi' : i < p - (j₀.val + 1) := by
      simp only [List.length_drop, hL_len] at hi
      exact hi
    simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_replicate, L]
    have hne : (⟨j₀.val + 1 + i, by omega⟩ : Fin p) ≠ j₀ := by
      intro heq
      have : j₀.val + 1 + i = j₀.val := congrArg Fin.val heq
      omega
    have hfb : f ⟨j₀.val + 1 + i, by omega⟩ = false :=
      Bool.eq_false_iff.mpr fun ht => hne ((hf _).mp ht)
    simp [hfb]
  have h3 : L[j₀.val]'(by omega) = B := by
    simp [L, (hf j₀).mpr rfl]
  have hsplit : L = L.take j₀.val ++ (L[j₀.val]'(by omega) :: L.drop (j₀.val + 1)) := by
    conv_lhs => rw [← List.take_append_drop j₀.val L]
    congr 1
    exact List.drop_eq_getElem_cons (by omega)
  have hprod : L.prod.trace = ((L.drop (j₀.val + 1) ++ L.take j₀.val) ++ [B]).prod.trace := by
    conv_lhs => rw [hsplit, h3]
    have hassoc : L.take j₀.val ++ (B :: L.drop (j₀.val + 1)) =
        (L.take j₀.val ++ [B]) ++ L.drop (j₀.val + 1) := by simp
    rw [hassoc, list_trace_append_comm]
    simp [List.append_assoc]
  rw [hprod, h1, h2, List.prod_append, List.prod_append, List.prod_replicate, List.prod_replicate,
    List.prod_singleton, ← pow_add]
  have hexp : p - 1 - j₀.val + j₀.val = p - 1 := by omega
  rw [hexp]

private lemma card_boolFun_count_eq (p r : ℕ) :
    (Finset.univ.filter fun f : Fin p → Bool =>
      (Finset.univ.filter fun j : Fin p => f j = true).card = r).card = Nat.choose p r := by
  let e : (Fin p → Bool) ≃ Finset (Fin p) :=
    { toFun := fun f => Finset.univ.filter fun j => f j = true
      invFun := fun s j => decide (j ∈ s)
      left_inv := fun f => by ext j; simp
      right_inv := fun s => by ext j; simp }
  have hbij : (Finset.univ.filter fun f : Fin p → Bool => (e f).card = r).card =
      (Finset.powersetCard r (Finset.univ : Finset (Fin p))).card := by
    refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_filter] at hf
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf.2⟩
    · intro f₁ _ f₂ _ h; exact e.injective h
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply s⟩
      rw [e.apply_symm_apply, hs.2]
  change (Finset.univ.filter fun f : Fin p → Bool => (e f).card = r).card = Nat.choose p r
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma word_trace_single_true_expect_zero {p : ℕ} {α : Type*} [Fintype α]
    (w : α → ℝ) (A : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ) (hmean : ∑ a : α, w a • B a = 0)
    (f : Fin p → Bool) (hf : (Finset.univ.filter fun j : Fin p => f j = true).card = 1) :
    ∑ a : α, w a *
      ((List.ofFn fun j : Fin p => if f j then B a else A).prod.trace).re = 0 := by
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hf
  have hiff : ∀ j : Fin p, f j = true ↔ j = j₀ := fun j => by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
      Finset.ext_iff.mp hj₀ j
  have htr_eq : ∀ a : α,
      ((List.ofFn fun j : Fin p => if f j then B a else A).prod.trace).re =
      ((A ^ (p - 1) * B a).trace).re := fun a =>
    congrArg Complex.re (trace_word_single_true A (B a) p f j₀ hiff)
  simp_rw [htr_eq]
  have hlin : ∑ a : α, w a * (A ^ (p - 1) * B a).trace.re =
      (A ^ (p - 1) * ∑ a : α, w a • B a).trace.re := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsm : A ^ (p - 1) * (w a • B a) = (w a : ℂ) • (A ^ (p - 1) * B a) := by
      rw [Matrix.mul_smul]; ext i j; simp [Complex.real_smul]
    rw [hsm, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hlin, hmean, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

private lemma word_trace_expect_le {m r : ℕ} (hm : 1 ≤ m) {α : Type*} [Fintype α]
    (w : α → ℝ) (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1)
    (A : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ) (M : ℝ)
    (hB_bound : ∀ a, schattenNorm (2 ^ m) (B a) ≤ M)
    (f : Fin (2 ^ m) → Bool)
    (hf : (Finset.univ.filter fun j : Fin (2 ^ m) => f j = true).card = r) :
    ∑ a : α, w a *
      ((List.ofFn fun j : Fin (2 ^ m) => if f j then B a else A).prod.trace).re ≤
      schattenNorm (2 ^ m) A ^ (2 ^ m - r) * M ^ r := by
  have ha_le : ∀ a : α,
      ((List.ofFn fun j : Fin (2 ^ m) => if f j then B a else A).prod.trace).re ≤
        schattenNorm (2 ^ m) A ^ (2 ^ m - r) * M ^ r := by
    intro a
    have h1 := Complex.re_le_norm
      ((List.ofFn fun j : Fin (2 ^ m) => if f j then B a else A).prod.trace)
    have h2 := schatten_trace_holder hm (fun j : Fin (2 ^ m) => if f j then B a else A)
    have hsplit_p : (∏ j : Fin (2 ^ m), schattenNorm (2 ^ m) (if f j then B a else A)) =
        (∏ j ∈ Finset.univ.filter (fun j => f j = true), schattenNorm (2 ^ m) (B a)) *
        (∏ j ∈ Finset.univ.filter (fun j => f j ≠ true), schattenNorm (2 ^ m) A) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => f j = true)]
      congr 1
      · exact Finset.prod_congr rfl fun j hj => by
          simp only [(Finset.mem_filter.mp hj).2, ↓reduceIte]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hnf : f j = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    have hc2 : (Finset.univ.filter fun j : Fin (2 ^ m) => f j ≠ true).card = 2 ^ m - r := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 ^ m)))) (p := fun j => f j = true)
      simp only [← ne_eq, Finset.card_univ, Fintype.card_fin] at hadd
      rw [hf] at hadd
      omega
    have h3 : (∏ j : Fin (2 ^ m), schattenNorm (2 ^ m) (if f j then B a else A)) ≤
        schattenNorm (2 ^ m) A ^ (2 ^ m - r) * M ^ r := by
      rw [hsplit_p, Finset.prod_const, Finset.prod_const, hf, hc2, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (schattenNorm_nonneg (2 ^ m) (B a)) (hB_bound a) r)
        (pow_nonneg (schattenNorm_nonneg (2 ^ m) A) _)
    exact h1.trans (h2.trans h3)
  calc ∑ a : α, w a * ((List.ofFn fun j : Fin (2 ^ m) => if f j then B a else A).prod.trace).re
      ≤ ∑ a : α, w a * (schattenNorm (2 ^ m) A ^ (2 ^ m - r) * M ^ r) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ha_le a) (hw_nn a)
    _ = (∑ a : α, w a) * (schattenNorm (2 ^ m) A ^ (2 ^ m - r) * M ^ r) := by rw [Finset.sum_mul]
    _ = schattenNorm (2 ^ m) A ^ (2 ^ m - r) * M ^ r := by rw [hw_sum, one_mul]

private lemma sum_choose_omit_one {p : ℕ} (hp : 1 ≤ p) (x y : ℝ) :
    (∑ r ∈ Finset.range (p + 1),
      if r = 1 then (0 : ℝ) else (Nat.choose p r : ℝ) * x ^ (p - r) * y ^ r) =
      (x + y) ^ p - (p : ℝ) * x ^ (p - 1) * y := by
  have hfull : ∑ r ∈ Finset.range (p + 1), (Nat.choose p r : ℝ) * x ^ (p - r) * y ^ r =
      (x + y) ^ p := by
    rw [add_pow, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hrle, Nat.choose_symm hrle]
    ring
  have hdiff : (∑ r ∈ Finset.range (p + 1), (Nat.choose p r : ℝ) * x ^ (p - r) * y ^ r) -
      (∑ r ∈ Finset.range (p + 1),
        if r = 1 then (0 : ℝ) else (Nat.choose p r : ℝ) * x ^ (p - r) * y ^ r) =
      (p : ℝ) * x ^ (p - 1) * y := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
    · simp [Nat.choose_one_right]
    · intro r _ hr1; simp [hr1]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  linarith

private lemma schatten_pow_expect_step {m : ℕ} (hm : 1 ≤ m) {α : Type*} [Fintype α]
    (w : α → ℝ) (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1)
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (B : α → Matrix ι ι ℂ) (hB : ∀ a, (B a).IsHermitian)
    (hmean : ∑ a : α, w a • B a = 0)
    (M : ℝ) (hM_nn : 0 ≤ M) (hB_bound : ∀ a, schattenNorm (2 ^ m) (B a) ≤ M) :
    ∑ a : α, w a * schattenNorm (2 ^ m) (A + B a) ^ (2 ^ m) ≤
      (schattenNorm (2 ^ m) A ^ 2 + 2 * (((2 ^ m : ℕ) : ℝ) - 1) * M ^ 2) ^ (2 ^ (m - 1)) := by
  set p : ℕ := 2 ^ m
  set t : ℕ := 2 ^ (m - 1)
  have ht_pos : 1 ≤ t := Nat.one_le_pow _ _ two_pos
  have hp_eq : p = 2 * t := two_pow_eq_two_mul_pred hm
  have hterm : ∀ a : α, schattenNorm p (A + B a) ^ p =
      ∑ f : Fin p → Bool,
        ((List.ofFn fun j : Fin p => if f j then B a else A).prod.trace).re := fun a => by
    have hAB : (A + B a).IsHermitian := hA.add (hB a)
    rw [hp_eq, schattenNorm_pow_two_mul ht_pos, schattenPow,
      show ((A + B a)ᴴ * (A + B a)) ^ t = (A + B a) ^ (2 * t) by rw [hAB.eq, ← sq, ← pow_mul],
      ← hp_eq, add_pow_eq_sum_words, Matrix.trace_sum, Complex.re_sum]
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  let cnt : (Fin p → Bool) → ℕ := fun f => (Finset.univ.filter fun j => f j = true).card
  rw [← Finset.sum_fiberwise_of_maps_to (g := cnt) (t := Finset.range (p + 1)) fun f _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans
      (by rw [Finset.card_univ, Fintype.card_fin])))]
  have hterm_le : ∀ r ∈ Finset.range (p + 1),
      ∑ f ∈ Finset.univ.filter (fun f : Fin p → Bool => cnt f = r),
        ∑ a : α, w a * ((List.ofFn fun j : Fin p => if f j then B a else A).prod.trace).re ≤
      if r = 1 then 0 else (Nat.choose p r : ℝ) * schattenNorm p A ^ (p - r) * M ^ r := by
    intro r _
    by_cases hr1 : r = 1
    · subst hr1
      simp only [↓reduceIte]
      rw [Finset.sum_eq_zero fun f hf =>
        word_trace_single_true_expect_zero w A B hmean f (Finset.mem_filter.mp hf).2]
    · simp only [hr1, ↓reduceIte]
      calc ∑ f ∈ Finset.univ.filter (fun f : Fin p → Bool => cnt f = r),
            ∑ a : α, w a * ((List.ofFn fun j : Fin p => if f j then B a else A).prod.trace).re
          ≤ ∑ _f ∈ Finset.univ.filter (fun f : Fin p → Bool => cnt f = r),
              schattenNorm p A ^ (p - r) * M ^ r :=
            Finset.sum_le_sum fun f hf =>
              word_trace_expect_le hm w hw_nn hw_sum A B M hB_bound f (Finset.mem_filter.mp hf).2
        _ = (Nat.choose p r : ℝ) * schattenNorm p A ^ (p - r) * M ^ r := by
            rw [Finset.sum_const, nsmul_eq_mul, card_boolFun_count_eq p r, mul_assoc]
  have hsmooth : (schattenNorm p A + M) ^ p - (p : ℝ) * schattenNorm p A ^ (p - 1) * M ≤
      (schattenNorm p A ^ 2 + 2 * ((p : ℝ) - 1) * M ^ 2) ^ t := by
    have h2t_cast : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; rfl
    rw [hp_eq, h2t_cast]
    exact scalar_binomial_smoothness ht_pos (schattenNorm_nonneg (2 * t) A) hM_nn
  exact (Finset.sum_le_sum hterm_le).trans
    ((sum_choose_omit_one (by omega : 1 ≤ p) (schattenNorm p A) M).le.trans hsmooth)

/-- Single-step Schatten-`2^m` smoothness increment for an independent centered Hermitian
summand. -/
private lemma schatten_sq_expect_step {m : ℕ} (hm : 1 ≤ m) {α : Type*} [Fintype α]
    (w : α → ℝ) (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1)
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (B : α → Matrix ι ι ℂ) (hB : ∀ a, (B a).IsHermitian)
    (hmean : ∑ a : α, w a • B a = 0)
    (M : ℝ) (hM_nn : 0 ≤ M) (hB_bound : ∀ a, schattenNorm (2 ^ m) (B a) ≤ M) :
    ∑ a : α, w a * schattenNorm (2 ^ m) (A + B a) ^ 2 ≤
      schattenNorm (2 ^ m) A ^ 2 + 2 * ((2 ^ m : ℝ) - 1) * M ^ 2 := by
  let t : ℕ := 2 ^ (m - 1)
  have ht_pos : 1 ≤ t := Nat.one_le_pow _ _ two_pos
  have hp_eq : 2 ^ m = 2 * t := two_pow_eq_two_mul_pred hm
  have hpow_bound :=
    schatten_pow_expect_step hm w hw_nn hw_sum A hA B hB hmean M hM_nn hB_bound
  have hjensen : (∑ a : α, w a * schattenNorm (2 ^ m) (A + B a) ^ 2) ^ t ≤
      ∑ a : α, w a * schattenNorm (2 ^ m) (A + B a) ^ (2 ^ m) := by
    have hconv := (convexOn_pow (𝕜 := ℝ) t).map_sum_le (t := Finset.univ) (w := w)
      (p := fun a => schattenNorm (2 ^ m) (A + B a) ^ 2)
      (fun a _ => hw_nn a) hw_sum (fun a _ => Set.mem_Ici.mpr (sq_nonneg _))
    simpa only [smul_eq_mul, ← pow_mul, ← hp_eq] using hconv
  have hle_pow := hjensen.trans hpow_bound
  have hp_cast : ((2 ^ m : ℕ) : ℝ) = (2 ^ m : ℝ) := by push_cast; rfl
  have hrhs_nn : 0 ≤ schattenNorm (2 ^ m) A ^ 2 + 2 * ((2 ^ m : ℝ) - 1) * M ^ 2 := by
    cast_nlinarith [Nat.one_le_pow m 2 two_pos, sq_nonneg (schattenNorm (2 ^ m) A), sq_nonneg M]
  rw [hp_cast] at hle_pow
  exact le_of_pow_le_pow_left₀ (by omega : t ≠ 0) hrhs_nn hle_pow

/-- Multi-step induction for independent finite centered Hermitian random matrices. -/
private lemma schatten_sq_expect_sum {m : ℕ} (hm : 1 ≤ m) :
    ∀ (k : ℕ) {α : Fin k → Type*} [∀ i, Fintype (α i)]
      (w : ∀ i : Fin k, α i → ℝ) (_ : ∀ i a, 0 ≤ w i a) (_ : ∀ i, ∑ a : α i, w i a = 1)
      (H : ∀ i : Fin k, α i → Matrix ι ι ℂ) (_ : ∀ i a, (H i a).IsHermitian)
      (_ : ∀ i, ∑ a : α i, w i a • H i a = 0)
      (M : Fin k → ℝ) (_ : ∀ i, 0 ≤ M i) (_ : ∀ i a, schattenNorm (2 ^ m) (H i a) ≤ M i),
      ∑ ω : ∀ i : Fin k, α i, (∏ i : Fin k, w i (ω i)) *
          schattenNorm (2 ^ m) (∑ i : Fin k, H i (ω i)) ^ 2 ≤
        2 * ((2 ^ m : ℝ) - 1) * ∑ i : Fin k, M i ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro α _ w _ _ H _ _ M _ _
    have ht_pos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ two_pos
    have hp_eq : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have h0 : schattenNorm (2 ^ m) (0 : Matrix ι ι ℂ) = 0 := by
      rw [hp_eq]; exact (schattenNorm_eq_zero_iff ht_pos 0).mpr rfl
    simp [h0]
  | succ k ih =>
    intro α _ w hw_nn hw_sum H hH hmean M hM_nn hbound
    let e : (∀ i : Fin (k + 1), α i) ≃ (∀ i : Fin k, α i.castSucc) × α (Fin.last k) :=
      { toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last k))
        invFun := fun q => Fin.snoc q.1 q.2
        left_inv := fun ω => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun q => Prod.ext (by ext i; simp) (by simp) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsplit : ∀ (τ : ∀ i : Fin k, α i.castSucc) (a : α (Fin.last k)),
        (∏ i : Fin (k + 1), w i (e.symm (τ, a) i)) *
          schattenNorm (2 ^ m) (∑ i : Fin (k + 1), H i (e.symm (τ, a) i)) ^ 2 =
        (∏ i : Fin k, w i.castSucc (τ i)) *
          (w (Fin.last k) a *
            schattenNorm (2 ^ m) ((∑ i : Fin k, H i.castSucc (τ i)) + H (Fin.last k) a) ^ 2) := by
      intro τ a
      have hprod : ∏ i : Fin (k + 1), w i (e.symm (τ, a) i) =
          (∏ i : Fin k, w i.castSucc (τ i)) * w (Fin.last k) a := by
        rw [Fin.prod_univ_castSucc]
        simp [e]
      have hsum : ∑ i : Fin (k + 1), H i (e.symm (τ, a) i) =
          (∑ i : Fin k, H i.castSucc (τ i)) + H (Fin.last k) a := by
        rw [Fin.sum_univ_castSucc]
        simp [e]
      rw [hprod, hsum, mul_assoc]
    simp_rw [hsplit, ← Finset.mul_sum]
    have hA_herm : ∀ τ : ∀ i : Fin k, α i.castSucc,
        (∑ i : Fin k, H i.castSucc (τ i)).IsHermitian := fun τ => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => (hH i.castSucc (τ i)).eq
    have hstep_le : ∑ τ : ∀ i : Fin k, α i.castSucc,
        (∏ i : Fin k, w i.castSucc (τ i)) *
          ∑ a : α (Fin.last k), w (Fin.last k) a *
            schattenNorm (2 ^ m) ((∑ i : Fin k, H i.castSucc (τ i)) + H (Fin.last k) a) ^ 2 ≤
        ∑ τ : ∀ i : Fin k, α i.castSucc,
          (∏ i : Fin k, w i.castSucc (τ i)) *
            (schattenNorm (2 ^ m) (∑ i : Fin k, H i.castSucc (τ i)) ^ 2 +
              2 * ((2 ^ m : ℝ) - 1) * M (Fin.last k) ^ 2) := by
      refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_
        (Finset.prod_nonneg fun i _ => hw_nn i.castSucc (τ i))
      exact schatten_sq_expect_step hm (w (Fin.last k)) (hw_nn (Fin.last k)) (hw_sum (Fin.last k))
        (∑ i : Fin k, H i.castSucc (τ i)) (hA_herm τ)
        (H (Fin.last k)) (hH (Fin.last k)) (hmean (Fin.last k))
        (M (Fin.last k)) (hM_nn (Fin.last k)) (hbound (Fin.last k))
    have hprod_sum_one : ∑ τ : ∀ i : Fin k, α i.castSucc,
        ∏ i : Fin k, w i.castSucc (τ i) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ => hw_sum i.castSucc
    have hih := ih (fun i => w i.castSucc) (fun i => hw_nn i.castSucc) (fun i => hw_sum i.castSucc)
      (fun i => H i.castSucc) (fun i => hH i.castSucc) (fun i => hmean i.castSucc)
      (fun i => M i.castSucc) (fun i => hM_nn i.castSucc) (fun i => hbound i.castSucc)
    calc ∑ τ : ∀ i : Fin k, α i.castSucc,
          (∏ i : Fin k, w i.castSucc (τ i)) *
            ∑ a : α (Fin.last k), w (Fin.last k) a *
              schattenNorm (2 ^ m) ((∑ i : Fin k, H i.castSucc (τ i)) + H (Fin.last k) a) ^ 2
        ≤ ∑ τ : ∀ i : Fin k, α i.castSucc,
            (∏ i : Fin k, w i.castSucc (τ i)) *
              (schattenNorm (2 ^ m) (∑ i : Fin k, H i.castSucc (τ i)) ^ 2 +
                2 * ((2 ^ m : ℝ) - 1) * M (Fin.last k) ^ 2) := hstep_le
      _ = (∑ τ : ∀ i : Fin k, α i.castSucc,
            (∏ i : Fin k, w i.castSucc (τ i)) *
              schattenNorm (2 ^ m) (∑ i : Fin k, H i.castSucc (τ i)) ^ 2) +
          (∑ τ : ∀ i : Fin k, α i.castSucc, ∏ i : Fin k, w i.castSucc (τ i)) *
            (2 * ((2 ^ m : ℝ) - 1) * M (Fin.last k) ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ 2 * ((2 ^ m : ℝ) - 1) * (∑ i : Fin k, M i.castSucc ^ 2) +
          1 * (2 * ((2 ^ m : ℝ) - 1) * M (Fin.last k) ^ 2) := by
          rw [hprod_sum_one]; linarith [hih]
      _ = 2 * ((2 ^ m : ℝ) - 1) * ∑ i : Fin (k + 1), M i ^ 2 := by
          rw [Fin.sum_univ_castSucc]; ring

end KhintchineInduction

/-- Elementary parameter bound: for `d ≥ 8`, choosing `m = ⌈log₂(ln d)⌉` (`p = 2^m`) satisfies
`√(2 * (p - 1)) * d^(1/p) ≤ √2 * e * √(ln d)`. -/
private lemma exists_pow_two_khintchine_factor {d : ℕ} (hd : 8 ≤ d) :
    ∃ m : ℕ, 1 ≤ m ∧
      Real.sqrt (2 * ((2 ^ m : ℝ) - 1)) * (d : ℝ) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) ≤
        Real.sqrt 2 * Real.exp 1 * Real.sqrt (Real.log (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog2 : (2 : ℝ) < Real.log (d : ℝ) := by
    have h8 : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have he2 : Real.exp 2 < 8 := by
      have he := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hsq]
      nlinarith [Real.exp_pos 1]
    have hlt : Real.exp 2 < (d : ℝ) := he2.trans_le h8
    have := Real.log_lt_log (Real.exp_pos 2) hlt
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  let m : ℕ := Nat.ceil (Real.logb 2 (Real.log (d : ℝ)))
  have hm_ge1 : 1 ≤ m := by
    have h1 : (1 : ℝ) < Real.logb 2 (Real.log (d : ℝ)) := by
      rw [Real.lt_logb_iff_rpow_lt one_lt_two hlog_pos, Real.rpow_one]
      exact hlog2
    have hle : (1 : ℝ) < (m : ℝ) := h1.trans_le (Nat.le_ceil _)
    have : 1 < m := by exact_mod_cast hle
    omega
  refine ⟨m, hm_ge1, ?_⟩
  let p : ℝ := (2 ^ m : ℕ)
  have hp_eq : p = (2 : ℝ) ^ m := by simp [p]
  have hp_ge : Real.log (d : ℝ) ≤ p := by
    have hceil : Real.logb 2 (Real.log (d : ℝ)) ≤ (m : ℝ) := Nat.le_ceil _
    rw [hp_eq, ← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow one_lt_two hlog_pos).mp hceil
  have hp_lt : p < 2 * Real.log (d : ℝ) := by
    have hm_pos : 0 < m := by omega
    have hlt : ((m - 1 : ℕ) : ℝ) < Real.logb 2 (Real.log (d : ℝ)) := by
      have hnot : ¬ (m - 1 : ℕ) ≥ Nat.ceil (Real.logb 2 (Real.log (d : ℝ))) := by omega
      exact lt_of_not_ge fun h => hnot (Nat.ceil_le.mpr h)
    have hrpow : (2 : ℝ) ^ ((m - 1 : ℕ) : ℝ) < Real.log (d : ℝ) :=
      (Real.lt_logb_iff_rpow_lt one_lt_two hlog_pos).mp hlt
    rw [Real.rpow_natCast] at hrpow
    have h2m : p = 2 * (2 : ℝ) ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      rw [hp_eq]; conv_lhs => rw [this, pow_succ']
    linarith
  set x : ℝ := p / Real.log (d : ℝ)
  have hx_ge1 : 1 ≤ x := (one_le_div hlog_pos).mpr hp_ge
  have hx_le2 : x ≤ 2 := (div_le_iff₀ hlog_pos).mpr hp_lt.le
  have hx_pos : 0 < x := by linarith
  -- Algebraic proof of `1 / x + (1 / 2) * log x ≤ 1` for `x ∈ [1, 2]`:
  have hphi : 1 / x + (1 / 2) * Real.log x ≤ 1 := by
    have hlog_sqrt : (1 / 2) * Real.log x ≤ Real.sqrt x - 1 := by
      have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
      have h1 := Real.log_le_sub_one_of_pos hsq_pos
      rw [Real.log_sqrt hx_pos.le] at h1
      linarith
    have hsq_ge1 : 1 ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx_ge1
    have hsq_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    have hnum : 1 + x * Real.sqrt x - 2 * x ≤ 0 := by
      have hfact : 1 + x * Real.sqrt x - 2 * x = (Real.sqrt x - 1) * (x - Real.sqrt x - 1) := by
        nlinarith [hsq_sq]
      rw [hfact]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have halg : 1 / x + (Real.sqrt x - 1) ≤ 1 := by
      rw [div_add' _ _ _ hx_pos.ne', div_le_iff₀ hx_pos]
      linarith
    linarith
  have hexp_bound : Real.exp (1 / x) * Real.sqrt x ≤ Real.exp 1 := by
    have hlhs : Real.exp (1 / x) * Real.sqrt x = Real.exp (1 / x + (1 / 2) * Real.log x) := by
      rw [Real.exp_add]
      congr 1
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos, mul_comm]
    rw [hlhs]
    exact Real.exp_le_exp.mpr hphi
  have hd_rpow : (d : ℝ) ^ ((1 : ℝ) / p) = Real.exp (1 / x) := by
    rw [Real.rpow_def_of_pos hd_pos]
    congr 1
    simp only [x]
    field_simp [hlog_pos.ne', (show p ≠ 0 by linarith)]
  have hsqrt_le : Real.sqrt (2 * ((2 ^ m : ℝ) - 1)) ≤
      Real.sqrt 2 * Real.sqrt x * Real.sqrt (Real.log (d : ℝ)) := by
    have h1 : 2 * ((2 ^ m : ℝ) - 1) ≤ 2 * p := by rw [hp_eq]; linarith
    have h2 : Real.sqrt (2 * ((2 ^ m : ℝ) - 1)) ≤ Real.sqrt (2 * p) := Real.sqrt_le_sqrt h1
    have h3 : 2 * p = (2 * x) * Real.log (d : ℝ) := by
      simp only [x]; field_simp [hlog_pos.ne']
    conv_rhs at h2 => rw [h3, Real.sqrt_mul (by positivity), Real.sqrt_mul two_pos.le]
    exact h2
  calc Real.sqrt (2 * ((2 ^ m : ℝ) - 1)) * (d : ℝ) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ))
      ≤ (Real.sqrt 2 * Real.sqrt x * Real.sqrt (Real.log (d : ℝ))) * Real.exp (1 / x) := by
        rw [← hd_rpow]
        exact mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
    _ = Real.sqrt 2 * (Real.exp (1 / x) * Real.sqrt x) * Real.sqrt (Real.log (d : ℝ)) := by ring
    _ ≤ Real.sqrt 2 * Real.exp 1 * Real.sqrt (Real.log (d : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left hexp_bound (Real.sqrt_nonneg _)

/-- **Non-Symmetrized Complex Rectangular Matrix Khintchine:**
Let `X_1, ..., X_k ∈ ℂ^{N_L × N_R}` with `8 ≤ N_L + N_R`, and let `ζ_1, ..., ζ_k` be mutually
independent finite-support complex random variables with `𝔼[ζ_i] = 0` and `‖ζ_i‖ ≤ 1`. Then
`𝔼[‖∑ i, ζ_i • X_i‖] ≤ √2 * e * √(ln (N_L + N_R)) * (∑ i, ‖X_i‖^2)^(1/2)`. -/
theorem complex_rectangular_matrix_khintchine
    {ιL ιR : Type*} [Fintype ιL] [Fintype ιR] [DecidableEq ιR]
    (hd : 8 ≤ Fintype.card ιL + Fintype.card ιR)
    {k : ℕ} {α : Fin k → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i : Fin k, α i → ℝ) (hw_nn : ∀ i a, 0 ≤ w i a) (hw_sum : ∀ i, ∑ a : α i, w i a = 1)
    (ζ : ∀ i : Fin k, α i → ℂ)
    (hmean : ∀ i, ∑ a : α i, (w i a : ℂ) * ζ i a = 0)
    (hbound : ∀ i a, ‖ζ i a‖ ≤ 1)
    (X : Fin k → Matrix ιL ιR ℂ) :
    ∑ ω : ∀ i : Fin k, α i,
        (∏ i : Fin k, w i (ω i)) * ‖∑ i : Fin k, ζ i (ω i) • X i‖ ≤
      Real.sqrt 2 * Real.exp 1 *
        Real.sqrt (Real.log ((Fintype.card ιL + Fintype.card ιR : ℕ) : ℝ)) *
        Real.sqrt (∑ i : Fin k, ‖X i‖ ^ 2) := by
  classical
  let d : ℕ := Fintype.card ιL + Fintype.card ιR
  have hd_card : Fintype.card (ιL ⊕ ιR) = d := Fintype.card_sum
  obtain ⟨m, hm1, hfac⟩ := exists_pow_two_khintchine_factor hd
  have ht_pos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ two_pos
  have hp_eq : 2 ^ m = 2 * 2 ^ (m - 1) := two_pow_eq_two_mul_pred hm1
  let H : ∀ i : Fin k, α i → Matrix (ιL ⊕ ιR) (ιL ⊕ ιR) ℂ :=
    fun i a => hermitianDilation (ζ i a • X i)
  have hH_herm : ∀ i a, (H i a).IsHermitian := fun i a => isHermitian_hermitianDilation _
  have hH_mean : ∀ i, ∑ a : α i, w i a • H i a = 0 := by
    intro i
    have hrewrite : ∑ a : α i, w i a • H i a =
        hermitianDilation ((∑ a : α i, (w i a : ℂ) * ζ i a) • X i) := by
      have h1 : ∀ a : α i, w i a • H i a = hermitianDilation (((w i a : ℂ) * ζ i a) • X i) := by
        intro a
        simp only [H, ← hermitianDilation_real_smul, smul_smul]
      simp_rw [h1, ← hermitianDilation_sum, Finset.sum_smul]
    rw [hrewrite, hmean i, zero_smul, hermitianDilation_zero]
  let M : Fin k → ℝ := fun i => (d : ℝ) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) * ‖X i‖
  have hM_nn : ∀ i, 0 ≤ M i := fun i => by positivity
  have hH_bound : ∀ i a, schattenNorm (2 ^ m) (H i a) ≤ M i := by
    intro i a
    have h1 := schattenNorm_le_of_isHermitian ht_pos (hH_herm i a)
    rw [← hp_eq, hd_card] at h1
    have h2 : ‖H i a‖ ≤ ‖X i‖ := by
      rw [l2OpNorm_hermitianDilation, norm_smul]
      calc ‖ζ i a‖ * ‖X i‖ ≤ 1 * ‖X i‖ := mul_le_mul_of_nonneg_right (hbound i a) (norm_nonneg _)
        _ = ‖X i‖ := one_mul _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hsum_sq := schatten_sq_expect_sum hm1 k w hw_nn hw_sum H hH_herm hH_mean M hM_nn hH_bound
  -- Compare `‖∑ ζ_i X_i‖` with `schattenNorm (2^m) (∑ H_i)` and apply Jensen (Cauchy–Schwarz).
  have hnorm_le : ∀ ω : ∀ i : Fin k, α i,
      ‖∑ i : Fin k, ζ i (ω i) • X i‖ ≤ schattenNorm (2 ^ m) (∑ i : Fin k, H i (ω i)) := by
    intro ω
    rw [← l2OpNorm_hermitianDilation, hermitianDilation_sum, hp_eq]
    exact l2OpNorm_le_schattenNorm ht_pos _
  have hprod_nn : ∀ ω : ∀ i : Fin k, α i, 0 ≤ ∏ i : Fin k, w i (ω i) := fun ω =>
    Finset.prod_nonneg fun i _ => hw_nn i (ω i)
  have hprod_sum : ∑ ω : ∀ i : Fin k, α i, ∏ i : Fin k, w i (ω i) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => hw_sum i
  have hE_le : ∑ ω : ∀ i : Fin k, α i,
        (∏ i : Fin k, w i (ω i)) * ‖∑ i : Fin k, ζ i (ω i) • X i‖ ≤
      Real.sqrt (∑ ω : ∀ i : Fin k, α i,
        (∏ i : Fin k, w i (ω i)) * schattenNorm (2 ^ m) (∑ i : Fin k, H i (ω i)) ^ 2) := by
    have h1 : ∑ ω : ∀ i : Fin k, α i,
        (∏ i : Fin k, w i (ω i)) * ‖∑ i : Fin k, ζ i (ω i) • X i‖ ≤
        ∑ ω : ∀ i : Fin k, α i,
          (∏ i : Fin k, w i (ω i)) * schattenNorm (2 ^ m) (∑ i : Fin k, H i (ω i)) :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hnorm_le ω) (hprod_nn ω)
    have h2 : (∑ ω : ∀ i : Fin k, α i,
        (∏ i : Fin k, w i (ω i)) * schattenNorm (2 ^ m) (∑ i : Fin k, H i (ω i))) ^ 2 ≤
        ∑ ω : ∀ i : Fin k, α i,
          (∏ i : Fin k, w i (ω i)) * schattenNorm (2 ^ m) (∑ i : Fin k, H i (ω i)) ^ 2 := by
      have hconv := (convexOn_pow (𝕜 := ℝ) 2).map_sum_le (t := Finset.univ)
        (w := fun ω : ∀ i : Fin k, α i => ∏ i : Fin k, w i (ω i))
        (p := fun ω => schattenNorm (2 ^ m) (∑ i : Fin k, H i (ω i)))
        (fun ω _ => hprod_nn ω) hprod_sum (fun ω _ => Set.mem_Ici.mpr (schattenNorm_nonneg _ _))
      simpa only [smul_eq_mul] using hconv
    exact h1.trans (Real.le_sqrt_of_sq_le h2)
  have hM_sum : 2 * ((2 ^ m : ℝ) - 1) * (∑ i : Fin k, M i ^ 2) =
      (Real.sqrt (2 * ((2 ^ m : ℝ) - 1)) * (d : ℝ) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ))) ^ 2 *
        (∑ i : Fin k, ‖X i‖ ^ 2) := by
    have h2m1 : (0 : ℝ) ≤ 2 * ((2 ^ m : ℝ) - 1) := by
      cast_linarith [Nat.one_le_pow m 2 two_pos]
    simp only [M, mul_pow, ← Finset.mul_sum, Real.sq_sqrt h2m1]
    ring
  calc ∑ ω : ∀ i : Fin k, α i,
        (∏ i : Fin k, w i (ω i)) * ‖∑ i : Fin k, ζ i (ω i) • X i‖
      ≤ Real.sqrt (∑ ω : ∀ i : Fin k, α i,
          (∏ i : Fin k, w i (ω i)) * schattenNorm (2 ^ m) (∑ i : Fin k, H i (ω i)) ^ 2) := hE_le
    _ ≤ Real.sqrt (2 * ((2 ^ m : ℝ) - 1) * ∑ i : Fin k, M i ^ 2) := Real.sqrt_le_sqrt hsum_sq
    _ = Real.sqrt (2 * ((2 ^ m : ℝ) - 1)) * (d : ℝ) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
          Real.sqrt (∑ i : Fin k, ‖X i‖ ^ 2) := by
        rw [hM_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ Real.sqrt 2 * Real.exp 1 * Real.sqrt (Real.log (d : ℝ)) *
          Real.sqrt (∑ i : Fin k, ‖X i‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg _)

end Cslib.Probability.MatrixConcentration
