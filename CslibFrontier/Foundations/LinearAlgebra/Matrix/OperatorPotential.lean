/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, matrix potential functions and singular-value expansion bounds)

public import CslibFrontier.Init
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyInterlacing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IsotropicPosition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDefCalculus
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix potential functions and singular-value expansion bounds

This module formalizes the linear-algebraic potential and singular-value core of the second
GapSVP-to-LWE reduction in Anthropic, *Public-key encryption from GapSVP within Õ(n),
classically* (2026), Sections 7.2 and 7.4 (Lemmas 7.6, 7.7, Definition 7.8, Lemma 7.9, and the
restart-contraction and short-vector growth bounds of Theorem 7.15), restated natively on
Mathlib's `MatrixOrder`, `Matrix.Norms.L2Operator`, `CFC.sqrt`, and the existing
`CslibFrontier` spectral, `log det`, and Courant–Fischer–Weyl libraries.

## Main definitions

* `Matrix.vecMatrix`: flattens an `α × β` real matrix into a vector indexed by `α × β`.
* `Matrix.rankOneSum`: scaled sum `c • ∑ l ∈ t, vecMulVec (g l) (g l)` of rank-one matrices.
* `Matrix.eigenspaceFinrank`: `Module.finrank ℝ` of the span of eigenvectors of `N` with
  eigenvalues in a set `S : Set ℝ`.
* `Matrix.invPotential`: inverse log-determinant potential `φ_c(N) = log det(1 + c • N⁻¹)`
  (Lemma 7.7).
* `Matrix.smallSingularValueCount`: number of singular values of `P` strictly below a threshold
  `θ` (Definition 7.8 sets `θ = 2 ^ (12 * h)`).
* `Matrix.ExpandsOnOrth`: expansion `‖P w‖ ≥ γ ‖w‖` on the orthogonal complement `Aᗮ`.

## Main results

* `Matrix.two_pow_le_det_one_add_rankOneSum`, `Matrix.ellipticalUpdate_count_le`: doubling
  determinant lower bound and elliptical potential update-count bound `r ≤ 2 |α| |β| log₂(20 / c)`
  on rank-one updates `Q_i = Q_{i-1} + c⁻¹ g_i g_iᵀ` (Lemma 7.6).
* `Matrix.invPotential_nonneg`, `Matrix.invPotential_le`: range `0 ≤ φ_c(N) ≤ |ι| log(1 + c)`
  for `N ≥ 1` (Lemma 7.7(a)).
* `Matrix.invPotential_anti`, `Matrix.invPotential_compression_le`: monotonicity of `φ_c` in the
  Loewner order and under isometric subspace compression `C N Cᵀ` with `C Cᵀ = 1` (Lemma 7.7(b)).
* `Matrix.PosSemidef.inv_one_add_smul_le_one_sub_inv`,
  `Matrix.PosDef.half_trace_sub_le_trace_inv_one_add_mul`,
  `Matrix.invPotential_sqrt_mul_one_add_le`: Loewner resolvent lower bound, spectral-projection
  trace bound, and strict potential drop
  `φ_c(N^{1/2} (1 + D) N^{1/2}) ≤ φ_c(N) - 0.49 (tr D - l / 64)` under PSD `D` with
  `‖D‖ ≤ 1 / 64`, where `l = eigenspaceFinrank N (Set.Ici c)` (Lemma 7.7(c)).
* `Matrix.one_le_transpose_mul_prod`, `Matrix.smallSingularValueCount_prod_le_tail`,
  `Matrix.smallSingularValueCount_prod_le`: lower-boundedness, monotonicity, and `21 h a` upper
  bound on small singular values of products of `3 / 2`-expanding operators (Lemma 7.9).
* `Matrix.smallSingularValueCount_halves_after_block`,
  `Matrix.smallSingularValueCount_eq_zero_of_restarts`,
  `Matrix.shortVector_norm_sq_lt_four_of_restarts`: the restart-halving, finite termination after
  `21 h (h + 1) ≤ 24 h²` restarts, and `‖u_i‖² < 4` short-vector bounds from Theorem 7.15.
-/

public section

namespace Matrix

open Finset Real
open scoped BigOperators InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

/-! ### Auxiliary spectral, Loewner, and determinant lemmas -/

section Aux

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] in
private theorem posDef_of_one_le {N : Matrix ι ι ℝ} (hN : (1 : Matrix ι ι ℝ) ≤ N) : N.PosDef := by
  have hsub : (N - 1).PosSemidef := Matrix.le_iff.mp hN
  simpa only [add_sub_cancel] using PosDef.one.add_posSemidef hsub

private theorem posDef_one_add_smul_inv {c : ℝ} {N : Matrix ι ι ℝ} (hc : 0 ≤ c) (hN : N.PosDef) :
    (1 + c • N⁻¹).PosDef :=
  PosDef.one.add_posSemidef (hN.inv.posSemidef.smul hc)

omit [DecidableEq ι] in
private theorem trace_mul_mono_left {A B C : Matrix ι ι ℝ} (hAB : A ≤ B) (hC : C.PosSemidef) :
    (A * C).trace ≤ (B * C).trace := by
  have h := (Matrix.le_iff.mp hAB).trace_mul_nonneg hC
  rw [Matrix.sub_mul, Matrix.trace_sub] at h
  linarith

omit [DecidableEq ι] in
private theorem trace_mul_mono_right {A B C : Matrix ι ι ℝ} (hA : A.PosSemidef) (hBC : B ≤ C) :
    (A * B).trace ≤ (A * C).trace := by
  have h := hA.trace_mul_nonneg (Matrix.le_iff.mp hBC)
  rw [Matrix.mul_sub, Matrix.trace_sub] at h
  linarith

private theorem continuousOn_spectrum_matrix (A : Matrix ι ι ℝ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) := by
  rw [continuousOn_iff_continuous_domRestrict]
  fun_prop

private theorem det_eq_prod_eigenvalues₀ {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A.det = ∏ k : Fin (Fintype.card ι), hA.eigenvalues₀ k := by
  rw [hA.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq, IsHermitian.eigenvalues]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ => rfl

private theorem log_det_le_of_le {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : A ≤ B) : Real.log A.det ≤ Real.log B.det := by
  have hposA : ∀ k : Fin (Fintype.card ι), 0 < hA.isHermitian.eigenvalues₀ k := fun k => by
    have hp := hA.eigenvalues_pos (Fintype.equivOfCardEq (Fintype.card_fin _) k)
    simpa only [IsHermitian.eigenvalues, Equiv.symm_apply_apply] using hp
  have hposB : ∀ k : Fin (Fintype.card ι), 0 < hB.isHermitian.eigenvalues₀ k := fun k => by
    have hp := hB.eigenvalues_pos (Fintype.equivOfCardEq (Fintype.card_fin _) k)
    simpa only [IsHermitian.eigenvalues, Equiv.symm_apply_apply] using hp
  rw [det_eq_prod_eigenvalues₀ hA.isHermitian, det_eq_prod_eigenvalues₀ hB.isHermitian,
    Real.log_prod fun k _ => (hposA k).ne', Real.log_prod fun k _ => (hposB k).ne']
  exact Finset.sum_le_sum fun k _ => Real.log_le_log (hposA k)
    (hA.isHermitian.weyl_mono_of_posSemidef hB.isHermitian (Matrix.le_iff.mp hAB) k)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem conj_le_conj_of_le {A B : Matrix ι ι ℝ} (hAB : A ≤ B) (X : Matrix κ ι ℝ) :
    X * A * Xᵀ ≤ X * B * Xᵀ := by
  rw [Matrix.le_iff] at hAB ⊢
  have heq : X * B * Xᵀ - X * A * Xᵀ = X * (B - A) * Xᴴ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_eq_transpose_of_trivial]
  rw [heq]
  exact hAB.mul_mul_conjTranspose_same X

private theorem sqrt_facts {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ R : Matrix ι ι ℝ, R = CFC.sqrt A ∧ R.PosDef ∧ R * R = A ∧ Rᵀ = R ∧ R⁻¹ᵀ = R⁻¹ ∧
      R⁻¹ * R = 1 ∧ R * R⁻¹ = 1 := by
  set R : Matrix ι ι ℝ := CFC.sqrt A
  have hRpd : R.PosDef := IsStrictlyPositive.posDef hA.isStrictlyPositive.sqrt
  have hRsq : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hRT : Rᵀ = R := hRpd.isHermitian.isSymm.eq
  have hRinvT : R⁻¹ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hRT]
  have hu : IsUnit R.det := hRpd.det_pos.ne'.isUnit
  exact ⟨R, rfl, hRpd, hRsq, hRT, hRinvT, Matrix.nonsing_inv_mul R hu, Matrix.mul_nonsing_inv R hu⟩

private theorem inv_le_inv_of_le {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  obtain ⟨R, -, -, hRsq, -, hRinvT, hRinv, hRmul⟩ := sqrt_facts hA
  have hRinv_inv : R⁻¹⁻¹ = R := Matrix.inv_eq_right_inv hRinv
  set M : Matrix ι ι ℝ := R⁻¹ * B * R⁻¹
  have hMge : (1 : Matrix ι ι ℝ) ≤ M := by
    have h1 := conj_le_conj_of_le hAB R⁻¹
    have hA1 : R⁻¹ * A * R⁻¹ᵀ = 1 := by
      rw [hRinvT, ← hRsq, ← Matrix.mul_assoc, hRinv, Matrix.one_mul, hRmul]
    rw [hA1, hRinvT] at h1
    exact h1
  have hMpd : M.PosDef := posDef_of_one_le hMge
  have hMeig : ∀ i : ι, 1 ≤ hMpd.isHermitian.eigenvalues i := by
    intro i
    have hc : cfc (fun _ : ℝ => (1 : ℝ)) M ≤ cfc (fun x : ℝ => x) M := by
      rw [cfc_const_one ℝ M (ha := hMpd.isHermitian.isSelfAdjoint),
        cfc_id' ℝ M (ha := hMpd.isHermitian.isSelfAdjoint)]
      exact hMge
    exact (hMpd.isHermitian.cfc_le_cfc_iff.mp hc) i
  have hMinv_le : M⁻¹ ≤ 1 := by
    have hinv : M⁻¹ = cfc (fun x : ℝ => x⁻¹) M := by
      have hid := hMpd.isHermitian.inv_cfc (f := fun x : ℝ => x)
        fun i => (hMpd.eigenvalues_pos i).ne'
      rwa [cfc_id' ℝ M (ha := hMpd.isHermitian.isSelfAdjoint)] at hid
    rw [hinv, ← cfc_const_one ℝ M (ha := hMpd.isHermitian.isSelfAdjoint),
      hMpd.isHermitian.cfc_le_cfc_iff]
    intro i
    exact inv_le_one_of_one_le₀ (hMeig i)
  have hconj := conj_le_conj_of_le hMinv_le R⁻¹
  have hMinv_eq : R⁻¹ * M⁻¹ * R⁻¹ᵀ = B⁻¹ := by
    rw [hRinvT]
    have hM_inv : M⁻¹ = R * B⁻¹ * R := by
      simp only [M, Matrix.mul_inv_rev, hRinv_inv, Matrix.mul_assoc]
    rw [hM_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRinv, Matrix.one_mul, Matrix.mul_assoc,
      hRmul, Matrix.mul_one]
  have hAinv_eq : R⁻¹ * 1 * R⁻¹ᵀ = A⁻¹ := by
    rw [Matrix.mul_one, hRinvT, ← hRsq, Matrix.mul_inv_rev]
  rwa [hMinv_eq, hAinv_eq] at hconj

private theorem det_le_trace_div_card_pow [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.det ≤ (A.trace / (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have htr : 0 < A.trace := hA.trace_pos
  set μ : ℝ := A.trace / Fintype.card ι
  have hμ : 0 < μ := div_pos htr hcard
  have hsc : (μ⁻¹ • A).PosDef := hA.smul (inv_pos.mpr hμ)
  have hlog := hsc.log_det_le_trace_sub_card
  rw [Matrix.det_smul, Matrix.trace_smul, smul_eq_mul,
    Real.log_mul (pow_pos (inv_pos.mpr hμ) _).ne' hA.det_pos.ne',
    Real.log_pow, Real.log_inv] at hlog
  have hμtr : μ⁻¹ * A.trace = Fintype.card ι := by
    dsimp only [μ]
    field_simp [htr.ne']
  rw [hμtr, sub_self] at hlog
  have hle : Real.log A.det ≤ Real.log (μ ^ Fintype.card ι) := by
    rw [Real.log_pow]
    linarith
  exact (Real.log_le_log_iff hA.det_pos (pow_pos hμ _)).mp hle

private theorem sq_dotProduct_le_quad_mul_quad_inv {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (u v : ι → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
  obtain ⟨R, -, -, hRsq, hRT, hRinvT, -, hRmul⟩ := sqrt_facts hA
  have hdot : u ⬝ᵥ v = (R *ᵥ u) ⬝ᵥ (R⁻¹ *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose, hRT,
      hRmul, Matrix.transpose_one, Matrix.one_mulVec]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (R *ᵥ u) (R⁻¹ *ᵥ v)
  have hRu : (R *ᵥ u) ⬝ᵥ (R *ᵥ u) = u ⬝ᵥ (A *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose, hRT,
      hRsq, hA.isHermitian.isSymm.eq, dotProduct_comm]
  have hRinvv : (R⁻¹ *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ v) = v ⬝ᵥ (A⁻¹ *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose, hRinvT,
      ← Matrix.mul_inv_rev, hRsq, hA.inv.isHermitian.isSymm.eq, dotProduct_comm]
  have hcs' : ((R *ᵥ u) ⬝ᵥ (R⁻¹ *ᵥ v)) ^ 2 ≤
      ((R *ᵥ u) ⬝ᵥ (R *ᵥ u)) * ((R⁻¹ *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ v)) := by
    simpa only [dotProduct, sq] using hcs
  rwa [← hdot, hRu, hRinvv] at hcs'

private theorem posSemidef_le_smul_one_of_l2_opNorm_le {D : Matrix ι ι ℝ} (hD : D.PosSemidef)
    {r : ℝ} (hr : ‖D‖ ≤ r) : D ≤ r • (1 : Matrix ι ι ℝ) := by
  rw [hD.isHermitian.le_smul_one_iff_eigenvalues_le]
  intro i
  set v : EuclideanSpace ℝ ι := hD.isHermitian.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := (hD.isHermitian.eigenvectorBasis.orthonormal.1 i)
  have hmul : ‖WithLp.toLp 2 (D *ᵥ v.ofLp)‖ = hD.isHermitian.eigenvalues i := by
    have heig := hD.isHermitian.mulVec_eigenvectorBasis i
    change ‖WithLp.toLp 2 (D *ᵥ ⇑(hD.isHermitian.eigenvectorBasis i))‖ = _
    rw [heig, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hD.eigenvalues_nonneg i), hv_norm, mul_one]
  have hop := Matrix.l2_opNorm_mulVec D v
  rw [hv_norm, mul_one] at hop
  exact hmul ▸ hop.trans hr

private theorem conj_inv_compression_le {N : Matrix ι ι ℝ} (hN : N.PosDef)
    {C : Matrix κ ι ℝ} (hC : C * Cᵀ = 1) :
    Cᵀ * (C * N * Cᵀ)⁻¹ * C ≤ N⁻¹ := by
  obtain ⟨R, -, -, hRsq, hRT, hRinvT, hRinv, hRmul⟩ := sqrt_facts hN
  have hCNpd : (C * N * Cᵀ).PosDef := by
    have hinj : Function.Injective fun v : κ → ℝ => v ᵥ* C := fun u v huv => by
      have h := congrArg (· ᵥ* Cᵀ) huv
      simpa only [Matrix.vecMul_vecMul, hC, Matrix.vecMul_one] using h
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hN.mul_mul_conjTranspose_same (B := C) hinj
  set A : Matrix κ ι ℝ := C * R
  have hAA : A * Aᵀ = C * N * Cᵀ := by
    simp only [A, Matrix.transpose_mul, hRT, Matrix.mul_assoc, ← hRsq]
  have hAAinv : (A * Aᵀ) * (A * Aᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (A * Aᵀ) (hAA.symm ▸ hCNpd.det_pos.ne'.isUnit)
  set P : Matrix ι ι ℝ := Aᵀ * (A * Aᵀ)⁻¹ * A
  have hPT : Pᵀ = P := by
    have hinvT : (A * Aᵀ)⁻¹ᵀ = (A * Aᵀ)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hAA, hCNpd.isHermitian.isSymm.eq]
    simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, hinvT, Matrix.mul_assoc]
  have hPP : P * P = P := by
    calc P * P = Aᵀ * (A * Aᵀ)⁻¹ * ((A * Aᵀ) * (A * Aᵀ)⁻¹) * A := by
          simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hAAinv, Matrix.mul_one]
  have hPle : P ≤ 1 := by
    rw [Matrix.le_iff]
    have hsq : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one, hPT,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_sub,
        Matrix.mul_one, hPP]
      abel
    exact hsq ▸ posSemidef_conjTranspose_mul_self (1 - P)
  have hconj := conj_le_conj_of_le hPle R⁻¹
  have hL : R⁻¹ * P * R⁻¹ᵀ = Cᵀ * (C * N * Cᵀ)⁻¹ * C := by
    rw [hRinvT]
    dsimp only [P]
    rw [hAA]
    simp only [A, Matrix.transpose_mul, hRT]
    calc R⁻¹ * (R * Cᵀ * (C * N * Cᵀ)⁻¹ * (C * R)) * R⁻¹
        = (R⁻¹ * R) * Cᵀ * (C * N * Cᵀ)⁻¹ * C * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Cᵀ * (C * N * Cᵀ)⁻¹ * C := by rw [hRinv, hRmul, Matrix.one_mul, Matrix.mul_one]
  have hR : R⁻¹ * 1 * R⁻¹ᵀ = N⁻¹ := by
    rw [Matrix.mul_one, hRinvT, ← hRsq, Matrix.mul_inv_rev]
  rwa [hL, hR] at hconj

end Aux

/-! ### Section 7.2, Lemma 7.6: Elliptical potential update-count bound -/

section EllipticalUpdate

variable {α β ι : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable [Fintype ι] [DecidableEq ι]

/-- Flattens a rectangular real matrix `A : Matrix α β ℝ` into a vector indexed by `α × β`. -/
@[expose] def vecMatrix (A : Matrix α β ℝ) : α × β → ℝ := fun p => A p.1 p.2

/-- Scaled sum `c • ∑ l ∈ t, g_l g_lᵀ` of rank-one symmetric matrices. -/
@[expose] def rankOneSum {r : ℕ} (c : ℝ) (g : Fin r → ι → ℝ) (t : Finset (Fin r)) :
    Matrix ι ι ℝ :=
  c • ∑ l ∈ t, vecMulVec (g l) (g l)

omit [DecidableEq α] in
/-- Squared Frobenius norm `vecMatrix x ⬝ᵥ vecMatrix x` is bounded by `|β| * ‖x‖²` in the
`L2Operator` norm. -/
theorem dotProduct_vecMatrix_le_card_mul_l2_opNorm_sq (x : Matrix α β ℝ) :
    vecMatrix x ⬝ᵥ vecMatrix x ≤ (Fintype.card β : ℝ) * ‖x‖ ^ 2 := by
  have hcol (j : β) : ∑ i : α, x i j ^ 2 ≤ ‖x‖ ^ 2 := by
    set ej : EuclideanSpace ℝ β := WithLp.toLp 2 (Pi.single j (1 : ℝ))
    have hej_sq : ‖ej‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ b : β, ‖ej.ofLp b‖ ^ 2 = if b = j then (1 : ℝ) else 0 := fun b => by
        by_cases hbj : b = j
        · subst hbj
          simp only [ej, Pi.single_eq_same, norm_one, one_pow, ↓reduceIte]
        · simp only [ej, Pi.single_eq_of_ne hbj, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, hbj, ↓reduceIte]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hej : ‖ej‖ = 1 := by nlinarith [norm_nonneg ej]
    have hop := Matrix.l2_opNorm_mulVec x ej
    rw [hej, mul_one] at hop
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
    rw [EuclideanSpace.norm_sq_eq] at hsq
    refine le_trans ?_ hsq
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    have hmul : (x *ᵥ ej.ofLp) i = x i j := by
      simp only [ej, mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change x i j ^ 2 = ‖(x *ᵥ ej.ofLp) i‖ ^ 2
    rw [hmul, Real.norm_eq_abs, sq_abs]
  calc vecMatrix x ⬝ᵥ vecMatrix x
      = ∑ j : β, ∑ i : α, x i j ^ 2 := by
        simp only [dotProduct, vecMatrix, Fintype.sum_prod_type, sq]
        exact Finset.sum_comm
    _ ≤ ∑ _j : β, ‖x‖ ^ 2 := Finset.sum_le_sum fun j _ => hcol j
    _ = (Fintype.card β : ℝ) * ‖x‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Single-step determinant doubling for a rank-one update `Q ↦ Q + c⁻¹ g gᵀ` (Lemma 7.6):
under `‖x‖ ≤ s / 8`, `xᵀ Q x ≤ 48 ‖x‖_F²`, and `|⟨g, x⟩_F| ≥ η / 2`, adding
`c⁻¹ g gᵀ` with `c = η² / (4 |β| s²)` at least doubles `det(1 + Q)`. -/
theorem two_mul_det_one_add_le_of_quad [Nonempty β] {Q : Matrix (α × β) (α × β) ℝ}
    (hQ : Q.PosSemidef) {η s : ℝ} (hη : 0 < η) (hs : 0 < s) {g x : Matrix α β ℝ}
    (hx : ‖x‖ ≤ s / 8)
    (hquad : vecMatrix x ⬝ᵥ (Q *ᵥ vecMatrix x) ≤ 48 * (vecMatrix x ⬝ᵥ vecMatrix x))
    (hlarge : η / 2 ≤ |vecMatrix g ⬝ᵥ vecMatrix x|) :
    let c := η ^ 2 / (4 * (Fintype.card β : ℝ) * s ^ 2)
    2 * (1 + Q).det ≤ (1 + Q + c⁻¹ • vecMulVec (vecMatrix g) (vecMatrix g)).det := by
  intro c
  have hβ : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 < c := by positivity
  have hpd : (1 + Q).PosDef := PosDef.one.add_posSemidef hQ
  have hfrob : vecMatrix x ⬝ᵥ vecMatrix x ≤ (Fintype.card β : ℝ) * s ^ 2 / 64 :=
    calc vecMatrix x ⬝ᵥ vecMatrix x ≤ (Fintype.card β : ℝ) * ‖x‖ ^ 2 :=
          dotProduct_vecMatrix_le_card_mul_l2_opNorm_sq x
      _ ≤ (Fintype.card β : ℝ) * (s / 8) ^ 2 := by gcongr
      _ = (Fintype.card β : ℝ) * s ^ 2 / 64 := by ring
  have hxne : vecMatrix x ≠ 0 := fun h0 => by
    rw [h0, dotProduct_zero, abs_zero] at hlarge
    linarith
  have hxpos : 0 < vecMatrix x ⬝ᵥ ((1 + Q) *ᵥ vecMatrix x) := by
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hxne
  have hqx : vecMatrix x ⬝ᵥ ((1 + Q) *ᵥ vecMatrix x) ≤
      49 * ((Fintype.card β : ℝ) * s ^ 2 / 64) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    linarith
  have hcs : c ≤ vecMatrix g ⬝ᵥ ((1 + Q)⁻¹ *ᵥ vecMatrix g) := by
    have h1 : c ≤ (η / 2) ^ 2 / (49 * ((Fintype.card β : ℝ) * s ^ 2 / 64)) := by
      dsimp only [c]
      have hdenom : 0 < (Fintype.card β : ℝ) * s ^ 2 := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : (η / 2) ^ 2 / (49 * ((Fintype.card β : ℝ) * s ^ 2 / 64)) ≤
        |vecMatrix g ⬝ᵥ vecMatrix x| ^ 2 / (vecMatrix x ⬝ᵥ ((1 + Q) *ᵥ vecMatrix x)) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hlarge 2) hxpos hqx
    have h3 : |vecMatrix g ⬝ᵥ vecMatrix x| ^ 2 / (vecMatrix x ⬝ᵥ ((1 + Q) *ᵥ vecMatrix x)) ≤
        vecMatrix g ⬝ᵥ ((1 + Q)⁻¹ *ᵥ vecMatrix g) := by
      rw [sq_abs, div_le_iff₀ hxpos, mul_comm, dotProduct_comm (vecMatrix g) (vecMatrix x)]
      exact sq_dotProduct_le_quad_mul_quad_inv hpd (vecMatrix x) (vecMatrix g)
    exact h1.trans (h2.trans h3)
  have hdet := Cslib.ForMathlib.Matrix.det_add_smul_vecMulVec hpd.det_pos.ne'.isUnit c⁻¹
    (vecMatrix g) (vecMatrix g)
  rw [hdet]
  have hfac : (2 : ℝ) ≤ 1 + c⁻¹ * (vecMatrix g ⬝ᵥ ((1 + Q)⁻¹ *ᵥ vecMatrix g)) := by
    have hmul : 1 ≤ c⁻¹ * (vecMatrix g ⬝ᵥ ((1 + Q)⁻¹ *ᵥ vecMatrix g)) := by
      rw [← inv_mul_cancel₀ hc.ne']
      exact mul_le_mul_of_nonneg_left hcs (inv_pos.mpr hc).le
    linarith
  nlinarith [hpd.det_pos]

private theorem one_add_le_two_mul_two_rpow_half {ξ : ℝ} (hξ : 0 ≤ ξ) :
    1 + ξ ≤ 2 * (2 : ℝ) ^ (ξ / 2) := by
  have hquad : 1 + 0.3 * ξ + (0.3 * ξ) ^ 2 / 2 ≤ Real.exp (0.3 * ξ) := by
    simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      pow_zero, pow_one, div_one] using Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 0.3 * ξ) 3
  have hexp : Real.exp (0.3 * ξ) ≤ (2 : ℝ) ^ (ξ / 2) := by
    rw [Real.rpow_def_of_pos two_pos]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9])
  have hpoly : 1 + ξ ≤ 2 * (1 + 0.3 * ξ + (0.3 * ξ) ^ 2 / 2) := by
    nlinarith [sq_nonneg (0.3 * ξ - 1)]
  linarith [mul_le_mul_of_nonneg_left (hquad.trans hexp) zero_le_two]

/-- If each of `r` rank-one updates at least doubles `det(1 + rankOneSum c g (Iio i))`, then
`2 ^ r ≤ (1 + rankOneSum c g univ).det`. -/
theorem two_pow_le_det_one_add_rankOneSum {r : ℕ} {c : ℝ} {g : Fin r → ι → ℝ}
    (hdbl : ∀ i : Fin r,
      2 * (1 + rankOneSum c g (Finset.Iio i)).det ≤ (1 + rankOneSum c g (Finset.Iic i)).det) :
    (2 : ℝ) ^ r ≤ (1 + rankOneSum c g Finset.univ).det := by
  suffices ∀ j (hj : j ≤ r),
      (2 : ℝ) ^ j ≤ (1 + rankOneSum c g (Finset.univ.filter fun l : Fin r => l.val < j)).det by
    simpa only [Fin.is_lt, Finset.filter_true] using this r le_rfl
  intro j hj
  induction j with
  | zero =>
    have hempty : (Finset.univ.filter fun l : Fin r => l.val < 0) = ∅ := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_lt_zero,
        Finset.notMem_empty]
    simp only [pow_zero, hempty, rankOneSum, Finset.sum_empty, smul_zero, add_zero,
      Matrix.det_one, le_refl]
  | succ j ih =>
    let idx : Fin r := ⟨j, hj⟩
    have hlt : (Finset.univ.filter fun l : Fin r => l.val < j) = Finset.Iio idx := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def, idx]
    have hle : (Finset.univ.filter fun l : Fin r => l.val < j + 1) = Finset.Iic idx := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def, idx,
        Nat.lt_succ_iff]
    rw [pow_succ', hle]
    calc 2 * (2 : ℝ) ^ j
        ≤ 2 * (1 + rankOneSum c g (Finset.Iio idx)).det :=
          mul_le_mul_of_nonneg_left (hlt ▸ ih (Nat.le_of_succ_le hj)) zero_le_two
      _ ≤ (1 + rankOneSum c g (Finset.Iic idx)).det := hdbl idx

private theorem elliptical_logb_bound {d r : ℕ} {c : ℝ} (hd : 0 < d) (hc_pos : 0 < c)
    (hc_le : c ≤ 1) (hamgm : (2 : ℝ) ^ r ≤ (1 + 9 * (r : ℝ) / ((d : ℝ) * c)) ^ d) :
    (r : ℝ) ≤ 2 * (d : ℝ) * Real.logb 2 (20 / c) := by
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set ξ : ℝ := (r : ℝ) / (d : ℝ)
  have hξ : 0 ≤ ξ := by positivity
  have hξd : ξ * (d : ℝ) = (r : ℝ) := div_mul_cancel₀ _ hd_real.ne'
  have hroot : (2 : ℝ) ^ ξ ≤ 1 + 9 * ξ / c := by
    refine le_of_pow_le_pow_left₀ hd.ne' (by positivity) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, hξd, Real.rpow_natCast]
    simpa only [ξ, mul_div_assoc, div_div, mul_comm (d : ℝ) c] using hamgm
  have hhalf : (2 : ℝ) ^ (ξ / 2) ≤ 20 / c := by
    have h1c : (1 : ℝ) ≤ 10 / c := (le_div_iff₀ hc_pos).mpr (by linarith)
    have h9 : 9 * ξ / c ≤ 10 * ξ / c := div_le_div_of_nonneg_right (by linarith) hc_pos.le
    have hprod : (2 : ℝ) ^ (ξ / 2) * (2 : ℝ) ^ (ξ / 2) ≤ (20 / c) * (2 : ℝ) ^ (ξ / 2) :=
      calc (2 : ℝ) ^ (ξ / 2) * (2 : ℝ) ^ (ξ / 2) = (2 : ℝ) ^ ξ := by
            rw [← Real.rpow_add two_pos, add_halves]
        _ ≤ 1 + 9 * ξ / c := hroot
        _ ≤ (10 / c) * (1 + ξ) := by
            rw [show (10 / c) * (1 + ξ) = 10 / c + 10 * ξ / c by ring]
            linarith
        _ ≤ (10 / c) * (2 * (2 : ℝ) ^ (ξ / 2)) :=
            mul_le_mul_of_nonneg_left (one_add_le_two_mul_two_rpow_half hξ) (by positivity)
        _ = (20 / c) * (2 : ℝ) ^ (ξ / 2) := by ring
    exact le_of_mul_le_mul_right hprod (Real.rpow_pos_of_pos two_pos _)
  have hlog : ξ / 2 ≤ Real.logb 2 (20 / c) :=
    (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr hhalf
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
  have hL : 2 * (d : ℝ) * (ξ / 2) = (r : ℝ) := by
    dsimp only [ξ]
    field_simp [hd_real.ne']
  rwa [hL] at hmul

omit [DecidableEq α] in
/-- Elliptical potential update-count bound (Paper 4, Section 7.2, Lemma 7.6): if `r` rank-one
updates with `‖g_i‖_F ≤ 3`, `‖x_i‖ ≤ s / 8`, `x_iᵀ Q_{i-1} x_i ≤ 48 ‖x_i‖_F²`, and
`|⟨g_i, x_i⟩_F| ≥ η / 2` are applied with `c = η² / (4 |β| s²)` (`0 < η ≤ 1`, `1 ≤ s`), then
`r ≤ 2 |α| |β| log₂(20 / c)`. -/
theorem ellipticalUpdate_count_le [Nonempty α] [Nonempty β] {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hs : 1 ≤ s) {r : ℕ} (g x : Fin r → Matrix α β ℝ)
    (hg : ∀ i, vecMatrix (g i) ⬝ᵥ vecMatrix (g i) ≤ 9)
    (hx : ∀ i, ‖x i‖ ≤ s / 8)
    (hQ : ∀ i,
      let c := η ^ 2 / (4 * (Fintype.card β : ℝ) * s ^ 2)
      vecMatrix (x i) ⬝ᵥ (rankOneSum c⁻¹ (fun l => vecMatrix (g l)) (Finset.Iio i) *ᵥ
        vecMatrix (x i)) ≤ 48 * (vecMatrix (x i) ⬝ᵥ vecMatrix (x i)))
    (hgx : ∀ i, η / 2 ≤ |vecMatrix (g i) ⬝ᵥ vecMatrix (x i)|) :
    let c := η ^ 2 / (4 * (Fintype.card β : ℝ) * s ^ 2)
    (r : ℝ) ≤ 2 * (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * Real.logb 2 (20 / c) := by
  classical
  intro c
  set d : ℕ := Fintype.card α * Fintype.card β
  have hd_pos : 0 < d := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hβ_ge : (1 : ℝ) ≤ Fintype.card β := Nat.one_le_cast.mpr Fintype.card_pos
  have hc_pos : 0 < c := by positivity
  have hc_le : c ≤ 1 := by
    dsimp only [c]
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg η, sq_nonneg s]
  set Qall : Matrix (α × β) (α × β) ℝ := rankOneSum c⁻¹ (fun l => vecMatrix (g l)) Finset.univ
  have hpsd (t : Finset (Fin r)) : (rankOneSum c⁻¹ (fun l => vecMatrix (g l)) t).PosSemidef :=
    (posSemidef_sum t fun l _ => by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star (vecMatrix (g l))).smul
      (inv_pos.mpr hc_pos).le
  have h2pow : (2 : ℝ) ^ r ≤ (1 + Qall).det := by
    refine two_pow_le_det_one_add_rankOneSum fun i => ?_
    have hstep := two_mul_det_one_add_le_of_quad (hpsd (Finset.Iio i)) hη (by linarith)
      (hx i) (hQ i) (hgx i)
    have hIic : Finset.Iic i = insert i (Finset.Iio i) := by
      ext l
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, le_iff_eq_or_lt]
    have heq : 1 + rankOneSum c⁻¹ (fun l => vecMatrix (g l)) (Finset.Iic i) =
        1 + rankOneSum c⁻¹ (fun l => vecMatrix (g l)) (Finset.Iio i) +
          c⁻¹ • vecMulVec (vecMatrix (g i)) (vecMatrix (g i)) := by
      rw [hIic, rankOneSum, Finset.sum_insert Finset.notMem_Iio_self, smul_add, add_comm (c⁻¹ • _),
        ← add_assoc, rankOneSum]
    exact heq ▸ hstep
  have htr : (1 + Qall).trace ≤ (d : ℝ) + c⁻¹ * (9 * (r : ℝ)) := by
    have hsum : (∑ l : Fin r, (vecMulVec (vecMatrix (g l)) (vecMatrix (g l))).trace) ≤ 9 * r := by
      have hterm (l : Fin r) : (vecMulVec (vecMatrix (g l)) (vecMatrix (g l))).trace ≤ 9 := by
        simpa only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, dotProduct] using hg l
      calc ∑ l : Fin r, (vecMulVec (vecMatrix (g l)) (vecMatrix (g l))).trace
          ≤ ∑ _l : Fin r, (9 : ℝ) := Finset.sum_le_sum fun l _ => hterm l
        _ = 9 * (r : ℝ) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_comm]
    simp only [Qall, rankOneSum, Matrix.trace_add, Matrix.trace_one, Fintype.card_prod,
      Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Nat.cast_mul, d]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hc_pos).le) _
  have hamgm : (2 : ℝ) ^ r ≤ (1 + 9 * (r : ℝ) / ((d : ℝ) * c)) ^ d := by
    have hpd_all : (1 + Qall).PosDef := PosDef.one.add_posSemidef (hpsd Finset.univ)
    have hdet := det_le_trace_div_card_pow hpd_all
    rw [Fintype.card_prod] at hdet
    refine h2pow.trans (hdet.trans (pow_le_pow_left₀ (div_nonneg hpd_all.trace_pos.le hd_real.le)
      ?_ d))
    calc (1 + Qall).trace / (d : ℝ) ≤ ((d : ℝ) + c⁻¹ * (9 * (r : ℝ))) / (d : ℝ) :=
          div_le_div_of_nonneg_right htr hd_real.le
      _ = 1 + 9 * (r : ℝ) / ((d : ℝ) * c) := by field_simp [hd_real.ne', hc_pos.ne']
  simpa only [d, Nat.cast_mul, mul_assoc] using elliptical_logb_bound hd_pos hc_pos hc_le hamgm

end EllipticalUpdate

/-! ### Section 7.2, Lemma 7.7: Inverse log-determinant potential `φ_c(N)` -/

section InvPotential

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Dimension of the span of eigenvectors of `N` with eigenvalues lying in `S`. -/
@[expose] noncomputable def eigenspaceFinrank (N : Matrix ι ι ℝ) (S : Set ℝ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ {v : ι → ℝ | ∃ μ ∈ S, N *ᵥ v = μ • v})

/-- For a real symmetric matrix `N`, `eigenspaceFinrank N S` equals the number of eigenvalues of
`N` (counted with multiplicity) lying in `S`. -/
theorem IsHermitian.eigenspaceFinrank_eq_card {N : Matrix ι ι ℝ} (hN : N.IsHermitian)
    (S : Set ℝ) [DecidablePred fun i : ι => hN.eigenvalues i ∈ S] :
    eigenspaceFinrank N S = Fintype.card {i : ι // hN.eigenvalues i ∈ S} := by
  let b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := hN.eigenvectorBasis
  let e : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let W : Submodule ℝ (EuclideanSpace ℝ ι) :=
    Submodule.span ℝ (Set.range fun j : {i : ι // hN.eigenvalues i ∈ S} => b j.val)
  have hmap : Submodule.map e.toLinearMap
      (Submodule.span ℝ {v : ι → ℝ | ∃ μ ∈ S, N *ᵥ v = μ • v}) = W := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨v, ⟨μ, hμS, hv⟩, rfl⟩
      change e v ∈ W
      rw [← b.sum_repr (e v)]
      refine Submodule.sum_mem W fun i _ => ?_
      by_cases hi : hN.eigenvalues i ∈ S
      · exact Submodule.smul_mem W _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · have hne : hN.eigenvalues i ≠ μ := fun heq => hi (heq ▸ hμS)
        have hdot : (b i).ofLp ⬝ᵥ v = 0 := by
          have h1 : hN.eigenvalues i * ((b i).ofLp ⬝ᵥ v) = (N *ᵥ (b i).ofLp) ⬝ᵥ v := by
            rw [show N *ᵥ (b i).ofLp = hN.eigenvalues i • (b i).ofLp from
              hN.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul]
          have h2 : (N *ᵥ (b i).ofLp) ⬝ᵥ v = μ * ((b i).ofLp ⬝ᵥ v) := by
            rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hN.isSymm.eq, hv,
              smul_dotProduct, smul_eq_mul, dotProduct_comm]
          have hmul : (hN.eigenvalues i - μ) * ((b i).ofLp ⬝ᵥ v) = 0 := by linarith
          exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
        have hrepr : b.repr (e v) i = 0 := by
          rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
            star_trivial, dotProduct_comm]
          exact hdot
        rw [hrepr, zero_smul]
        exact W.zero_mem
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      exact Submodule.subset_span ⟨(b i).ofLp, ⟨hN.eigenvalues i, hi,
        hN.mulVec_eigenvectorBasis i⟩, rfl⟩
  have hli : LinearIndependent ℝ (fun j : {i : ι // hN.eigenvalues i ∈ S} => b j.val) :=
    b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  calc eigenspaceFinrank N S
      = Module.finrank ℝ (Submodule.map e.toLinearMap
          (Submodule.span ℝ {v : ι → ℝ | ∃ μ ∈ S, N *ᵥ v = μ • v})) :=
        (e.finrank_map_eq _).symm
    _ = Module.finrank ℝ W := by rw [hmap]
    _ = Fintype.card {i : ι // hN.eigenvalues i ∈ S} := finrank_span_eq_card hli

/-- Inverse log-determinant potential `φ_c(N) = log det(1 + c • N⁻¹)` from Paper 4, Lemma 7.7. -/
@[expose] noncomputable def invPotential (c : ℝ) (N : Matrix ι ι ℝ) : ℝ :=
  Real.log (1 + c • N⁻¹).det

/-- Lower bound `0 ≤ φ_c(N)` for `c ≥ 0` and `N ≥ 1` (Paper 4, Lemma 7.7(a)). -/
theorem invPotential_nonneg {c : ℝ} {N : Matrix ι ι ℝ} (hc : 0 ≤ c) (hN : 1 ≤ N) :
    0 ≤ invPotential c N := by
  have hpd : N.PosDef := posDef_of_one_le hN
  have h1le : (1 : Matrix ι ι ℝ) ≤ 1 + c • N⁻¹ :=
    le_add_of_nonneg_right (hpd.inv.posSemidef.smul hc).nonneg
  simpa only [invPotential, Matrix.det_one, Real.log_one] using
    log_det_le_of_le PosDef.one (posDef_one_add_smul_inv hc hpd) h1le

/-- Upper bound `φ_c(N) ≤ |ι| log(1 + c)` for `c ≥ 0` and `N ≥ 1` (Paper 4, Lemma 7.7(a)). -/
theorem invPotential_le {c : ℝ} {N : Matrix ι ι ℝ} (hc : 0 ≤ c) (hN : 1 ≤ N) :
    invPotential c N ≤ (Fintype.card ι : ℝ) * Real.log (1 + c) := by
  have hpd : N.PosDef := posDef_of_one_le hN
  have hinv_le : N⁻¹ ≤ 1 := by
    have h1inv : (1 : Matrix ι ι ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
    simpa only [h1inv] using inv_le_inv_of_le PosDef.one hN
  have hle : 1 + c • N⁻¹ ≤ (1 + c) • (1 : Matrix ι ι ℝ) := by
    rw [add_smul, one_smul]
    exact add_le_add_right (smul_le_smul_of_nonneg_left hinv_le hc) 1
  have hlog := log_det_le_of_le (posDef_one_add_smul_inv hc hpd)
    (PosDef.one.smul (by linarith : 0 < 1 + c)) hle
  simpa only [invPotential, Matrix.det_smul, Matrix.det_one, mul_one, Real.log_pow] using hlog

/-- Loewner antitonicity of `φ_c` (Paper 4, Lemma 7.7(b)): `1 ≤ N₁ ≤ N₂` implies
`φ_c(N₂) ≤ φ_c(N₁)`. -/
theorem invPotential_anti {c : ℝ} {N₁ N₂ : Matrix ι ι ℝ} (hc : 0 ≤ c) (hN₁ : 1 ≤ N₁)
    (h12 : N₁ ≤ N₂) : invPotential c N₂ ≤ invPotential c N₁ := by
  have h1 : N₁.PosDef := posDef_of_one_le hN₁
  have h2 : N₂.PosDef := posDef_of_one_le (hN₁.trans h12)
  exact log_det_le_of_le (posDef_one_add_smul_inv hc h2) (posDef_one_add_smul_inv hc h1)
    (add_le_add_right (smul_le_smul_of_nonneg_left (inv_le_inv_of_le h1 h12) hc) 1)

/-- Compression monotonicity of `φ_c` (Paper 4, Lemma 7.7(b)): for any isometric compression
`C * Cᵀ = 1`, `φ_c(C * N * Cᵀ) ≤ φ_c(N)`. -/
theorem invPotential_compression_le {c : ℝ} {N : Matrix ι ι ℝ} (hc : 0 ≤ c) (hN : 1 ≤ N)
    {C : Matrix κ ι ℝ} (hC : C * Cᵀ = 1) :
    invPotential c (C * N * Cᵀ) ≤ invPotential c N := by
  have hNpd : N.PosDef := posDef_of_one_le hN
  have hCNge : (1 : Matrix κ κ ℝ) ≤ C * N * Cᵀ := by
    simpa only [Matrix.mul_one, hC] using conj_le_conj_of_le hN C
  have hCNpd : (C * N * Cᵀ).PosDef := posDef_of_one_le hCNge
  have hcomp : Cᵀ * (C * N * Cᵀ)⁻¹ * C ≤ N⁻¹ := conj_inv_compression_le hNpd hC
  have hdet_eq : (1 + c • (C * N * Cᵀ)⁻¹).det =
      (1 + c • (Cᵀ * (C * N * Cᵀ)⁻¹ * C)).det := by
    have hL : c • (C * N * Cᵀ)⁻¹ = (c • (C * N * Cᵀ)⁻¹ * C) * Cᵀ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, Matrix.mul_one]
    have hR : c • (Cᵀ * (C * N * Cᵀ)⁻¹ * C) = Cᵀ * (c • (C * N * Cᵀ)⁻¹ * C) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hL, hR, Matrix.det_one_add_mul_comm]
  have hpsd_comp : (Cᵀ * (C * N * Cᵀ)⁻¹ * C).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hCNpd.inv.posSemidef.conjTranspose_mul_mul_same C
  have hpd_mid : (1 + c • (Cᵀ * (C * N * Cᵀ)⁻¹ * C)).PosDef :=
    PosDef.one.add_posSemidef (hpsd_comp.smul hc)
  have hle : 1 + c • (Cᵀ * (C * N * Cᵀ)⁻¹ * C) ≤ 1 + c • N⁻¹ :=
    add_le_add_right (smul_le_smul_of_nonneg_left hcomp hc) 1
  unfold invPotential
  rw [hdet_eq]
  exact log_det_le_of_le hpd_mid (posDef_one_add_smul_inv hc hNpd) hle

/-- Loewner resolvent lower bound: for positive semidefinite `D ≤ r • 1`,
`(1 + r)⁻¹ • D ≤ 1 - (1 + D)⁻¹`. -/
theorem PosSemidef.inv_one_add_smul_le_one_sub_inv {D : Matrix ι ι ℝ} (hD : D.PosSemidef)
    {r : ℝ} (hsmall : D ≤ r • (1 : Matrix ι ι ℝ)) :
    (1 + r)⁻¹ • D ≤ 1 - (1 + D)⁻¹ := by
  have hinv : (1 + D)⁻¹ = cfc (fun x : ℝ => (1 + x)⁻¹) D := by
    have h1D : 1 + D = cfc (fun x : ℝ => 1 + 1 * x) D := by
      rw [hD.isHermitian.cfc_affine 1 1, one_smul, one_smul]
    have hne : ∀ i : ι, 1 + 1 * hD.isHermitian.eigenvalues i ≠ 0 := fun i => by
      linarith [hD.eigenvalues_nonneg i]
    rw [h1D, hD.isHermitian.inv_cfc hne]
    exact cfc_congr fun x _ => by ring
  have hL : (1 + r)⁻¹ • D = cfc (fun x : ℝ => 0 + (1 + r)⁻¹ * x) D := by
    rw [hD.isHermitian.cfc_affine 0 (1 + r)⁻¹, zero_smul, zero_add]
  have hR : 1 - (1 + D)⁻¹ = cfc (fun x : ℝ => 1 - (1 + x)⁻¹) D := by
    rw [hinv, ← cfc_const_one ℝ D (ha := hD.isHermitian.isSelfAdjoint),
      ← cfc_sub (fun _ => (1 : ℝ)) (fun x => (1 + x)⁻¹) D
        (continuousOn_spectrum_matrix D _) (continuousOn_spectrum_matrix D _)]
  rw [hL, hR, hD.isHermitian.cfc_le_cfc_iff]
  intro i
  have ha0 : 0 ≤ hD.isHermitian.eigenvalues i := hD.eigenvalues_nonneg i
  have ha1 : hD.isHermitian.eigenvalues i ≤ r :=
    hD.isHermitian.le_smul_one_iff_eigenvalues_le.mp hsmall i
  rw [zero_add, le_sub_comm, inv_eq_one_div, inv_eq_one_div, div_mul_eq_mul_div, one_mul,
    div_le_iff₀ (by linarith)]
  have hsub : 1 - hD.isHermitian.eigenvalues i / (1 + r) =
      (1 + r - hD.isHermitian.eigenvalues i) / (1 + r) := by
    field_simp [show (1 + r) ≠ 0 by linarith]
  rw [hsub, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- Spectral projection trace lower bound: for positive definite `N`, `0 < c`, and positive
semidefinite `D ≤ r • 1`,
`(1 / 2) * (tr D - r * eigenspaceFinrank N (Set.Ici c)) ≤ tr((1 + c⁻¹ • N)⁻¹ D)`. -/
theorem PosDef.half_trace_sub_le_trace_inv_one_add_mul {c r : ℝ} {N D : Matrix ι ι ℝ}
    (hc : 0 < c) (hN : N.PosDef) (hD : D.PosSemidef) (hsmall : D ≤ r • (1 : Matrix ι ι ℝ)) :
    (1 / 2 : ℝ) * (D.trace - r * (eigenspaceFinrank N (Set.Ici c) : ℝ)) ≤
      ((1 + c⁻¹ • N)⁻¹ * D).trace := by
  classical
  let ind : ℝ → ℝ := fun x => if c ≤ x then 1 else 0
  set P : Matrix ι ι ℝ := cfc ind N
  have hPpsd : P.PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef, ← cfc_const_zero ℝ N]
    exact hN.isHermitian.cfc_le_cfc_iff.mpr fun i => by
      dsimp only [ind]
      split_ifs <;> norm_num
  have hPtr : P.trace = (eigenspaceFinrank N (Set.Ici c) : ℝ) := by
    have htr := hN.isHermitian.re_trace_cfc ind
    simp only [RCLike.re_to_real] at htr
    rw [hN.isHermitian.eigenspaceFinrank_eq_card (Set.Ici c), htr]
    simp only [ind, Set.mem_Ici, Finset.sum_boole, Fintype.card_subtype]
  have hinvN : (1 + c⁻¹ • N)⁻¹ = cfc (fun x : ℝ => (1 + c⁻¹ * x)⁻¹) N := by
    have haff : 1 + c⁻¹ • N = cfc (fun x : ℝ => 1 + c⁻¹ * x) N := by
      rw [hN.isHermitian.cfc_affine 1 c⁻¹, one_smul]
    have hne : ∀ i : ι, 1 + c⁻¹ * hN.isHermitian.eigenvalues i ≠ 0 := fun i => by
      have hpos := hN.eigenvalues_pos i
      positivity
    rw [haff, hN.isHermitian.inv_cfc hne]
  have hhalf : (1 / 2 : ℝ) • (1 - P) ≤ (1 + c⁻¹ • N)⁻¹ := by
    have hL : (1 / 2 : ℝ) • (1 - P) = cfc (fun x : ℝ => (1 / 2) * (1 - ind x)) N := by
      rw [← cfc_const_one ℝ N (ha := hN.isHermitian.isSelfAdjoint),
        ← cfc_sub (fun _ => (1 : ℝ)) ind N (continuousOn_spectrum_matrix N _)
          (continuousOn_spectrum_matrix N _),
        ← cfc_const_mul (1 / 2 : ℝ) _ N (continuousOn_spectrum_matrix N _)]
    rw [hL, hinvN, hN.isHermitian.cfc_le_cfc_iff]
    intro i
    have hpos := hN.eigenvalues_pos i
    dsimp only [ind]
    split_ifs with hci
    · rw [sub_self, mul_zero]
      positivity
    · rw [sub_zero, mul_one, one_div, inv_le_inv₀ two_pos (by positivity)]
      have hdiv : c⁻¹ * hN.isHermitian.eigenvalues i ≤ 1 :=
        (inv_mul_le_iff₀ hc).mpr (by linarith)
      linarith
  have hPD : (P * D).trace ≤ r * (eigenspaceFinrank N (Set.Ici c) : ℝ) := by
    simpa only [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, hPtr] using
      trace_mul_mono_right hPpsd hsmall
  have hmon := trace_mul_mono_left hhalf hD
  rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub,
    smul_eq_mul] at hmon
  linarith

/-- Potential drop under a small PSD perturbation (Paper 4, Lemma 7.7(c)): for `0 < c`, `N ≥ 1`,
`D.PosSemidef`, and `‖D‖ ≤ 1 / 64`,
`φ_c(N^{1/2} (1 + D) N^{1/2}) ≤ φ_c(N) - 0.49 * (tr D - (1 / 64) * l)`,
where `l = eigenspaceFinrank N (Set.Ici c)` is the number of eigenvalues of `N` that are `≥ c`. -/
theorem invPotential_sqrt_mul_one_add_le {c : ℝ} {N D : Matrix ι ι ℝ} (hc : 0 < c) (hN : 1 ≤ N)
    (hD : D.PosSemidef) (hDnorm : ‖D‖ ≤ 1 / 64) :
    invPotential c (CFC.sqrt N * (1 + D) * CFC.sqrt N) ≤
      invPotential c N - 0.49 * (D.trace - 1 / 64 * (eigenspaceFinrank N (Set.Ici c) : ℝ)) := by
  have hNpd : N.PosDef := posDef_of_one_le hN
  have hsmall : D ≤ (1 / 64 : ℝ) • 1 := posSemidef_le_smul_one_of_l2_opNorm_le hD hDnorm
  obtain ⟨R, hReq, -, hRsq, hRT, -, hRinv, hRmul⟩ := sqrt_facts hNpd
  rw [← hReq]
  have hNle : N ≤ R * (1 + D) * R := by
    simpa only [Matrix.mul_one, hRT, hRsq] using
      conj_le_conj_of_le (le_add_of_nonneg_right hD.nonneg : (1 : Matrix ι ι ℝ) ≤ 1 + D) R
  set E : Matrix ι ι ℝ := 1 + c • N⁻¹
  set E' : Matrix ι ι ℝ := 1 + c • (R * (1 + D) * R)⁻¹
  have hEpd : E.PosDef := posDef_one_add_smul_inv hc.le hNpd
  have hE'pd : E'.PosDef := posDef_one_add_smul_inv hc.le (posDef_of_one_le (hN.trans hNle))
  set Δ : Matrix ι ι ℝ := R⁻¹ * (1 - (1 + D)⁻¹) * R⁻¹
  have hE'_eq : E' = E - c • Δ := by
    simp only [E, E', Δ, ← hRsq, Matrix.mul_inv_rev, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.one_mul, smul_sub, Matrix.mul_assoc]
    abel
  have hlog : Real.log E'.det - Real.log E.det ≤ -(E⁻¹ * (c • Δ)).trace := by
    have h := hEpd.log_det_sub_log_det_le_trace hE'pd
    rw [hE'_eq, Matrix.mul_sub, Matrix.nonsing_inv_mul E hEpd.det_pos.ne'.isUnit,
      Matrix.trace_sub, Matrix.trace_one, ← hE'_eq] at h
    linarith
  have hPi : c • (R⁻¹ * E⁻¹ * R⁻¹) = (1 + c⁻¹ • N)⁻¹ := by
    have hconj : R * E * R = c • (1 + c⁻¹ • N) := by
      simp only [E, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
        Matrix.smul_mul, ← hRsq, Matrix.mul_inv_rev]
      rw [hRsq, ← Matrix.mul_assoc R R⁻¹, hRmul, Matrix.one_mul, hRinv, smul_add, smul_smul,
        mul_inv_cancel₀ hc.ne', one_smul, add_comm]
    refine (Matrix.inv_eq_right_inv ?_).symm
    have h1 : (c • (1 + c⁻¹ • N)) * (R⁻¹ * E⁻¹ * R⁻¹) = 1 := by
      rw [← hconj]
      calc R * E * R * (R⁻¹ * E⁻¹ * R⁻¹)
          = R * E * (R * R⁻¹) * E⁻¹ * R⁻¹ := by simp only [Matrix.mul_assoc]
        _ = R * (E * E⁻¹) * R⁻¹ := by simp only [hRmul, Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv E hEpd.det_pos.ne'.isUnit, Matrix.mul_one, hRmul]
    simpa only [Matrix.smul_mul, Matrix.mul_smul] using h1
  have htr_eq : (E⁻¹ * (c • Δ)).trace = ((1 + c⁻¹ • N)⁻¹ * (1 - (1 + D)⁻¹)).trace := by
    rw [← hPi, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
    congr 1
    calc (E⁻¹ * (R⁻¹ * (1 - (1 + D)⁻¹) * R⁻¹)).trace
        = ((E⁻¹ * R⁻¹) * ((1 - (1 + D)⁻¹) * R⁻¹)).trace := by simp only [Matrix.mul_assoc]
      _ = ((1 - (1 + D)⁻¹) * (R⁻¹ * E⁻¹ * R⁻¹)).trace := by
            rw [Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = (R⁻¹ * E⁻¹ * R⁻¹ * (1 - (1 + D)⁻¹)).trace := Matrix.trace_mul_comm ..
  have htr_lb : (32 / 65 : ℝ) * (D.trace - 1 / 64 * (eigenspaceFinrank N (Set.Ici c) : ℝ)) ≤
      (E⁻¹ * (c • Δ)).trace := by
    rw [htr_eq]
    have hPi_psd : (1 + c⁻¹ • N)⁻¹.PosSemidef :=
      (PosDef.one.add_posSemidef (hNpd.posSemidef.smul (inv_pos.mpr hc).le)).inv.posSemidef
    have h1 := trace_mul_mono_right hPi_psd (by
      simpa only [show (1 + (1 / 64 : ℝ))⁻¹ = 64 / 65 by norm_num] using
        hD.inv_one_add_smul_le_one_sub_inv hsmall)
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h1
    linarith [hNpd.half_trace_sub_le_trace_inv_one_add_mul hc hD hsmall]
  rcases le_total (1 / 64 * (eigenspaceFinrank N (Set.Ici c) : ℝ)) D.trace with hmany | hfew
  · change Real.log E'.det ≤ Real.log E.det - _
    linarith [hlog, htr_lb, show (0.49 : ℝ) ≤ 32 / 65 by norm_num]
  · linarith [invPotential_anti hc.le hN hNle]

end InvPotential

/-! ### Section 7.2 (Def 7.8, Lemma 7.9) and Section 7.4 (Theorem 7.15): Small singular values -/

section SmallSingularValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Number of singular values of `P` strictly less than `θ`, defined as the dimension of the span
of eigenvectors of `Pᵀ * P` with eigenvalue `< θ ^ 2` (Paper 4, Definition 7.8 sets
`θ = 2 ^ (12 * h)`). -/
@[expose] noncomputable def smallSingularValueCount (θ : ℝ) (P : Matrix ι ι ℝ) : ℕ :=
  eigenspaceFinrank (Pᵀ * P) (Set.Iio (θ ^ 2))

omit [DecidableEq ι] in
/-- For `0 < θ`, `smallSingularValueCount θ P` equals the dimension of the span of eigenvectors
of `Pᵀ * P` whose singular value `√μ` is strictly less than `θ`. -/
theorem smallSingularValueCount_eq_finrank_sqrt {θ : ℝ} (hθ : 0 < θ) (P : Matrix ι ι ℝ) :
    smallSingularValueCount θ P =
      Module.finrank ℝ
        (Submodule.span ℝ {v : ι → ℝ | ∃ μ, Real.sqrt μ < θ ∧ (Pᵀ * P) *ᵥ v = μ • v}) := by
  have hset : {v : ι → ℝ | ∃ μ ∈ Set.Iio (θ ^ 2), (Pᵀ * P) *ᵥ v = μ • v} =
      {v : ι → ℝ | ∃ μ, Real.sqrt μ < θ ∧ (Pᵀ * P) *ᵥ v = μ • v} := by
    ext v
    constructor
    · rintro ⟨μ, hμ, hv⟩
      exact ⟨μ, (Real.sqrt_lt' hθ).mpr hμ, hv⟩
    · rintro ⟨μ, hμ, hv⟩
      exact ⟨μ, (Real.sqrt_lt' hθ).mp hμ, hv⟩
  unfold smallSingularValueCount eigenspaceFinrank
  rw [hset]

/-- Expansion condition `‖P w‖ ≥ γ ‖w‖` for all `w` orthogonal to a subspace `A`. -/
@[expose] def ExpandsOnOrth (P : Matrix ι ι ℝ) (A : Submodule ℝ (EuclideanSpace ℝ ι))
    (γ : ℝ) : Prop :=
  ∀ w ∈ Aᗮ, γ * ‖w‖ ≤ ‖toEuclideanLin P w‖

omit [DecidableEq ι] in
private theorem isHermitian_transpose_mul_self (P : Matrix ι ι ℝ) : (Pᵀ * P).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_conjTranspose_mul_self P).isHermitian

private theorem inner_transpose_mul_self (P : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    ⟪w, toEuclideanLin (Pᵀ * P) w⟫_ℝ = ‖toEuclideanLin P w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
  change ((Pᵀ * P) *ᵥ w.ofLp) ⬝ᵥ w.ofLp = (P *ᵥ w.ofLp) ⬝ᵥ (P *ᵥ w.ofLp)
  rw [dotProduct_comm, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    dotProduct_comm]

private theorem norm_le_toEuclideanLin_of_one_le {A : Matrix ι ι ℝ} (hA : (1 : Matrix ι ι ℝ) ≤ A)
    (w : EuclideanSpace ℝ ι) : ‖w‖ ≤ ‖toEuclideanLin A w‖ := by
  have hquad : ‖w‖ ^ 2 ≤ ⟪w, toEuclideanLin A w⟫_ℝ := by
    have hpsd := Matrix.le_iff.mp hA
    have hnonneg : 0 ≤ w.ofLp ⬝ᵥ ((A - 1) *ᵥ w.ofLp) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg w.ofLp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hnonneg
    have h1 : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have h2 : w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) = ⟪w, toEuclideanLin A w⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    linarith
  have hcs : ⟪w, toEuclideanLin A w⟫_ℝ ≤ ‖w‖ * ‖toEuclideanLin A w‖ :=
    real_inner_le_norm w (toEuclideanLin A w)
  by_cases hw : w = 0
  · subst hw
    simp only [norm_zero, map_zero, le_refl]
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    nlinarith

private theorem smallSingularValueCount_eq_card_eigenvalues₀ (θ : ℝ) (P : Matrix ι ι ℝ) :
    smallSingularValueCount θ P =
      Fintype.card {k : Fin (Fintype.card ι) //
        (isHermitian_transpose_mul_self P).eigenvalues₀ k < θ ^ 2} := by
  let hH := isHermitian_transpose_mul_self P
  rw [smallSingularValueCount, hH.eigenspaceFinrank_eq_card (Set.Iio (θ ^ 2))]
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  refine Fintype.card_congr ?_
  exact Equiv.subtypeEquiv e fun i => Iff.rfl

private theorem smallSingularValueCount_add_finrank_le {θ : ℝ} (hθ : 0 ≤ θ) (P : Matrix ι ι ℝ)
    {E : Submodule ℝ (EuclideanSpace ℝ ι)} (hE : ∀ w ∈ E, θ * ‖w‖ ≤ ‖toEuclideanLin P w‖) :
    smallSingularValueCount θ P + Module.finrank ℝ E ≤ Fintype.card ι := by
  let hH := isHermitian_transpose_mul_self P
  set s : ℕ := smallSingularValueCount θ P
  have hs_eq : s = Fintype.card {k : Fin (Fintype.card ι) // hH.eigenvalues₀ k < θ ^ 2} :=
    smallSingularValueCount_eq_card_eigenvalues₀ θ P
  by_cases hs0 : s = 0
  · rw [hs0, zero_add]
    exact (Submodule.finrank_le E).trans finrank_euclideanSpace.le
  · by_contra hgt
    push Not at hgt
    have hs_le : s ≤ Fintype.card ι := by
      rw [hs_eq]
      exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
    let k : Fin (Fintype.card ι) := ⟨Fintype.card ι - s, by omega⟩
    have hk_val : k.val = Fintype.card ι - s := rfl
    have hk_lt : hH.eigenvalues₀ k < θ ^ 2 := by
      by_contra hge
      push Not at hge
      have hsub : (Finset.univ.filter fun j : Fin (Fintype.card ι) => hH.eigenvalues₀ j < θ ^ 2) ⊆
          Finset.univ.filter fun j : Fin (Fintype.card ι) => k < j := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hjk
        push Not at hjk
        have hanti := hH.eigenvalues₀_antitone hjk
        linarith
      have hcard := Finset.card_le_card hsub
      have hgt_card : (Finset.univ.filter fun j : Fin (Fintype.card ι) => k < j).card = s - 1 := by
        have hset : (Finset.univ.filter fun j : Fin (Fintype.card ι) => k < j) = Finset.Ioi k := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
        rw [hset, Fin.card_Ioi, hk_val]
        omega
      rw [← Fintype.card_subtype, ← hs_eq, hgt_card] at hcard
      omega
    obtain ⟨v, hvE, hvne, hray⟩ := hH.exists_ne_zero_re_inner_le_eigenvalues₀ k (W := E) (by omega)
    simp only [RCLike.re_to_real, inner_transpose_mul_self] at hray
    have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvne)
    have hlb : θ ^ 2 * ‖v‖ ^ 2 ≤ ‖toEuclideanLin P v‖ ^ 2 := by
      have h1 := hE v hvE
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      simpa only [mul_pow] using h2
    nlinarith

private theorem toEuclideanLin_mul_apply (A B : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    toEuclideanLin (A * B) w = toEuclideanLin A (toEuclideanLin B w) := by
  apply WithLp.ofLp_injective 2
  exact (Matrix.mulVec_mulVec w.ofLp A B).symm

private theorem toEuclideanLin_one_apply (w : EuclideanSpace ℝ ι) :
    toEuclideanLin (1 : Matrix ι ι ℝ) w = w := by
  apply WithLp.ofLp_injective 2
  exact Matrix.one_mulVec w.ofLp

private theorem norm_le_prod_of_one_le (l : List (Matrix ι ι ℝ)) (hl : ∀ A ∈ l, 1 ≤ A)
    (w : EuclideanSpace ℝ ι) : ‖w‖ ≤ ‖toEuclideanLin l.prod w‖ := by
  induction l with
  | nil => rw [List.prod_nil, toEuclideanLin_one_apply]
  | cons A t ih =>
    rw [List.prod_cons, toEuclideanLin_mul_apply]
    exact (ih fun B hB => hl B (.tail A hB)).trans
      (norm_le_toEuclideanLin_of_one_le (hl A (.head t)) _)

private theorem exists_expanded_subspace {γ : ℝ} (hγ : 0 ≤ γ)
    (l : List (Matrix ι ι ℝ × Submodule ℝ (EuclideanSpace ℝ ι)))
    (hl : ∀ x ∈ l, 1 ≤ x.1 ∧ ExpandsOnOrth x.1 x.2 γ)
    {a : ℝ} {m : ℕ} (hm : m ≤ l.length)
    (hdim : ∀ x ∈ l.take m, (Module.finrank ℝ x.2 : ℝ) ≤ a) :
    ∃ E : Submodule ℝ (EuclideanSpace ℝ ι),
      (Fintype.card ι : ℝ) ≤ (Module.finrank ℝ E : ℝ) + (m : ℝ) * a ∧
        ∀ w ∈ E, γ ^ m * ‖w‖ ≤ ‖toEuclideanLin (l.map Prod.fst).prod w‖ := by
  induction m generalizing l with
  | zero =>
    refine ⟨⊤, by simp only [finrank_top, finrank_euclideanSpace, Nat.cast_zero, zero_mul,
      add_zero, le_refl], fun w _ => ?_⟩
    simpa only [pow_zero, one_mul] using
      norm_le_prod_of_one_le (l.map Prod.fst) (by
        intro A hA
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
        exact (hl x hx).1) w
  | succ m ih =>
    cases l with
    | nil =>
      simp only [List.length_nil] at hm
      omega
    | cons x t =>
      obtain ⟨E, hE, hlow⟩ := ih t (fun y hy => hl y (.tail x hy))
        (Nat.le_of_succ_le_succ hm) (fun y hy => hdim y (List.mem_cons_of_mem x hy))
      let Q : Matrix ι ι ℝ := (t.map Prod.fst).prod
      let f : EuclideanSpace ℝ ι →ₗ[ℝ] x.2 :=
        x.2.orthogonalProjectionOnto.toLinearMap.comp (toEuclideanLin Q)
      have hker : ∀ w ∈ LinearMap.ker f, toEuclideanLin Q w ∈ x.2ᗮ := fun w hw =>
        x.2.orthogonalProjectionOnto_eq_zero_iff.mp (LinearMap.mem_ker.mp hw)
      have hcodim : Module.finrank ℝ E ≤
          Module.finrank ℝ ↥(E ⊓ LinearMap.ker f) + Module.finrank ℝ x.2 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (f.domRestrict E)
        have hker_eq : Submodule.map E.subtype (LinearMap.ker (f.domRestrict E)) =
            E ⊓ LinearMap.ker f := by
          ext v
          simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
            Submodule.coe_subtype, Submodule.mem_inf]
          exact ⟨fun ⟨⟨_, hu⟩, hpu, h⟩ => h ▸ ⟨hu, hpu⟩, fun ⟨hvE, hpv⟩ => ⟨⟨v, hvE⟩, hpv, rfl⟩⟩
        have hker_dim : Module.finrank ℝ (LinearMap.ker (f.domRestrict E)) =
            Module.finrank ℝ ↥(E ⊓ LinearMap.ker f) := by
          rw [← hker_eq, Submodule.finrank_map_subtype_eq]
        have hrange : Module.finrank ℝ (LinearMap.range (f.domRestrict E)) ≤
            Module.finrank ℝ x.2 := Submodule.finrank_le _
        omega
      refine ⟨E ⊓ LinearMap.ker f, ?_, fun w hw => ?_⟩
      · have hxdim : (Module.finrank ℝ x.2 : ℝ) ≤ a := hdim x (List.mem_cons_self ..)
        have hcodim' : (Module.finrank ℝ E : ℝ) ≤
            (Module.finrank ℝ ↥(E ⊓ LinearMap.ker f) : ℝ) + (Module.finrank ℝ x.2 : ℝ) := by
          exact_mod_cast hcodim
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      · rw [List.map_cons, List.prod_cons, toEuclideanLin_mul_apply, pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hlow w hw.1) hγ).trans
          ((hl x (.head t)).2 (toEuclideanLin Q w) (hker w hw.2))

/-- First assertion of Paper 4, Lemma 7.9: for a product `P = P_r ⋯ P_1` with `1 ≤ P_i`,
`1 ≤ Pᵀ * P`. -/
theorem one_le_transpose_mul_prod (l : List (Matrix ι ι ℝ)) (hl : ∀ A ∈ l, 1 ≤ A) :
    (1 : Matrix ι ι ℝ) ≤ l.prodᵀ * l.prod := by
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_transpose_mul_self l.prod).sub isHermitian_one) fun v => ?_
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg, star_trivial]
  set w : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hnorm := norm_le_prod_of_one_le l hl w
  have hsq := pow_le_pow_left₀ (norm_nonneg w) hnorm 2
  rw [← inner_transpose_mul_self l.prod w, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial] at hsq
  change v ⬝ᵥ v ≤ ((l.prodᵀ * l.prod) *ᵥ v) ⬝ᵥ v at hsq
  rwa [dotProduct_comm ((l.prodᵀ * l.prod) *ᵥ v) v] at hsq

/-- Second assertion of Paper 4, Lemma 7.9: left multiplication by a symmetric operator `A ≥ 1`
cannot increase the number of small singular values. -/
theorem smallSingularValueCount_prod_le_tail (θ : ℝ) (l : List (Matrix ι ι ℝ))
    (hl : ∀ A ∈ l, 1 ≤ A) :
    smallSingularValueCount θ l.prod ≤ smallSingularValueCount θ l.tail.prod := by
  cases l with
  | nil => exact le_rfl
  | cons A t =>
    rw [List.tail_cons, smallSingularValueCount_eq_card_eigenvalues₀,
      smallSingularValueCount_eq_card_eigenvalues₀]
    have hle : t.prodᵀ * t.prod ≤ (A * t.prod)ᵀ * (A * t.prod) := by
      rw [Matrix.le_iff]
      refine PosSemidef.of_dotProduct_mulVec_nonneg
        ((isHermitian_transpose_mul_self (A * t.prod)).sub (isHermitian_transpose_mul_self t.prod))
        fun v => ?_
      rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, star_trivial]
      set w : EuclideanSpace ℝ ι := WithLp.toLp 2 v
      have h1 := norm_le_toEuclideanLin_of_one_le (hl A (.head t)) (toEuclideanLin t.prod w)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [← toEuclideanLin_mul_apply, ← inner_transpose_mul_self (A * t.prod) w,
        ← inner_transpose_mul_self t.prod w, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
      change ((t.prodᵀ * t.prod) *ᵥ v) ⬝ᵥ v ≤ (((A * t.prod)ᵀ * (A * t.prod)) *ᵥ v) ⬝ᵥ v at hsq
      rwa [dotProduct_comm _ v, dotProduct_comm _ v] at hsq
    have hweyl := fun k => (isHermitian_transpose_mul_self t.prod).weyl_mono_of_posSemidef
      (isHermitian_transpose_mul_self (A * t.prod)) (Matrix.le_iff.mp hle) k
    rw [Fintype.card_subtype, Fintype.card_subtype]
    refine Finset.card_le_card fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact lt_of_le_of_lt (hweyl k) hk

/-- Generalized third assertion of Paper 4, Lemma 7.9: if the `m` most recent factors in `l`
expand by `γ ≥ 0` off subspaces of dimension `≤ a` and `0 ≤ θ ≤ γ ^ m`, then the product has at
most `m * a` singular values strictly below `θ`. -/
theorem smallSingularValueCount_prod_le_of_pow {γ θ a : ℝ} (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) {m : ℕ}
    (hpow : θ ≤ γ ^ m) (l : List (Matrix ι ι ℝ × Submodule ℝ (EuclideanSpace ℝ ι)))
    (hl : ∀ x ∈ l, 1 ≤ x.1 ∧ ExpandsOnOrth x.1 x.2 γ) (hm : m ≤ l.length)
    (hdim : ∀ x ∈ l.take m, (Module.finrank ℝ x.2 : ℝ) ≤ a) :
    (smallSingularValueCount θ (l.map Prod.fst).prod : ℝ) ≤ (m : ℝ) * a := by
  obtain ⟨E, hE, hlow⟩ := exists_expanded_subspace hγ l hl hm hdim
  have hcf := smallSingularValueCount_add_finrank_le hθ (l.map Prod.fst).prod fun w hw =>
    (mul_le_mul_of_nonneg_right hpow (norm_nonneg w)).trans (hlow w hw)
  have hcf' : (smallSingularValueCount θ (l.map Prod.fst).prod : ℝ) + (Module.finrank ℝ E : ℝ) ≤
      (Fintype.card ι : ℝ) := by
    exact_mod_cast hcf
  linarith

/-- Third assertion of Paper 4, Lemma 7.9: for a list `[(P_r, A_r), …, (P_1, A_1)]` of
`3 / 2`-expanding symmetric operators `P_i ≥ 1` with `r ≥ 21 * h` and `dim A_i ≤ a` on the last
`21 * h` factors, `nsmall(2^(12*h), P_r ⋯ P_1) ≤ 21 * h * a`. -/
theorem smallSingularValueCount_prod_le (h : ℕ) {a : ℝ}
    (l : List (Matrix ι ι ℝ × Submodule ℝ (EuclideanSpace ℝ ι)))
    (hl : ∀ x ∈ l, 1 ≤ x.1 ∧ ExpandsOnOrth x.1 x.2 (3 / 2))
    (hlen : 21 * h ≤ l.length)
    (hdim : ∀ x ∈ l.take (21 * h), (Module.finrank ℝ x.2 : ℝ) ≤ a) :
    (smallSingularValueCount ((2 : ℝ) ^ (12 * h)) (l.map Prod.fst).prod : ℝ) ≤
      21 * (h : ℝ) * a := by
  have hpow : (2 : ℝ) ^ (12 * h) ≤ (3 / 2 : ℝ) ^ (21 * h) := by
    rw [pow_mul, pow_mul]
    gcongr
    norm_num
  have hres := smallSingularValueCount_prod_le_of_pow (by norm_num) (by positivity) hpow l hl
    hlen hdim
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hres

/-- Restart-chain product `P_k = F_{k-1} ⋯ F_0` of expanding operators. -/
@[expose] def restartProd (F : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | k + 1 => F k * restartProd F k

private theorem restartProd_eq_list_prod (F : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    restartProd F k = ((List.range k).reverse.map F).prod := by
  induction k with
  | zero => simp only [restartProd, List.range_zero, List.reverse_nil, List.map_nil, List.prod_nil]
  | succ k ih =>
    rw [restartProd, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.prod_cons, ih]

private theorem smallSingularValueCount_restartProd_anti (θ : ℝ) (F : ℕ → Matrix ι ι ℝ)
    (hF : ∀ i, 1 ≤ F i) : Antitone fun k => smallSingularValueCount θ (restartProd F k) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have hlist := smallSingularValueCount_prod_le_tail θ (F k :: ((List.range k).reverse.map F))
    (by
      intro A hA
      rcases List.mem_cons.mp hA with rfl | hmem
      · exact hF k
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
        exact hF i)
  simpa only [List.prod_cons, List.tail_cons, ← restartProd_eq_list_prod, restartProd] using hlist

/-- Block halving from Paper 4, Theorem 7.15(b): if each restart operator `F_i ≥ 1` expands by
`3 / 2` off a subspace `A_i` of dimension `≤ nsmall(P_i) / (45 * h)` (with `h ≥ 1`), then every
block of `21 * h` consecutive restarts at least halves `smallSingularValueCount`. -/
theorem smallSingularValueCount_halves_after_block {h : ℕ} (hh : 1 ≤ h)
    (F : ℕ → Matrix ι ι ℝ) (A : ℕ → Submodule ℝ (EuclideanSpace ℝ ι))
    (hF : ∀ i, 1 ≤ F i ∧ ExpandsOnOrth (F i) (A i) (3 / 2))
    (hdim : ∀ i, (Module.finrank ℝ (A i) : ℝ) ≤
      (smallSingularValueCount ((2 : ℝ) ^ (12 * h)) (restartProd F i) : ℝ) / (45 * (h : ℝ)))
    (k : ℕ) :
    2 * smallSingularValueCount ((2 : ℝ) ^ (12 * h)) (restartProd F (k + 21 * h)) ≤
      smallSingularValueCount ((2 : ℝ) ^ (12 * h)) (restartProd F k) := by
  let θ : ℝ := (2 : ℝ) ^ (12 * h)
  let l : List (Matrix ι ι ℝ × Submodule ℝ (EuclideanSpace ℝ ι)) :=
    (List.range (k + 21 * h)).reverse.map fun i => (F i, A i)
  have hl_prod : (l.map Prod.fst).prod = restartProd F (k + 21 * h) := by
    rw [restartProd_eq_list_prod, List.map_map]
    rfl
  have hl_valid : ∀ x ∈ l, 1 ≤ x.1 ∧ ExpandsOnOrth x.1 x.2 (3 / 2) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hF i
  have hl_len : 21 * h ≤ l.length := by
    simp only [l, List.length_map, List.length_reverse, List.length_range]
    omega
  have hanti := smallSingularValueCount_restartProd_anti θ F (fun i => (hF i).1)
  have htake : ∀ x ∈ l.take (21 * h), (Module.finrank ℝ x.2 : ℝ) ≤
      (smallSingularValueCount θ (restartProd F k) : ℝ) / (45 * (h : ℝ)) := by
    intro x hx
    have htake_eq : l.take (21 * h) =
        ((List.range (k + 21 * h)).reverse.take (21 * h)).map fun i => (F i, A i) := by
      simp only [l, List.map_take]
    rw [htake_eq] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi_ge : k ≤ i := by
      rw [List.mem_iff_getElem] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      simp only [List.length_take, List.length_reverse, List.length_range] at hj
      have hj' : j < 21 * h := lt_of_lt_of_le hj (Nat.min_le_left ..)
      have hj_tot : j < k + 21 * h := by omega
      simp only [List.getElem_take, List.getElem_reverse, List.length_range, List.getElem_range]
      omega
    exact (hdim i).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hanti hi_ge))
      (by positivity))
  have hbound := smallSingularValueCount_prod_le h l hl_valid hl_len htake
  rw [hl_prod] at hbound
  have hreal : 2 * (smallSingularValueCount θ (restartProd F (k + 21 * h)) : ℝ) ≤
      (smallSingularValueCount θ (restartProd F k) : ℝ) := by
    have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh
    have hcoeff : 21 * (h : ℝ) *
        ((smallSingularValueCount θ (restartProd F k) : ℝ) / (45 * (h : ℝ))) =
        (21 / 45 : ℝ) * (smallSingularValueCount θ (restartProd F k) : ℝ) := by
      field_simp [hh_pos.ne']
    rw [hcoeff] at hbound
    have hnonneg : (0 : ℝ) ≤ smallSingularValueCount θ (restartProd F k) := Nat.cast_nonneg _
    linarith
  have hnat : 2 * smallSingularValueCount θ (restartProd F (k + 21 * h)) ≤
      smallSingularValueCount θ (restartProd F k) := by exact_mod_cast hreal
  exact hnat

/-- Restart termination bound from Paper 4, Theorem 7.15(b): if `h ≥ 7`, `|ι| < 2 ^ (h + 1)`, and
every restart step satisfies `dim A_i ≤ nsmall(P_i) / (45 * h)`, then `nsmall(P_r) = 0` after
`r = 21 * h * (h + 1)` restarts, and hence also at `r = 24 * h ^ 2`. -/
theorem smallSingularValueCount_eq_zero_of_restarts {h : ℕ} (hh : 7 ≤ h)
    (hcard : Fintype.card ι < 2 ^ (h + 1))
    (F : ℕ → Matrix ι ι ℝ) (A : ℕ → Submodule ℝ (EuclideanSpace ℝ ι))
    (hF : ∀ i, 1 ≤ F i ∧ ExpandsOnOrth (F i) (A i) (3 / 2))
    (hdim : ∀ i, (Module.finrank ℝ (A i) : ℝ) ≤
      (smallSingularValueCount ((2 : ℝ) ^ (12 * h)) (restartProd F i) : ℝ) / (45 * (h : ℝ))) :
    smallSingularValueCount ((2 : ℝ) ^ (12 * h)) (restartProd F (21 * h * (h + 1))) = 0 ∧
      smallSingularValueCount ((2 : ℝ) ^ (12 * h)) (restartProd F (24 * h ^ 2)) = 0 := by
  let θ : ℝ := (2 : ℝ) ^ (12 * h)
  have hpow_le : ∀ m : ℕ,
      2 ^ m * smallSingularValueCount θ (restartProd F (m * (21 * h))) ≤ Fintype.card ι := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, one_mul, zero_mul, smallSingularValueCount_eq_card_eigenvalues₀]
      exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
    | succ m ih =>
      have hstep := smallSingularValueCount_halves_after_block (by omega) F A hF hdim
        (m * (21 * h))
      rw [Nat.succ_mul]
      calc 2 ^ (m + 1) * smallSingularValueCount θ (restartProd F (m * (21 * h) + 21 * h))
          = 2 ^ m * (2 * smallSingularValueCount θ (restartProd F (m * (21 * h) + 21 * h))) := by
            ring
        _ ≤ 2 ^ m * smallSingularValueCount θ (restartProd F (m * (21 * h))) :=
            Nat.mul_le_mul_left _ hstep
        _ ≤ Fintype.card ι := ih
  have hzero : smallSingularValueCount θ (restartProd F (21 * h * (h + 1))) = 0 := by
    have h1 := hpow_le (h + 1)
    rw [mul_comm (h + 1) (21 * h)] at h1
    by_contra hne
    have hge1 : 1 ≤ smallSingularValueCount θ (restartProd F (21 * h * (h + 1))) :=
      Nat.pos_of_ne_zero hne
    have h2 : 2 ^ (h + 1) ≤ Fintype.card ι :=
      le_trans (by simpa only [mul_one] using Nat.mul_le_mul_left (2 ^ (h + 1)) hge1) h1
    omega
  have hle_steps : 21 * h * (h + 1) ≤ 24 * h ^ 2 := by nlinarith
  have hzero2 : smallSingularValueCount θ (restartProd F (24 * h ^ 2)) = 0 := by
    have hanti := smallSingularValueCount_restartProd_anti θ F (fun i => (hF i).1) hle_steps
    dsimp only at hanti
    omega
  exact ⟨hzero, hzero2⟩

/-- Short-vector squared-norm growth bound from Paper 4, Theorem 7.15(a): for any `h : ℕ` and
`i ≤ 24 h²`, if `u 0 ≤ 1` and each restart multiplies `u` by at most `1 + 12 / (16 * h) ^ 2`, then
`u i < 4` throughout all `24 h² + 1` iterations. -/
theorem shortVector_norm_sq_lt_four_of_restarts {h i : ℕ} (hi : i ≤ 24 * h ^ 2)
    (u : ℕ → ℝ) (hu0 : u 0 ≤ 1)
    (hstep : ∀ j < i, u (j + 1) ≤ (1 + 12 / (16 * (h : ℝ)) ^ 2) * u j) :
    u i < 4 := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have hi0 : i = 0 := by omega
    subst hi0
    linarith
  set α : ℝ := 12 / (16 * (h : ℝ)) ^ 2
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hα : 0 ≤ α := by positivity
  have hpow : ∀ k ≤ i, u k ≤ (1 + α) ^ k := by
    intro k hk
    induction k with
    | zero => simpa only [pow_zero] using hu0
    | succ k ih =>
      rw [pow_succ']
      exact (hstep k hk).trans
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (by linarith))
  have hle_exp : (1 + α) ^ i ≤ Real.exp (9 / 8) := by
    have h1 : (1 + α) ^ i ≤ (Real.exp α) ^ i :=
      pow_le_pow_left₀ (by linarith) (add_comm 1 α ▸ Real.add_one_le_exp α) i
    rw [← Real.exp_natCast_mul] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hi' : (i : ℝ) ≤ 24 * (h : ℝ) ^ 2 := by exact_mod_cast hi
    have hmul : (i : ℝ) * α ≤ (24 * (h : ℝ) ^ 2) * α := mul_le_mul_of_nonneg_right hi' hα
    have hval : (24 * (h : ℝ) ^ 2) * α = 9 / 8 := by
      dsimp only [α]
      field_simp [hh_pos.ne']
      ring
    linarith
  have hexp_lt : Real.exp (9 / 8) < 4 := by
    have hpow9 : (Real.exp (9 / 8)) ^ 8 < (4 : ℝ) ^ 8 := by
      rw [← Real.exp_natCast_mul,
        show ((8 : ℕ) : ℝ) * (9 / 8 : ℝ) = ((9 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc (Real.exp 1) ^ 9 < (2.72 : ℝ) ^ 9 :=
            pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        _ < (4 : ℝ) ^ 8 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 8 (by norm_num) hpow9
  exact lt_of_le_of_lt ((hpow i le_rfl).trans hle_exp) hexp_lt

end SmallSingularValues

/-! ### Concrete non-vacuity witnesses -/

private example :
    let N : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := (1 / 64 : ℝ) • 1
    invPotential 2 (CFC.sqrt N * (1 + D) * CFC.sqrt N) ≤
      invPotential 2 N - 0.49 * (D.trace - 1 / 64 * (eigenspaceFinrank N (Set.Ici 2) : ℝ)) := by
  intro N D
  refine invPotential_sqrt_mul_one_add_le (by norm_num) le_rfl
    (PosSemidef.one.smul (by norm_num)) ?_
  have hnorm : ‖D‖ = 1 / 64 := by
    change ‖(1 / 64 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 / 64
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_one, mul_one]
  linarith

private example :
    (1 : ℝ) ≤ 2 * (Fintype.card (Fin 1) : ℝ) * (Fintype.card (Fin 1) : ℝ) *
      Real.logb 2 (20 / ((1 : ℝ) ^ 2 / (4 * (Fintype.card (Fin 1) : ℝ) * (8 : ℝ) ^ 2))) := by
  simpa only [Nat.cast_one] using
    ellipticalUpdate_count_le (α := Fin 1) (β := Fin 1) (η := 1) (s := 8)
      zero_lt_one le_rfl (by norm_num) (r := 1) (fun _ => 1) (fun _ => 1)
      (fun _ => by
        simp only [vecMatrix, dotProduct, Fintype.sum_prod_type, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq]
        norm_num)
      (fun _ => by
        rw [norm_one]
        norm_num)
      (fun i => by
        have hi : Finset.Iio i = ∅ := by
          ext l
          fin_cases i
          fin_cases l
          simp only [Finset.mem_Iio, lt_self_iff_false, Finset.notMem_empty]
        simp only [rankOneSum, hi, Finset.sum_empty, smul_zero, zero_mulVec, vecMatrix, dotProduct,
          Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Matrix.one_apply_eq, mul_one]
        norm_num)
      (fun _ => by
        simp only [vecMatrix, dotProduct, Fintype.sum_prod_type, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq]
        norm_num)

private example :
    let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (2 : ℝ) ^ 96]
    smallSingularValueCount ((2 : ℝ) ^ (12 * 8)) P = 1 := by
  intro P
  have hPtP : Pᵀ * P = diagonal ![1, ((2 : ℝ) ^ 96) ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hspan : Submodule.span ℝ
      {v : Fin 2 → ℝ | ∃ μ ∈ Set.Iio (((2 : ℝ) ^ (12 * 8)) ^ 2), (Pᵀ * P) *ᵥ v = μ • v} =
      Submodule.span ℝ {(![1, 0] : Fin 2 → ℝ)} := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro v ⟨μ, hμ, hv⟩
      have h1 : ((2 : ℝ) ^ 96) ^ 2 * v 1 = μ * v 1 := by
        have := congrFun hv 1
        simpa only [hPtP, mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero] using this
      have hv1 : v 1 = 0 := by
        have hne : ((2 : ℝ) ^ 96) ^ 2 - μ ≠ 0 := by
          have hlt : μ < ((2 : ℝ) ^ 96) ^ 2 := by simpa only [Set.mem_Iio] using hμ
          linarith
        exact (mul_eq_zero.mp (by linarith : (((2 : ℝ) ^ 96) ^ 2 - μ) * v 1 = 0)).resolve_left hne
      have hveq : v = v 0 • (![1, 0] : Fin 2 → ℝ) := by
        ext i
        fin_cases i
        · simp [Pi.smul_apply]
        · simp [hv1]
      rw [hveq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_le]
      rintro _ rfl
      refine Submodule.subset_span ⟨1, ?_, ?_⟩
      · simp only [Set.mem_Iio]
        norm_num
      · ext i
        fin_cases i <;> simp [hPtP, mulVec_diagonal]
  rw [smallSingularValueCount, eigenspaceFinrank, hspan]
  refine finrank_span_singleton fun h => ?_
  have h0 := congrFun h 0
  norm_num at h0

private example : (1 + 12 / (16 * (8 : ℝ)) ^ 2) ^ (24 * 8 ^ 2) < 4 := by
  simpa only [pow_zero] using
    shortVector_norm_sq_lt_four_of_restarts (h := 8) (i := 24 * 8 ^ 2) le_rfl
      (fun k => (1 + 12 / (16 * (8 : ℝ)) ^ 2) ^ k) (by norm_num) (fun j _ => by
        simp only [Nat.cast_ofNat, pow_succ', le_refl])

end Matrix
