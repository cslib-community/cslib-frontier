/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Analysis.Normed.VolumetricPacking
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Projective packing of pure quantum states

For unit pure states `ψ, φ ∈ ℂ^ι`, the trace distance between their density matrices satisfies the
exact formula `traceDistance (pureState ψ) (pureState φ) = √(1 - |⟨ψ, φ⟩|²)`
(`Cslib.Quantum.traceDistance_pureState`), which is invariant under global phases and bounded above
by `‖ψ - z • φ‖` for every unit scalar `z ∈ S¹`.

Embedding the closed ball of radius `1 / 4` in `EuclideanSpace ℂ {x : Fin n → Bool // x ≠ 0}` (real
dimension `2 ^ (n + 1) - 2`) into the unit sphere of `Qubits n` via the positive-first-coordinate
hemisphere chart `v ↦ (√(1 - ‖v‖²), v)` gives a bi-Lipschitz map into projective state space.
Combining this chart with the volumetric packing lower bound in
`CslibFrontier/Foundations/Analysis/Normed/VolumetricPacking.lean` yields an explicit finite set of
at least `(1 / (12 * ε)) ^ (2 ^ (n + 1) - 2)` unit states in `Qubits n` pairwise separated by
strictly more than `ε` in trace distance (and hence modulo global phase in Euclidean norm).

## Main results

* `Cslib.Quantum.rootFidelity_pureState`: `rootFidelity (pureState ψ) (pureState φ) = ‖⟨ψ, φ⟩‖`.
* `Cslib.Quantum.traceDistance_pureState`:
  `traceDistance (pureState ψ) (pureState φ) = √(1 - ‖⟨ψ, φ⟩‖²)`.
* `Cslib.Quantum.traceDistance_pureState_le_norm_sub_smul`:
  `traceDistance (pureState ψ) (pureState φ) ≤ ‖ψ - z • φ‖` for every unit phase `z`.
* `Cslib.Quantum.exists_state_packing`: explicit finite packing of
  `(1 / (12 * ε)) ^ (2^(n+1) - 2)` unit states in `Qubits n` pairwise `> ε` apart in trace
  distance and projective Euclidean distance.
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped MatrixOrder ComplexOrder

section PureStateDistance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem pureState_mul_pureState (ψ φ : EuclideanSpace ℂ ι) :
    pureState ψ * pureState φ = inner ℂ ψ φ • vecMulVec ψ.ofLp (star φ.ofLp) := by
  have h (u : EuclideanSpace ℂ ι) : pureState u = vecMulVec u.ofLp (star u.ofLp) := by
    ext i j
    simp only [pureState_apply, vecMulVec_apply, Pi.star_apply]
  rw [h ψ, h φ, vecMulVec_mul_vecMulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  ext i j
  simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq ι] in
private theorem pureState_mul_pureState_of_inner_eq_zero {ψ φ : EuclideanSpace ℂ ι}
    (h : inner ℂ ψ φ = 0) : pureState ψ * pureState φ = 0 := by
  rw [pureState_mul_pureState, h, zero_smul]

omit [Fintype ι] [DecidableEq ι] in
private theorem pureState_conjTranspose (ψ : EuclideanSpace ℂ ι) :
    (pureState ψ)ᴴ = pureState ψ :=
  (posSemidef_pureState ψ).isHermitian.eq

/-- The root fidelity between two pure states `|ψ⟩⟨ψ|` and `|φ⟩⟨φ|` equals `|⟨ψ, φ⟩|`. -/
theorem rootFidelity_pureState {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    rootFidelity (pureState ψ) (pureState φ) = ‖inner ℂ ψ φ‖ := by
  have hsqrt (u : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) : CFC.sqrt (pureState u) = pureState u := by
    have hnonneg : (0 : Matrix ι ι ℂ) ≤ pureState u :=
      Matrix.nonneg_iff_posSemidef.mpr (posSemidef_pureState u)
    exact (CFC.sqrt_eq_iff (pureState u) (pureState u) hnonneg hnonneg).2
      (pureState_mul_self_of_norm_eq_one u hu)
  unfold rootFidelity
  rw [hsqrt ψ hψ, hsqrt φ hφ, pureState_mul_pureState, Matrix.traceNorm_smul]
  have hM : (Matrix.vecMulVec ψ.ofLp (star φ.ofLp)).traceNorm = 1 := by
    unfold Matrix.traceNorm
    have hgram : (Matrix.vecMulVec ψ.ofLp (star φ.ofLp))ᴴ *
        Matrix.vecMulVec ψ.ofLp (star φ.ofLp) = pureState φ := by
      have hconj : (Matrix.vecMulVec ψ.ofLp (star φ.ofLp))ᴴ =
          Matrix.vecMulVec φ.ofLp (star ψ.ofLp) := by
        ext i j
        simp only [conjTranspose_apply, vecMulVec_apply, Pi.star_apply, star_mul', star_star]
        ring
      rw [hconj, vecMulVec_mul_vecMulVec,
        Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq, hψ,
        Complex.ofReal_one, one_pow, one_smul]
      ext i j
      simp only [pureState_apply, vecMulVec_apply, Pi.star_apply]
    rw [hgram, hsqrt φ hφ, (isDensityMatrix_pureState hφ).trace_eq_one, Complex.one_re]
  rw [hM, mul_one]

/-- **Exact trace distance between pure states**: for unit vectors `ψ, φ ∈ ℂ^ι`,
`traceDistance (pureState ψ) (pureState φ) = √(1 - ‖⟨ψ, φ⟩‖²)`. -/
theorem traceDistance_pureState {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    traceDistance (pureState ψ) (pureState φ) = Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  have hupper : traceDistance (pureState ψ) (pureState φ) ≤ Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
    rw [← rootFidelity_pureState hψ hφ]
    exact traceDistance_le_sqrt_one_sub_rootFidelity_sq
      (isDensityMatrix_pureState hψ) (isDensityMatrix_pureState hφ)
  refine le_antisymm hupper ?_
  set α : ℂ := inner ℂ ψ φ
  set s : ℝ := Real.sqrt (1 - ‖α‖ ^ 2)
  have hα_le : ‖α‖ ≤ 1 := by
    simpa only [hψ, hφ, mul_one] using norm_inner_le_norm (𝕜 := ℂ) ψ φ
  have h1sub : 0 ≤ 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  have hs_sq : s ^ 2 = 1 - ‖α‖ ^ 2 := Real.sq_sqrt h1sub
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  rcases hs_nonneg.eq_or_lt with hs0 | hs_pos
  · rw [← hs0]
    unfold traceDistance
    exact div_nonneg (Matrix.traceNorm_nonneg _) (by norm_num)
  let w : EuclideanSpace ℂ ι := φ - α • ψ
  have hinner_ψw : inner ℂ ψ w = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ, α]
    norm_num
  have hnorm_w_sq : ‖w‖ ^ 2 = s ^ 2 := by
    have hre : RCLike.re (inner ℂ φ (α • ψ)) = ‖α‖ ^ 2 := by
      rw [inner_smul_right, ← inner_conj_symm φ ψ]
      change (α * star α).re = ‖α‖ ^ 2
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h1 : ‖φ - α • ψ‖ ^ 2 = ‖φ‖ ^ 2 - 2 * RCLike.re (inner ℂ φ (α • ψ)) + ‖α • ψ‖ ^ 2 :=
      @norm_sub_sq ℂ _ _ _ _ φ (α • ψ)
    rw [hre, norm_smul, hψ, hφ, mul_one, one_pow] at h1
    change ‖φ - α • ψ‖ ^ 2 = s ^ 2
    linarith
  have hnorm_w : ‖w‖ = s := by
    have := congrArg Real.sqrt hnorm_w_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hs_pos.le] at this
  let e₂ : EuclideanSpace ℂ ι := ((s⁻¹ : ℝ) : ℂ) • w
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs_pos), hnorm_w,
      inv_mul_cancel₀ hs_pos.ne']
  have hinner_12 : inner ℂ ψ e₂ = 0 := by
    rw [inner_smul_right, hinner_ψw, mul_zero]
  have hinner_21 : inner ℂ e₂ ψ = 0 := by
    rw [← inner_conj_symm, hinner_12, map_zero]
  have hφ_eq : φ = α • ψ + (s : ℂ) • e₂ := by
    simp only [e₂, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne',
      Complex.ofReal_one, one_smul, w, add_sub_cancel]
  let P₁ : Matrix ι ι ℂ := pureState ψ
  let P₂ : Matrix ι ι ℂ := pureState e₂
  let E₁₂ : Matrix ι ι ℂ := vecMulVec ψ.ofLp (star e₂.ofLp)
  let E₂₁ : Matrix ι ι ℂ := vecMulVec e₂.ofLp (star ψ.ofLp)
  have hdot11 : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
    rw [Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq, hψ]; norm_num
  have hdot22 : star e₂.ofLp ⬝ᵥ e₂.ofLp = 1 := by
    rw [Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq, he₂_norm]; norm_num
  have hdot12 : star ψ.ofLp ⬝ᵥ e₂.ofLp = 0 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, hinner_12]
  have hdot21 : star e₂.ofLp ⬝ᵥ ψ.ofLp = 0 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, hinner_21]
  have hP₁_def : P₁ = vecMulVec ψ.ofLp (star ψ.ofLp) := by
    ext i j; simp only [P₁, pureState_apply, vecMulVec_apply, Pi.star_apply]
  have hP₂_def : P₂ = vecMulVec e₂.ofLp (star e₂.ofLp) := by
    ext i j; simp only [P₂, pureState_apply, vecMulVec_apply, Pi.star_apply]
  have hP₁P₁ : P₁ * P₁ = P₁ := pureState_mul_self_of_norm_eq_one ψ hψ
  have hP₂P₂ : P₂ * P₂ = P₂ := pureState_mul_self_of_norm_eq_one e₂ he₂_norm
  have hP₁P₂ : P₁ * P₂ = 0 := pureState_mul_pureState_of_inner_eq_zero hinner_12
  have hP₂P₁ : P₂ * P₁ = 0 := pureState_mul_pureState_of_inner_eq_zero hinner_21
  have hP₁E₁₂ : P₁ * E₁₂ = E₁₂ := by
    rw [hP₁_def, vecMulVec_mul_vecMulVec, hdot11, one_smul]
  have hE₁₂P₂ : E₁₂ * P₂ = E₁₂ := by
    rw [hP₂_def, vecMulVec_mul_vecMulVec, hdot22, one_smul]
  have hP₂E₁₂ : P₂ * E₁₂ = 0 := by
    rw [hP₂_def, vecMulVec_mul_vecMulVec, hdot21, zero_smul]; ext i j; simp [vecMulVec_apply]
  have hE₁₂P₁ : E₁₂ * P₁ = 0 := by
    rw [hP₁_def, vecMulVec_mul_vecMulVec, hdot21, zero_smul]; ext i j; simp [vecMulVec_apply]
  have hP₂E₂₁ : P₂ * E₂₁ = E₂₁ := by
    rw [hP₂_def, vecMulVec_mul_vecMulVec, hdot22, one_smul]
  have hE₂₁P₁ : E₂₁ * P₁ = E₂₁ := by
    rw [hP₁_def, vecMulVec_mul_vecMulVec, hdot11, one_smul]
  have hP₁E₂₁ : P₁ * E₂₁ = 0 := by
    rw [hP₁_def, vecMulVec_mul_vecMulVec, hdot12, zero_smul]; ext i j; simp [vecMulVec_apply]
  have hE₂₁P₂ : E₂₁ * P₂ = 0 := by
    rw [hP₂_def, vecMulVec_mul_vecMulVec, hdot12, zero_smul]; ext i j; simp [vecMulVec_apply]
  have hE₁₂E₂₁ : E₁₂ * E₂₁ = P₁ := by
    rw [vecMulVec_mul_vecMulVec, hdot22, one_smul, hP₁_def]
  have hE₂₁E₁₂ : E₂₁ * E₁₂ = P₂ := by
    rw [vecMulVec_mul_vecMulVec, hdot11, one_smul, hP₂_def]
  have hE₁₂E₁₂ : E₁₂ * E₁₂ = 0 := by
    rw [vecMulVec_mul_vecMulVec, hdot21, zero_smul]; ext i j; simp [vecMulVec_apply]
  have hE₂₁E₂₁ : E₂₁ * E₂₁ = 0 := by
    rw [vecMulVec_mul_vecMulVec, hdot12, zero_smul]; ext i j; simp [vecMulVec_apply]
  have hE₁₂_ct : E₁₂ᴴ = E₂₁ := by
    ext i j
    simp only [conjTranspose_apply, E₁₂, E₂₁, vecMulVec_apply, Pi.star_apply, star_mul', star_star]
    ring
  have hE₂₁_ct : E₂₁ᴴ = E₁₂ := by
    rw [← hE₁₂_ct, conjTranspose_conjTranspose]
  have hαstar : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hstarα : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, hαstar]
  have hssq_c : (s : ℂ) * (s : ℂ) = 1 - ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, hs_sq, Complex.ofReal_sub, Complex.ofReal_one]
  let P : Matrix ι ι ℂ := P₁ + P₂
  let B : Matrix ι ι ℂ := (s : ℂ) • P₁ - (s : ℂ) • P₂ - α • E₁₂ - star α • E₂₁
  have hP_ct : Pᴴ = P := by
    simp only [P, conjTranspose_add, P₁, P₂, pureState_conjTranspose]
  have hB_ct : Bᴴ = B := by
    simp only [B, conjTranspose_sub, conjTranspose_smul, P₁, P₂, pureState_conjTranspose,
      hE₁₂_ct, hE₂₁_ct, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    abel
  have hPP : P * P = P := by
    simp only [P, add_mul, mul_add, hP₁P₁, hP₂P₂, hP₁P₂, hP₂P₁, add_zero, zero_add]
  have hPB : P * B = B := by
    simp only [P, B, mul_sub, add_mul, mul_smul_comm, hP₁P₁, hP₂P₂, hP₁P₂, hP₂P₁,
      hP₁E₁₂, hP₂E₁₂, hP₁E₂₁, hP₂E₂₁, add_zero, zero_add]
  have hBP : B * P = B := by
    simp only [P, B, sub_mul, mul_add, smul_mul_assoc, hP₁P₁, hP₂P₂, hP₁P₂, hP₂P₁,
      hE₁₂P₁, hE₁₂P₂, hE₂₁P₁, hE₂₁P₂, smul_zero]
    abel
  have hBB : B * B = P := by
    have hcoeff : (s : ℂ) * (s : ℂ) + α * star α = 1 := by rw [hssq_c, hαstar]; ring
    have hcoeff' : (s : ℂ) * (s : ℂ) + star α * α = 1 := by rw [hssq_c, hstarα]; ring
    calc B * B
        = ((s : ℂ) * (s : ℂ) + α * star α) • P₁ +
            ((s : ℂ) * (s : ℂ) + star α * α) • P₂ := by
          simp only [B, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
            hP₁P₁, hP₂P₂, hP₁P₂, hP₂P₁, hP₁E₁₂, hE₁₂P₂, hP₂E₁₂, hE₁₂P₁, hP₂E₂₁, hE₂₁P₁,
            hP₁E₂₁, hE₂₁P₂, hE₁₂E₂₁, hE₂₁E₁₂, hE₁₂E₁₂, hE₂₁E₂₁, smul_zero, sub_zero, zero_sub]
          module
      _ = P := by rw [hcoeff, hcoeff', one_smul, one_smul]
  have hdiff : pureState ψ - pureState φ = (s : ℂ) • B := by
    have hφ_mat : pureState φ = (α * star α) • P₁ + ((s : ℂ) * (s : ℂ)) • P₂ +
        (α * (s : ℂ)) • E₁₂ + ((s : ℂ) * star α) • E₂₁ := by
      ext i j
      simp only [pureState_apply, hφ_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
        Matrix.add_apply, Matrix.smul_apply, P₁, P₂, E₁₂, E₂₁, vecMulVec_apply, Pi.star_apply]
      ring
    calc pureState ψ - pureState φ
        = (1 - α * star α) • P₁ - ((s : ℂ) * (s : ℂ)) • P₂ -
            (α * (s : ℂ)) • E₁₂ - ((s : ℂ) * star α) • E₂₁ := by
          rw [hφ_mat]; change P₁ - _ = _; module
      _ = ((s : ℂ) * (s : ℂ)) • P₁ - ((s : ℂ) * (s : ℂ)) • P₂ -
            ((s : ℂ) * α) • E₁₂ - ((s : ℂ) * star α) • E₂₁ := by
          rw [hαstar, ← hssq_c, mul_comm α (s : ℂ)]
      _ = (s : ℂ) • B := by
          simp only [B, smul_sub, smul_smul]
  let U : Matrix ι ι ℂ := 1 - P + B
  have hU_ct : Uᴴ = U := by
    simp only [U, conjTranspose_add, conjTranspose_sub, conjTranspose_one, hP_ct, hB_ct]
  have hU_unitary : U ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hU_ct]
    calc U * U = (1 - P) * (1 - P) + (1 - P) * B + B * (1 - P) + B * B := by
          simp only [U]; noncomm_ring
      _ = (1 - P) + 0 + 0 + P := by
          have h1 : (1 - P) * (1 - P) = 1 - P := by
            simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]; abel
          have h2 : (1 - P) * B = 0 := by rw [sub_mul, Matrix.one_mul, hPB, sub_self]
          have h3 : B * (1 - P) = 0 := by rw [mul_sub, Matrix.mul_one, hBP, sub_self]
          rw [h1, h2, h3, hBB]
      _ = 1 := by abel
  have hUA : Uᴴ * (pureState ψ - pureState φ) = (s : ℂ) • P := by
    rw [hU_ct, hdiff, mul_smul_comm]
    congr 1
    calc U * B = (1 - P) * B + B * B := by simp only [U, add_mul]
      _ = P := by rw [sub_mul, Matrix.one_mul, hPB, sub_self, zero_add, hBB]
  have htr : (Uᴴ * (pureState ψ - pureState φ)).trace.re = 2 * s := by
    rw [hUA, trace_smul, trace_add, (isDensityMatrix_pureState hψ).trace_eq_one,
      (isDensityMatrix_pureState he₂_norm).trace_eq_one]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.one_re, Complex.add_im, Complex.one_im]
    ring
  have hbound := re_trace_conjTranspose_mul_le_traceNorm (pureState ψ - pureState φ) U hU_unitary
  rw [htr] at hbound
  unfold traceDistance
  linarith

/-- For unit states `ψ, φ` and any unit global phase `z : ℂ`, the trace distance between
`pureState ψ` and `pureState φ` is at most the Euclidean distance `‖ψ - z • φ‖`. -/
theorem traceDistance_pureState_le_norm_sub_smul {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    traceDistance (pureState ψ) (pureState φ) ≤ ‖ψ - z • φ‖ := by
  rw [traceDistance_pureState hψ hφ]
  have hnorm_sq : ‖ψ - z • φ‖ ^ 2 = 2 - 2 * RCLike.re (inner ℂ ψ (z • φ)) := by
    rw [@norm_sub_sq ℂ, norm_smul, hz, hψ, hφ]; ring
  have hre : RCLike.re (inner ℂ ψ (z • φ)) ≤ ‖inner ℂ ψ φ‖ := by
    calc RCLike.re (inner ℂ ψ (z • φ))
        ≤ ‖inner ℂ ψ (z • φ)‖ := RCLike.re_le_norm _
      _ = ‖inner ℂ ψ φ‖ := by rw [inner_smul_right, norm_mul, hz, one_mul]
  have hα_le : ‖inner ℂ ψ φ‖ ≤ 1 := by
    simpa only [hψ, hφ, mul_one] using norm_inner_le_norm (𝕜 := ℂ) ψ φ
  have hsq : 1 - ‖inner ℂ ψ φ‖ ^ 2 ≤ ‖ψ - z • φ‖ ^ 2 := by
    nlinarith [norm_nonneg (inner ℂ ψ φ)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))

end PureStateDistance

section StatePackingConstruction

/-- The all-zero computational basis index `0^n`. -/
private def zeroBits (n : ℕ) : Fin n → Bool := fun _ => false

/-- The real normed coordinate space of non-zero amplitudes in `Qubits n`, of real dimension
`2 ^ (n + 1) - 2`. -/
private abbrev OffZeroSpace (n : ℕ) :=
  EuclideanSpace ℂ {x : Fin n → Bool // x ≠ zeroBits n}

private theorem finrank_real_offZeroSpace (n : ℕ) :
    Module.finrank ℝ (OffZeroSpace n) = 2 ^ (n + 1) - 2 := by
  have hC : Module.finrank ℂ (OffZeroSpace n) = Fintype.card {x : Fin n → Bool // x ≠ zeroBits n} :=
    finrank_euclideanSpace
  have hcard : Fintype.card {x : Fin n → Bool // x ≠ zeroBits n} = 2 ^ n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h1 : Fintype.card {x : Fin n → Bool // x = zeroBits n} = 1 := Fintype.card_unique
    omega
  have hmul := Module.finrank_mul_finrank ℝ ℂ (OffZeroSpace n)
  rw [Complex.finrank_real_complex, hC, hcard] at hmul
  rw [← hmul, Nat.pow_succ']
  omega

/-- Positive-first-coordinate hemisphere lift from the closed ball `‖v‖ ≤ 1` in `OffZeroSpace n`
into the unit sphere of `Qubits n`. -/
private noncomputable def hemisphereLift {n : ℕ} (v : OffZeroSpace n) : Qubits n :=
  WithLp.toLp 2 fun x =>
    if hx : x = zeroBits n then ((Real.sqrt (1 - ‖v‖ ^ 2) : ℝ) : ℂ)
    else v.ofLp ⟨x, hx⟩

private theorem norm_hemisphereLift {n : ℕ} {v : OffZeroSpace n} (hv : ‖v‖ ≤ 1) :
    ‖hemisphereLift v‖ = 1 := by
  have h1sub : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hsq : ‖hemisphereLift v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (zeroBits n))]
    have h0 : ‖(hemisphereLift v).ofLp (zeroBits n)‖ ^ 2 = 1 - ‖v‖ ^ 2 := by
      simp only [hemisphereLift, ↓reduceDIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h1sub]
    have hrest : ∑ x ∈ Finset.univ.erase (zeroBits n), ‖(hemisphereLift v).ofLp x‖ ^ 2 =
        ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      symm
      refine Finset.sum_bij (fun (y : {x : Fin n → Bool // x ≠ zeroBits n}) _ => y.val)
        (fun y _ => Finset.mem_erase.2 ⟨y.property, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_erase.1 hx).1⟩, Finset.mem_univ _, rfl⟩)
        fun y _ => ?_
      simp only [hemisphereLift, y.property, ↓reduceDIte, Subtype.eta]
    rw [h0, hrest]
    ring
  have := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at this

private theorem norm_sub_le_hemisphereLift_sub_smul {n : ℕ} {v w : OffZeroSpace n}
    (hv : ‖v‖ ≤ 1 / 4) (hw : ‖w‖ ≤ 1 / 4) (z : ℂ) :
    (2 / 3 : ℝ) * ‖v - w‖ ≤ ‖hemisphereLift v - z • hemisphereLift w‖ := by
  set a : ℝ := Real.sqrt (1 - ‖v‖ ^ 2)
  set b : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  have ha_ge : (3 / 4 : ℝ) ≤ a :=
    (Real.le_sqrt (by norm_num) (by nlinarith [norm_nonneg v])).2 (by nlinarith [norm_nonneg v])
  have hb_ge : (3 / 4 : ℝ) ≤ b :=
    (Real.le_sqrt (by norm_num) (by nlinarith [norm_nonneg w])).2 (by nlinarith [norm_nonneg w])
  have ha_sq : a ^ 2 = 1 - ‖v‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg v])
  have hb_sq : b ^ 2 = 1 - ‖w‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg w])
  have hab_diff : |a - b| ≤ ‖v - w‖ / 3 := by
    have hmul : |a - b| * (a + b) ≤ ‖v - w‖ * (1 / 2) := by
      have h1 : |a - b| * (a + b) = |a ^ 2 - b ^ 2| := by
        rw [← abs_of_pos (by linarith : 0 < a + b), ← abs_mul]
        congr 1; ring
      have h2 : |a ^ 2 - b ^ 2| = |‖w‖ - ‖v‖| * (‖w‖ + ‖v‖) := by
        rw [ha_sq, hb_sq, ← abs_of_nonneg (by positivity : 0 ≤ ‖w‖ + ‖v‖), ← abs_mul]
        congr 1; ring
      rw [h1, h2]
      have htri : |‖w‖ - ‖v‖| ≤ ‖v - w‖ := by
        rw [norm_sub_rev]
        exact abs_norm_sub_norm_le w v
      exact mul_le_mul htri (by linarith) (by positivity) (norm_nonneg _)
    nlinarith [abs_nonneg (a - b)]
  have h0_le : ‖(a : ℂ) - z * (b : ℂ)‖ ≤ ‖hemisphereLift v - z • hemisphereLift w‖ := by
    have hcoord : (hemisphereLift v - z • hemisphereLift w).ofLp (zeroBits n) =
        (a : ℂ) - z * (b : ℂ) := by
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hemisphereLift, ↓reduceDIte, a, b]
    rw [← hcoord]
    exact PiLp.norm_apply_le _ (zeroBits n)
  have hrest_le : ‖v - z • w‖ ≤ ‖hemisphereLift v - z • hemisphereLift w‖ := by
    have hsq : ‖v - z • w‖ ^ 2 ≤ ‖hemisphereLift v - z • hemisphereLift w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc ∑ y : {x : Fin n → Bool // x ≠ zeroBits n}, ‖(v - z • w).ofLp y‖ ^ 2
          = ∑ x ∈ Finset.univ.erase (zeroBits n),
              ‖(hemisphereLift v - z • hemisphereLift w).ofLp x‖ ^ 2 := by
            refine Finset.sum_bij (fun (y : {x : Fin n → Bool // x ≠ zeroBits n}) _ => y.val)
              (fun y _ => Finset.mem_erase.2 ⟨y.property, Finset.mem_univ _⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun x hx => ⟨⟨x, (Finset.mem_erase.1 hx).1⟩, Finset.mem_univ _, rfl⟩)
              fun y _ => ?_
            simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
              hemisphereLift, y.property, ↓reduceDIte, Subtype.eta]
        _ ≤ ∑ x : Fin n → Bool, ‖(hemisphereLift v - z • hemisphereLift w).ofLp x‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _)))
  have h1z : (3 / 4 : ℝ) * ‖(1 : ℂ) - z‖ ≤ ‖(a : ℂ) - z * (b : ℂ)‖ + ‖v - w‖ / 3 := by
    have hmul : b * ‖(1 : ℂ) - z‖ = ‖(b : ℂ) - z * (b : ℂ)‖ := by
      rw [show (b : ℂ) - z * (b : ℂ) = ((1 : ℂ) - z) * (b : ℂ) by ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < b), mul_comm]
    have htri : ‖(b : ℂ) - z * (b : ℂ)‖ ≤ ‖(a : ℂ) - z * (b : ℂ)‖ + |a - b| := by
      have heq : (b : ℂ) - z * (b : ℂ) = ((a : ℂ) - z * (b : ℂ)) + ((b : ℂ) - (a : ℂ)) := by ring
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    nlinarith [norm_nonneg ((1 : ℂ) - z)]
  have hvw : ‖v - w‖ ≤ ‖v - z • w‖ + (1 / 4 : ℝ) * ‖(1 : ℂ) - z‖ := by
    have heq : v - w = (v - z • w) + (z - 1) • w := by
      rw [sub_smul, one_smul]; abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_sub_rev z 1]
    nlinarith [norm_nonneg ((1 : ℂ) - z)]
  linarith

private theorem third_norm_sub_le_traceDistance_hemisphereLift {n : ℕ} {v w : OffZeroSpace n}
    (hv : ‖v‖ ≤ 1 / 4) (hw : ‖w‖ ≤ 1 / 4) :
    (1 / 3 : ℝ) * ‖v - w‖ ≤
      traceDistance (pureState (hemisphereLift v)) (pureState (hemisphereLift w)) := by
  have hv1 : ‖hemisphereLift v‖ = 1 := norm_hemisphereLift (hv.trans (by norm_num))
  have hw1 : ‖hemisphereLift w‖ = 1 := norm_hemisphereLift (hw.trans (by norm_num))
  set α : ℂ := inner ℂ (hemisphereLift v) (hemisphereLift w)
  let z : ℂ := if h : α = 0 then 1 else star α / (‖α‖ : ℂ)
  have hz : ‖z‖ = 1 := by
    by_cases h : α = 0
    · simp only [z, h, ↓reduceDIte, norm_one]
    · simp only [z, h, ↓reduceDIte, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.2 h), div_self (norm_ne_zero_iff.2 h)]
  have hzα : RCLike.re (z * α) = ‖α‖ := by
    by_cases h : α = 0
    · simp only [h, mul_zero, norm_zero, map_zero]
    · have hmul : z * α = (‖α‖ : ℂ) := by
        simp only [z, h, ↓reduceDIte]
        rw [div_mul_eq_mul_div, Complex.star_def, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow, pow_two,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))]
      rw [hmul]
      exact Complex.ofReal_re _
  have hdist_sq : ‖hemisphereLift v - z • hemisphereLift w‖ ^ 2 = 2 - 2 * ‖α‖ := by
    rw [@norm_sub_sq ℂ, norm_smul, hz, hv1, hw1, inner_smul_right, hzα]
    ring
  have htd : traceDistance (pureState (hemisphereLift v)) (pureState (hemisphereLift w)) =
      Real.sqrt (1 - ‖α‖ ^ 2) := traceDistance_pureState hv1 hw1
  have hα_le : ‖α‖ ≤ 1 := by
    simpa only [hv1, hw1, mul_one] using
      norm_inner_le_norm (𝕜 := ℂ) (hemisphereLift v) (hemisphereLift w)
  have h1sub : 0 ≤ 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  have htd_sq : traceDistance (pureState (hemisphereLift v)) (pureState (hemisphereLift w)) ^ 2 =
      1 - ‖α‖ ^ 2 := by
    rw [htd, Real.sq_sqrt h1sub]
  have hlb := norm_sub_le_hemisphereLift_sub_smul hv hw z
  have hsq_le : ((2 / 3 : ℝ) * ‖v - w‖) ^ 2 ≤ 2 * (1 - ‖α‖ ^ 2) := by
    have h1 : ((2 / 3 : ℝ) * ‖v - w‖) ^ 2 ≤ ‖hemisphereLift v - z • hemisphereLift w‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlb 2
    rw [hdist_sq] at h1
    nlinarith [norm_nonneg α]
  have hfinal_sq : ((1 / 3 : ℝ) * ‖v - w‖) ^ 2 ≤
      traceDistance (pureState (hemisphereLift v)) (pureState (hemisphereLift w)) ^ 2 := by
    rw [htd_sq]
    nlinarith
  have htd_nn :
      0 ≤ traceDistance (pureState (hemisphereLift v)) (pureState (hemisphereLift w)) := by
    rw [htd]; exact Real.sqrt_nonneg _
  exact (pow_le_pow_iff_left₀ (by positivity) htd_nn two_ne_zero).1 hfinal_sq

/-- **Projective state-space packing lower bound**: for every `n : ℕ` and `ε > 0`, there exists a
finite set `P : Finset (Qubits n)` of at least `(1 / (12 * ε)) ^ (2 ^ (n + 1) - 2)` unit states
that are pairwise strictly more than `ε` apart in trace distance (and hence strictly more than `ε`
apart in Euclidean norm modulo every global phase `z ∈ S¹`). -/
theorem exists_state_packing (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset (Qubits n),
      (1 / (12 * ε)) ^ (2 ^ (n + 1) - 2) ≤ (P.card : ℝ) ∧
      (∀ ψ ∈ P, ‖ψ‖ = 1) ∧
      (∀ ψ ∈ P, ∀ φ ∈ P, ψ ≠ φ → ε < traceDistance (pureState ψ) (pureState φ)) ∧
      (∀ ψ ∈ P, ∀ φ ∈ P, ψ ≠ φ → ∀ z : ℂ, ‖z‖ = 1 → ε < ‖ψ - z • φ‖) := by
  classical
  obtain ⟨Q, hQcard, hQball, hQsep⟩ :=
    Cslib.Metric.exists_separated_closedBall_of_volumetric (0 : OffZeroSpace n)
      (R := 1 / 4) (ε := 3 * ε) (by norm_num) (by positivity)
  have hQnorm : ∀ v ∈ Q, ‖v‖ ≤ 1 / 4 := fun v hv => by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hQball v hv
  have hinj : Set.InjOn hemisphereLift (Q : Set (OffZeroSpace n)) := by
    intro v hv w hw hvw
    by_contra hne
    have hsep : 3 * ε < ‖v - w‖ := by
      simpa only [dist_eq_norm] using hQsep v hv w hw hne
    have htd := third_norm_sub_le_traceDistance_hemisphereLift (hQnorm v hv) (hQnorm w hw)
    rw [hvw] at htd
    have hzero :
        traceDistance (pureState (hemisphereLift w)) (pureState (hemisphereLift w)) = 0 := by
      unfold traceDistance
      rw [sub_self, Matrix.traceNorm_zero, zero_div]
    linarith
  refine ⟨Q.image hemisphereLift, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    rw [finrank_real_offZeroSpace] at hQcard
    have hratio : (1 / 4 : ℝ) / (3 * ε) = 1 / (12 * ε) := by ring
    rwa [hratio] at hQcard
  · intro ψ hψ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hψ
    exact norm_hemisphereLift ((hQnorm v hv).trans (by norm_num))
  · intro ψ hψ φ hφ hne
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hψ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hφ
    have hvw : v ≠ w := fun h => hne (congrArg hemisphereLift h)
    have hsep : 3 * ε < ‖v - w‖ := by
      simpa only [dist_eq_norm] using hQsep v hv w hw hvw
    have htd := third_norm_sub_le_traceDistance_hemisphereLift (hQnorm v hv) (hQnorm w hw)
    linarith
  · intro ψ hψ φ hφ hne z _hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hψ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hφ
    have hvw : v ≠ w := fun h => hne (congrArg hemisphereLift h)
    have hsep : 3 * ε < ‖v - w‖ := by
      simpa only [dist_eq_norm] using hQsep v hv w hw hvw
    have hlb := norm_sub_le_hemisphereLift_sub_smul (hQnorm v hv) (hQnorm w hw) z
    linarith

end StatePackingConstruction

end Cslib.Quantum
