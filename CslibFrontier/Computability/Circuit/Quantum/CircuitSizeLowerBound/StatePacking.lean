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
  set α : ℂ := inner ℂ ψ φ
  set s : ℝ := Real.sqrt (1 - ‖α‖ ^ 2)
  have hα_le : ‖α‖ ≤ 1 := by
    simpa only [hψ, hφ, mul_one] using norm_inner_le_norm (𝕜 := ℂ) ψ φ
  have h1sub : 0 ≤ 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  have hs_sq : s ^ 2 = 1 - ‖α‖ ^ 2 := Real.sq_sqrt h1sub
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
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
  rcases hs_nonneg.eq_or_lt with hs0 | hs_pos
  · have hw0 : w = 0 := by
      rw [← norm_eq_zero]
      nlinarith [norm_nonneg w]
    have hφ_eq : φ = α • ψ := sub_eq_zero.1 hw0
    have hα_norm : ‖α‖ = 1 := by nlinarith [norm_nonneg α]
    rw [hφ_eq, pureState_smul_of_norm_eq_one α hα_norm ψ, ← hs0]
    unfold traceDistance
    rw [sub_self, Matrix.traceNorm_zero, zero_div]
  · have hnorm_w : ‖w‖ = s := by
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
    let A : Matrix ι ι ℂ := pureState ψ - pureState φ
    let P : Matrix ι ι ℂ := pureState ψ + pureState e₂
    have hP_mul : P * P = P := by
      simp only [P, add_mul, mul_add, pureState_mul_self_of_norm_eq_one ψ hψ,
        pureState_mul_self_of_norm_eq_one e₂ he₂_norm,
        pureState_mul_pureState_of_inner_eq_zero hinner_12,
        pureState_mul_pureState_of_inner_eq_zero hinner_21, add_zero, zero_add]
    have hA_gram : Aᴴ * A = ((s : ℂ) • P) * ((s : ℂ) • P) := by
      have hA_ct : Aᴴ = A := by
        simp only [A, conjTranspose_sub, pureState_conjTranspose]
      have hssq : (s : ℂ) * (s : ℂ) = 1 - α * star α := by
        rw [← Complex.ofReal_mul, ← pow_two, hs_sq, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hA_ct, smul_mul_smul_comm, hP_mul, hssq]
      simp only [A, sub_mul, mul_sub, pureState_mul_self_of_norm_eq_one ψ hψ,
        pureState_mul_self_of_norm_eq_one φ hφ, pureState_mul_pureState]
      rw [← inner_conj_symm φ ψ]
      change pureState ψ - star α • vecMulVec φ.ofLp (star ψ.ofLp) -
          (α • vecMulVec ψ.ofLp (star φ.ofLp) - pureState φ) =
        (1 - α * star α) • P
      have hssq' : (s : ℂ) ^ 2 = 1 - α * (starRingEnd ℂ) α := by
        simpa only [sq, Complex.star_def] using hssq
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
        pureState_apply, vecMulVec_apply, Pi.star_apply, hφ_eq, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, P]
      linear_combination e₂.ofLp i * (starRingEnd ℂ) (e₂.ofLp j) * hssq'
    have hP_nonneg : (0 : Matrix ι ι ℂ) ≤ (s : ℂ) • P := by
      have hpsd : (s • P).PosSemidef :=
        ((posSemidef_pureState ψ).add (posSemidef_pureState e₂)).smul hs_pos.le
      have hsmul : (s : ℂ) • P = s • P := by
        ext i j
        simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      rw [hsmul]
      exact Matrix.nonneg_iff_posSemidef.mpr hpsd
    have hsqrt : CFC.sqrt (Aᴴ * A) = (s : ℂ) • P :=
      (CFC.sqrt_eq_iff (Aᴴ * A) ((s : ℂ) • P)
        (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A))
        hP_nonneg).2 hA_gram.symm
    unfold traceDistance Matrix.traceNorm
    change (CFC.sqrt (Aᴴ * A)).trace.re / 2 = s
    rw [hsqrt, trace_smul, trace_add, (isDensityMatrix_pureState hψ).trace_eq_one,
      (isDensityMatrix_pureState he₂_norm).trace_eq_one]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.one_re, Complex.add_im, Complex.one_im]
    ring

/-- For unit states `ψ, φ` and any unit global phase `z : ℂ`, the trace distance between
`pureState ψ` and `pureState φ` is at most the Euclidean distance `‖ψ - z • φ‖`. -/
theorem traceDistance_pureState_le_norm_sub_smul {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    traceDistance (pureState ψ) (pureState φ) ≤ ‖ψ - z • φ‖ := by
  rw [traceDistance_pureState hψ hφ]
  have hnorm_sq : ‖ψ - z • φ‖ ^ 2 = 2 - 2 * RCLike.re (inner ℂ ψ (z • φ)) := by
    rw [@norm_sub_sq ℂ, norm_smul, hz, hψ, hφ]
    ring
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
        congr 1
        ring
      have h2 : |a ^ 2 - b ^ 2| = |‖w‖ - ‖v‖| * (‖w‖ + ‖v‖) := by
        rw [ha_sq, hb_sq, ← abs_of_nonneg (by positivity : 0 ≤ ‖w‖ + ‖v‖), ← abs_mul]
        congr 1
        ring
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
      rw [sub_smul, one_smul]
      abel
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
    rw [htd]
    exact Real.sqrt_nonneg _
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
