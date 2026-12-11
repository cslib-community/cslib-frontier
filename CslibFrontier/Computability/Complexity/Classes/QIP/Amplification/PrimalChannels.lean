/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import CslibFrontier.Tactic.SumRing

/-!
# 3-Message QIP Verifier Channels and Primal SDP Feasibility

This module develops the quadratic-form helpers, `2 × 2` block matrices, forward and
backward 3-message verifier channels, and the primal semidefinite-programming feasibility bound
needed for exact `s ^ k` parallel-repetition soundness ([KitaevWatrous2000], [Watrous2008]).

For a fixed finite-dimensional 3-message verifier `V`, the round-1 forward channel
`Φ₁(σ) = Tr_M(V_0 (|v0⟩⟨v0| ⊗ σ) V_0ᴴ)` and the backward accepting channel
`Φ₂(τ) = Tr_M(V_1ᴴ τ V_1)` define two convex sets `qip3StateSet1 V` and `qip3StateSet2 V` of
verifier density matrices. By Uhlmann-style purification alignment, any positive semidefinite
block matrix `[[ρ₁, X], [Xᴴ, ρ₂]]` with `ρ₁ ∈ K₁` and `ρ₂ ∈ K₂` satisfies
`Re Tr(X) ≤ √(qipUnitaryValue V)` (`Cslib.Quantum.re_trace_le_sqrt_of_block_posSemidef`).

## Main definitions

* `Cslib.Quantum.block2x2`: `2 × 2` Hermitian block matrix `[[A₁, X], [Xᴴ, A₂]]`.
* `Cslib.Quantum.qip3AccProj`: accepting-subspace projector `P_acc ⊗ I_M` on `VReg × MReg`.
* `Cslib.Quantum.qip3Channel1`, `Cslib.Quantum.qip3Channel2`: forward round-1 and backward
  accepting verifier channels.
* `Cslib.Quantum.IsAcceptingDensity`: density matrix supported on `V.acc × MReg`.
* `Cslib.Quantum.qip3StateSet1`, `Cslib.Quantum.qip3StateSet2`: images of `Φ₁` and `Φ₂`.
* `Cslib.Quantum.acceptingFinalVec`: projection of a prover's final state onto `V.acc`.

## Main results

* `Cslib.Quantum.re_trace_le_sqrt_of_block_posSemidef`: primal SDP feasibility bound
  `Re Tr(X) ≤ √s` whenever `qipUnitaryValue V ≤ s`.

## Implementation notes

Ancilla reindexing equivalences in `re_trace_le_sqrt_of_block_posSemidef` use pattern matching
rather than nested positional projections. Matrix inverses and positive-definite perturbation
lemmas reuse Mathlib's `Matrix.PosDef.inv`, `Matrix.PosDef.isUnit`, and
`Matrix.PosDef.posSemidef_add` directly.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
-/

public section

namespace Cslib.Quantum

open Finset Matrix
open scoped Kronecker InnerProductSpace ComplexOrder MatrixOrder

/-! ### Quadratic-form helpers -/

section MatrixQuadraticHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- For any complex number `z`, `Re (star z * z) = ‖z‖ ^ 2`. -/
theorem re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

omit [DecidableEq ι] in
/-- Self-adjointness of a Hermitian matrix with respect to the complex dot product. -/
theorem hermitian_star_mulVec_dotProduct {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (x y : ι → ℂ) : star (H *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (H *ᵥ y) := by
  rw [Matrix.star_mulVec, dotProduct_mulVec, hH.eq]

omit [DecidableEq ι] in
/-- A Hermitian matrix whose real quadratic form is everywhere nonnegative is positive
semidefinite. -/
theorem posSemidef_of_re_dotProduct_nonneg {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hquad : ∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) : A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  exact ⟨hA, fun x => Complex.nonneg_iff.mpr
    ⟨hquad x, (Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp hA x).symm⟩⟩

omit [DecidableEq ι] in
/-- The real part of `star x ⬝ᵥ x` is always nonnegative. -/
theorem re_dotProduct_self_nonneg (x : ι → ℂ) : 0 ≤ (star x ⬝ᵥ x).re := by
  classical
  simpa only [Matrix.one_mulVec, RCLike.re_eq_complex_re] using
    Matrix.PosSemidef.one.re_dotProduct_nonneg x

omit [Fintype ι] [DecidableEq ι] in
/-- Entrywise Cauchy–Schwarz bound for any PSD matrix: `‖A i j‖ ≤ √(A i i).re * √(A j j).re`. -/
theorem psd_entry_norm_le [Finite ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i j : ι) :
    ‖A i j‖ ≤ Real.sqrt (A i i).re * Real.sqrt (A j j).re := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let R := CFC.sqrt A
  have hRR : Rᴴ * R = A := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self A hA.nonneg]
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
    simp only [col, conjTranspose_apply]
    exact (re_star_mul_self (R k idx)).symm
  calc ‖A i j‖ = ‖⟪col i, col j⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖col i‖ * ‖col j‖ := norm_inner_le_norm (col i) (col j)
    _ = Real.sqrt (A i i).re * Real.sqrt (A j j).re := by
      rw [← hnorm_sq i, ← hnorm_sq j, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

omit [DecidableEq ι] in
/-- Trace of the product of two PSD matrices has nonnegative real part. -/
theorem re_trace_mul_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re :=
  (Complex.nonneg_iff.mp (hA.trace_mul_nonneg hB)).1

end MatrixQuadraticHelpers

/-! ### 2×2 block matrices, 3-message QIP channels, and primal feasibility -/

section ChannelsAndPrimal

/-- The 2×2 block matrix `[[A₁, X], [Xᴴ, A₂]]` indexed by `Bool × ι`. -/
@[expose] def block2x2 {ι : Type*} (A₁ A₂ X : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ
  | (false, i), (false, j) => A₁ i j
  | (false, i), (true, j) => X i j
  | (true, i), (false, j) => Xᴴ i j
  | (true, i), (true, j) => A₂ i j

/-- Addition distributes entrywise across `block2x2`. -/
theorem block2x2_add {ι : Type*} (A₁ A₂ X B₁ B₂ Y : Matrix ι ι ℂ) :
    block2x2 (A₁ + B₁) (A₂ + B₂) (X + Y) = block2x2 A₁ A₂ X + block2x2 B₁ B₂ Y := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [block2x2]

/-- Real scalar multiplication pulls out of `block2x2`. -/
theorem block2x2_smul {ι : Type*} (r : ℝ) (A₁ A₂ X : Matrix ι ι ℂ) :
    block2x2 ((r : ℂ) • A₁) ((r : ℂ) • A₂) ((r : ℂ) • X) = (r : ℂ) • block2x2 A₁ A₂ X := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [block2x2]

/-- Zero blocks assemble to the zero matrix. -/
theorem block2x2_zero {ι : Type*} :
    block2x2 (0 : Matrix ι ι ℂ) 0 0 = 0 := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [block2x2]

/-- For vectors `v, w : ι → ℂ`, `[[v vᴴ, v wᴴ], [w vᴴ, w wᴴ]]` is positive semidefinite. -/
theorem posSemidef_block2x2_outer {ι : Type*} (v w : ι → ℂ) :
    (block2x2 (vecMulVec v (star v)) (vecMulVec w (star w)) (vecMulVec v (star w))).PosSemidef := by
  let z : Bool × ι → ℂ := fun p => if p.fst then w p.snd else v p.snd
  have heq : block2x2 (vecMulVec v (star v)) (vecMulVec w (star w)) (vecMulVec v (star w)) =
      vecMulVec z (star z) := by
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    cases b₁ <;> cases b₂ <;> simp [block2x2, vecMulVec_apply, conjTranspose_apply, z, mul_comm]
  rw [heq]
  exact posSemidef_vecMulVec_self_star z

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

omit [Fintype VReg] [Fintype MReg] in
/-- The accepting-subspace projector `P_acc ⊗ I_M` on `VReg × MReg`. -/
@[expose] def qip3AccProj (V : QIPVerifier 3 VReg MReg) :
    Matrix (VReg × MReg) (VReg × MReg) ℂ :=
  projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)

/-- The channel `Φ₁(σ) = Tr_M(V_0 (|v0⟩⟨v0| ⊗ σ) V_0ᴴ)` for a 3-message verifier `V`. -/
@[expose] noncomputable def qip3Channel1 (V : QIPVerifier 3 VReg MReg)
    (σ : Matrix MReg MReg ℂ) : Matrix VReg VReg ℂ :=
  partialTraceRight
    ((V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ) *
      (pureState (ket V.v0) ⊗ₖ σ) *
      (V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ)

/-- The channel `Φ₂(τ) = Tr_M(V_1ᴴ τ V_1)` for a 3-message verifier `V`. -/
@[expose] noncomputable def qip3Channel2 (V : QIPVerifier 3 VReg MReg)
    (τ : Matrix (VReg × MReg) (VReg × MReg) ℂ) : Matrix VReg VReg ℂ :=
  partialTraceRight
    ((V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ *
      τ *
      (V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ))

/-- `qip3Channel1 V` maps density matrices on `MReg` to density matrices on `VReg`. -/
theorem isDensityMatrix_qip3Channel1 (V : QIPVerifier 3 VReg MReg)
    {σ : Matrix MReg MReg ℂ} (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (qip3Channel1 V σ) :=
  (IsDensityMatrix.conj_unitary
    ⟨(posSemidef_pureState _).kronecker hσ.posSemidef, by
      rw [Matrix.trace_kronecker, trace_pureState, norm_ket, one_pow, Complex.ofReal_one,
        one_mul, hσ.trace_eq_one]⟩
    (V.step ⟨0, by decide⟩).property).partialTraceRight

/-- `qip3Channel2 V` maps density matrices on `VReg × MReg` to density matrices on `VReg`. -/
theorem isDensityMatrix_qip3Channel2 (V : QIPVerifier 3 VReg MReg)
    {τ : Matrix (VReg × MReg) (VReg × MReg) ℂ} (hτ : IsDensityMatrix τ) :
    IsDensityMatrix (qip3Channel2 V τ) := by
  have h := hτ.conj_unitary (star (V.step ⟨1, by decide⟩)).property
  have hst : ((star (V.step ⟨1, by decide⟩) : unitaryGroup (VReg × MReg) ℂ) :
      Matrix (VReg × MReg) (VReg × MReg) ℂ) =
      (V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ :=
    star_eq_conjTranspose (V.step ⟨1, by decide⟩).val
  rw [hst, conjTranspose_conjTranspose] at h
  exact h.partialTraceRight

/-- A density matrix on `VReg × MReg` supported on the verifier's accepting subspace `V.acc`. -/
structure IsAcceptingDensity (V : QIPVerifier 3 VReg MReg)
    (τ : Matrix (VReg × MReg) (VReg × MReg) ℂ) : Prop where
  /-- `τ` is a density matrix (positive semidefinite with unit trace). -/
  isDensityMatrix : IsDensityMatrix τ
  /-- `τ` is fixed under conjugation by the accepting-subspace projector `qip3AccProj V`. -/
  fixed_by_acc : qip3AccProj V * τ * qip3AccProj V = τ

/-- Image `K₁` of `qip3Channel1 V` on density matrices of `MReg`. -/
@[expose] def qip3StateSet1 (V : QIPVerifier 3 VReg MReg) : Set (Matrix VReg VReg ℂ) :=
  {ρ | ∃ σ : Matrix MReg MReg ℂ, IsDensityMatrix σ ∧ qip3Channel1 V σ = ρ}

/-- Image `K₂` of `qip3Channel2 V` on accepting density matrices of `VReg × MReg`. -/
@[expose] def qip3StateSet2 (V : QIPVerifier 3 VReg MReg) : Set (Matrix VReg VReg ℂ) :=
  {ρ | ∃ τ : Matrix (VReg × MReg) (VReg × MReg) ℂ, IsAcceptingDensity V τ ∧ qip3Channel2 V τ = ρ}

/-- Projection of a prover's final state onto the verifier's accepting subspace `V.acc`. -/
@[expose] noncomputable def acceptingFinalVec {PReg : Type*} [Fintype PReg] [DecidableEq PReg]
    {V : QIPVerifier 3 VReg MReg} (P : UnitaryProver V PReg) :
    EuclideanSpace ℂ ((VReg × MReg) × PReg) :=
  WithLp.toLp 2 fun ((v, m), p) => if v ∈ V.acc then P.finalState.ofLp ((v, m), p) else 0

/-- Squared norm of `acceptingFinalVec P` equals `P.acceptProb`. -/
theorem norm_sq_acceptingFinalVec {PReg : Type*} [Fintype PReg] [DecidableEq PReg]
    {V : QIPVerifier 3 VReg MReg} (P : UnitaryProver V PReg) :
    ‖acceptingFinalVec P‖ ^ 2 = P.acceptProb := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold UnitaryProver.acceptProb acceptProbVec measureProb
  rw [Finset.sum_filter]
  refine sum_congr rfl fun ((v, m), p) _ => ?_
  dsimp only [acceptingFinalVec]
  split_ifs <;> simp

/-- Embed a bipartite vector `u` on `ι × α` into `ι × β` by padding an ancilla `γ` in basis state
`c` along an equivalence `e : β ≃ α × γ`. -/
private noncomputable def padRightAncilla {ι α β γ : Type*} [DecidableEq γ]
    (e : β ≃ α × γ) (c : γ) (u : EuclideanSpace ℂ (ι × α)) : EuclideanSpace ℂ (ι × β) :=
  WithLp.toLp 2 fun (v, b) => if (e b).snd = c then u.ofLp (v, (e b).fst) else 0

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

/-- Joint state `(V_0 ⊗ I_Anc) (|v0⟩ ⊗ init)` after the verifier's first unitary. -/
private noncomputable def qip3InitJoint {Anc : Type*} [Fintype Anc] [DecidableEq Anc]
    (V : QIPVerifier 3 VReg MReg) (init : EuclideanSpace ℂ (MReg × Anc)) :
    EuclideanSpace ℂ ((VReg × MReg) × Anc) :=
  unitaryEquiv (unitaryLeft (V.step ⟨0, by decide⟩))
    (reindexVec (Equiv.prodAssoc VReg MReg Anc).symm (prodState (ket V.v0) init))

private theorem partialTraceRight_qip3_initStep {Anc : Type*} [Fintype Anc] [DecidableEq Anc]
    (V : QIPVerifier 3 VReg MReg) (σ : Matrix MReg MReg ℂ)
    (init : EuclideanSpace ℂ (MReg × Anc))
    (hinit : partialTraceRight (pureState init) = σ) :
    partialTraceRight (pureState (reindexVec (Equiv.prodAssoc VReg MReg Anc)
        (qip3InitJoint V init))) =
      qip3Channel1 V σ := by
  have hpt : partialTraceRight (pureState (qip3InitJoint V init)) =
      (V.step ⟨0, by decide⟩ : Matrix _ _ ℂ) * (pureState (ket V.v0) ⊗ₖ σ) *
        (V.step ⟨0, by decide⟩ : Matrix _ _ ℂ)ᴴ := by
    unfold qip3InitJoint
    rw [unitaryEquiv_pureState, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
      conjTranspose_kronecker, conjTranspose_one, partialTraceRight_mul_kronecker_one,
      partialTraceRight_kronecker_one_mul]
    congr 2
    ext ⟨v₁, m₁⟩ ⟨v₂, m₂⟩
    have hpt_init := congrFun (congrFun hinit m₁) m₂
    simp only [partialTraceRight_apply, pureState_apply, reindexVec_apply, prodState_apply,
      kroneckerMap_apply, Equiv.symm_symm, Equiv.prodAssoc_apply] at hpt_init ⊢
    rw [← hpt_init]
    sum_ring [star_mul']
  ext v₁ v₂
  have hre :
      partialTraceRight
        (pureState (reindexVec (Equiv.prodAssoc VReg MReg Anc) (qip3InitJoint V init))) v₁ v₂ =
      partialTraceRight (partialTraceRight (pureState (qip3InitJoint V init))) v₁ v₂ := by
    simp only [partialTraceRight_apply, pureState_apply, reindexVec_apply,
      Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type]
  rw [hre, hpt]
  rfl

private theorem partialTraceRight_qip3_finalInvStep {Anc : Type*} [Fintype Anc] [DecidableEq Anc]
    (V : QIPVerifier 3 VReg MReg) (τ : Matrix (VReg × MReg) (VReg × MReg) ℂ)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × Anc))
    (hψ : partialTraceRight (pureState ψ) = τ) :
    partialTraceRight (pureState (reindexVec (Equiv.prodAssoc VReg MReg Anc)
        (unitaryEquiv (unitaryLeft (star (V.step ⟨1, by decide⟩))) ψ))) =
      qip3Channel2 V τ := by
  have hpt :
      partialTraceRight (pureState
        (unitaryEquiv (unitaryLeft (star (V.step ⟨1, by decide⟩))) ψ)) =
      (V.step ⟨1, by decide⟩ : Matrix _ _ ℂ)ᴴ * τ * (V.step ⟨1, by decide⟩ : Matrix _ _ ℂ) := by
    have hstar : ((star (V.step ⟨1, by decide⟩) : unitaryGroup (VReg × MReg) ℂ) :
        Matrix (VReg × MReg) (VReg × MReg) ℂ) =
        (V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ :=
      star_eq_conjTranspose (V.step ⟨1, by decide⟩).val
    rw [unitaryEquiv_pureState, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
      conjTranspose_kronecker, conjTranspose_one, partialTraceRight_mul_kronecker_one,
      partialTraceRight_kronecker_one_mul, hstar, conjTranspose_conjTranspose, hψ]
  ext v₁ v₂
  have hre :
      partialTraceRight (pureState (reindexVec (Equiv.prodAssoc VReg MReg Anc)
        (unitaryEquiv (unitaryLeft (star (V.step ⟨1, by decide⟩))) ψ))) v₁ v₂ =
      partialTraceRight (partialTraceRight (pureState
        (unitaryEquiv (unitaryLeft (star (V.step ⟨1, by decide⟩))) ψ))) v₁ v₂ := by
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
  let R := CFC.sqrt (block2x2 ρ₁ ρ₂ X)
  have hRR : R * Rᴴ = block2x2 ρ₁ ρ₂ X := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ hblk.nonneg]
  refine ⟨WithLp.toLp 2 fun (v, k) => R (false, v) k,
    WithLp.toLp 2 fun (v, k) => R (true, v) k, ?_, ?_, ?_⟩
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
    (hτ_acc : qip3AccProj V * τ * qip3AccProj V = τ)
    {ψτ : EuclideanSpace ℂ ((VReg × MReg) × Anc)} (hψτ_norm : ‖ψτ‖ = 1)
    (hψτ_pt : partialTraceRight (pureState ψτ) = τ) :
    ‖⟪ψτ, P.finalState⟫_ℂ‖ ≤ Real.sqrt P.acceptProb := by
  have hacc_inner : ⟪ψτ, acceptingFinalVec P⟫_ℂ = ⟪ψτ, P.finalState⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, acceptingFinalVec]
    refine sum_congr rfl fun ((v, m), r) _ => ?_
    by_cases hv : v ∈ V.acc
    · simp [hv]
    · simp only [hv, ↓reduceIte, zero_mul]
      have hdiag : τ (v, m) (v, m) = 0 := by
        have h := congrFun (congrFun hτ_acc (v, m)) (v, m)
        simp only [qip3AccProj, Matrix.mul_apply, kroneckerMap_apply, projSubset, diagonal_apply,
          Matrix.one_apply, hv, ↓reduceIte, zero_mul, ite_self, Finset.sum_const_zero] at h
        exact h.symm
      have hsum0 : ∑ r' : Anc, ‖ψτ.ofLp ((v, m), r')‖ ^ 2 = 0 := by
        have h := congrFun (congrFun hψτ_pt (v, m)) (v, m)
        rw [hdiag] at h
        simp only [partialTraceRight_apply, pureState_apply, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum] at h
        exact Complex.ofReal_eq_zero.mp h
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 r (mem_univ _)
      simp [norm_eq_zero.mp (sq_eq_zero_iff.mp h0)]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) ψτ (acceptingFinalVec P)
  rw [hacc_inner, hψτ_norm, one_mul] at hcs
  exact hcs.trans (by rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_acceptingFinalVec])

/-- **Primal feasibility bound**: if `qipUnitaryValue V ≤ s`, then any PSD block matrix
`[[ρ₁, X], [Xᴴ, ρ₂]]` with `ρ₁ ∈ K₁` and `ρ₂ ∈ K₂` satisfies `Re Tr(X) ≤ √s`. -/
theorem re_trace_le_sqrt_of_block_posSemidef (V : QIPVerifier 3 VReg MReg)
    {s : ℝ} (hs : qipUnitaryValue V ≤ s)
    {ρ₁ ρ₂ X : Matrix VReg VReg ℂ}
    (hρ₁ : ρ₁ ∈ qip3StateSet1 V) (hρ₂ : ρ₂ ∈ qip3StateSet2 V)
    (hblk : (block2x2 ρ₁ ρ₂ X).PosSemidef) :
    X.trace.re ≤ Real.sqrt s := by
  -- Extract purifications of `σ`, `τ`, and the coupled block matrix `[[ρ₁, X], [Xᴴ, ρ₂]]`.
  obtain ⟨σ, hσ, rfl⟩ := hρ₁
  obtain ⟨τ, ⟨hτ, hτ_acc⟩, rfl⟩ := hρ₂
  obtain ⟨u₁, u₂, hu₁_pt, hu₂_pt, hu_inner⟩ := block2x2_purification hblk
  obtain ⟨ψσ, hψσ_norm, hψσ_pt⟩ := exists_purification hσ
  obtain ⟨ψτ, hψτ_norm, hψτ_pt⟩ := exists_purification hτ
  -- Embed all purifications into a common prover ancilla register `Anc`.
  let Anc := (Bool × VReg) × MReg × (VReg × MReg)
  let q0 : Bool × VReg := (false, V.v0)
  let p0 : Anc := (q0, V.m0, (V.v0, V.m0))
  have : Nonempty Anc := ⟨p0⟩
  let eU : MReg × Anc ≃ (Bool × VReg) × (MReg × MReg × (VReg × MReg)) :=
    { toFun := fun (m, (q, m', vm)) => (q, (m, m', vm))
      invFun := fun (q, (m, m', vm)) => (m, (q, m', vm))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e1 : Anc ≃ MReg × ((Bool × VReg) × (VReg × MReg)) :=
    { toFun := fun (q, m, vm) => (m, (q, vm))
      invFun := fun (m, (q, vm)) => (q, m, vm)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : Anc ≃ (VReg × MReg) × ((Bool × VReg) × MReg) :=
    { toFun := fun (q, m, vm) => (vm, (q, m))
      invFun := fun (vm, (q, m)) => (q, m, vm)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let embedU := padRightAncilla (ι := VReg) eU (V.m0, V.m0, (V.v0, V.m0))
  let init₁ : EuclideanSpace ℂ (MReg × Anc) := padRightAncilla e1 (q0, (V.v0, V.m0)) ψσ
  let ψτ_emb : EuclideanSpace ℂ ((VReg × MReg) × Anc) := padRightAncilla e2 (q0, V.m0) ψτ
  let φ₁_joint := qip3InitJoint V init₁
  let φ₁ := reindexVec (Equiv.prodAssoc VReg MReg Anc) φ₁_joint
  let φ₂_joint : EuclideanSpace ℂ ((VReg × MReg) × Anc) :=
    unitaryEquiv (unitaryLeft (star (V.step ⟨1, by decide⟩))) ψτ_emb
  let φ₂ := reindexVec (Equiv.prodAssoc VReg MReg Anc) φ₂_joint
  -- Align the round-1 and round-2 purifications on `MReg × Anc` via local unitaries `U₁, U₂`.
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
  -- Assemble the unitary prover with turn `U₂ * U₁` and compute its overlap with `ψτ_emb`.
  let P : UnitaryProver V Anc :=
    { p0 := p0
      initState := init₁
      norm_initState := by rw [norm_padRightAncilla, hψσ_norm]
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
    have hkron : kronUnitary (1 : unitaryGroup VReg ℂ) (U₂ * U₁) =
        kronUnitary (1 : unitaryGroup VReg ℂ) U₂ * kronUnitary 1 U₁ := by
      rw [← kronUnitary_mul, mul_one]
    calc ⟪ψτ_emb, P.finalState⟫_ℂ
        = ⟪φ₂_joint, unitaryEquiv (unitaryRight (U₂ * U₁)) φ₁_joint⟫_ℂ := hadj
      _ = ⟪φ₂, unitaryEquiv (kronUnitary (1 : unitaryGroup VReg ℂ) (U₂ * U₁)) φ₁⟫_ℂ := hre_inner
      _ = ⟪φ₂, unitaryEquiv
            (kronUnitary (1 : unitaryGroup VReg ℂ) U₂ * kronUnitary 1 U₁) φ₁⟫_ℂ := by
          rw [hkron]
      _ = ⟪embedU u₂, embedU u₁⟫_ℂ := by
          rw [unitaryEquiv_mul, hU₁, ← hU₂, LinearIsometryEquiv.inner_map_map]
      _ = X.trace := by rw [inner_padRightAncilla, hu_inner]
  have hle := norm_inner_le_sqrt_acceptProb V P hτ_acc (ψτ := ψτ_emb)
    (by rw [norm_padRightAncilla, hψτ_norm])
    (by rw [partialTraceRight_padRightAncilla, hψτ_pt])
  rw [hP_inner] at hle
  exact ((Complex.re_le_norm X.trace).trans hle).trans
    (Real.sqrt_le_sqrt ((acceptProb_le_qipUnitaryValue V P).trans hs))

end ChannelsAndPrimal

end Cslib.Quantum
