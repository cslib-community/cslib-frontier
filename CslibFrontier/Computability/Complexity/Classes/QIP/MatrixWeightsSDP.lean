/-
Copyright (c) 2026 Karn Seth, Johannes Bausch, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.QIP.Amplification.PrimalChannels
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.MMWU
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Multiplicative Weights SDP Separation for 3-Message `QIP`

This module formalizes the primal Matrix Multiplicative Weights Update (MMWU) semidefinite-program
separation for finite-dimensional 3-message quantum interactive proof verifiers
(`QIPVerifier 3 VReg MReg`), following the Jain–Ji–Upadhyay–Watrous / Watrous minimax SDP
framework ([Watrous2008], [Watrous2018], [KitaevWatrous2000], [AroraHazanKale2012]).

## Scope

This module proves the **single-instance, finite-dimensional** `QIPVerifier 3 VReg MReg`
equivalence and MMWU decision separation:

* `Cslib.Quantum.exists_feasible_of_prover` maps any `UnitaryProver V PReg` to a primal density
  pair `(ξ, σ)` on `(VReg × MReg)` and `MReg` satisfying `partialTraceRight ξ = qip3Channel1 V σ`
  and `(qip3AcceptOp V * ξ).trace.re = P.acceptProb`.
* `Cslib.Quantum.exists_prover_of_nearFeasible`,
  `Cslib.Quantum.sqrt_qipUnitaryValue_ge_of_nearFeasible`, and
  `Cslib.Quantum.not_nearFeasible_of_qipUnitaryValue_le` prove via `exists_purification` and
  `exists_localUnitary_norm_sub_sq_le_traceNorm` that any pair `(ξ, σ)` with
  `γ ≤ (qip3AcceptOp V * ξ).trace.re` and
  `Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 V σ) ≤ η` yields a unitary prover achieving
  `√γ ≤ √(qipUnitaryValue V) + √η` (with `PReg = MReg × (VReg × MReg)`).
* `Cslib.Quantum.qip3MMWU_separates` and `Cslib.Quantum.qip3ExactMMWU_separates` separate
  `c ≤ qipUnitaryValue V` from `qipUnitaryValue V ≤ s` (`0 ≤ s < c ≤ 1`) in
  `T = qip3MMWURounds VReg MReg c s = O(log (|VReg| * |MReg|²) / (c - s)⁴)` MMWU steps using
  both exact matrix exponentials and any `η`-accurate Hermitian matrix-exponential oracle within
  `η ≤ qip3MMWUTol VReg MReg c s = ((c - s)² / 1536) * exp (-((c - s)² / 512) * T)`.

Bridging uniform `UniformInteractiveVerifier` families to `QIPVerifier 3` with completeness
amplification and constructing `NC`/`PolySpace` truncated matrix-exponential approximants remain
separate follow-up steps toward uniform `QIP ⊆ PSPACE`.
-/

public section

open Finset Matrix Cslib.Matrix.MMWU
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Cslib.Quantum

/-! ### Primal SDP Operators and Adjoint Identities -/

section PrimalOperators

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- Effective acceptance observable `V₁ᴴ (Π_acc ⊗ I_M) V₁` acting on the pre-final joint
register `VReg × MReg` of a 3-message verifier `V`. -/
@[expose] noncomputable def qip3AcceptOp (V : QIPVerifier 3 VReg MReg) :
    Matrix (VReg × MReg) (VReg × MReg) ℂ :=
  (V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ * qip3AccProj V *
    (V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)

/-- Adjoint of `qip3Channel1 V`, mapping Hermitian operators on `VReg` to Hermitian operators on
`MReg` via `Φ₁ᴴ(Y) = ⟨v₀| V₀ᴴ (Y ⊗ I_M) V₀ |v₀⟩`. -/
@[expose] noncomputable def qip3InitChannelAdjoint (V : QIPVerifier 3 VReg MReg)
    (Y : Matrix VReg VReg ℂ) : Matrix MReg MReg ℂ :=
  ((V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ *
      (Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) *
      (V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)).submatrix
    (Prod.mk V.v0) (Prod.mk V.v0)

private theorem isHermitian_kronecker {α β : Type*}
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).IsHermitian := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  have h1 : star (A i' i) = A i i' := congr_fun (congr_fun hA.eq i) i'
  have h2 : star (B k' k) = B k k' := congr_fun (congr_fun hB.eq k) k'
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul', h1, h2]

/-- `qip3AcceptOp V` is Hermitian. -/
theorem isHermitian_qip3AcceptOp (V : QIPVerifier 3 VReg MReg) :
    (qip3AcceptOp V).IsHermitian := by
  let V₁ : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨1, by decide⟩
  have hP : (qip3AccProj V).IsHermitian :=
    isHermitian_kronecker (isHermitian_projSubset V.acc) isHermitian_one
  change (V₁ᴴ * qip3AccProj V * V₁)ᴴ = V₁ᴴ * qip3AccProj V * V₁
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hP.eq, Matrix.mul_assoc]

/-- `qip3AcceptOp V` has `L2Operator` norm at most `1`. -/
theorem l2_opNorm_qip3AcceptOp_le_one (V : QIPVerifier 3 VReg MReg) :
    ‖qip3AcceptOp V‖ ≤ 1 := by
  let V₁ : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨1, by decide⟩
  have hV₁ : V₁ᴴ * V₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp (V.step ⟨1, by decide⟩).property
  have hP_pos : (qip3AccProj V).PosSemidef := by
    have hdiag : (projSubset V.acc).PosSemidef :=
      Matrix.PosSemidef.diagonal fun v => by by_cases hv : v ∈ V.acc <;> simp [hv]
    simpa only [qip3AccProj] using hdiag.kronecker Matrix.PosSemidef.one
  have hP_le : (1 - qip3AccProj V).PosSemidef := by
    have hsub_pos : (1 - projSubset V.acc).PosSemidef := by
      have h1 : (1 - projSubset V.acc : Matrix VReg VReg ℂ) =
          diagonal fun v => if v ∈ V.acc then (0 : ℂ) else 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases hi : i ∈ V.acc <;> simp [projSubset, hi]
        · simp [projSubset, hij]
      rw [h1]
      exact Matrix.PosSemidef.diagonal fun v => by by_cases hv : v ∈ V.acc <;> simp [hv]
    have hkr_eq : (1 - projSubset V.acc) ⊗ₖ (1 : Matrix MReg MReg ℂ) = 1 - qip3AccProj V := by
      ext ⟨v, m⟩ ⟨v', m'⟩
      by_cases hv : v = v' <;> by_cases hm : m = m' <;>
        simp [qip3AccProj, projSubset, Matrix.kroneckerMap_apply, hv, hm]
    exact hkr_eq ▸ hsub_pos.kronecker Matrix.PosSemidef.one
  have hlo : -((1 : ℝ) • (1 : Matrix (VReg × MReg) (VReg × MReg) ℂ)) ≤ qip3AcceptOp V := by
    rw [Matrix.le_iff, sub_neg_eq_add, one_smul]
    have hpsd : (V₁ᴴ * qip3AccProj V * V₁).PosSemidef := by
      simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
        hP_pos.conjTranspose_mul_mul_same V₁
    simpa only [qip3AcceptOp] using hpsd.add Matrix.PosSemidef.one
  have hhi : qip3AcceptOp V ≤ (1 : ℝ) • (1 : Matrix (VReg × MReg) (VReg × MReg) ℂ) := by
    rw [Matrix.le_iff, one_smul]
    have hconj : V₁ᴴ * (1 - qip3AccProj V) * V₁ = 1 - qip3AcceptOp V := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV₁, qip3AcceptOp]
    rw [← hconj]
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
      hP_le.conjTranspose_mul_mul_same V₁
  exact (l2_opNorm_le_iff_loewner (isHermitian_qip3AcceptOp V) zero_le_one).mpr ⟨hlo, hhi⟩

/-- `qip3InitChannelAdjoint V Y` is Hermitian whenever `Y` is Hermitian. -/
theorem isHermitian_qip3InitChannelAdjoint (V : QIPVerifier 3 VReg MReg) {Y : Matrix VReg VReg ℂ}
    (hY : Y.IsHermitian) : (qip3InitChannelAdjoint V Y).IsHermitian := by
  let V₀ : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨0, by decide⟩
  have hY1 : (Y ⊗ₖ (1 : Matrix MReg MReg ℂ)).IsHermitian :=
    isHermitian_kronecker hY isHermitian_one
  have hmid : (V₀ᴴ * (Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) * V₀).IsHermitian := by
    change (V₀ᴴ * (Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) * V₀)ᴴ = _
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hY1.eq, Matrix.mul_assoc]
  exact hmid.submatrix (Prod.mk V.v0)

/-- `qip3InitChannelAdjoint V` is a contraction on Hermitian matrices: `‖Y‖ ≤ 1 → ‖Φ₁ᴴ(Y)‖ ≤ 1`. -/
theorem l2_opNorm_qip3InitChannelAdjoint_le_one (V : QIPVerifier 3 VReg MReg)
    {Y : Matrix VReg VReg ℂ} (hY : Y.IsHermitian) (hYn : ‖Y‖ ≤ 1) :
    ‖qip3InitChannelAdjoint V Y‖ ≤ 1 := by
  let V₀ : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨0, by decide⟩
  have hV₀ : V₀ᴴ * V₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp (V.step ⟨0, by decide⟩).property
  obtain ⟨hY_lo, hY_hi⟩ := (l2_opNorm_le_iff_loewner hY zero_le_one).mp hYn
  rw [Matrix.le_iff, one_smul] at hY_lo hY_hi
  have hsub_one : (1 : Matrix (VReg × MReg) (VReg × MReg) ℂ).submatrix
      (Prod.mk V.v0) (Prod.mk V.v0) = (1 : Matrix MReg MReg ℂ) := by
    ext i j
    simp [Matrix.one_apply]
  have hlo : -((1 : ℝ) • (1 : Matrix MReg MReg ℂ)) ≤ qip3InitChannelAdjoint V Y := by
    rw [Matrix.le_iff, sub_neg_eq_add, one_smul]
    have hYp : (Y + 1).PosSemidef := by simpa only [sub_neg_eq_add] using hY_lo
    have hkr_add : (Y + 1) ⊗ₖ (1 : Matrix MReg MReg ℂ) = (Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) + 1 := by
      ext ⟨v, m⟩ ⟨v', m'⟩
      by_cases hv : v = v' <;> by_cases hm : m = m' <;> simp [Matrix.kroneckerMap_apply, hv, hm]
    have hpsd1 : ((Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) + 1).PosSemidef :=
      hkr_add ▸ hYp.kronecker Matrix.PosSemidef.one
    have hconj : V₀ᴴ * ((Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) + 1) * V₀ =
        (V₀ᴴ * (Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) * V₀) + 1 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hV₀]
    have hpsd2 := hpsd1.conjTranspose_mul_mul_same V₀
    rw [hconj] at hpsd2
    have hsub : (qip3InitChannelAdjoint V Y +
        (1 : Matrix (VReg × MReg) (VReg × MReg) ℂ).submatrix (Prod.mk V.v0)
          (Prod.mk V.v0)).PosSemidef := hpsd2.submatrix (Prod.mk V.v0)
    rw [hsub_one] at hsub
    exact hsub
  have hhi : qip3InitChannelAdjoint V Y ≤ (1 : ℝ) • (1 : Matrix MReg MReg ℂ) := by
    rw [Matrix.le_iff, one_smul]
    have hkr_sub : (1 - Y) ⊗ₖ (1 : Matrix MReg MReg ℂ) = 1 - (Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) := by
      ext ⟨v, m⟩ ⟨v', m'⟩
      by_cases hv : v = v' <;> by_cases hm : m = m' <;> simp [Matrix.kroneckerMap_apply, hv, hm]
    have hpsd1 : (1 - (Y ⊗ₖ (1 : Matrix MReg MReg ℂ))).PosSemidef :=
      hkr_sub ▸ hY_hi.kronecker Matrix.PosSemidef.one
    have hconj : V₀ᴴ * (1 - (Y ⊗ₖ (1 : Matrix MReg MReg ℂ))) * V₀ =
        1 - (V₀ᴴ * (Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) * V₀) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV₀]
    have hpsd2 := hpsd1.conjTranspose_mul_mul_same V₀
    rw [hconj] at hpsd2
    have hsub : ((1 : Matrix (VReg × MReg) (VReg × MReg) ℂ).submatrix (Prod.mk V.v0)
        (Prod.mk V.v0) - qip3InitChannelAdjoint V Y).PosSemidef :=
      hpsd2.submatrix (Prod.mk V.v0)
    rw [hsub_one] at hsub
    exact hsub
  exact (l2_opNorm_le_iff_loewner (isHermitian_qip3InitChannelAdjoint V hY) zero_le_one).mpr
    ⟨hlo, hhi⟩

private theorem trace_mul_pureState_ket_kronecker {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (M : Matrix (α × β) (α × β) ℂ) (a₀ : α) (σ : Matrix β β ℂ) :
    (M * (pureState (ket a₀) ⊗ₖ σ)).trace =
      (M.submatrix (Prod.mk a₀) (Prod.mk a₀) * σ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, pureState_apply, ket_apply, Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single a₀]
  · simp only [↓reduceIte, star_one]
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ a₀) h

/-- Trace duality `Tr(Φ₁ᴴ(Y) σ) = Tr(Y Φ₁(σ))`. -/
theorem trace_qip3InitChannelAdjoint_mul (V : QIPVerifier 3 VReg MReg)
    (Y : Matrix VReg VReg ℂ) (σ : Matrix MReg MReg ℂ) :
    (qip3InitChannelAdjoint V Y * σ).trace = (Y * qip3Channel1 V σ).trace := by
  let V₀ : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨0, by decide⟩
  calc (qip3InitChannelAdjoint V Y * σ).trace
      = ((V₀ᴴ * (Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) * V₀) * (pureState (ket V.v0) ⊗ₖ σ)).trace := by
          symm
          exact trace_mul_pureState_ket_kronecker _ V.v0 σ
    _ = ((Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) * (V₀ * (pureState (ket V.v0) ⊗ₖ σ) * V₀ᴴ)).trace := by
          rw [Matrix.mul_assoc V₀ᴴ, Matrix.mul_assoc V₀ᴴ, Matrix.trace_mul_comm V₀ᴴ]
          simp only [Matrix.mul_assoc]
    _ = (Y * qip3Channel1 V σ).trace := trace_kronecker_one_mul Y _

end PrimalOperators

/-! ### Exact Primal SDP Characterization of `qipUnitaryValue` -/

section PrimalEquivalence

variable {VReg MReg PReg : Type*} [Fintype VReg] [DecidableEq VReg]
  [Fintype MReg] [DecidableEq MReg] [Fintype PReg] [DecidableEq PReg]

omit [DecidableEq VReg] in
private theorem partialTraceRight_kronecker_conj {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (U : Matrix ι ι ℂ) (A : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight ((U ⊗ₖ (1 : Matrix κ κ ℂ)) * A * (U ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) =
      U * partialTraceRight A * Uᴴ := by
  have hct : (U ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ = Uᴴ ⊗ₖ (1 : Matrix κ κ ℂ) := by
    ext ⟨i, k⟩ ⟨i', k'⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
  rw [hct, partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul]

omit [Fintype VReg] in
private theorem partialTraceRight_partialTraceRight_eq {ι κ τ : Type*}
    [Fintype κ] [Fintype τ] (ρ : Matrix ((ι × κ) × τ) ((ι × κ) × τ) ℂ) :
    partialTraceRight (partialTraceRight ρ) =
      partialTraceRight (ρ.submatrix (Equiv.prodAssoc ι κ τ).symm
        (Equiv.prodAssoc ι κ τ).symm) := by
  ext i₁ i₂
  simp only [partialTraceRight_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply]
  rw [Fintype.sum_prod_type]

omit [Fintype PReg] [DecidableEq PReg] in
private theorem pureState_reindexVec' {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (ψ : EuclideanSpace ℂ ι) :
    pureState (reindexVec e ψ) = (pureState ψ).submatrix e.symm e.symm := by
  ext k k'
  simp only [pureState_apply, reindexVec_apply, Matrix.submatrix_apply]

private theorem qip3_acceptOp_eq (V : QIPVerifier 3 VReg MReg)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    acceptProbVec V.acc (unitaryEquiv (unitaryLeft (V.step ⟨1, by decide⟩)) ψ) =
      (qip3AcceptOp V * partialTraceRight (pureState ψ)).trace.re := by
  rw [← acceptProbDensity_pureState, unitaryEquiv_pureState]
  let V₁ : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨1, by decide⟩
  have hL : (unitaryLeft (τ := PReg) (V.step ⟨1, by decide⟩) :
      Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ) =
      V₁ ⊗ₖ (1 : Matrix PReg PReg ℂ) := rfl
  unfold acceptProbDensity
  rw [hL, trace_kronecker_one_mul, partialTraceRight_kronecker_conj]
  congr 1
  calc (qip3AccProj V * (V₁ * partialTraceRight (pureState ψ) * V₁ᴴ)).trace
      = ((qip3AccProj V * V₁ * partialTraceRight (pureState ψ)) * V₁ᴴ).trace := by
          simp only [Matrix.mul_assoc]
    _ = (V₁ᴴ * (qip3AccProj V * V₁ * partialTraceRight (pureState ψ))).trace :=
          Matrix.trace_mul_comm _ V₁ᴴ
    _ = (qip3AcceptOp V * partialTraceRight (pureState ψ)).trace := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
          rfl

private theorem partialTraceRight_initVec (V : QIPVerifier 3 VReg MReg)
    (P : UnitaryProver V PReg) :
    partialTraceRight (pureState P.initVec) =
      pureState (ket V.v0) ⊗ₖ partialTraceRight (pureState P.initState) := by
  ext ⟨v₁, m₁⟩ ⟨v₂, m₂⟩
  simp only [UnitaryProver.initVec, show (3 : ℕ) % 2 = 1 by decide, ↓reduceIte,
    partialTraceRight_apply, pureState_apply, reindexVec_apply, Equiv.symm_symm,
    prodState_apply, kroneckerMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Equiv.prodAssoc_apply, star_mul']
  ring

private theorem partialTraceRight_stateAfter_zero (V : QIPVerifier 3 VReg MReg)
    (P : UnitaryProver V PReg) :
    partialTraceRight (pureState (P.stateAfter 0 (by decide))) =
      (V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ) *
        (pureState (ket V.v0) ⊗ₖ partialTraceRight (pureState P.initState)) *
        (V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ := by
  have hψ₀_eq : pureState (P.stateAfter 0 (by decide)) =
      ((V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ) ⊗ₖ
        (1 : Matrix PReg PReg ℂ)) * pureState P.initVec *
      ((V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ) ⊗ₖ
        (1 : Matrix PReg PReg ℂ))ᴴ := by
    simpa only [UnitaryProver.stateAfter, unitaryLeft, kronUnitary, OneMemClass.coe_one] using
      unitaryEquiv_pureState (unitaryLeft (τ := PReg) (V.step ⟨0, by decide⟩)) P.initVec
  rw [hψ₀_eq, partialTraceRight_kronecker_conj, partialTraceRight_initVec]

/-- Every `UnitaryProver V PReg` yields a feasible primal SDP pair `(ξ, σ)` with
`partialTraceRight ξ = qip3Channel1 V σ` and `(qip3AcceptOp V * ξ).trace.re = P.acceptProb`. -/
theorem exists_feasible_of_prover (V : QIPVerifier 3 VReg MReg) (P : UnitaryProver V PReg) :
    ∃ (ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ) (σ : Matrix MReg MReg ℂ),
      IsDensityMatrix ξ ∧ IsDensityMatrix σ ∧
        partialTraceRight ξ = qip3Channel1 V σ ∧
        (qip3AcceptOp V * ξ).trace.re = P.acceptProb := by
  let ψ₀ : EuclideanSpace ℂ ((VReg × MReg) × PReg) := P.stateAfter 0 (by decide)
  let ψ₁ : EuclideanSpace ℂ ((VReg × MReg) × PReg) :=
    unitaryEquiv (unitaryRight (P.turn ⟨0, by decide⟩)) ψ₀
  let ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ := partialTraceRight (pureState ψ₁)
  let σ : Matrix MReg MReg ℂ := partialTraceRight (pureState P.initState)
  have hψ₁_norm : ‖ψ₁‖ = 1 := by
    simpa only [ψ₁, LinearIsometryEquiv.norm_map] using P.norm_stateAfter 0 (by decide)
  refine ⟨ξ, σ, (isDensityMatrix_pureState hψ₁_norm).partialTraceRight,
    (isDensityMatrix_pureState P.norm_initState).partialTraceRight, ?_, ?_⟩
  · let e : (VReg × MReg) × PReg ≃ VReg × (MReg × PReg) := Equiv.prodAssoc VReg MReg PReg
    let U : unitaryGroup (MReg × PReg) ℂ := P.turn ⟨0, by decide⟩
    have hU : (U : Matrix (MReg × PReg) (MReg × PReg) ℂ)ᴴ *
        (U : Matrix (MReg × PReg) (MReg × PReg) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.property
    have hR : ((unitaryRight (ι := VReg) U :
        Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ)).submatrix e.symm e.symm =
        (1 : Matrix VReg VReg ℂ) ⊗ₖ (U : Matrix (MReg × PReg) (MReg × PReg) ℂ) := by
      ext ⟨v, mp⟩ ⟨v', mp'⟩
      simp [unitaryRight, reindexUnitary, kronUnitary, e, Matrix.submatrix_apply]
    have hR_ct : ((unitaryRight (ι := VReg) U :
        Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ)ᴴ).submatrix e.symm e.symm =
        ((1 : Matrix VReg VReg ℂ) ⊗ₖ
          (U : Matrix (MReg × PReg) (MReg × PReg) ℂ))ᴴ := by
      ext ⟨v, mp⟩ ⟨v', mp'⟩
      simp [unitaryRight, reindexUnitary, kronUnitary, e, Matrix.submatrix_apply]
    have hsub_mul (A B : Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ) :
        (A * B).submatrix e.symm e.symm =
          A.submatrix e.symm e.symm * B.submatrix e.symm e.symm := by
      simpa only [Equiv.apply_symm_apply] using
        (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm
    have hψ₁_re : partialTraceRight ξ = partialTraceRight (partialTraceRight (pureState ψ₀)) := by
      rw [show ξ = partialTraceRight (pureState ψ₁) from rfl,
        partialTraceRight_partialTraceRight_eq]
      rw [show pureState ψ₁ = _ from unitaryEquiv_pureState _ _]
      rw [hsub_mul, hsub_mul, hR, hR_ct]
      have hkraus := partialTraceRight_kraus (ι := VReg) (Finset.univ : Finset Unit)
        (fun _ => (U : Matrix (MReg × PReg) (MReg × PReg) ℂ))
        (by simpa only [Finset.univ_unique, Finset.sum_singleton] using hU)
        ((pureState ψ₀).submatrix e.symm e.symm)
      simp only [Finset.univ_unique, Finset.sum_singleton] at hkraus
      rw [hkraus, ← partialTraceRight_partialTraceRight_eq]
    rw [hψ₁_re, show partialTraceRight (pureState ψ₀) = _ from
      partialTraceRight_stateAfter_zero V P]
    rfl
  · symm
    have hfinal : P.finalState = unitaryEquiv (unitaryLeft (V.step ⟨1, by decide⟩)) ψ₁ := rfl
    rw [UnitaryProver.acceptProb, hfinal, qip3_acceptOp_eq]

private theorem sum_ket_mul_ket_star {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    ∑ a : α, (ket a₀).ofLp a * star ((ket a₀).ofLp a) = 1 := by
  simp only [ket_apply, mul_one, ite_mul, zero_mul, star_one, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private theorem partialTraceRight_pad_initState {φσ : EuclideanSpace ℂ (MReg × MReg)}
    {σ : Matrix MReg MReg ℂ} (hσ : partialTraceRight (pureState φσ) = σ) (v₀ : VReg) (m₀ : MReg) :
    partialTraceRight (pureState (reindexVec (Equiv.prodAssoc MReg MReg (VReg × MReg))
      (prodState φσ (ket (v₀, m₀))))) = σ := by
  ext m₁ m₂
  rw [← hσ]
  simp only [partialTraceRight_apply, Fintype.sum_prod_type, pureState_apply, reindexVec_apply,
    Equiv.prodAssoc_symm_apply, prodState_apply, star_mul']
  refine Finset.sum_congr rfl fun m' _ => ?_
  calc ∑ a : VReg, ∑ b : MReg,
        φσ.ofLp (m₁, m') * (ket (v₀, m₀)).ofLp (a, b) *
          (star (φσ.ofLp (m₂, m')) * star ((ket (v₀, m₀)).ofLp (a, b)))
      = φσ.ofLp (m₁, m') * star (φσ.ofLp (m₂, m')) *
          ∑ p : VReg × MReg, (ket (v₀, m₀)).ofLp p * star ((ket (v₀, m₀)).ofLp p) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
    _ = φσ.ofLp (m₁, m') * star (φσ.ofLp (m₂, m')) := by rw [sum_ket_mul_ket_star, mul_one]

private noncomputable def padXiEquiv (VReg MReg : Type*) :
    ((VReg × MReg) × (VReg × MReg)) × MReg ≃ VReg × (MReg × (MReg × (VReg × MReg))) where
  toFun x := (x.1.1.1, (x.1.1.2, (x.2, x.1.2)))
  invFun y := (((y.1, y.2.1), y.2.2.2), y.2.2.1)
  left_inv x := by
    rcases x with ⟨⟨⟨v, m₁⟩, vm⟩, m₂⟩
    rfl
  right_inv y := by
    rcases y with ⟨v, ⟨m₁, ⟨m₂, vm⟩⟩⟩
    rfl

private theorem sum_const_mul_ket_mul_ket_star (c₁ c₂ : ℂ) (m₀ : MReg) :
    ∑ m : MReg, c₁ * (ket m₀).ofLp m * (c₂ * star ((ket m₀).ofLp m)) = c₁ * c₂ := by
  calc ∑ m : MReg, c₁ * (ket m₀).ofLp m * (c₂ * star ((ket m₀).ofLp m))
      = c₁ * c₂ * ∑ m : MReg, (ket m₀).ofLp m * star ((ket m₀).ofLp m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    _ = c₁ * c₂ := by rw [sum_ket_mul_ket_star, mul_one]

omit [DecidableEq VReg] in
private theorem partialTraceRight_padXi_VReg {φξ : EuclideanSpace ℂ ((VReg × MReg) × (VReg × MReg))}
    {ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ} (hξ : partialTraceRight (pureState φξ) = ξ)
    (m₀ : MReg) :
    partialTraceRight (pureState (reindexVec (padXiEquiv VReg MReg) (prodState φξ (ket m₀)))) =
      partialTraceRight ξ := by
  ext v₁ v₂
  rw [← hξ]
  simp only [partialTraceRight_apply, Fintype.sum_prod_type, pureState_apply, reindexVec_apply,
    padXiEquiv, Equiv.coe_fn_symm_mk, prodState_apply, star_mul']
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => sum_const_mul_ket_mul_ket_star _ _ m₀

omit [DecidableEq VReg] in
private theorem partialTraceRight_padXi_VM {φξ : EuclideanSpace ℂ ((VReg × MReg) × (VReg × MReg))}
    {ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ} (hξ : partialTraceRight (pureState φξ) = ξ)
    (m₀ : MReg) :
    partialTraceRight (pureState (reindexVec (Equiv.prodAssoc VReg MReg (MReg × (VReg × MReg))).symm
      (reindexVec (padXiEquiv VReg MReg) (prodState φξ (ket m₀))))) = ξ := by
  ext ⟨v₁, m₁⟩ ⟨v₂, m₂⟩
  rw [← hξ]
  simp only [partialTraceRight_apply, Fintype.sum_prod_type, pureState_apply, reindexVec_apply,
    Equiv.symm_symm, Equiv.prodAssoc_apply, padXiEquiv, Equiv.coe_fn_symm_mk, prodState_apply,
    star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => sum_const_mul_ket_mul_ket_star _ _ m₀

omit [DecidableEq MReg] [DecidableEq PReg] in
private theorem sqrt_acceptProbVec_sub_le (acc : Finset VReg)
    (x y : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    Real.sqrt (acceptProbVec acc x) - Real.sqrt (acceptProbVec acc y) ≤ ‖x - y‖ := by
  classical
  let S : Finset ((VReg × MReg) × PReg) := Finset.univ.filter fun p => p.1.1 ∈ acc
  let proj (z : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
      EuclideanSpace ℂ ((VReg × MReg) × PReg) :=
    WithLp.toLp 2 fun i => if i ∈ S then z.ofLp i else 0
  have hnorm_sq (z : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
      ‖proj z‖ ^ 2 = acceptProbVec acc z := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold acceptProbVec measureProb
    have hsplit : ∑ i : (VReg × MReg) × PReg, ‖(proj z).ofLp i‖ ^ 2 =
        ∑ i : (VReg × MReg) × PReg, if i ∈ S then ‖z.ofLp i‖ ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [proj, hi]
    rw [hsplit, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨⟨v, _⟩, _⟩
    simp [S]
  have hsqrt (z : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
      Real.sqrt (acceptProbVec acc z) = ‖proj z‖ := by
    rw [← hnorm_sq z, Real.sqrt_sq (norm_nonneg _)]
  have hproj_sub : ‖proj x - proj y‖ ≤ ‖x - y‖ := by
    have hsq : ‖proj x - proj y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [proj, hi]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  rw [hsqrt x, hsqrt y]
  exact (norm_sub_norm_le (proj x) (proj y)).trans hproj_sub

/-- Explicit prover construction from any near-feasible primal SDP pair `(ξ, σ)`. -/
theorem exists_prover_of_nearFeasible (V : QIPVerifier 3 VReg MReg)
    {ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ} {σ : Matrix MReg MReg ℂ}
    (hξ : IsDensityMatrix ξ) (hσ : IsDensityMatrix σ) {γ η : ℝ}
    (_hγ0 : 0 ≤ γ) (_hη0 : 0 ≤ η) (hacc : γ ≤ (qip3AcceptOp V * ξ).trace.re)
    (htr : Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 V σ) ≤ η) :
    ∃ P : UnitaryProver V (MReg × (VReg × MReg)),
      Real.sqrt γ ≤ Real.sqrt P.acceptProb + Real.sqrt η := by
  obtain ⟨φσ, hφσ_norm, hφσ_tr⟩ := exists_purification hσ
  obtain ⟨φξ, hφξ_norm, hφξ_tr⟩ := exists_purification hξ
  let Anc := MReg × (VReg × MReg)
  let e : (VReg × MReg) × Anc ≃ VReg × (MReg × Anc) := Equiv.prodAssoc VReg MReg Anc
  let initS : EuclideanSpace ℂ (MReg × Anc) :=
    reindexVec (Equiv.prodAssoc MReg MReg (VReg × MReg)) (prodState φσ (ket (V.v0, V.m0)))
  have hinitS_norm : ‖initS‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_prodState, hφσ_norm, norm_ket, mul_one]
  let P₀ : UnitaryProver V Anc := ⟨(V.m0, (V.v0, V.m0)), initS, hinitS_norm, fun _ => 1⟩
  let ψ₀ : EuclideanSpace ℂ ((VReg × MReg) × Anc) := P₀.stateAfter 0 (by decide)
  let ψ₀_V : EuclideanSpace ℂ (VReg × (MReg × Anc)) := reindexVec e ψ₀
  have hψ₀_V_norm : ‖ψ₀_V‖ = 1 := by
    simpa only [ψ₀_V, LinearIsometryEquiv.norm_map] using P₀.norm_stateAfter 0 (by decide)
  have hψ₀_V_tr : partialTraceRight (pureState ψ₀_V) = qip3Channel1 V σ := by
    rw [show pureState ψ₀_V = (pureState ψ₀).submatrix e.symm e.symm from
        pureState_reindexVec' e ψ₀,
      ← partialTraceRight_partialTraceRight_eq, partialTraceRight_stateAfter_zero V P₀,
      partialTraceRight_pad_initState hφσ_tr V.v0 V.m0]
    rfl
  let φξ_full : EuclideanSpace ℂ (VReg × (MReg × Anc)) :=
    reindexVec (padXiEquiv VReg MReg) (prodState φξ (ket V.m0))
  have hφξ_full_norm : ‖φξ_full‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_prodState, hφξ_norm, norm_ket, mul_one]
  obtain ⟨U, hU, hdist⟩ :=
    exists_localUnitary_norm_sub_sq_le_traceNorm ψ₀_V φξ_full hψ₀_V_norm hφξ_full_norm
  let P : UnitaryProver V Anc := ⟨(V.m0, (V.v0, V.m0)), initS, hinitS_norm, fun _ => ⟨U, hU⟩⟩
  let ψ₁_P : EuclideanSpace ℂ ((VReg × MReg) × Anc) :=
    unitaryEquiv (unitaryRight (ι := VReg) ⟨U, hU⟩) (P.stateAfter 0 (by decide))
  let ψ₁' : EuclideanSpace ℂ ((VReg × MReg) × Anc) := reindexVec e.symm φξ_full
  have hP_state0 : P.stateAfter 0 (by decide) = ψ₀ := rfl
  have hdiff_norm : ‖ψ₁' - ψ₁_P‖ ≤ Real.sqrt η := by
    have hre : ψ₁_P - ψ₁' = reindexVec e.symm
        (WithLp.toLp 2 (((1 : Matrix VReg VReg ℂ) ⊗ₖ U) *ᵥ ψ₀_V.ofLp) - φξ_full) := by
      ext ⟨⟨v, m⟩, a⟩
      simp [ψ₁_P, ψ₁', hP_state0, unitaryEquiv_apply, unitaryRight, reindexUnitary, kronUnitary,
        reindexVec, ψ₀_V, e, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type]
    have hsq : ‖ψ₁' - ψ₁_P‖ ^ 2 ≤ η := by
      rw [norm_sub_rev, hre, LinearIsometryEquiv.norm_map]
      refine hdist.trans ?_
      rw [hψ₀_V_tr, partialTraceRight_padXi_VReg hφξ_tr V.m0, ← neg_sub, traceNorm_neg]
      exact htr
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  refine ⟨P, ?_⟩
  have hacc_ψ₁' : γ ≤
      acceptProbVec V.acc (unitaryEquiv (unitaryLeft (V.step ⟨1, by decide⟩)) ψ₁') := by
    rw [qip3_acceptOp_eq, partialTraceRight_padXi_VM hφξ_tr V.m0]
    exact hacc
  have hsub := sqrt_acceptProbVec_sub_le V.acc
    (unitaryEquiv (unitaryLeft (V.step ⟨1, by decide⟩)) ψ₁') P.finalState
  have hnorm_final :
      ‖unitaryEquiv (unitaryLeft (V.step ⟨1, by decide⟩)) ψ₁' - P.finalState‖ = ‖ψ₁' - ψ₁_P‖ := by
    rw [show P.finalState = unitaryEquiv (unitaryLeft (V.step ⟨1, by decide⟩)) ψ₁_P from rfl,
      ← map_sub]
    exact (unitaryEquiv (unitaryLeft (τ := Anc) (V.step ⟨1, by decide⟩))).norm_map _
  have hsqrt_le : Real.sqrt γ ≤ Real.sqrt (acceptProbVec V.acc
      (unitaryEquiv (unitaryLeft (V.step ⟨1, by decide⟩)) ψ₁')) := Real.sqrt_le_sqrt hacc_ψ₁'
  change Real.sqrt (acceptProbVec V.acc _) - Real.sqrt P.acceptProb ≤ _ at hsub
  linarith [hdiff_norm, hnorm_final, hsqrt_le, hsub]

/-- **Primal SDP soundness**: any density-matrix pair `(ξ, σ)` achieving acceptance `≥ γ` and
marginal trace-norm violation `Matrix.traceNorm (Tr_M(ξ) - Φ₁(σ)) ≤ η` satisfies
`√γ ≤ √(qipUnitaryValue V) + √η`. -/
theorem sqrt_qipUnitaryValue_ge_of_nearFeasible (V : QIPVerifier 3 VReg MReg)
    {ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ} {σ : Matrix MReg MReg ℂ}
    (hξ : IsDensityMatrix ξ) (hσ : IsDensityMatrix σ) {γ η : ℝ}
    (hγ0 : 0 ≤ γ) (hη0 : 0 ≤ η) (hacc : γ ≤ (qip3AcceptOp V * ξ).trace.re)
    (htr : Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 V σ) ≤ η) :
    Real.sqrt γ ≤ Real.sqrt (qipUnitaryValue V) + Real.sqrt η := by
  obtain ⟨P, hP⟩ := exists_prover_of_nearFeasible V hξ hσ hγ0 hη0 hacc htr
  have : Nonempty (MReg × (VReg × MReg)) := ⟨(V.m0, (V.v0, V.m0))⟩
  have hP_sqrt : Real.sqrt P.acceptProb ≤ Real.sqrt (qipUnitaryValue V) :=
    Real.sqrt_le_sqrt (acceptProb_le_qipUnitaryValue V P)
  linarith [hP, hP_sqrt]

/-- No density pair `(ξ, σ)` can simultaneously achieve acceptance `≥ (c + s) / 2` and
marginal trace-norm violation `≤ (c - s)² / 64` when `qipUnitaryValue V ≤ s` (`0 ≤ s < c ≤ 1`). -/
theorem not_nearFeasible_of_qipUnitaryValue_le (V : QIPVerifier 3 VReg MReg) {c s : ℝ}
    (hs0 : 0 ≤ s) (hsc : s < c) (hc1 : c ≤ 1) (hno : qipUnitaryValue V ≤ s)
    {ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ} {σ : Matrix MReg MReg ℂ}
    (hξ : IsDensityMatrix ξ) (hσ : IsDensityMatrix σ)
    (hacc : (c + s) / 2 ≤ (qip3AcceptOp V * ξ).trace.re) :
    (c - s) ^ 2 / 64 < Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 V σ) := by
  by_contra hle
  push Not at hle
  let g : ℝ := c - s
  have hg_pos : 0 < g := sub_pos.mpr hsc
  have hbound := sqrt_qipUnitaryValue_ge_of_nearFeasible V hξ hσ (by linarith) (by positivity)
    hacc hle
  have hsqrt_eta : Real.sqrt (g ^ 2 / 64) = g / 8 := by
    rw [show g ^ 2 / 64 = (g / 8) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hsqrt_val : Real.sqrt (qipUnitaryValue V) ≤ Real.sqrt s := Real.sqrt_le_sqrt hno
  have hdiff : Real.sqrt ((c + s) / 2) - Real.sqrt s ≤ g / 8 := by
    linarith [hbound, hsqrt_eta, hsqrt_val]
  have hsum_le : Real.sqrt ((c + s) / 2) + Real.sqrt s ≤ 2 := by
    have h1 : Real.sqrt ((c + s) / 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have h2 : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    linarith
  have hprod : (Real.sqrt ((c + s) / 2) - Real.sqrt s) * (Real.sqrt ((c + s) / 2) + Real.sqrt s) =
      g / 2 := by
    have ha : Real.sqrt ((c + s) / 2) ^ 2 = (c + s) / 2 := Real.sq_sqrt (by linarith)
    have hb : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
    nlinarith [ha, hb]
  have hsum_nn : 0 ≤ Real.sqrt ((c + s) / 2) + Real.sqrt s := by positivity
  have hmul := mul_le_mul_of_nonneg_right hdiff hsum_nn
  have hrhs : (g / 8) * (Real.sqrt ((c + s) / 2) + Real.sqrt s) ≤ g / 4 := by
    nlinarith [hsum_le, hg_pos]
  linarith [hprod, hmul, hrhs, hg_pos]

end PrimalEquivalence

/-! ### Oracle Separation, Exact & Controlled-Precision MMWU Certificates -/

section MMWUSeparation

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- Honest MMWU separation threshold: `(c + s) / 2 ≤ Re Tr(Q ξ)` and
`Matrix.traceNorm (Tr_M(ξ) - Φ₁(σ)) ≤ (c - s)² / 64`. -/
@[expose] noncomputable def qip3FeasibleCert (V : QIPVerifier 3 VReg MReg) (c s : ℝ)
    (ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ) (σ : Matrix MReg MReg ℂ) : Prop :=
  (c + s) / 2 ≤ (qip3AcceptOp V * ξ).trace.re ∧
    Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 V σ) ≤ (c - s) ^ 2 / 64

/-- Number of primal MMWU rounds `T = ⌈65536 * log(|VReg| * |MReg|²) / (c - s)⁴⌉ + 1`. -/
@[expose] noncomputable def qip3MMWURounds (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    (c s : ℝ) : ℕ :=
  Nat.ceil (65536 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) / (c - s) ^ 4) + 1

/-- Required matrix-exponential `L2Operator`-norm accuracy for perturbed MMWU:
`((c - s)² / 1536) * exp (-((c - s)² / 512) * qip3MMWURounds VReg MReg c s)`. -/
@[expose] noncomputable def qip3MMWUTol (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    (c s : ℝ) : ℝ :=
  ((c - s) ^ 2 / 1536) *
    Real.exp (-((c - s) ^ 2 / 512 * qip3MMWURounds VReg MReg c s))

open Classical in
/-- Separating gain matrices `(A, B)` for `(ξ, σ)` against threshold `γ`:
if acceptance `< γ`, returns `(qip3AcceptOp V, 0)`; otherwise returns the Helstrom separation pair
`(-(Y ⊗ I_M), Φ₁ᴴ(Y))` where `Y = helstromObservable (Tr_M(ξ) - Φ₁(σ))`. -/
@[expose] noncomputable def qip3OracleGain (V : QIPVerifier 3 VReg MReg) (γ : ℝ)
    (ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ) (σ : Matrix MReg MReg ℂ) :
    Matrix (VReg × MReg) (VReg × MReg) ℂ × Matrix MReg MReg ℂ :=
  if (qip3AcceptOp V * ξ).trace.re < γ then (qip3AcceptOp V, 0)
  else if hΔ : (partialTraceRight ξ - qip3Channel1 V σ).IsHermitian then
    let Y := helstromObservable hΔ
    (-(Y ⊗ₖ (1 : Matrix MReg MReg ℂ)), qip3InitChannelAdjoint V Y)
  else (0, 0)

omit [Fintype VReg] in
private theorem isHermitian_partialTraceRight {ι κ : Type*} [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.IsHermitian) :
    (partialTraceRight ρ).IsHermitian := by
  ext i j
  simp only [partialTraceRight_apply, conjTranspose_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa only [Matrix.conjTranspose_apply] using congr_fun (congr_fun hρ.eq (i, k)) (j, k)

private theorem isHermitian_qip3Channel1 (V : QIPVerifier 3 VReg MReg) {σ : Matrix MReg MReg ℂ}
    (hσ : σ.IsHermitian) : (qip3Channel1 V σ).IsHermitian := by
  let V₀ : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨0, by decide⟩
  have hk : (pureState (ket V.v0) ⊗ₖ σ).IsHermitian :=
    isHermitian_kronecker (posSemidef_pureState (ket V.v0)).isHermitian hσ
  have hmid : (V₀ * (pureState (ket V.v0) ⊗ₖ σ) * V₀ᴴ).IsHermitian := by
    change (V₀ * (pureState (ket V.v0) ⊗ₖ σ) * V₀ᴴ)ᴴ = _
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hk.eq, Matrix.mul_assoc]
  exact isHermitian_partialTraceRight hmid

private theorem l2_opNorm_le_one_of_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) (hY2 : Y * Y = 1) : ‖Y‖ ≤ 1 := by
  have hlo : -((1 : ℝ) • (1 : Matrix ι ι ℂ)) ≤ Y := by
    rw [Matrix.le_iff, sub_neg_eq_add, one_smul]
    have hsq : ((1 + Y)ᴴ * (1 + Y)) = (2 : ℝ) • (Y + 1) := by
      have hct : (1 + Y)ᴴ = 1 + Y := by simp [hY.eq]
      rw [hct, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul, hY2]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_ofNat]
      norm_num
      ring
    have hhalf := (hsq ▸ Matrix.posSemidef_conjTranspose_mul_self (1 + Y)).smul
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    simpa only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] using hhalf
  have hhi : Y ≤ (1 : ℝ) • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.le_iff, one_smul]
    have hsq : ((1 - Y)ᴴ * (1 - Y)) = (2 : ℝ) • (1 - Y) := by
      have hct : (1 - Y)ᴴ = 1 - Y := by simp [hY.eq]
      rw [hct, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hY2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_ofNat]
      norm_num
      ring
    have hhalf := (hsq ▸ Matrix.posSemidef_conjTranspose_mul_self (1 - Y)).smul
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    simpa only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] using hhalf
  exact (l2_opNorm_le_iff_loewner hY zero_le_one).mpr ⟨hlo, hhi⟩

private theorem l2_opNorm_neg_kronecker_one_le_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) (hYn : ‖Y‖ ≤ 1) :
    ‖-(Y ⊗ₖ (1 : Matrix κ κ ℂ))‖ ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := (l2_opNorm_le_iff_loewner hY zero_le_one).mp hYn
  rw [Matrix.le_iff, sub_neg_eq_add, one_smul] at hlo
  rw [Matrix.le_iff, one_smul] at hhi
  have hYh : (-(Y ⊗ₖ (1 : Matrix κ κ ℂ))).IsHermitian :=
    (isHermitian_kronecker hY isHermitian_one).neg
  have hlo' : -((1 : ℝ) • (1 : Matrix (ι × κ) (ι × κ) ℂ)) ≤ -(Y ⊗ₖ (1 : Matrix κ κ ℂ)) := by
    rw [Matrix.le_iff, sub_neg_eq_add, one_smul]
    have heq : (1 - Y) ⊗ₖ (1 : Matrix κ κ ℂ) = -(Y ⊗ₖ (1 : Matrix κ κ ℂ)) + 1 := by
      ext ⟨i, k⟩ ⟨i', k'⟩
      by_cases hi : i = i' <;> by_cases hk : k = k' <;>
        simp [Matrix.kroneckerMap_apply, hi, hk, sub_eq_add_neg, add_comm]
    exact heq ▸ hhi.kronecker Matrix.PosSemidef.one
  have hhi' : -(Y ⊗ₖ (1 : Matrix κ κ ℂ)) ≤ (1 : ℝ) • (1 : Matrix (ι × κ) (ι × κ) ℂ) := by
    rw [Matrix.le_iff, one_smul]
    have heq : (Y + 1) ⊗ₖ (1 : Matrix κ κ ℂ) = 1 - -(Y ⊗ₖ (1 : Matrix κ κ ℂ)) := by
      ext ⟨i, k⟩ ⟨i', k'⟩
      by_cases hi : i = i' <;> by_cases hk : k = k' <;>
        simp [Matrix.kroneckerMap_apply, hi, hk, add_comm]
    exact heq ▸ hlo.kronecker Matrix.PosSemidef.one
  exact (l2_opNorm_le_iff_loewner hYh zero_le_one).mpr ⟨hlo', hhi'⟩

/-- `qip3OracleGain` always produces Hermitian matrices with `L2Operator` norm at most `1`. -/
theorem qip3OracleGain_isHermitian_and_norm_le_one (V : QIPVerifier 3 VReg MReg) (γ : ℝ)
    (ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ) (σ : Matrix MReg MReg ℂ) :
    let g := qip3OracleGain V γ ξ σ
    (g.1.IsHermitian ∧ g.2.IsHermitian) ∧ (‖g.1‖ ≤ 1 ∧ ‖g.2‖ ≤ 1) := by
  dsimp only [qip3OracleGain]
  split_ifs with h1 hΔ
  · exact ⟨⟨isHermitian_qip3AcceptOp V, Matrix.isHermitian_zero⟩,
      ⟨l2_opNorm_qip3AcceptOp_le_one V, by simp⟩⟩
  · have hYh : (helstromObservable hΔ).IsHermitian := isHermitian_helstromObservable hΔ
    have hYn : ‖helstromObservable hΔ‖ ≤ 1 :=
      l2_opNorm_le_one_of_sq_eq_one hYh (helstromObservable_mul_self hΔ)
    exact ⟨⟨(isHermitian_kronecker hYh isHermitian_one).neg,
      isHermitian_qip3InitChannelAdjoint V hYh⟩,
      ⟨l2_opNorm_neg_kronecker_one_le_one hYh hYn,
      l2_opNorm_qip3InitChannelAdjoint_le_one V hYh hYn⟩⟩
  · exact ⟨⟨Matrix.isHermitian_zero, Matrix.isHermitian_zero⟩, ⟨by simp, by simp⟩⟩

private theorem qip3OracleGain_gap_of_fail (V : QIPVerifier 3 VReg MReg) {γ η_tr : ℝ}
    {ξ_star ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ} {σ_star σ : Matrix MReg MReg ℂ}
    (hξ_herm : ξ.IsHermitian) (hσ_herm : σ.IsHermitian)
    (hfeas_ch : partialTraceRight ξ_star = qip3Channel1 V σ_star)
    (hfeas_acc : γ + η_tr ≤ (qip3AcceptOp V * ξ_star).trace.re)
    (hfail : ¬ (γ ≤ (qip3AcceptOp V * ξ).trace.re ∧
      Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 V σ) ≤ η_tr)) :
    let g := qip3OracleGain V γ ξ σ
    η_tr ≤ ((ξ_star * g.1).trace.re - (ξ * g.1).trace.re) +
      ((σ_star * g.2).trace.re - (σ * g.2).trace.re) := by
  have hΔ_herm : (partialTraceRight ξ - qip3Channel1 V σ).IsHermitian :=
    (isHermitian_partialTraceRight hξ_herm).sub (isHermitian_qip3Channel1 V hσ_herm)
  by_cases hacc : (qip3AcceptOp V * ξ).trace.re < γ
  · have hg : qip3OracleGain V γ ξ σ = (qip3AcceptOp V, 0) := by
      simp only [qip3OracleGain, hacc, ↓reduceIte]
    rw [hg]
    simp only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, sub_self, add_zero]
    rw [Matrix.trace_mul_comm ξ_star, Matrix.trace_mul_comm ξ]
    linarith [hfeas_acc, hacc]
  · have hacc_ge : γ ≤ (qip3AcceptOp V * ξ).trace.re := le_of_not_gt hacc
    have htr_gt : η_tr < Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 V σ) := by
      by_contra hle
      exact hfail ⟨hacc_ge, le_of_not_gt hle⟩
    let Y := helstromObservable hΔ_herm
    have hg : qip3OracleGain V γ ξ σ =
        (-(Y ⊗ₖ (1 : Matrix MReg MReg ℂ)), qip3InitChannelAdjoint V Y) := by
      simp only [qip3OracleGain, hacc, ↓reduceIte, hΔ_herm, ↓reduceDIte, Y]
    rw [hg]
    have hstar_sum : (ξ_star * -(Y ⊗ₖ (1 : Matrix MReg MReg ℂ))).trace.re +
        (σ_star * qip3InitChannelAdjoint V Y).trace.re = 0 := by
      rw [Matrix.trace_mul_comm ξ_star, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re,
        trace_kronecker_one_mul, Matrix.trace_mul_comm σ_star,
        trace_qip3InitChannelAdjoint_mul, hfeas_ch]
      linarith
    have hcurr_sum : (ξ * -(Y ⊗ₖ (1 : Matrix MReg MReg ℂ))).trace.re +
        (σ * qip3InitChannelAdjoint V Y).trace.re =
        -Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 V σ) := by
      rw [Matrix.trace_mul_comm ξ, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re,
        trace_kronecker_one_mul, Matrix.trace_mul_comm σ,
        trace_qip3InitChannelAdjoint_mul, ← re_trace_helstromObservable_mul hΔ_herm,
        Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      ring
    linarith [hstar_sum, hcurr_sum, htr_gt]

private theorem isDensityMatrix_traceNormalize_of_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {G W : ℕ → Matrix ι ι ℂ} {ε η δ : ℝ} {T : ℕ}
    (hε0 : 0 ≤ ε) (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hG_herm : ∀ t < T, (G t).IsHermitian) (hG_norm : ∀ t < T, ‖G t‖ ≤ 1)
    (hW_herm : ∀ t < T, (W t).IsHermitian)
    (hη : η ≤ (δ / 3) * Real.exp (-(ε * T)))
    (happrox : ∀ t < T, ‖W t - NormedSpace.exp (mmwuLogPotential ε G t)‖ ≤ η)
    {t : ℕ} (ht : t < T) :
    (W t).PosDef ∧ IsDensityMatrix (traceNormalize (W t)) := by
  have hH_herm : (mmwuLogPotential ε G t).IsHermitian :=
    isHermitian_mmwuLogPotential ε fun s hs => hG_herm s (hs.trans ht)
  have hH_norm : ‖mmwuLogPotential ε G t‖ ≤ ε * T :=
    (l2_opNorm_mmwuLogPotential_le hε0 fun s hs => hG_norm s (hs.trans ht)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.le) hε0)
  have hexp_pos : 0 < Real.exp (-(ε * T)) := Real.exp_pos _
  have hη_lt : η < Real.exp (-(ε * T)) := by
    have hthird : δ / 3 ≤ 1 / 3 := by linarith
    nlinarith [hexp_pos, hη, hthird]
  have hpd := posDef_of_l2_opNorm_sub_exp_lt hH_herm (hW_herm t ht) (by positivity) hH_norm
    hη_lt (happrox t ht)
  exact ⟨hpd, ⟨posSemidef_traceNormalize hpd, trace_traceNormalize hpd⟩⟩

private theorem mmwu_twoTrack_contradiction (V : QIPVerifier 3 VReg MReg)
    {c s : ℝ} (hs0 : 0 ≤ s) (hsc : s < c) (hc1 : c ≤ 1)
    {W₁ : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ} {W₂ : ℕ → Matrix MReg MReg ℂ}
    (hc_val : c ≤ qipUnitaryValue V)
    (hreg₁ : ∀ {ξ_star : Matrix (VReg × MReg) (VReg × MReg) ℂ},
      ξ_star.PosSemidef → ξ_star.trace = 1 →
      (ξ_star * ∑ t ∈ Finset.range (qip3MMWURounds VReg MReg c s),
        (qip3OracleGain V ((c + s) / 2) (traceNormalize (W₁ t))
          (traceNormalize (W₂ t))).1).trace.re ≤
        (∑ t ∈ Finset.range (qip3MMWURounds VReg MReg c s),
          (traceNormalize (W₁ t) * (qip3OracleGain V ((c + s) / 2)
            (traceNormalize (W₁ t)) (traceNormalize (W₂ t))).1).trace.re) +
          Real.log (Fintype.card (VReg × MReg)) / ((c - s) ^ 2 / 512) +
            ((c - s) ^ 2 / 512 + (c - s) ^ 2 / 512) * qip3MMWURounds VReg MReg c s)
    (hreg₂ : ∀ {σ_star : Matrix MReg MReg ℂ},
      σ_star.PosSemidef → σ_star.trace = 1 →
      (σ_star * ∑ t ∈ Finset.range (qip3MMWURounds VReg MReg c s),
        (qip3OracleGain V ((c + s) / 2) (traceNormalize (W₁ t))
          (traceNormalize (W₂ t))).2).trace.re ≤
        (∑ t ∈ Finset.range (qip3MMWURounds VReg MReg c s),
          (traceNormalize (W₂ t) * (qip3OracleGain V ((c + s) / 2)
            (traceNormalize (W₁ t)) (traceNormalize (W₂ t))).2).trace.re) +
          Real.log (Fintype.card MReg) / ((c - s) ^ 2 / 512) +
            ((c - s) ^ 2 / 512 + (c - s) ^ 2 / 512) * qip3MMWURounds VReg MReg c s)
    (hW₁_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₁ t).IsHermitian)
    (hW₂_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₂ t).IsHermitian)
    (hnone : ∀ t < qip3MMWURounds VReg MReg c s,
      ¬ qip3FeasibleCert V c s (traceNormalize (W₁ t)) (traceNormalize (W₂ t))) :
    False := by
  let g : ℝ := c - s
  let T : ℕ := qip3MMWURounds VReg MReg c s
  have hg_pos : 0 < g := sub_pos.mpr hsc
  obtain ⟨_, P, hP_gt⟩ : ∃ (d : ℕ) (P : UnitaryProver V (Fin (d + 1))),
      c - g / 4 < P.acceptProb := by
    by_contra hall
    push Not at hall
    exact absurd ((qipUnitaryValue_le_iff V).mpr hall) (not_le.mpr (by linarith))
  obtain ⟨ξ_star, σ_star, hξ_star, hσ_star, hch_star, hacc_star⟩ := exists_feasible_of_prover V P
  have hgap : (c + s) / 2 + g ^ 2 / 64 ≤ (qip3AcceptOp V * ξ_star).trace.re := by
    have hg_sq : g ^ 2 / 64 ≤ g / 4 := by nlinarith [hg_pos, show g ≤ 1 by linarith]
    linarith [hacc_star, hP_gt, hg_sq]
  let A : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ := fun t =>
    (qip3OracleGain V ((c + s) / 2) (traceNormalize (W₁ t)) (traceNormalize (W₂ t))).1
  let B : ℕ → Matrix MReg MReg ℂ := fun t =>
    (qip3OracleGain V ((c + s) / 2) (traceNormalize (W₁ t)) (traceNormalize (W₂ t))).2
  have hsum_gap : (T : ℝ) * (g ^ 2 / 64) ≤
      (∑ t ∈ range T, ((ξ_star * A t).trace.re - (traceNormalize (W₁ t) * A t).trace.re)) +
      (∑ t ∈ range T, ((σ_star * B t).trace.re - (traceNormalize (W₂ t) * B t).trace.re)) := by
    rw [← Finset.sum_add_distrib]
    calc (T : ℝ) * (g ^ 2 / 64) = ∑ _t ∈ range T, (g ^ 2 / 64) := by simp [mul_comm]
      _ ≤ ∑ t ∈ range T, (((ξ_star * A t).trace.re - (traceNormalize (W₁ t) * A t).trace.re) +
            ((σ_star * B t).trace.re - (traceNormalize (W₂ t) * B t).trace.re)) :=
          Finset.sum_le_sum fun t ht => qip3OracleGain_gap_of_fail V
            (isHermitian_traceNormalize (hW₁_herm t (mem_range.mp ht)))
            (isHermitian_traceNormalize (hW₂_herm t (mem_range.mp ht)))
            hch_star hgap (hnone t (mem_range.mp ht))
  have hsumA := hreg₁ hξ_star.posSemidef hξ_star.trace_eq_one
  have hsumB := hreg₂ hσ_star.posSemidef hσ_star.trace_eq_one
  simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] at hsumA hsumB
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum_gap
  let L : ℝ := Real.log (Fintype.card VReg * Fintype.card MReg ^ 2)
  have hlog : Real.log (Fintype.card (VReg × MReg)) + Real.log (Fintype.card MReg) = L := by
    rw [← Real.log_mul (Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨(V.v0, V.m0)⟩)).ne'
      (Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨V.m0⟩)).ne', Fintype.card_prod]
    exact congrArg Real.log (by push_cast; ring)
  have hlt : 512 * L / g ^ 2 < (g ^ 2 / 128) * T := by
    have hceil : 65536 * L / g ^ 4 < (T : ℝ) := by
      have hc := Nat.le_ceil (65536 * L / g ^ 4)
      have hT : (T : ℝ) = (Nat.ceil (65536 * L / g ^ 4) : ℝ) + 1 := by
        simp [T, qip3MMWURounds, g, L]
      linarith
    have hmul := mul_lt_mul_of_pos_left hceil (by positivity : 0 < g ^ 2 / 128)
    rw [show (g ^ 2 / 128) * (65536 * L / g ^ 4) = 512 * L / g ^ 2 by
      field_simp [hg_pos.ne']
      ring] at hmul
    exact hmul
  dsimp only [A, B, g, T] at hsumA hsumB hsum_gap hlt ⊢
  have hsplit : 512 * L / (c - s) ^ 2 + (c - s) ^ 2 / 128 * (qip3MMWURounds VReg MReg c s) =
      (Real.log (Fintype.card (VReg × MReg)) / ((c - s) ^ 2 / 512) +
        ((c - s) ^ 2 / 512 + (c - s) ^ 2 / 512) * (qip3MMWURounds VReg MReg c s)) +
      (Real.log (Fintype.card MReg) / ((c - s) ^ 2 / 512) +
        ((c - s) ^ 2 / 512 + (c - s) ^ 2 / 512) * (qip3MMWURounds VReg MReg c s)) := by
    rw [← hlog]
    field_simp [hg_pos.ne']
    ring
  linarith [hsum_gap, hsumA, hsumB, hlt, hsplit, show (qip3MMWURounds VReg MReg c s : ℝ) *
    ((c - s) ^ 2 / 64) = (c - s) ^ 2 / 128 * (qip3MMWURounds VReg MReg c s) +
    (c - s) ^ 2 / 128 * (qip3MMWURounds VReg MReg c s) by ring]

/-- **Controlled-precision MMWU completeness**: if `c ≤ qipUnitaryValue V` (`0 ≤ s < c ≤ 1`) and
`W₁ t, W₂ t` are Hermitian matrices within operator norm `η ≤ qip3MMWUTol VReg MReg c s` of the
MMWU matrix exponentials generated by `qip3OracleGain`, then every iterate's trace normalization is
a density matrix and some iterate `t < qip3MMWURounds VReg MReg c s` satisfies
`qip3FeasibleCert V c s`. -/
theorem qip3MMWU_perturbed_complete (V : QIPVerifier 3 VReg MReg) {c s η : ℝ}
    (hs0 : 0 ≤ s) (hsc : s < c) (hc1 : c ≤ 1)
    {W₁ : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ} {W₂ : ℕ → Matrix MReg MReg ℂ}
    (hW₁_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₁ t).IsHermitian)
    (hW₂_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₂ t).IsHermitian)
    (hη0 : 0 ≤ η) (hη : η ≤ qip3MMWUTol VReg MReg c s)
    (happrox₁ : ∀ t < qip3MMWURounds VReg MReg c s,
      ‖W₁ t - NormedSpace.exp (mmwuLogPotential ((c - s) ^ 2 / 512)
        (fun u => (qip3OracleGain V ((c + s) / 2)
          (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).1) t)‖ ≤ η)
    (happrox₂ : ∀ t < qip3MMWURounds VReg MReg c s,
      ‖W₂ t - NormedSpace.exp (mmwuLogPotential ((c - s) ^ 2 / 512)
        (fun u => (qip3OracleGain V ((c + s) / 2)
          (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).2) t)‖ ≤ η)
    (hc_val : c ≤ qipUnitaryValue V) :
    (∀ t < qip3MMWURounds VReg MReg c s,
      IsDensityMatrix (traceNormalize (W₁ t)) ∧ IsDensityMatrix (traceNormalize (W₂ t))) ∧
      ∃ t < qip3MMWURounds VReg MReg c s,
        qip3FeasibleCert V c s (traceNormalize (W₁ t)) (traceNormalize (W₂ t)) := by
  have : Nonempty (VReg × MReg) := ⟨(V.v0, V.m0)⟩
  have : Nonempty MReg := ⟨V.m0⟩
  let g : ℝ := c - s
  let T : ℕ := qip3MMWURounds VReg MReg c s
  have hg_pos : 0 < g := sub_pos.mpr hsc
  have hg_le : g ≤ 1 := by linarith
  have hε0 : 0 < g ^ 2 / 512 := by positivity
  have hε1 : g ^ 2 / 512 ≤ 1 := by nlinarith
  let A : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ := fun t =>
    (qip3OracleGain V ((c + s) / 2) (traceNormalize (W₁ t)) (traceNormalize (W₂ t))).1
  let B : ℕ → Matrix MReg MReg ℂ := fun t =>
    (qip3OracleGain V ((c + s) / 2) (traceNormalize (W₁ t)) (traceNormalize (W₂ t))).2
  have hA_herm : ∀ t < T, (A t).IsHermitian := fun t _ =>
    (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).1.1
  have hA_norm : ∀ t < T, ‖A t‖ ≤ 1 := fun t _ =>
    (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).2.1
  have hB_herm : ∀ t < T, (B t).IsHermitian := fun t _ =>
    (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).1.2
  have hB_norm : ∀ t < T, ‖B t‖ ≤ 1 := fun t _ =>
    (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).2.2
  have hη_fmt : η ≤ ((g ^ 2 / 512) / 3) * Real.exp (-((g ^ 2 / 512) * T)) := by
    simpa only [qip3MMWUTol, g, T, show g ^ 2 / 512 / 3 = g ^ 2 / 1536 by ring] using hη
  have hdens : ∀ t < T,
      IsDensityMatrix (traceNormalize (W₁ t)) ∧ IsDensityMatrix (traceNormalize (W₂ t)) :=
    fun t ht => ⟨(isDensityMatrix_traceNormalize_of_approx hε0.le hε0.le hε1
      hA_herm hA_norm hW₁_herm hη_fmt happrox₁ ht).2,
      (isDensityMatrix_traceNormalize_of_approx hε0.le hε0.le hε1
      hB_herm hB_norm hW₂_herm hη_fmt happrox₂ ht).2⟩
  refine ⟨hdens, ?_⟩
  by_contra hnone
  push Not at hnone
  exact mmwu_twoTrack_contradiction V hs0 hsc hc1 hc_val
    (fun hξ_psd hξ_tr => (mmwu_perturbed_regret_le hε0 hε1 hε0.le hε1 hA_herm hA_norm
      hW₁_herm hη0 hη_fmt happrox₁ hξ_psd hξ_tr).2)
    (fun hσ_psd hσ_tr => (mmwu_perturbed_regret_le hε0 hε1 hε0.le hε1 hB_herm hB_norm
      hW₂_herm hη0 hη_fmt happrox₂ hσ_psd hσ_tr).2)
    hW₁_herm hW₂_herm hnone

/-- **Controlled-precision MMWU soundness**: if `qipUnitaryValue V ≤ s` (`0 ≤ s < c ≤ 1`), then no
iterate `t < qip3MMWURounds VReg MReg c s` of any `η`-accurate Hermitian MMWU trajectory can satisfy
`qip3FeasibleCert V c s`. -/
theorem qip3MMWU_perturbed_sound (V : QIPVerifier 3 VReg MReg) {c s η : ℝ}
    (hs0 : 0 ≤ s) (hsc : s < c) (hc1 : c ≤ 1)
    {W₁ : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ} {W₂ : ℕ → Matrix MReg MReg ℂ}
    (hW₁_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₁ t).IsHermitian)
    (hW₂_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₂ t).IsHermitian)
    (hη : η ≤ qip3MMWUTol VReg MReg c s)
    (happrox₁ : ∀ t < qip3MMWURounds VReg MReg c s,
      ‖W₁ t - NormedSpace.exp (mmwuLogPotential ((c - s) ^ 2 / 512)
        (fun u => (qip3OracleGain V ((c + s) / 2)
          (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).1) t)‖ ≤ η)
    (happrox₂ : ∀ t < qip3MMWURounds VReg MReg c s,
      ‖W₂ t - NormedSpace.exp (mmwuLogPotential ((c - s) ^ 2 / 512)
        (fun u => (qip3OracleGain V ((c + s) / 2)
          (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).2) t)‖ ≤ η)
    (hs_val : qipUnitaryValue V ≤ s) :
    ∀ t < qip3MMWURounds VReg MReg c s,
      ¬ qip3FeasibleCert V c s (traceNormalize (W₁ t)) (traceNormalize (W₂ t)) := by
  have : Nonempty (VReg × MReg) := ⟨(V.v0, V.m0)⟩
  have : Nonempty MReg := ⟨V.m0⟩
  let g : ℝ := c - s
  let T : ℕ := qip3MMWURounds VReg MReg c s
  have hg_pos : 0 ≤ g := (sub_pos.mpr hsc).le
  have hg_le : g ≤ 1 := by linarith
  have hε0 : 0 ≤ g ^ 2 / 512 := by positivity
  have hε1 : g ^ 2 / 512 ≤ 1 := by nlinarith
  have hη_fmt : η ≤ ((g ^ 2 / 512) / 3) * Real.exp (-((g ^ 2 / 512) * T)) := by
    simpa only [qip3MMWUTol, g, T, show g ^ 2 / 512 / 3 = g ^ 2 / 1536 by ring] using hη
  intro t ht hcert
  have hξ_d := (isDensityMatrix_traceNormalize_of_approx hε0 hε0 hε1
    (fun s _ => (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).1.1)
    (fun s _ => (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).2.1)
    hW₁_herm hη_fmt happrox₁ ht).2
  have hσ_d := (isDensityMatrix_traceNormalize_of_approx hε0 hε0 hε1
    (fun s _ => (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).1.2)
    (fun s _ => (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).2.2)
    hW₂_herm hη_fmt happrox₂ ht).2
  have hgt := not_nearFeasible_of_qipUnitaryValue_le V hs0 hsc hc1 hs_val hξ_d hσ_d hcert.1
  linarith [hcert.2, hgt]

/-- **Main controlled-precision MMWU separation theorem**: under promise
`c ≤ qipUnitaryValue V ∨ qipUnitaryValue V ≤ s` (`0 ≤ s < c ≤ 1`), any `η`-accurate Hermitian
MMWU trajectory (`η ≤ qip3MMWUTol VReg MReg c s`) hits `qip3FeasibleCert V c s` within
`qip3MMWURounds VReg MReg c s` iterations if and only if `c ≤ qipUnitaryValue V`. -/
theorem qip3MMWU_separates (V : QIPVerifier 3 VReg MReg) {c s η : ℝ}
    (hs0 : 0 ≤ s) (hsc : s < c) (hc1 : c ≤ 1)
    (hpromise : c ≤ qipUnitaryValue V ∨ qipUnitaryValue V ≤ s)
    {W₁ : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ} {W₂ : ℕ → Matrix MReg MReg ℂ}
    (hW₁_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₁ t).IsHermitian)
    (hW₂_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₂ t).IsHermitian)
    (hη0 : 0 ≤ η) (hη : η ≤ qip3MMWUTol VReg MReg c s)
    (happrox₁ : ∀ t < qip3MMWURounds VReg MReg c s,
      ‖W₁ t - NormedSpace.exp (mmwuLogPotential ((c - s) ^ 2 / 512)
        (fun u => (qip3OracleGain V ((c + s) / 2)
          (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).1) t)‖ ≤ η)
    (happrox₂ : ∀ t < qip3MMWURounds VReg MReg c s,
      ‖W₂ t - NormedSpace.exp (mmwuLogPotential ((c - s) ^ 2 / 512)
        (fun u => (qip3OracleGain V ((c + s) / 2)
          (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).2) t)‖ ≤ η) :
    (∃ t < qip3MMWURounds VReg MReg c s,
      qip3FeasibleCert V c s (traceNormalize (W₁ t)) (traceNormalize (W₂ t))) ↔
      c ≤ qipUnitaryValue V := by
  constructor
  · rintro ⟨t, ht, hcert⟩
    rcases hpromise with hc_val | hs_val
    · exact hc_val
    · exact False.elim (qip3MMWU_perturbed_sound V hs0 hsc hc1 hW₁_herm hW₂_herm hη
        happrox₁ happrox₂ hs_val t ht hcert)
  · intro hc_val
    exact (qip3MMWU_perturbed_complete V hs0 hsc hc1 hW₁_herm hW₂_herm hη0 hη
      happrox₁ happrox₂ hc_val).2

/-- Cumulative exact MMWU gain sums `(∑_{s < t} A_s, ∑_{s < t} B_s)` along the deterministic
exact-exponential trajectory. -/
@[expose] noncomputable def qip3ExactAcc (V : QIPVerifier 3 VReg MReg) (ε γ : ℝ) :
    ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ × Matrix MReg MReg ℂ
  | 0 => (0, 0)
  | t + 1 =>
      let prev := qip3ExactAcc V ε γ t
      let g := qip3OracleGain V γ (traceNormalize (NormedSpace.exp (ε • prev.1)))
        (traceNormalize (NormedSpace.exp (ε • prev.2)))
      (prev.1 + g.1, prev.2 + g.2)

/-- Exact-exponential primal MMWU state `ξ_t` at iteration `t`. -/
@[expose] noncomputable def qip3ExactXi (V : QIPVerifier 3 VReg MReg) (ε γ : ℝ) (t : ℕ) :
    Matrix (VReg × MReg) (VReg × MReg) ℂ :=
  traceNormalize (NormedSpace.exp (ε • (qip3ExactAcc V ε γ t).1))

/-- Exact-exponential channel-input MMWU state `σ_t` at iteration `t`. -/
@[expose] noncomputable def qip3ExactSigma (V : QIPVerifier 3 VReg MReg) (ε γ : ℝ) (t : ℕ) :
    Matrix MReg MReg ℂ :=
  traceNormalize (NormedSpace.exp (ε • (qip3ExactAcc V ε γ t).2))

private theorem qip3ExactAcc_eq_sum (V : QIPVerifier 3 VReg MReg) (ε γ : ℝ) (t : ℕ) :
    (qip3ExactAcc V ε γ t).1 =
        ∑ u ∈ Finset.range t,
          (qip3OracleGain V γ (qip3ExactXi V ε γ u) (qip3ExactSigma V ε γ u)).1 ∧
      (qip3ExactAcc V ε γ t).2 =
        ∑ u ∈ Finset.range t,
          (qip3OracleGain V γ (qip3ExactXi V ε γ u) (qip3ExactSigma V ε γ u)).2 := by
  induction t with
  | zero => simp [qip3ExactAcc]
  | succ t ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih.1, ← ih.2]
      exact ⟨rfl, rfl⟩

/-- **Exact MMWU completeness**: if `c ≤ qipUnitaryValue V` (`0 ≤ s < c ≤ 1`), the deterministic
exact-exponential trajectory hits `qip3FeasibleCert V c s` within `qip3MMWURounds VReg MReg c s`
steps. -/
theorem qip3ExactMMWU_complete (V : QIPVerifier 3 VReg MReg) {c s : ℝ}
    (hs0 : 0 ≤ s) (hsc : s < c) (hc1 : c ≤ 1) (hc_val : c ≤ qipUnitaryValue V) :
    ∃ t < qip3MMWURounds VReg MReg c s,
      qip3FeasibleCert V c s
        (qip3ExactXi V ((c - s) ^ 2 / 512) ((c + s) / 2) t)
        (qip3ExactSigma V ((c - s) ^ 2 / 512) ((c + s) / 2) t) := by
  have : Nonempty (VReg × MReg) := ⟨(V.v0, V.m0)⟩
  have : Nonempty MReg := ⟨V.m0⟩
  let g : ℝ := c - s
  let ε : ℝ := g ^ 2 / 512
  let γ : ℝ := (c + s) / 2
  let T : ℕ := qip3MMWURounds VReg MReg c s
  let A : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ := fun t =>
    (qip3OracleGain V γ (qip3ExactXi V ε γ t) (qip3ExactSigma V ε γ t)).1
  let B : ℕ → Matrix MReg MReg ℂ := fun t =>
    (qip3OracleGain V γ (qip3ExactXi V ε γ t) (qip3ExactSigma V ε γ t)).2
  let W₁ : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ := fun t =>
    NormedSpace.exp (mmwuLogPotential ε A t)
  let W₂ : ℕ → Matrix MReg MReg ℂ := fun t =>
    NormedSpace.exp (mmwuLogPotential ε B t)
  have hξ_eq (t : ℕ) : traceNormalize (W₁ t) = qip3ExactXi V ε γ t := by
    rw [show W₁ t = NormedSpace.exp (ε • (qip3ExactAcc V ε γ t).1) by
      dsimp only [W₁, mmwuLogPotential, A]
      rw [(qip3ExactAcc_eq_sum V ε γ t).1]]
    rfl
  have hσ_eq (t : ℕ) : traceNormalize (W₂ t) = qip3ExactSigma V ε γ t := by
    rw [show W₂ t = NormedSpace.exp (ε • (qip3ExactAcc V ε γ t).2) by
      dsimp only [W₂, mmwuLogPotential, B]
      rw [(qip3ExactAcc_eq_sum V ε γ t).2]]
    rfl
  have hg_pos : 0 < g := sub_pos.mpr hsc
  have hg_le : g ≤ 1 := by linarith
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    nlinarith
  by_contra hnone
  push Not at hnone
  refine mmwu_twoTrack_contradiction V hs0 hsc hc1 (W₁ := W₁) (W₂ := W₂) hc_val ?_ ?_
    (fun t _ => (isHermitian_mmwuLogPotential ε fun u _ =>
      (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).1.1).posSemidef_exp.isHermitian)
    (fun t _ => (isHermitian_mmwuLogPotential ε fun u _ =>
      (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).1.2).posSemidef_exp.isHermitian)
    fun t ht hcert => hnone t ht (hξ_eq t ▸ hσ_eq t ▸ hcert)
  · intro ξ_star hpsd htr
    have hr := mmwu_regret_le (M := A) (T := T) hε0 hε1
      (fun t _ => (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).1.1)
      (fun t _ => (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).2.1) hpsd htr
    have heqW (t : ℕ) : traceNormalize (NormedSpace.exp (mmwuLogPotential ε A t)) =
        qip3ExactXi V ε γ t := hξ_eq t
    simp_rw [hξ_eq, hσ_eq]
    simp_rw [heqW] at hr
    dsimp only [A, ε, γ, g, T] at hr ⊢
    linarith [hr, show (0 : ℝ) ≤ ((c - s) ^ 2 / 512) * qip3MMWURounds VReg MReg c s by
      positivity]
  · intro σ_star hpsd htr
    have hr := mmwu_regret_le (M := B) (T := T) hε0 hε1
      (fun t _ => (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).1.2)
      (fun t _ => (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).2.2) hpsd htr
    have heqW (t : ℕ) : traceNormalize (NormedSpace.exp (mmwuLogPotential ε B t)) =
        qip3ExactSigma V ε γ t := hσ_eq t
    simp_rw [hξ_eq, hσ_eq]
    simp_rw [heqW] at hr
    dsimp only [B, ε, γ, g, T] at hr ⊢
    linarith [hr, show (0 : ℝ) ≤ ((c - s) ^ 2 / 512) * qip3MMWURounds VReg MReg c s by
      positivity]

/-- **Exact MMWU soundness**: if `qipUnitaryValue V ≤ s` (`0 ≤ s < c ≤ 1`), no iterate of the
exact-exponential trajectory satisfies `qip3FeasibleCert V c s`. -/
theorem qip3ExactMMWU_sound (V : QIPVerifier 3 VReg MReg) {c s : ℝ}
    (hs0 : 0 ≤ s) (hsc : s < c) (hc1 : c ≤ 1) (hs_val : qipUnitaryValue V ≤ s)
    (t : ℕ) :
    ¬ qip3FeasibleCert V c s
      (qip3ExactXi V ((c - s) ^ 2 / 512) ((c + s) / 2) t)
      (qip3ExactSigma V ((c - s) ^ 2 / 512) ((c + s) / 2) t) := by
  have : Nonempty (VReg × MReg) := ⟨(V.v0, V.m0)⟩
  have : Nonempty MReg := ⟨V.m0⟩
  let g : ℝ := c - s
  let ε : ℝ := g ^ 2 / 512
  let γ : ℝ := (c + s) / 2
  let A : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ := fun u =>
    (qip3OracleGain V γ (qip3ExactXi V ε γ u) (qip3ExactSigma V ε γ u)).1
  let B : ℕ → Matrix MReg MReg ℂ := fun u =>
    (qip3OracleGain V γ (qip3ExactXi V ε γ u) (qip3ExactSigma V ε γ u)).2
  have hW₁_pd : (NormedSpace.exp (mmwuLogPotential ε A t)).PosDef :=
    ((isHermitian_mmwuLogPotential ε fun u _ => (qip3OracleGain_isHermitian_and_norm_le_one V
      _ _ _).1.1).posSemidef_exp.posDef_iff_isUnit).mpr (Matrix.isUnit_exp _)
  have hW₂_pd : (NormedSpace.exp (mmwuLogPotential ε B t)).PosDef :=
    ((isHermitian_mmwuLogPotential ε fun u _ => (qip3OracleGain_isHermitian_and_norm_le_one V
      _ _ _).1.2).posSemidef_exp.posDef_iff_isUnit).mpr (Matrix.isUnit_exp _)
  have hξ_eq : traceNormalize (NormedSpace.exp (mmwuLogPotential ε A t)) = qip3ExactXi V ε γ t := by
    rw [show NormedSpace.exp (mmwuLogPotential ε A t) =
        NormedSpace.exp (ε • (qip3ExactAcc V ε γ t).1) by
      dsimp only [mmwuLogPotential, A]
      rw [(qip3ExactAcc_eq_sum V ε γ t).1]]
    rfl
  have hσ_eq : traceNormalize (NormedSpace.exp (mmwuLogPotential ε B t)) =
      qip3ExactSigma V ε γ t := by
    rw [show NormedSpace.exp (mmwuLogPotential ε B t) =
        NormedSpace.exp (ε • (qip3ExactAcc V ε γ t).2) by
      dsimp only [mmwuLogPotential, B]
      rw [(qip3ExactAcc_eq_sum V ε γ t).2]]
    rfl
  have hξ_d : IsDensityMatrix (qip3ExactXi V ε γ t) :=
    hξ_eq ▸ ⟨posSemidef_traceNormalize hW₁_pd, trace_traceNormalize hW₁_pd⟩
  have hσ_d : IsDensityMatrix (qip3ExactSigma V ε γ t) :=
    hσ_eq ▸ ⟨posSemidef_traceNormalize hW₂_pd, trace_traceNormalize hW₂_pd⟩
  intro hcert
  have hgt := not_nearFeasible_of_qipUnitaryValue_le V hs0 hsc hc1 hs_val hξ_d hσ_d hcert.1
  linarith [hcert.2, hgt]

/-- **Exact MMWU separation theorem**: under promise
`c ≤ qipUnitaryValue V ∨ qipUnitaryValue V ≤ s` (`0 ≤ s < c ≤ 1`), the deterministic exact
exponential MMWU trajectory `(qip3ExactXi, qip3ExactSigma)` finds `qip3FeasibleCert V c s`
within `qip3MMWURounds VReg MReg c s` steps if and only if `c ≤ qipUnitaryValue V`. -/
theorem qip3ExactMMWU_separates (V : QIPVerifier 3 VReg MReg) {c s : ℝ}
    (hs0 : 0 ≤ s) (hsc : s < c) (hc1 : c ≤ 1)
    (hpromise : c ≤ qipUnitaryValue V ∨ qipUnitaryValue V ≤ s) :
    (∃ t < qip3MMWURounds VReg MReg c s,
      qip3FeasibleCert V c s
        (qip3ExactXi V ((c - s) ^ 2 / 512) ((c + s) / 2) t)
        (qip3ExactSigma V ((c - s) ^ 2 / 512) ((c + s) / 2) t)) ↔
      c ≤ qipUnitaryValue V := by
  constructor
  · rintro ⟨t, _, hcert⟩
    rcases hpromise with hc_val | hs_val
    · exact hc_val
    · exact False.elim (qip3ExactMMWU_sound V hs0 hsc hc1 hs_val t hcert)
  · exact qip3ExactMMWU_complete V hs0 hsc hc1

end MMWUSeparation

end Cslib.Quantum
