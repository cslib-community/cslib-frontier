/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PerturbationProjection
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Block Extremal Loewner Bounds and Local Schrieffer–Wolff Pullback

This module formalizes the analytic core of constant-energy-density locality reductions for local
Hamiltonians, replacing global inverse-polynomial penalties ([KempeKitaevRegev2006]) with additive
ancilla penalties `H_0 = ∑_a P_{1,a}` and constant-depth unitary pullbacks suitable for lifting
circuit-depth lower bounds such as [AnshuBreuckmannNirkhe2023]:

1. **Zero-block extremal Loewner AM–GM bounds (`zeroBlock_groundAncilla_vanish`,
   `zeroBlock_rayleigh_ge`, `zeroBlock_strict_rayleigh_ge`):** any Hermitian perturbation `M`
   vanishing on the ground-ancilla block `Π_T M Π_T = 0` with operator norm `≤ β` satisfies
   `-(η β) ‖φ‖² - (1 + η⁻¹) β ⟨φ, H_{0,T} φ⟩ ≤ ⟨φ, M φ⟩` for all `η > 0`; when additionally
   `Π_T M = M Π_T = 0`, the identity shift vanishes (`-β ⟨φ, H_{0,T} φ⟩ ≤ ⟨φ, M φ⟩`).
2. **Unconditional spectral and density-matrix pullback (`groundEnergy_conj_unitary`,
   `groundEnergy_mul_norm_sq_le_sysLift`, `loewner_trace_pullback`, `exists_ancillaGroundLift`,
   `localSW_groundEnergy_and_pullback_with_excited`, `localSW_groundEnergy_and_pullback`):**
   under per-ancilla incidence absorption `∑_{j : a ∈ T_j} (1 + η⁻¹) β_j + ∑_{l : a ∈ S_l} α_l ≤ 1`
   and any unitary `U ∈ unitaryGroup`, ground energy is preserved within `δ = η ∑ β_j + δ_R` and
   every low-energy mixed state `ρ` pulls back via `σ = Tr_anc(U ρ Uᴴ)` with excess energy at most
   `(τ' + 2 δ) / γ`.
3. **Multi-round locality-excess halving, telescoping, PSD normalization, operator-level qPCP gap
   transfer, exact integer bisection, and strict ancilla frustration (`localityStep_sub_two`,
   `localityStep_iter_le_three`, `multiRound_groundEnergy_telescope`,
   `multiRound_geometric_error_le`, `psdNorm_energy_pullback`, `abs_groundEnergy_sub_le_of_opNorm`,
   `groundEnergy_gap_transfer_of_opNorm_approx`, `bisectIter_invariant`,
   `ancillaGadget_noncommuting_strictly_frustrated`).**

## Main definitions

* `Cslib.Quantum.AncMat`, `Cslib.Quantum.matCLM`, `Cslib.Quantum.rayleigh`,
  `Cslib.Quantum.sysLift`: matrix algebra, Rayleigh form, and system lift on `ι × (Fin m → Bool)`.
* `Cslib.Quantum.ancZeroProj`, `Cslib.Quantum.ancPenalty`: ground-ancilla projector `Π_T` and
  additive ancilla excitation penalty `H_{0,T}`.
* `Cslib.Quantum.localityStep`, `Cslib.Quantum.bisectStep`, `Cslib.Quantum.bisectIter`:
  subdivision locality-descent step and exact dyadic integer bisection.

## Main results

* `Cslib.Quantum.zeroBlock_rayleigh_ge`, `Cslib.Quantum.zeroBlock_strict_rayleigh_ge`:
  zero-block extremal Loewner bounds.
* `Cslib.Quantum.localSW_groundEnergy_and_pullback_with_excited`,
  `Cslib.Quantum.localSW_groundEnergy_and_pullback`: unconditional two-sided ground-energy
  preservation and mixed-state density-matrix pullback.
* `Cslib.Quantum.multiRound_groundEnergy_telescope`,
  `Cslib.Quantum.multiRound_geometric_error_le`: exact multi-round error telescoping.
* `Cslib.Quantum.groundEnergy_gap_transfer_of_opNorm_approx`, `Cslib.Quantum.bisectIter_invariant`:
  operator-level gap-preserving qPCP transfer and exact integer bisection invariant.
* `Cslib.Quantum.ancillaGadget_noncommuting_strictly_frustrated`: quantitative strict spectral
  frustration and non-commutativity of the 2-local ancilla gadget pair.

## References

* [J. Kempe, A. Kitaev, O. Regev, *The Complexity of the Local Hamiltonian Problem*]
  [KempeKitaevRegev2006].
* [A. Anshu, N. P. Breuckmann, C. Nirkhe, *NLTS Hamiltonians from Good Quantum Codes*]
  [AnshuBreuckmannNirkhe2023].
-/

public section

namespace Cslib.Quantum

open Finset Matrix
open scoped InnerProductSpace Kronecker ComplexOrder

/-! ### Section 1: Ancilla-register operators and Zero-Block Extremal Loewner Bounds -/

section ZeroBlock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Square matrix algebra on data space `ι` tensored with `m` ancilla qubits. -/
abbrev AncMat (ι : Type*) (m : ℕ) := Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ

/-- Continuous linear map on `EuclideanSpace ℂ` induced by an `AncMat ι m`. -/
noncomputable abbrev matCLM {m : ℕ} (M : AncMat ι m) := toEuclideanCLM (𝕜 := ℂ) M

/-- Real Rayleigh form `Re ⟪φ, M φ⟫` on `EuclideanSpace ℂ (ι × (Fin m → Bool))`. -/
noncomputable abbrev rayleigh {m : ℕ} (M : AncMat ι m) (φ) := (⟪φ, matCLM M φ⟫_ℂ).re

/-- Embedding `H ⊗ I_anc` onto data space `ι` tensored with `m` ancilla qubits. -/
abbrev sysLift (m : ℕ) (H : Matrix ι ι ℂ) : AncMat ι m := H ⊗ₖ 1

/-- Ground-ancilla projector `Π_T = I ⊗ ∏_{a ∈ T} |0⟩⟨0|_a`. -/
@[expose] noncomputable def ancZeroProj (ι : Type*) [DecidableEq ι] {m : ℕ} (T : Finset (Fin m)) :
    AncMat ι m := diagonal fun p => if ∀ a ∈ T, p.2 a = false then 1 else 0

/-- Additive ancilla excitation penalty `H_{0,T} = ∑_{a ∈ T} I ⊗ |1⟩⟨1|_a`. -/
@[expose] noncomputable def ancPenalty (ι : Type*) [DecidableEq ι] {m : ℕ} (T : Finset (Fin m)) :
    AncMat ι m := diagonal fun p => ∑ a ∈ T, if p.2 a = true then 1 else 0

omit [Fintype ι] in
/-- `ancZeroProj ι T` is Hermitian. -/
theorem ancZeroProj_isHermitian {m : ℕ} (T : Finset (Fin m)) :
    (ancZeroProj ι T).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _
    (funext fun p => by by_cases h : ∀ a ∈ T, p.2 a = false <;> simp [h])

omit [Fintype ι] in
/-- `ancPenalty ι T` is Hermitian. -/
theorem ancPenalty_isHermitian {m : ℕ} (T : Finset (Fin m)) :
    (ancPenalty ι T).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun p => by
    change star (∑ a ∈ T, if p.2 a = true then (1 : ℂ) else 0) = _
    rw [star_sum]
    exact sum_congr rfl fun a _ => by by_cases h : p.2 a = true <;> simp [h])

private lemma abs_re_le {m : ℕ} {M : AncMat ι m} {β : ℝ}
    (h : ∀ u, ‖matCLM M u‖ ≤ β * ‖u‖) (u v) :
    |(⟪u, matCLM M v⟫_ℂ).re| ≤ β * ‖u‖ * ‖v‖ :=
  ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans <| by
    nlinarith [norm_nonneg u, h v]

private lemma rayleigh_ancPenalty {m : ℕ} (T : Finset (Fin m)) (φ) :
    rayleigh (ancPenalty ι T) φ = ∑ p, ∑ a ∈ T, if p.2 a = true then ‖φ.ofLp p‖ ^ 2 else 0 := by
  rw [rayleigh, EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM, ancPenalty]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, sum_mul, Complex.re_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun a _ => by
    split_ifs <;> simp [Complex.mul_conj, -Complex.ofReal_pow, Complex.normSq_eq_norm_sq]

private lemma norm_sq_ancZeroProj_le {m : ℕ} (T : Finset (Fin m))
    (φ : EuclideanSpace ℂ (ι × (Fin m → Bool))) :
    ‖matCLM (ancZeroProj ι T) φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun p _ => ?_
  simp only [matCLM, ofLp_toEuclideanCLM, ancZeroProj, mulVec_diagonal]
  split_ifs
  · rw [one_mul]
  · rw [zero_mul, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _

private lemma norm_sq_sub_ancZeroProj_le_rayleigh_ancPenalty {m : ℕ} (T : Finset (Fin m))
    (φ : EuclideanSpace ℂ (ι × (Fin m → Bool))) :
    ‖φ - matCLM (ancZeroProj ι T) φ‖ ^ 2 ≤ rayleigh (ancPenalty ι T) φ := by
  rw [EuclideanSpace.norm_sq_eq, rayleigh_ancPenalty]
  refine sum_le_sum fun p _ => ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, matCLM, ofLp_toEuclideanCLM, ancZeroProj,
    mulVec_diagonal]
  by_cases hp : ∀ a ∈ T, p.2 a = false
  · rw [ite_eq_left hp, one_mul, sub_self, norm_zero, zero_pow two_ne_zero]
    exact sum_nonneg fun a _ => by split_ifs <;> positivity
  · rw [ite_eq_right hp, zero_mul, sub_zero]
    push Not at hp
    obtain ⟨a₀, ha₀, htrue⟩ := hp
    have htrue' : p.2 a₀ = true := Bool.eq_true_of_not_eq_false htrue
    calc ‖φ.ofLp p‖ ^ 2
        = if p.2 a₀ = true then ‖φ.ofLp p‖ ^ 2 else 0 := by rw [ite_eq_left htrue']
      _ ≤ ∑ a ∈ T, if p.2 a = true then ‖φ.ofLp p‖ ^ 2 else 0 :=
          single_le_sum (f := fun a => if p.2 a = true then ‖φ.ofLp p‖ ^ 2 else 0)
            (fun a _ => by split_ifs <;> positivity) ha₀

private lemma zeroBlock_inner {m : ℕ} (T : Finset (Fin m)) {X : AncMat ι m}
    (h0 : ancZeroProj ι T * X * ancZeroProj ι T = 0) (φ) :
    ⟪matCLM (ancZeroProj ι T) φ, matCLM X (matCLM (ancZeroProj ι T) φ)⟫_ℂ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_toEuclideanCLM (ancZeroProj_isHermitian T)]
  change ⟪φ, (matCLM (ancZeroProj ι T) * matCLM X * matCLM (ancZeroProj ι T)) φ⟫_ℂ = 0
  simp only [matCLM, ← map_mul, h0, map_zero, zero_apply, inner_zero_right]

/-- Any zero-block operator `Π_T M Π_T = 0` has vanishing Rayleigh expectation on every vector
in the ground-ancilla subspace `Π_T φ = φ`. -/
theorem zeroBlock_groundAncilla_vanish {m : ℕ} (T : Finset (Fin m)) {M : AncMat ι m}
    (h0 : ancZeroProj ι T * M * ancZeroProj ι T = 0)
    {φ : EuclideanSpace ℂ (ι × (Fin m → Bool))} (hφ : matCLM (ancZeroProj ι T) φ = φ) :
    rayleigh M φ = 0 := by
  rw [rayleigh, ← hφ, zeroBlock_inner T h0 φ, Complex.zero_re]

/-- **Zero-Block Extremal Loewner AM–GM Bound:** for Hermitian `M` with `Π_T M Π_T = 0` and
operator norm `≤ β`, `-(η β) ‖φ‖² - (1 + η⁻¹) β ⟨φ, H_{0,T} φ⟩ ≤ ⟨φ, M φ⟩` for all `η > 0`. -/
theorem zeroBlock_rayleigh_ge {m : ℕ} (T : Finset (Fin m)) {M : AncMat ι m} (hM : M.IsHermitian)
    (h0 : ancZeroProj ι T * M * ancZeroProj ι T = 0) {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 < η)
    (hnorm : ∀ u, ‖matCLM M u‖ ≤ β * ‖u‖) (φ : EuclideanSpace ℂ (ι × (Fin m → Bool))) :
    -(η * β) * ‖φ‖ ^ 2 - (1 + η⁻¹) * β * rayleigh (ancPenalty ι T) φ ≤ rayleigh M φ := by
  let L := matCLM M
  let φ₀ := matCLM (ancZeroProj ι T) φ
  let φ₁ := φ - φ₀
  have hsplit : rayleigh M φ = 2 * (⟪φ₀, L φ₁⟫_ℂ).re + (⟪φ₁, L φ₁⟫_ℂ).re := by
    rw [rayleigh]
    conv_lhs => rw [(add_sub_cancel φ₀ φ).symm]
    simp only [map_add, inner_add_left, inner_add_right, Complex.add_re]
    rw [zeroBlock_inner T h0 φ, Complex.zero_re, ← ContinuousLinearMap.adjoint_inner_left,
      adjoint_toEuclideanCLM hM, ← inner_conj_symm, Complex.conj_re]
    linarith
  have hamgm : 2 * ‖φ₀‖ * ‖φ₁‖ ≤ η * ‖φ₀‖ ^ 2 + η⁻¹ * ‖φ₁‖ ^ 2 := by
    rw [← mul_le_mul_iff_left₀ hη]
    field_simp [hη.ne']
    nlinarith [sq_nonneg (η * ‖φ₀‖ - ‖φ₁‖)]
  have hcross : -(β * (η * ‖φ₀‖ ^ 2 + η⁻¹ * ‖φ₁‖ ^ 2)) ≤ 2 * (⟪φ₀, L φ₁⟫_ℂ).re := by
    have h1 := (abs_le.mp (abs_re_le hnorm φ₀ φ₁)).1
    nlinarith
  have hdiag : -(β * ‖φ₁‖ ^ 2) ≤ (⟪φ₁, L φ₁⟫_ℂ).re := by
    have h1 := (abs_le.mp (abs_re_le hnorm φ₁ φ₁)).1
    nlinarith
  have h0le : ‖φ₀‖ ^ 2 ≤ ‖φ‖ ^ 2 := norm_sq_ancZeroProj_le T φ
  have h1le : ‖φ₁‖ ^ 2 ≤ rayleigh (ancPenalty ι T) φ :=
    norm_sq_sub_ancZeroProj_le_rayleigh_ancPenalty T φ
  have hηinv : 0 ≤ 1 + η⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h0le (mul_nonneg hη.le hβ),
    mul_le_mul_of_nonneg_left h1le (mul_nonneg hηinv hβ)]

/-- **Strict Zero-Block Loewner Bound (Excited-Sector Coupling):** if `Π_T N = 0` and `N Π_T = 0`
with operator norm `≤ α`, then `-α ⟨φ, H_{0,T} φ⟩ ≤ ⟨φ, N φ⟩` with zero identity shift. -/
theorem zeroBlock_strict_rayleigh_ge {m : ℕ} (T : Finset (Fin m)) {N : AncMat ι m}
    (hL : ancZeroProj ι T * N = 0) (hR : N * ancZeroProj ι T = 0) {α : ℝ} (hα : 0 ≤ α)
    (hnorm : ∀ u, ‖matCLM N u‖ ≤ α * ‖u‖) (φ : EuclideanSpace ℂ (ι × (Fin m → Bool))) :
    -α * rayleigh (ancPenalty ι T) φ ≤ rayleigh N φ := by
  let φ₀ := matCLM (ancZeroProj ι T) φ
  let φ₁ := φ - φ₀
  have hN0 : matCLM N φ₀ = 0 := by
    change (matCLM N * matCLM (ancZeroProj ι T)) φ = 0
    simp only [matCLM, ← map_mul, hR, map_zero, zero_apply]
  have h0N : ⟪φ₀, matCLM N φ₁⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      adjoint_toEuclideanCLM (ancZeroProj_isHermitian T)]
    change ⟪φ, (matCLM (ancZeroProj ι T) * matCLM N) φ₁⟫_ℂ = 0
    simp only [matCLM, ← map_mul, hL, map_zero, zero_apply, inner_zero_right]
  have hray : rayleigh N φ = (⟪φ₁, matCLM N φ₁⟫_ℂ).re := by
    rw [rayleigh]
    have hsplit : φ = φ₀ + φ₁ := (add_sub_cancel φ₀ φ).symm
    conv_lhs => rw [hsplit]
    rw [map_add, hN0, zero_add, inner_add_left, h0N, zero_add]
  have hdiag : -(α * ‖φ₁‖ ^ 2) ≤ (⟪φ₁, matCLM N φ₁⟫_ℂ).re := by
    have h1 := (abs_le.mp (abs_re_le hnorm φ₁ φ₁)).1
    nlinarith
  have h1le : ‖φ₁‖ ^ 2 ≤ rayleigh (ancPenalty ι T) φ :=
    norm_sq_sub_ancZeroProj_le_rayleigh_ancPenalty T φ
  nlinarith [mul_le_mul_of_nonneg_left h1le hα]

end ZeroBlock

/-! ### Section 2: Unconditional Spectral Invariance and Density-Matrix Pullback -/

section SpectralPullback

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma rayleigh_conj_eq {m : ℕ} (A B : AncMat ι m)
    (φ : EuclideanSpace ℂ (ι × (Fin m → Bool))) :
    rayleigh (B * A * Bᴴ) φ = rayleigh A (matCLM Bᴴ φ) := by
  have hadj : ContinuousLinearMap.adjoint (matCLM B) = matCLM Bᴴ := by
    change star (toEuclideanCLM (𝕜 := ℂ) B) = toEuclideanCLM (𝕜 := ℂ) (star B)
    rw [map_star]
  simp only [rayleigh]
  congr 1
  have hmul : matCLM (B * A * Bᴴ) φ = matCLM B (matCLM A (matCLM Bᴴ φ)) := by
    simp only [matCLM, map_mul]
    rfl
  rw [hmul, ← ContinuousLinearMap.adjoint_inner_left, hadj]

/-- Unitary conjugation preserves `groundEnergy`. -/
theorem groundEnergy_conj_unitary [Nonempty ι] {m : ℕ} {Htilde U : AncMat ι m}
    (hHtilde : Htilde.IsHermitian) (hU : U ∈ unitaryGroup (ι × (Fin m → Bool)) ℂ)
    (hH' : (U * Htilde * Uᴴ).IsHermitian) :
    groundEnergy hH' = groundEnergy hHtilde := by
  have hU' : Uᴴ ∈ unitaryGroup (ι × (Fin m → Bool)) ℂ :=
    mem_unitaryGroup_iff.mpr (by
      simpa only [star_eq_conjTranspose, conjTranspose_conjTranspose] using
        mem_unitaryGroup_iff'.mp hU)
  have hnormU : ∀ φ, ‖matCLM U φ‖ = ‖φ‖ :=
    (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU
  have hnormU' : ∀ φ, ‖matCLM Uᴴ φ‖ = ‖φ‖ :=
    (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM Uᴴ).mp hU'
  have hle1 : groundEnergy hHtilde ≤ groundEnergy hH' := by
    refine le_groundEnergy_of_rayleigh hH' fun φ => ?_
    change groundEnergy hHtilde * ‖φ‖ ^ 2 ≤ rayleigh (U * Htilde * Uᴴ) φ
    rw [rayleigh_conj_eq, ← hnormU' φ]
    exact groundEnergy_mul_norm_sq_le hHtilde (matCLM Uᴴ φ)
  have hle2 : groundEnergy hH' ≤ groundEnergy hHtilde := by
    refine le_groundEnergy_of_rayleigh hHtilde fun φ => ?_
    have hback : Htilde = Uᴴ * (U * Htilde * Uᴴ) * U := by
      have h1 : Uᴴ * U = 1 := by
        simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
      calc Htilde = 1 * Htilde * 1 := by simp only [Matrix.one_mul, Matrix.mul_one]
        _ = (Uᴴ * U) * Htilde * (Uᴴ * U) := by rw [h1]
        _ = Uᴴ * (U * Htilde * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    change groundEnergy hH' * ‖φ‖ ^ 2 ≤ rayleigh Htilde φ
    conv_rhs => rw [hback]
    have hconj : rayleigh (Uᴴ * (U * Htilde * Uᴴ) * U) φ =
        rayleigh (U * Htilde * Uᴴ) (matCLM U φ) := by
      simpa only [conjTranspose_conjTranspose] using rayleigh_conj_eq (U * Htilde * Uᴴ) Uᴴ φ
    rw [hconj, ← hnormU φ]
    exact groundEnergy_mul_norm_sq_le hH' (matCLM U φ)
  exact le_antisymm hle2 hle1

/-- Variational lower bound for the system-lifted operator `H ⊗ I_anc`. -/
theorem groundEnergy_mul_norm_sq_le_sysLift [Nonempty ι] {m : ℕ} {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (φ : EuclideanSpace ℂ (ι × (Fin m → Bool))) :
    groundEnergy hH * ‖φ‖ ^ 2 ≤ rayleigh (sysLift m H) φ := by
  let slice (b : Fin m → Bool) : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => φ.ofLp (i, b)
  have hnorm : ‖φ‖ ^ 2 = ∑ b : Fin m → Bool, ‖slice b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun b _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
  have hinner : ⟪φ, matCLM (sysLift m H) φ⟫_ℂ =
      ∑ b : Fin m → Bool, ⟪slice b, toEuclideanCLM (𝕜 := ℂ) H (slice b)⟫_ℂ := by
    rw [matCLM, inner_toEuclideanCLM_eq_sum, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun b _ => ?_
    rw [inner_toEuclideanCLM_eq_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type_right, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [sysLift, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, slice]
  have hray : rayleigh (sysLift m H) φ =
      ∑ b : Fin m → Bool, (⟪slice b, toEuclideanCLM (𝕜 := ℂ) H (slice b)⟫_ℂ).re := by
    rw [rayleigh, hinner, Complex.re_sum]
  rw [hnorm, hray, mul_sum]
  exact sum_le_sum fun b _ => groundEnergy_mul_norm_sq_le hH (slice b)

private lemma trace_mul_re_nonneg_of_rayleigh_nonneg {m : ℕ} {A B : AncMat ι m}
    (hA : ∀ φ, 0 ≤ rayleigh A φ) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  let hBh := hB.isHermitian
  let U : AncMat ι m := (hBh.eigenvectorUnitary : AncMat ι m)
  let D : AncMat ι m := diagonal (RCLike.ofReal ∘ hBh.eigenvalues)
  have hspec : B = U * D * Uᴴ := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hBh.spectral_theorem
  have htr : (A * B).trace = (Uᴴ * A * U * D).trace := by
    rw [hspec, ← Matrix.mul_assoc A, Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace, Complex.re_sum]
  refine sum_nonneg fun p _ => ?_
  simp only [Matrix.diag_apply, D, Matrix.mul_diagonal, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal]
  rw [mul_comm, Complex.re_ofReal_mul]
  let ep : EuclideanSpace ℂ (ι × (Fin m → Bool)) := WithLp.toLp 2 (Pi.single p 1)
  have hentry : (Uᴴ * A * U) p p = ⟪ep, matCLM (Uᴴ * A * U) ep⟫_ℂ := by
    rw [matCLM, inner_toEuclideanCLM_eq_sum]
    rw [sum_eq_single p]
    · rw [sum_eq_single p]
      · simp [ep]
      · intro q _ hq; simp [ep, Pi.single_eq_of_ne hq]
      · intro h; exact absurd (mem_univ p) h
    · intro q _ hq
      exact sum_eq_zero fun r _ => by simp [ep, Pi.single_eq_of_ne hq]
    · intro h; exact absurd (mem_univ p) h
  have hdiag : ((Uᴴ * A * U) p p).re = rayleigh A (matCLM U ep) := by
    rw [hentry]
    simpa only [conjTranspose_conjTranspose] using rayleigh_conj_eq A Uᴴ ep
  rw [hdiag]
  exact mul_nonneg (hB.eigenvalues_nonneg p) (hA _)

/-- A Rayleigh lower bound `γ (H ⊗ I) - c I ≤ U Htilde Uᴴ` lifts unconditionally to the
mixed-state trace pullback on `partialTraceRight (U * ρ * Uᴴ)`. -/
theorem loewner_trace_pullback {m : ℕ} {H : Matrix ι ι ℂ} {Htilde U : AncMat ι m}
    (hU : U ∈ unitaryGroup (ι × (Fin m → Bool)) ℂ) {γ c : ℝ}
    (hRay : ∀ φ, γ * rayleigh (sysLift m H) φ - c * ‖φ‖ ^ 2 ≤ rayleigh (U * Htilde * Uᴴ) φ)
    (ρ : AncMat ι m) (hρ : IsDensityMatrix ρ) :
    γ * (H * partialTraceRight (U * ρ * Uᴴ)).trace.re ≤ (Htilde * ρ).trace.re + c := by
  let σ : AncMat ι m := U * ρ * Uᴴ
  have hσ : IsDensityMatrix σ := hρ.conj_unitary hU
  let D : AncMat ι m := U * Htilde * Uᴴ + (c : ℂ) • (1 : AncMat ι m) - (γ : ℂ) • sysLift m H
  have hD : ∀ φ, 0 ≤ rayleigh D φ := by
    intro φ
    have h1 : rayleigh (1 : AncMat ι m) φ = ‖φ‖ ^ 2 := by
      rw [rayleigh, matCLM, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      change ((‖φ‖ : ℂ) ^ 2).re = ‖φ‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hexp : rayleigh D φ =
        rayleigh (U * Htilde * Uᴴ) φ + c * ‖φ‖ ^ 2 - γ * rayleigh (sysLift m H) φ := by
      simp only [D, rayleigh, matCLM, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply,
        inner_sub_right, inner_add_right, inner_smul_right, Complex.sub_re, Complex.add_re,
        Complex.re_ofReal_mul]
      rw [← rayleigh, ← rayleigh, ← rayleigh, h1]
    linarith [hRay φ]
  have hnonneg : 0 ≤ (D * σ).trace.re := trace_mul_re_nonneg_of_rayleigh_nonneg hD hσ.posSemidef
  have hU1 : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have htr1 : (U * Htilde * Uᴴ * σ).trace = (Htilde * ρ).trace := by
    have hmul : U * Htilde * Uᴴ * σ = U * (Htilde * ρ) * Uᴴ := by
      simp only [σ, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
    rw [hmul, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
  have htrD : (D * σ).trace =
      (Htilde * ρ).trace + (c : ℂ) - (γ : ℂ) * (H * partialTraceRight σ).trace := by
    simp only [D, sub_mul, add_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Matrix.one_mul, htr1, hσ.trace_eq_one, mul_one,
      sysLift, trace_kronecker_one_mul]
  have hre : (D * σ).trace.re =
      (Htilde * ρ).trace.re + c - γ * (H * partialTraceRight σ).trace.re := by
    rw [htrD]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  linarith

/-- Tensoring a ground state of `H` with `|0^m⟩` witnesses the ancilla-ground lift. -/
theorem exists_ancillaGroundLift [Nonempty ι] {m : ℕ} {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ φ₀ : EuclideanSpace ℂ (ι × (Fin m → Bool)), ‖φ₀‖ = 1 ∧
      (∀ S, matCLM (ancZeroProj ι S) φ₀ = φ₀) ∧
      rayleigh (ancPenalty ι univ) φ₀ = 0 ∧
      rayleigh (sysLift m H) φ₀ = groundEnergy hH := by
  obtain ⟨ψ, hψn, _, hψe⟩ := exists_groundState hH
  let z0 : Fin m → Bool := fun _ => false
  let φ₀ : EuclideanSpace ℂ (ι × (Fin m → Bool)) :=
    WithLp.toLp 2 fun p => if p.2 = z0 then ψ.ofLp p.1 else 0
  have hnorm_sq : ‖φ₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    have hcollapse : ∑ b : Fin m → Bool, ∑ i : ι, ‖φ₀.ofLp (i, b)‖ ^ 2 =
        ∑ i : ι, ‖ψ.ofLp i‖ ^ 2 := by
      rw [sum_eq_single z0]
      · exact sum_congr rfl fun i _ => by simp [φ₀]
      · intro b _ hb; exact sum_eq_zero fun i _ => by simp [φ₀, hb]
      · intro h; exact absurd (mem_univ z0) h
    rw [hcollapse, ← EuclideanSpace.norm_sq_eq, hψn, one_pow]
  have hnorm1 : ‖φ₀‖ = 1 := by nlinarith [norm_nonneg φ₀]
  have hproj : ∀ S, matCLM (ancZeroProj ι S) φ₀ = φ₀ := by
    intro S; ext ⟨i, b⟩
    simp only [matCLM, ofLp_toEuclideanCLM, ancZeroProj, mulVec_diagonal]
    by_cases hb : b = z0
    · subst hb; simp [φ₀, z0]
    · simp [φ₀, hb]
  have hpen : rayleigh (ancPenalty ι univ) φ₀ = 0 := by
    rw [rayleigh, matCLM, inner_toEuclideanCLM_eq_sum]
    simp only [ancPenalty, diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true, Complex.re_sum]
    refine sum_eq_zero fun ⟨i, b⟩ _ => ?_
    by_cases hb : b = z0
    · subst hb; simp [z0]
    · simp [φ₀, hb]
  have hsys : rayleigh (sysLift m H) φ₀ = groundEnergy hH := by
    have hinner : ⟪φ₀, matCLM (sysLift m H) φ₀⟫_ℂ = ⟪ψ, toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ := by
      rw [matCLM, inner_toEuclideanCLM_eq_sum, inner_toEuclideanCLM_eq_sum,
        Fintype.sum_prod_type_right, sum_eq_single z0]
      · refine sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_prod_type_right, sum_comm]
        refine sum_congr rfl fun j _ => ?_
        simp only [sysLift, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          ite_mul, zero_mul, φ₀, sum_ite_eq', mem_univ, ite_true]
      · intro b _ hb
        exact sum_eq_zero fun i _ => sum_eq_zero fun p _ => by simp [φ₀, hb]
      · intro h; exact absurd (mem_univ z0) h
    rw [rayleigh, hinner, hψe]
  exact ⟨φ₀, hnorm1, hproj, hpen, hsys⟩

private lemma sum_ancPenalty_eq_weighted {m : ℕ} {K : Type*} [Fintype K]
    (S : K → Finset (Fin m)) (c : K → ℝ) (φ : EuclideanSpace ℂ (ι × (Fin m → Bool))) :
    ∑ k : K, c k * rayleigh (ancPenalty ι (S k)) φ =
      ∑ a : Fin m, (∑ k ∈ univ.filter (fun k => a ∈ S k), c k) *
        (∑ p : ι × (Fin m → Bool), if p.2 a = true then ‖φ.ofLp p‖ ^ 2 else 0) := by
  let w a : ℝ := ∑ p : ι × (Fin m → Bool), if p.2 a = true then ‖φ.ofLp p‖ ^ 2 else 0
  have hw T : rayleigh (ancPenalty ι T) φ = ∑ a ∈ T, w a := by
    rw [rayleigh_ancPenalty, sum_comm]
  change ∑ k : K, c k * rayleigh (ancPenalty ι (S k)) φ =
      ∑ a : Fin m, (∑ k ∈ univ.filter (fun k => a ∈ S k), c k) * w a
  simp only [hw, mul_sum, sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

/-- **Unconditional Two-Family Local Schrieffer–Wolff Ground-Energy & Mixed-State Pullback:**
handles both strict excited-sector zero-block couplings `N l` (`Π_{S_l} N_l = N_l Π_{S_l} = 0`,
zero identity shift) and off-diagonal zero-block couplings `M j` (`Π_{T_j} M_j Π_{T_j} = 0`,
absorbed via AM–GM parameter `η > 0`), under the additive per-ancilla incidence condition
`∑_{j : a ∈ T_j} (1 + η⁻¹) β_j + ∑_{l : a ∈ S_l} α_l ≤ 1`. -/
theorem localSW_groundEnergy_and_pullback_with_excited [Nonempty ι] {m : ℕ}
    {J L : Type*} [Fintype J] [Fintype L]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {Htilde U Ppos R : AncMat ι m}
    (hHtilde : Htilde.IsHermitian) (hU : U ∈ unitaryGroup (ι × (Fin m → Bool)) ℂ)
    {M : J → AncMat ι m} {T : J → Finset (Fin m)} {β : J → ℝ}
    {N : L → AncMat ι m} {S : L → Finset (Fin m)} {α : L → ℝ}
    {γ η δR : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hR : ∀ u, ‖matCLM R u‖ ≤ δR * ‖u‖)
    (hP : (∀ φ, 0 ≤ rayleigh Ppos φ) ∧ ancZeroProj ι univ * Ppos * ancZeroProj ι univ = 0)
    (hN : ∀ l, 0 ≤ α l ∧ ancZeroProj ι (S l) * N l = 0 ∧ N l * ancZeroProj ι (S l) = 0 ∧
      ∀ u, ‖matCLM (N l) u‖ ≤ α l * ‖u‖)
    (hM : ∀ j, 0 ≤ β j ∧ (M j).IsHermitian ∧ ancZeroProj ι (T j) * M j * ancZeroProj ι (T j) = 0 ∧
      ∀ u, ‖matCLM (M j) u‖ ≤ β j * ‖u‖)
    (hdec : U * Htilde * Uᴴ =
      ancPenalty ι univ + (γ : ℂ) • sysLift m H + Ppos + (∑ l, N l) + (∑ j, M j) + R)
    (hinc : ∀ a : Fin m,
      (∑ j ∈ univ.filter (fun j => a ∈ T j), (1 + η⁻¹) * β j) +
      (∑ l ∈ univ.filter (fun l => a ∈ S l), α l) ≤ 1) :
    |groundEnergy hHtilde - γ * groundEnergy hH| ≤ η * ∑ j, β j + δR ∧
    ∀ ρ τ', IsDensityMatrix ρ → (Htilde * ρ).trace.re ≤ groundEnergy hHtilde + τ' →
      (H * partialTraceRight (U * ρ * Uᴴ)).trace.re ≤
        groundEnergy hH + (τ' + 2 * (η * ∑ j, β j + δR)) / γ := by
  let δ := η * ∑ j, β j + δR
  have hH' : (U * Htilde * Uᴴ).IsHermitian := by
    simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hHtilde.eq,
      Matrix.mul_assoc]
  have hExp (φ) : rayleigh (U * Htilde * Uᴴ) φ = rayleigh (ancPenalty ι univ) φ +
      γ * rayleigh (sysLift m H) φ + rayleigh Ppos φ + (∑ l, rayleigh (N l) φ) +
      (∑ j, rayleigh (M j) φ) + rayleigh R φ := by
    simp only [rayleigh, hdec, matCLM, map_add, map_smul, map_sum, add_apply, smul_apply,
      sum_apply, inner_add_right, inner_sum, inner_smul_right, Complex.add_re, Complex.re_sum,
      Complex.re_ofReal_mul]
  have hRay (φ) : γ * rayleigh (sysLift m H) φ - δ * ‖φ‖ ^ 2 ≤ rayleigh (U * Htilde * Uᴴ) φ := by
    have hMsum := sum_le_sum fun j (_ : j ∈ univ) => by
      obtain ⟨hβ, hMh, hM0, hMn⟩ := hM j
      exact zeroBlock_rayleigh_ge (T j) hMh hM0 hβ hη hMn φ
    have hNsum := sum_le_sum fun l (_ : l ∈ univ) => by
      obtain ⟨hα, hNL, hNR, hNn⟩ := hN l
      exact zeroBlock_strict_rayleigh_ge (S l) hNL hNR hα hNn φ
    simp only [sum_sub_distrib, ← sum_mul, ← mul_sum, ← neg_mul] at hMsum
    simp only [neg_mul, sum_neg_distrib] at hNsum
    have hpen : (∑ j, (1 + η⁻¹) * β j * rayleigh (ancPenalty ι (T j)) φ) +
        (∑ l, α l * rayleigh (ancPenalty ι (S l)) φ) ≤ rayleigh (ancPenalty ι univ) φ := by
      rw [sum_ancPenalty_eq_weighted, sum_ancPenalty_eq_weighted, rayleigh_ancPenalty, sum_comm,
        ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      rw [← add_mul]
      exact mul_le_of_le_one_left (sum_nonneg fun p _ => by split_ifs <;> positivity) (hinc a)
    rw [hExp φ]
    linarith [hP.1 φ, (abs_le.mp (abs_re_le hR φ φ)).1]
  have hge : γ * groundEnergy hH - δ ≤ groundEnergy hHtilde := by
    rw [← groundEnergy_conj_unitary hHtilde hU hH']
    exact le_groundEnergy_of_rayleigh hH' fun φ => by
      nlinarith [hRay φ, groundEnergy_mul_norm_sq_le_sysLift hH φ]
  have hle : groundEnergy hHtilde ≤ γ * groundEnergy hH + δ := by
    rw [← groundEnergy_conj_unitary hHtilde hU hH']
    obtain ⟨φ₀, hn, hp, hpen0, hH0⟩ := exists_ancillaGroundLift hH
    have hev : _ ≤ rayleigh (U * Htilde * Uᴴ) φ₀ := groundEnergy_le_rayleigh hH' hn
    have hN0 : ∑ l, rayleigh (N l) φ₀ = 0 := sum_eq_zero fun l _ =>
      zeroBlock_groundAncilla_vanish (S l) (by rw [(hN l).2.1, Matrix.zero_mul]) (hp (S l))
    have hM0 : ∑ j, rayleigh (M j) φ₀ = 0 := sum_eq_zero fun j _ =>
      zeroBlock_groundAncilla_vanish (T j) (hM j).2.2.1 (hp (T j))
    rw [hExp φ₀, hpen0, hH0, zeroBlock_groundAncilla_vanish univ hP.2 (hp univ), hN0, hM0] at hev
    linarith [show rayleigh R φ₀ ≤ δR by simpa [hn] using (abs_le.mp (abs_re_le hR φ₀ φ₀)).2,
      mul_nonneg hη.le (sum_nonneg (s := (univ : Finset J)) fun j _ => (hM j).1)]
  refine ⟨abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩, fun ρ τ' hρ hE => ?_⟩
  exact ((le_div_iff₀' hγ).mpr <| show _ ≤ γ * groundEnergy hH + (τ' + 2 * δ) by
    linarith [loewner_trace_pullback hU hRay ρ hρ]).trans_eq
    (by dsimp only [δ]; field_simp [hγ.ne'])

/-- **Unconditional Single-Family Local Schrieffer–Wolff Pullback:** specializes
`localSW_groundEnergy_and_pullback_with_excited` to `L = Empty`. -/
theorem localSW_groundEnergy_and_pullback [Nonempty ι] {m : ℕ} {J : Type*} [Fintype J]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {Htilde U Ppos R : AncMat ι m}
    (hHtilde : Htilde.IsHermitian) (hU : U ∈ unitaryGroup (ι × (Fin m → Bool)) ℂ)
    {M : J → AncMat ι m} {T : J → Finset (Fin m)} {β : J → ℝ}
    {γ η δR : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hR : ∀ u, ‖matCLM R u‖ ≤ δR * ‖u‖)
    (hP : (∀ φ, 0 ≤ rayleigh Ppos φ) ∧ ancZeroProj ι univ * Ppos * ancZeroProj ι univ = 0)
    (hM : ∀ j, 0 ≤ β j ∧ (M j).IsHermitian ∧ ancZeroProj ι (T j) * M j * ancZeroProj ι (T j) = 0 ∧
      ∀ u, ‖matCLM (M j) u‖ ≤ β j * ‖u‖)
    (hdec : U * Htilde * Uᴴ = ancPenalty ι univ + (γ : ℂ) • sysLift m H + Ppos + ∑ j, M j + R)
    (hinc : ∀ a : Fin m, ∑ j ∈ univ.filter (fun j => a ∈ T j), (1 + η⁻¹) * β j ≤ 1) :
    |groundEnergy hHtilde - γ * groundEnergy hH| ≤ η * ∑ j, β j + δR ∧
    ∀ ρ τ', IsDensityMatrix ρ → (Htilde * ρ).trace.re ≤ groundEnergy hHtilde + τ' →
      (H * partialTraceRight (U * ρ * Uᴴ)).trace.re ≤
        groundEnergy hH + (τ' + 2 * (η * ∑ j, β j + δR)) / γ :=
  localSW_groundEnergy_and_pullback_with_excited (L := Empty) hH hHtilde hU hγ hη hR hP
    (N := Empty.elim) (S := Empty.elim) (α := Empty.elim)
    (fun l => Empty.elim l) hM (by simpa only [Fintype.sum_empty, add_zero] using hdec)
    (fun a => by simpa only [univ_eq_empty, filter_empty, sum_empty, add_zero] using hinc a)

end SpectralPullback

/-! ### Section 3: Locality-Excess Halving, Multi-Round Telescoping, qPCP & Frustration -/

section LocalityAndApplications

/-- Single subdivision locality-descent step `s ↦ 1 + ⌈s / 2⌉` for `s ≥ 4` (stationary for
`s ≤ 3`). -/
@[expose] def localityStep (s : ℕ) : ℕ := if s ≤ 3 then s else 1 + (s + 1) / 2

/-- Exact locality-excess monovariant halving: for `s ≥ 4`, `localityStep s - 2 = ⌈(s - 2) / 2⌉`. -/
theorem localityStep_sub_two {s : ℕ} (hs : 4 ≤ s) :
    localityStep s - 2 = ((s - 2) + 1) / 2 := by
  have hst : localityStep s = 1 + (s + 1) / 2 := by
    simp only [localityStep, ite_eq_right_iff]; omega
  omega

/-- Iterated subdivision reaches locality `≤ 3` in `R` rounds whenever `k - 2 ≤ 2 ^ R`. -/
theorem localityStep_iter_le_three : ∀ (R s : ℕ), 3 ≤ s → s - 2 ≤ 2 ^ R →
    localityStep^[R] s ≤ 3 := by
  intro R
  induction R with
  | zero =>
    intro s hs hle
    simp only [Function.iterate_zero, id_eq]
    omega
  | succ R ih =>
    intro s hs hle
    rw [Function.iterate_succ_apply]
    by_cases h3 : s ≤ 3
    · have hst : localityStep s = s := by simp only [localityStep, ite_eq_left_iff]; omega
      rw [hst]
      exact ih s hs (by omega)
    · have hhalve := localityStep_sub_two (show 4 ≤ s by omega)
      exact ih (localityStep s) (by omega) (by omega)

private lemma sum_Ico_prod_succ (k : ℕ) (γ δ : ℕ → ℝ) :
    ∑ r ∈ range (k + 1), (∏ j ∈ Ico (r + 1) (k + 1), γ j) * δ r =
      δ k + γ k * ∑ r ∈ range k, (∏ j ∈ Ico (r + 1) k, γ j) * δ r := by
  rw [sum_range_succ, Ico_self, prod_empty, one_mul, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [← mul_assoc, mul_comm (γ k), ← prod_Ico_succ_top (Nat.succ_le_of_lt (mem_range.mp hr))]

/-- Exact multi-round telescoping of ground-energy approximation over `R` rounds. -/
theorem multiRound_groundEnergy_telescope (R : ℕ) (E γ δ : ℕ → ℝ)
    (hγ : ∀ r < R, 0 < γ r)
    (hstep : ∀ r < R, |E (r + 1) - γ r * E r| ≤ δ r) :
    |E R - (∏ r ∈ range R, γ r) * E 0| ≤
      ∑ r ∈ range R, (∏ j ∈ Ico (r + 1) R, γ j) * δ r := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hγR : 0 < γ R := hγ R (Nat.lt_succ_self R)
    have hprev := ih (fun r hr => hγ r (Nat.lt_succ_of_lt hr))
      (fun r hr => hstep r (Nat.lt_succ_of_lt hr))
    have hcur := hstep R (Nat.lt_succ_self R)
    have hprod : (∏ r ∈ range (R + 1), γ r) * E 0 = γ R * ((∏ r ∈ range R, γ r) * E 0) := by
      rw [prod_range_succ]; ring
    have htri : |E (R + 1) - (∏ r ∈ range (R + 1), γ r) * E 0| ≤
        |E (R + 1) - γ R * E R| + γ R * |E R - (∏ r ∈ range R, γ r) * E 0| := by
      rw [hprod]
      have h1 := abs_add_le (E (R + 1) - γ R * E R)
        (γ R * E R - γ R * ((∏ r ∈ range R, γ r) * E 0))
      rw [show (E (R + 1) - γ R * E R) + (γ R * E R - γ R * ((∏ r ∈ range R, γ r) * E 0)) =
        E (R + 1) - γ R * ((∏ r ∈ range R, γ r) * E 0) by ring] at h1
      have h2 : |γ R * E R - γ R * ((∏ r ∈ range R, γ r) * E 0)| =
          γ R * |E R - (∏ r ∈ range R, γ r) * E 0| := by
        rw [← mul_sub, abs_mul, abs_of_pos hγR]
      linarith
    rw [sum_Ico_prod_succ]
    nlinarith

/-- Geometric-series error cap across `R` active/inactive locality-descent rounds:
if every inactive round has `δ r = 0, ε (r + 1) ≤ γ r * ε r` and every active round has
`δ r ≤ (1 / 8) * γ r * ε r, ε (r + 1) ≤ (1 / 2) * γ r * ε r`, then the telescoped error is at
most `(1 / 4) * (∏ γ r) * ε 0`. -/
theorem multiRound_geometric_error_le (R : ℕ) (γ δ ε : ℕ → ℝ) (active : ℕ → Bool)
    (hγ : ∀ r < R, 0 < γ r) (hε : ∀ r ≤ R, 0 ≤ ε r)
    (hinact : ∀ r < R, active r = false → δ r = 0 ∧ ε (r + 1) ≤ γ r * ε r)
    (hact : ∀ r < R, active r = true →
      δ r ≤ (1 / 8) * γ r * ε r ∧ ε (r + 1) ≤ (1 / 2) * γ r * ε r) :
    ∑ r ∈ range R, (∏ j ∈ Ico (r + 1) R, γ j) * δ r ≤
      (1 / 4) * (∏ r ∈ range R, γ r) * ε 0 := by
  have hinv : ∀ k ≤ R,
      (∑ r ∈ range k, (∏ j ∈ Ico (r + 1) k, γ j) * δ r) + (1 / 4) * ε k ≤
        (1 / 4) * (∏ r ∈ range k, γ r) * ε 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkR : k < R := hk
      have hγk : 0 < γ k := hγ k hkR
      have hprev := ih (Nat.le_of_succ_le hk)
      have hstep : δ k + (1 / 4) * ε (k + 1) ≤ (1 / 4) * γ k * ε k := by
        cases h : active k
        · obtain ⟨h0, h1⟩ := hinact k hkR h; linarith
        · obtain ⟨h0, h1⟩ := hact k hkR h; linarith
      rw [sum_Ico_prod_succ, prod_range_succ]
      nlinarith
  linarith [hinv R le_rfl, hε R le_rfl]

/-- Weyl-type ground-energy stability under operator-norm perturbation: if `‖(A - B) u‖ ≤ δ ‖u‖`
for all `u`, then `|groundEnergy hA - groundEnergy hB| ≤ δ`. -/
theorem abs_groundEnergy_sub_le_of_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {δ : ℝ}
    (hdiff : ∀ u : EuclideanSpace ℂ ι, ‖toEuclideanCLM (𝕜 := ℂ) (A - B) u‖ ≤ δ * ‖u‖) :
    |groundEnergy hA - groundEnergy hB| ≤ δ := by
  have hone : ∀ {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian),
      (∀ u : EuclideanSpace ℂ ι, ‖toEuclideanCLM (𝕜 := ℂ) (X - Y) u‖ ≤ δ * ‖u‖) →
      groundEnergy hX ≤ groundEnergy hY + δ := by
    intro X Y hX hY hXY
    obtain ⟨ψ, hψn, _, hψe⟩ := exists_groundState hY
    have hlow := groundEnergy_le_rayleigh hX hψn
    have hsplit : (⟪ψ, toEuclideanCLM (𝕜 := ℂ) X ψ⟫_ℂ).re =
        (⟪ψ, toEuclideanCLM (𝕜 := ℂ) Y ψ⟫_ℂ).re +
        (⟪ψ, toEuclideanCLM (𝕜 := ℂ) (X - Y) ψ⟫_ℂ).re := by
      have : X = Y + (X - Y) := by abel
      conv_lhs => rw [this]
      simp only [map_add, add_apply, inner_add_right, Complex.add_re]
    have hbd : |(⟪ψ, toEuclideanCLM (𝕜 := ℂ) (X - Y) ψ⟫_ℂ).re| ≤ δ := by
      have h1 := ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_left (hXY ψ) (norm_nonneg ψ))
      simpa only [hψn, mul_one, one_mul] using h1
    linarith [(abs_le.mp hbd).2]
  have hdiff' : ∀ u : EuclideanSpace ℂ ι, ‖toEuclideanCLM (𝕜 := ℂ) (B - A) u‖ ≤ δ * ‖u‖ := by
    intro u
    have hneg : B - A = -(A - B) := by abel
    rw [hneg, map_neg, neg_apply, norm_neg]
    exact hdiff u
  exact abs_sub_le_iff.mpr ⟨by linarith [hone hA hB hdiff], by linarith [hone hB hA hdiff']⟩

/-- Canonical PSD normalization energy transfer: for `H_+ = (M / 2) I + (1 / 2) H_tr`, an excess
energy `≤ (ε' / (6 D₁)) M` under `H_+` with `M ≤ 3 D₁ N` implies excess energy `≤ ε' N` under
`H_tr`. -/
theorem psdNorm_energy_pullback {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Htr : Matrix ι ι ℂ} (hHtr : Htr.IsHermitian) {M D₁ N : ℝ} {ε' : ℝ}
    (hD₁ : 0 < D₁) (hε' : 0 ≤ ε') (hM : M ≤ 3 * D₁ * N) :
    let Hplus : Matrix ι ι ℂ := ((M / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
      ((1 / 2 : ℝ) : ℂ) • Htr
    ∃ hHplus : Hplus.IsHermitian,
      groundEnergy hHplus = M / 2 + (1 / 2) * groundEnergy hHtr ∧
      ∀ ρ, IsDensityMatrix ρ →
        (Hplus * ρ).trace.re ≤ groundEnergy hHplus + (ε' / (6 * D₁)) * M →
        (Htr * ρ).trace.re ≤ groundEnergy hHtr + ε' * N := by
  intro Hplus
  have hHplus : Hplus.IsHermitian := by
    refine IsHermitian.add ?_ ?_
    · rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    · rw [IsHermitian, conjTranspose_smul, hHtr.eq, Complex.star_def, Complex.conj_ofReal]
  have hray (φ : EuclideanSpace ℂ ι) :
      (⟪φ, toEuclideanCLM (𝕜 := ℂ) Hplus φ⟫_ℂ).re =
        (M / 2) * ‖φ‖ ^ 2 + (1 / 2) * (⟪φ, toEuclideanCLM (𝕜 := ℂ) Htr φ⟫_ℂ).re := by
    have h1 : (⟪φ, toEuclideanCLM (𝕜 := ℂ) (1 : Matrix ι ι ℂ) φ⟫_ℂ).re = ‖φ‖ ^ 2 := by
      rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      change ((‖φ‖ : ℂ) ^ 2).re = ‖φ‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [Hplus, map_add, map_smul, add_apply, smul_apply, inner_add_right, inner_smul_right,
      Complex.add_re, Complex.re_ofReal_mul, h1]
  have hge : groundEnergy hHplus = M / 2 + (1 / 2) * groundEnergy hHtr := by
    obtain ⟨ψ, hψn, _, hψe⟩ := exists_groundState hHtr
    refine groundEnergy_eq_of_rayleigh hHplus (fun φ => ?_) hψn ?_
    · rw [hray φ]
      linarith [groundEnergy_mul_norm_sq_le hHtr φ]
    · rw [hray ψ, hψn, one_pow, mul_one, hψe]
  refine ⟨hHplus, hge, fun ρ hρ hE => ?_⟩
  have htr : (Hplus * ρ).trace.re = M / 2 + (1 / 2) * (Htr * ρ).trace.re := by
    simp only [Hplus, add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, hρ.trace_eq_one, mul_one, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul]
  rw [htr, hge] at hE
  have hεM : (ε' / (6 * D₁)) * M ≤ (1 / 2) * (ε' * N) := by
    have h1 : (ε' / (6 * D₁)) * M ≤ (ε' / (6 * D₁)) * (3 * D₁ * N) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    have h2 : (ε' / (6 * D₁)) * (3 * D₁ * N) = (1 / 2) * (ε' * N) := by
      field_simp [hD₁.ne']; ring
    linarith
  linarith

/-- **Operator-Level Gap-Preserving qPCP Reduction Transfer:** if `λ_min(H̃)` approximates
`γ λ_min(H)` within `(1 / 4) γ ε n` and a dyadic rounding `Ĥ` satisfies
`‖Ĥ - H̃‖ ≤ (1 / 16) γ ε n`, then YES instances `λ_min(H) ≤ a` map to `λ_min(Ĥ) ≤ â` and NO
instances `λ_min(H) ≥ a + ε n` map to `λ_min(Ĥ) ≥ â + (3 / 8) γ ε n`. -/
theorem groundEnergy_gap_transfer_of_opNorm_approx
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {H : Matrix ι₁ ι₁ ℂ} (hH : H.IsHermitian)
    {Htilde Hhat : Matrix ι₂ ι₂ ℂ} (hHtilde : Htilde.IsHermitian) (hHhat : Hhat.IsHermitian)
    {γ ε n a : ℝ} (hγ : 0 < γ)
    (happrox : |groundEnergy hHtilde - γ * groundEnergy hH| ≤ (1 / 4) * γ * ε * n)
    (hround : ∀ u : EuclideanSpace ℂ ι₂,
      ‖toEuclideanCLM (𝕜 := ℂ) (Hhat - Htilde) u‖ ≤ ((1 / 16) * γ * ε * n) * ‖u‖) :
    let ahat := γ * a + (5 / 16) * γ * ε * n
    (groundEnergy hH ≤ a → groundEnergy hHhat ≤ ahat) ∧
    (a + ε * n ≤ groundEnergy hH → ahat + (3 / 8) * γ * ε * n ≤ groundEnergy hHhat) := by
  intro ahat
  have h1 := abs_le.mp happrox
  have h2 := abs_le.mp (abs_groundEnergy_sub_le_of_opNorm hHhat hHtilde hround)
  refine ⟨fun hYES => ?_, fun hNO => ?_⟩
  · have : γ * groundEnergy hH ≤ γ * a := mul_le_mul_of_nonneg_left hYES hγ.le
    dsimp only [ahat]; linarith
  · have : γ * (a + ε * n) ≤ γ * groundEnergy hH := mul_le_mul_of_nonneg_left hNO hγ.le
    dsimp only [ahat]; linarith

/-- Single integer-bisection step approximating `(u / v)^(1 / d)` at dyadic scale `2^-(t+1)`. -/
@[expose] def bisectStep (u v d t ℓ : ℕ) : ℕ :=
  if v * (2 * ℓ + 1) ^ d ≤ u * (2 ^ (t + 1)) ^ d then 2 * ℓ + 1 else 2 * ℓ

/-- Iterated integer bisection for `(u / v)^(1 / d)` over `t` bits of precision. -/
@[expose] def bisectIter (u v d : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => bisectStep u v d t (bisectIter u v d t)

/-- **Exact Integer Bisection Loop Invariant:** for `u ≤ v`, `d ≥ 1`, and all `t : ℕ`,
`(bisectIter u v d t / 2^t)^d ≤ u / v ≤ ((bisectIter u v d t + 1) / 2^t)^d`. -/
theorem bisectIter_invariant (u v d : ℕ) (hu : u ≤ v) (hd : 1 ≤ d) (t : ℕ) :
    v * (bisectIter u v d t) ^ d ≤ u * (2 ^ t) ^ d ∧
      u * (2 ^ t) ^ d ≤ v * (bisectIter u v d t + 1) ^ d := by
  induction t with
  | zero =>
    simp only [bisectIter, pow_zero, one_pow, mul_one, zero_add]
    refine ⟨?_, hu⟩
    cases d with
    | zero => omega
    | succ d => simp only [zero_pow (Nat.succ_ne_zero d), mul_zero, Nat.zero_le]
  | succ t ih =>
    obtain ⟨hlo, hhi⟩ := ih
    simp only [bisectIter, bisectStep]
    have hpow : (2 ^ (t + 1)) ^ d = 2 ^ d * (2 ^ t) ^ d := by rw [pow_succ', mul_pow]
    split_ifs with hmid
    · refine ⟨hmid, ?_⟩
      have h2 : 2 * bisectIter u v d t + 1 + 1 = 2 * (bisectIter u v d t + 1) := by omega
      rw [h2, mul_pow, hpow]
      have := Nat.mul_le_mul_left (2 ^ d) hhi
      linarith
    · refine ⟨?_, by omega⟩
      rw [mul_pow, hpow]
      have := Nat.mul_le_mul_left (2 ^ d) hlo
      linarith

private lemma ancillaGadget_h1_groundEnergy_le :
    let h₁ : Matrix Bool Bool ℂ := ((1 / 2 : ℝ) : ℂ) • (1 - ((1 / 2 : ℝ) : ℂ) • pauliZ)
    ∀ hh₁ : h₁.IsHermitian, groundEnergy hh₁ ≤ 1 / 4 := by
  intro h₁ hh₁
  let e0 : EuclideanSpace ℂ Bool := WithLp.toLp 2 fun b => if b then 0 else 1
  have hn : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]; simp [e0]
    nlinarith [norm_nonneg e0]
  have hle := groundEnergy_le_rayleigh hh₁ hn
  have hval : (⟪e0, toEuclideanCLM (𝕜 := ℂ) h₁ e0⟫_ℂ).re = 1 / 4 := by
    rw [inner_toEuclideanCLM_eq_sum]; simp [e0, h₁]; norm_num
  linarith

private lemma ancillaGadget_h2_groundEnergy_le (β : ℝ) :
    let h₂ : Matrix Bool Bool ℂ := ((1 / 2 : ℝ) : ℂ) • (1 + (β : ℂ) • pauliX)
    ∀ hh₂ : h₂.IsHermitian, groundEnergy hh₂ ≤ (1 - β) / 2 := by
  intro h₂ hh₂
  let em : EuclideanSpace ℂ Bool :=
    WithLp.toLp 2 fun b => (((if b then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2) : ℝ) : ℂ)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : ‖em‖ = 1 := by
    have hsq : ‖em‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp only [em, Complex.norm_real, Real.norm_eq_abs, sq_abs, abs_neg, div_pow, one_pow,
        hsq2, ite_true]
      norm_num
    nlinarith [norm_nonneg em]
  have hle := groundEnergy_le_rayleigh hh₂ hn
  have hval : (⟪em, toEuclideanCLM (𝕜 := ℂ) h₂ em⟫_ℂ).re = (1 - β) / 2 := by
    rw [inner_toEuclideanCLM_eq_sum]
    simp only [em, h₂, Fintype.sum_bool, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      pauliX_apply, smul_eq_mul, ite_true, Complex.star_def, Complex.conj_ofReal]
    norm_num
    ring_nf
    rw [hsq2]
    ring
  linarith

private lemma ancillaGadget_sum_rayleigh_ge {β : ℝ} (hβ : 0 < β) :
    let h₁ : Matrix Bool Bool ℂ := ((1 / 2 : ℝ) : ℂ) • (1 - ((1 / 2 : ℝ) : ℂ) • pauliZ)
    let h₂ : Matrix Bool Bool ℂ := ((1 / 2 : ℝ) : ℂ) • (1 + (β : ℂ) • pauliX)
    ∀ hh : (h₁ + h₂).IsHermitian, (3 / 4 - β / 2) + min 1 β / 6 ≤ groundEnergy hh := by
  intro h₁ h₂ hh
  refine le_groundEnergy_of_rayleigh hh fun φ => ?_
  set a := φ.ofLp false
  set b := φ.ofLp true
  have hnorm : ‖φ‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool, add_comm]
  have hsq_re : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hsym : (star b * a).re = (star a * b).re := by
    rw [← Complex.conj_re (star b * a), map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
  have hexp : (⟪φ, toEuclideanCLM (𝕜 := ℂ) (h₁ + h₂) φ⟫_ℂ).re =
      (3 / 4) * ‖a‖ ^ 2 + (5 / 4) * ‖b‖ ^ 2 + β * (star a * b).re := by
    rw [inner_toEuclideanCLM_eq_sum]
    simp only [h₁, h₂, Fintype.sum_bool, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, pauliZ_apply, pauliX_apply, smul_eq_mul, ite_true, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_false, a, b]
    have hrew : star b * (((1 / 2 : ℝ) : ℂ) * (1 - ((1 / 2 : ℝ) : ℂ) * (-1)) +
          ((1 / 2 : ℝ) : ℂ) * (1 + (β : ℂ) * 0)) * b +
        star b * (((1 / 2 : ℝ) : ℂ) * (0 - ((1 / 2 : ℝ) : ℂ) * 0) +
          ((1 / 2 : ℝ) : ℂ) * (0 + (β : ℂ) * 1)) * a +
        (star a * (((1 / 2 : ℝ) : ℂ) * (0 - ((1 / 2 : ℝ) : ℂ) * 0) +
          ((1 / 2 : ℝ) : ℂ) * (0 + (β : ℂ) * 1)) * b +
        star a * (((1 / 2 : ℝ) : ℂ) * (1 - ((1 / 2 : ℝ) : ℂ) * 1) +
          ((1 / 2 : ℝ) : ℂ) * (1 + (β : ℂ) * 0)) * a) =
        ((3 / 4 : ℝ) : ℂ) * (star a * a) + ((5 / 4 : ℝ) : ℂ) * (star b * b) +
        ((β / 2 : ℝ) : ℂ) * (star a * b) + ((β / 2 : ℝ) : ℂ) * (star b * a) := by
      push_cast; ring
    rw [hrew]
    simp only [Complex.add_re, Complex.re_ofReal_mul, hsq_re, hsym]
    ring
  have hcs : -(‖a‖ * ‖b‖) ≤ (star a * b).re := by
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm (star a * b)).trans_eq
      (by rw [norm_mul, norm_star]))).1
    linarith
  have hmin1 : min 1 β ≤ 1 := min_le_left 1 β
  have hmin2 : min 1 β ≤ β := min_le_right 1 β
  have hmin_nn : 0 ≤ min 1 β := le_min zero_le_one hβ.le
  have hc1 : min 1 β * (‖b‖ ^ 2 + (‖a‖ - ‖b‖) ^ 2) ≤ ‖b‖ ^ 2 + β * (‖a‖ - ‖b‖) ^ 2 := by
    nlinarith [sq_nonneg ‖b‖, sq_nonneg (‖a‖ - ‖b‖)]
  have hc2 : (1 / 3) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ ‖b‖ ^ 2 + (‖a‖ - ‖b‖) ^ 2 := by
    nlinarith [sq_nonneg (2 * ‖a‖ - 3 * ‖b‖), sq_nonneg ‖b‖]
  have hc3 := mul_le_mul_of_nonneg_left hc2 hmin_nn
  rw [hnorm, hexp]
  nlinarith [mul_le_mul_of_nonneg_left hcs hβ.le]

/-- **Strict Non-Commutativity and Quantitative Spectral Frustration of the 3-to-2 Ancilla Gadget:**
for `h₁ = (1 - (1 / 2) Z) / 2` and `h₂ = (1 + β X) / 2` (`β > 0`), `h₁` and `h₂` do not commute,
share no simultaneous ground state, and satisfy the quantitative frustration gap
`groundEnergy h₁ + groundEnergy h₂ + min 1 β / 6 ≤ groundEnergy (h₁ + h₂)`. -/
theorem ancillaGadget_noncommuting_strictly_frustrated {β : ℝ} (hβ : 0 < β) :
    let h₁ : Matrix Bool Bool ℂ := ((1 / 2 : ℝ) : ℂ) • (1 - ((1 / 2 : ℝ) : ℂ) • pauliZ)
    let h₂ : Matrix Bool Bool ℂ := ((1 / 2 : ℝ) : ℂ) • (1 + (β : ℂ) • pauliX)
    ∃ (hh₁ : h₁.IsHermitian) (hh₂ : h₂.IsHermitian),
      h₁ * h₂ ≠ h₂ * h₁ ∧
      (¬ ∃ ψ : EuclideanSpace ℂ Bool, ‖ψ‖ = 1 ∧
        (⟪ψ, toEuclideanCLM (𝕜 := ℂ) h₁ ψ⟫_ℂ).re = groundEnergy hh₁ ∧
        (⟪ψ, toEuclideanCLM (𝕜 := ℂ) h₂ ψ⟫_ℂ).re = groundEnergy hh₂) ∧
      groundEnergy hh₁ + groundEnergy hh₂ + min 1 β / 6 ≤ groundEnergy (hh₁.add hh₂) := by
  intro h₁ h₂
  have hh₁ : h₁.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
      pauliZ_isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  have hh₂ : h₂.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      pauliX_isHermitian.eq, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have hnc : h₁ * h₂ ≠ h₂ * h₁ := by
    intro hcomm
    have h01 := congr_fun (congr_fun hcomm false) true
    simp only [h₁, h₂, Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.one_apply, pauliZ_apply, pauliX_apply, smul_eq_mul,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true,
      ite_false] at h01
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    push_cast at h01
    apply hβc
    linear_combination -4 * h01
  have hgap : groundEnergy hh₁ + groundEnergy hh₂ + min 1 β / 6 ≤ groundEnergy (hh₁.add hh₂) := by
    linarith [ancillaGadget_h1_groundEnergy_le hh₁, ancillaGadget_h2_groundEnergy_le β hh₂,
      ancillaGadget_sum_rayleigh_ge hβ (hh₁.add hh₂)]
  have hno_shared : ¬ ∃ ψ : EuclideanSpace ℂ Bool, ‖ψ‖ = 1 ∧
      (⟪ψ, toEuclideanCLM (𝕜 := ℂ) h₁ ψ⟫_ℂ).re = groundEnergy hh₁ ∧
      (⟪ψ, toEuclideanCLM (𝕜 := ℂ) h₂ ψ⟫_ℂ).re = groundEnergy hh₂ := by
    rintro ⟨ψ, hψn, hψ1, hψ2⟩
    have hle := groundEnergy_le_rayleigh (hh₁.add hh₂) hψn
    have hadd : (⟪ψ, toEuclideanCLM (𝕜 := ℂ) (h₁ + h₂) ψ⟫_ℂ).re =
        (⟪ψ, toEuclideanCLM (𝕜 := ℂ) h₁ ψ⟫_ℂ).re +
        (⟪ψ, toEuclideanCLM (𝕜 := ℂ) h₂ ψ⟫_ℂ).re := by
      simp only [map_add, add_apply, inner_add_right, Complex.add_re]
    have hmin_pos : 0 < min (1 : ℝ) β := lt_min zero_lt_one hβ
    linarith
  exact ⟨hh₁, hh₂, hnc, hno_shared, hgap⟩

end LocalityAndApplications

end Cslib.Quantum
