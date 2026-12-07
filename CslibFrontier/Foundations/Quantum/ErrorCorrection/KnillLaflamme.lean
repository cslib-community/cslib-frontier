/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Knill-Laflamme quantum error-correction characterization

This module formalizes finite-dimensional quantum error-correcting codes as orthogonal projectors
`P : Matrix ι ι ℂ` (`IsCodeProjector`), completely positive trace-preserving (CPTP) Kraus channels
(`krausApply`, `IsCPTP`), and the bidirectional **Knill-Laflamme (1997)** characterization
(`knillLaflamme_iff_exists_recovery`) showing that a CPTP error channel `E` is recoverable on a
code `P` if and only if there exists a complex matrix `c` such that
`P * (E a)ᴴ * E b * P = c a b • P` for all `a, b`.

We also define multi-qudit operator support (`liftOp`, `IsSupportedOn`, `oneLocalOp`), code
distance (`HasDistance`), and transversal tensor-product operators (`transversalMatrix`) used by
the Quantum Singleton, Quantum Hamming, and Eastin-Knill modules.

## Main definitions

* `Cslib.Quantum.ErrorCorrection.IsCodeProjector`: Hermitian idempotent matrix defining a code.
* `Cslib.Quantum.ErrorCorrection.codeSubspace`, `Cslib.Quantum.ErrorCorrection.codeDim`: the code
  subspace `range P` and its complex dimension `K`.
* `Cslib.Quantum.ErrorCorrection.IsCodeState`: density matrix supported on the code subspace.
* `Cslib.Quantum.ErrorCorrection.krausApply`, `Cslib.Quantum.ErrorCorrection.IsCPTP`: Kraus
  channel action and trace-preservation condition.
* `Cslib.Quantum.ErrorCorrection.KnillLaflammeCondition`,
  `Cslib.Quantum.ErrorCorrection.ExistsRecoveryChannel`: the algebraic Knill-Laflamme condition
  and existence of a CPTP recovery channel.
* `Cslib.Quantum.ErrorCorrection.liftOp`, `Cslib.Quantum.ErrorCorrection.IsSupportedOn`,
  `Cslib.Quantum.ErrorCorrection.oneLocalOp`, `Cslib.Quantum.ErrorCorrection.HasDistance`,
  `Cslib.Quantum.ErrorCorrection.transversalMatrix`,
  `Cslib.Quantum.ErrorCorrection.ActsTriviallyOnCode`: multi-qudit locality, code distance, and
  transversal operators.

## Main results

* `Cslib.Quantum.ErrorCorrection.IsCodeProjector.trace_eq_codeDim`: `Tr(P) = codeDim P`.
* `Cslib.Quantum.ErrorCorrection.IsCodeProjector.exists_orthonormalBasis`: orthonormal basis of
  the code subspace decomposing `P = ∑ r, |ψ_r⟩⟨ψ_r|`.
* `Cslib.Quantum.ErrorCorrection.exists_smul_of_forall_unit_eigenvector`: a matrix whose action
  scales every unit code vector acts as a single scalar multiple on `P`.
* `Cslib.Quantum.ErrorCorrection.knillLaflamme_of_exists_recovery`: recovery implies the
  Knill-Laflamme condition.
* `Cslib.Quantum.ErrorCorrection.exists_recovery_linear_of_knillLaflamme`: the Knill-Laflamme
  condition for a CPTP error channel yields an explicit CPTP recovery channel via spectral
  diagonalization.
* `Cslib.Quantum.ErrorCorrection.knillLaflamme_iff_exists_recovery`: the exact bidirectional
  Knill-Laflamme theorem ([Nielsen and Chuang][NielsenChuang2010], Theorem 10.1).

## References

* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010],
  §10.3.1, Theorem 10.1
-/

public section

namespace Cslib.Quantum.ErrorCorrection

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder

section CodeProjector

variable {ι ι' : Type*}

/-- An orthogonal projector `P` defining a finite-dimensional quantum code subspace. -/
structure IsCodeProjector [Fintype ι] (P : Matrix ι ι ℂ) : Prop where
  /-- A code projector is Hermitian. -/
  isHermitian : P.IsHermitian
  /-- A code projector is idempotent. -/
  idempotent : P * P = P

/-- If `Mᴴ * M = 0` over `ℂ`, then `M = 0`. -/
theorem eq_zero_of_conjTranspose_mul_self_eq_zero [Fintype ι'] {M : Matrix ι' ι ℂ}
    (hM : Mᴴ * M = 0) : M = 0 := by
  ext i j
  have hdiag : (Mᴴ * M) j j = 0 := by rw [hM]; rfl
  rw [Matrix.mul_apply] at hdiag
  have hre : ∑ k : ι', ‖M k j‖ ^ 2 = 0 := by
    have h0 : (∑ k : ι', ((‖M k j‖ ^ 2 : ℝ) : ℂ)) = 0 := by
      convert hdiag using 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have h1 : (∑ k : ι', ‖M k j‖ ^ 2 : ℝ) = (∑ k : ι', ((‖M k j‖ ^ 2 : ℝ) : ℂ)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => (Complex.ofReal_re _).symm
    rw [h0, Complex.zero_re] at h1
    exact h1
  have hmem := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (‖M k j‖)).mp hre
    i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hmem)

/-- If `M` is positive semidefinite and `star v ⬝ᵥ (M *ᵥ v) = 0`, then `M *ᵥ v = 0`. -/
theorem mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) {v : ι → ℂ} (hv : star v ⬝ᵥ (M *ᵥ v) = 0) : M *ᵥ v = 0 := by
  classical
  let U : Matrix ι ι ℂ := hM.isHermitian.eigenvectorUnitary
  let d : ι → ℝ := hM.isHermitian.eigenvalues
  have hspec : M = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
      using hM.isHermitian.spectral_theorem
  let w : ι → ℂ := Uᴴ *ᵥ v
  have hsum : ∑ i : ι, (d i : ℂ) * (star (w i) * w i) = 0 := by
    have h2 : star v ⬝ᵥ ((U * diagonal (fun i => (d i : ℂ)) * Uᴴ) *ᵥ v) =
        star w ⬝ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ w) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
      have hvw : star v ᵥ* U = star w := by
        rw [← conjTranspose_conjTranspose U, ← star_mulVec]
      rw [hvw]
    rw [hspec] at hv
    rw [h2] at hv
    convert hv using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.star_apply, mulVec_diagonal]
    ring
  have hre : ∑ i : ι, d i * ‖w i‖ ^ 2 = 0 := by
    have h0 : (∑ i : ι, ((d i * ‖w i‖ ^ 2 : ℝ) : ℂ)) = 0 := by
      convert hsum using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
    have h1 : (∑ i : ι, d i * ‖w i‖ ^ 2 : ℝ) =
        (∑ i : ι, ((d i * ‖w i‖ ^ 2 : ℝ) : ℂ)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => (Complex.ofReal_re _).symm
    rw [h0, Complex.zero_re] at h1
    exact h1
  have hdiag : diagonal (fun i => (d i : ℂ)) *ᵥ w = 0 := by
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hM.eigenvalues_nonneg j) (sq_nonneg _)).mp hre i (Finset.mem_univ i)
    simp only [mulVec_diagonal, Pi.zero_apply]
    rcases mul_eq_zero.mp hi with hd | hw
    · have hd' : d i = 0 := hd
      simp [hd']
    · simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hw)]
  rw [hspec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  change U *ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ w) = 0
  rw [hdiag, mulVec_zero]

/-- The code subspace `range P` inside `EuclideanSpace ℂ ι`. -/
noncomputable def codeSubspace [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) :
    Submodule ℂ (EuclideanSpace ℂ ι) :=
  LinearMap.range (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P).toLinearMap

/-- The complex dimension `K = dim_ℂ(range P)` of a quantum code. -/
noncomputable def codeDim [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) : ℕ :=
  Module.finrank ℂ (codeSubspace P)

theorem codeDim_eq_rank [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) :
    codeDim P = P.rank := by
  rw [codeDim, ← Matrix.finrank_range_mulVecLin]
  let e : EuclideanSpace ℂ ι ≃ₗ[ℂ] (ι → ℂ) := EuclideanSpace.equiv ι ℂ
  have hmap : Submodule.map e.toLinearMap (codeSubspace P) = LinearMap.range P.mulVecLin := by
    ext v
    simp only [Submodule.mem_map, codeSubspace, LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
      exact ⟨φ.ofLp, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P (WithLp.toLp 2 w),
        ⟨WithLp.toLp 2 w, rfl⟩, rfl⟩
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq e (codeSubspace P)).symm

namespace IsCodeProjector

theorem posSemidef [Fintype ι] {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) : P.PosSemidef := by
  have h : P = Pᴴ * P := by rw [hP.isHermitian.eq, hP.idempotent]
  rw [h]
  exact posSemidef_conjTranspose_mul_self P

theorem conjTranspose_eq [Fintype ι] {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) : Pᴴ = P :=
  hP.isHermitian.eq

theorem mem_codeSubspace_iff [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ codeSubspace P ↔ P *ᵥ ψ.ofLp = ψ.ofLp := by
  rw [codeSubspace, LinearMap.mem_range]
  constructor
  · rintro ⟨φ, rfl⟩
    change P *ᵥ (P *ᵥ φ.ofLp) = P *ᵥ φ.ofLp
    rw [mulVec_mulVec, hP.idempotent]
  · intro hψ
    refine ⟨ψ, ?_⟩
    ext i
    exact congrFun hψ i

theorem mulVec_of_mem_codeSubspace [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) {ψ : EuclideanSpace ℂ ι} (hψ : ψ ∈ codeSubspace P) :
    P *ᵥ ψ.ofLp = ψ.ofLp :=
  (hP.mem_codeSubspace_iff ψ).mp hψ

private theorem eigenvalues_eq_zero_or_one [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) (i : ι) :
    hP.isHermitian.eigenvalues i = 0 ∨ hP.isHermitian.eigenvalues i = 1 := by
  let v := hP.isHermitian.eigenvectorBasis i
  have hv : P *ᵥ v.ofLp = (hP.isHermitian.eigenvalues i : ℂ) • v.ofLp :=
    hP.isHermitian.mulVec_eigenvectorBasis i
  have hv2 : P *ᵥ (P *ᵥ v.ofLp) =
      ((hP.isHermitian.eigenvalues i : ℂ) * (hP.isHermitian.eigenvalues i : ℂ)) • v.ofLp := by
    rw [hv, mulVec_smul, hv, smul_smul]
  rw [mulVec_mulVec, hP.idempotent, hv] at hv2
  have hv_ne : v.ofLp ≠ 0 := by
    intro h0
    have hnorm : ‖v‖ = 1 := hP.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hv0 : v = 0 := by ext k; exact congrFun h0 k
    rw [hv0, norm_zero] at hnorm
    norm_num at hnorm
  have hsub : ((hP.isHermitian.eigenvalues i : ℂ) -
      (hP.isHermitian.eigenvalues i : ℂ) * (hP.isHermitian.eigenvalues i : ℂ)) • v.ofLp = 0 := by
    rw [sub_smul, hv2, sub_self]
  have hsc : (hP.isHermitian.eigenvalues i : ℂ) -
      (hP.isHermitian.eigenvalues i : ℂ) * (hP.isHermitian.eigenvalues i : ℂ) = 0 :=
    (smul_eq_zero.mp hsub).resolve_right hv_ne
  have hreal : hP.isHermitian.eigenvalues i * (1 - hP.isHermitian.eigenvalues i) = 0 := by
    have hre := congrArg Complex.re hsc
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.zero_re] at hre
    linarith
  rcases mul_eq_zero.mp hreal with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

/-- The trace of an orthogonal code projector equals the dimension of its code subspace. -/
theorem trace_eq_codeDim [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) : P.trace = (codeDim P : ℂ) := by
  rw [hP.isHermitian.trace_eq_sum_eigenvalues, codeDim_eq_rank P,
    hP.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : ι => hP.isHermitian.eigenvalues i ≠ 0)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : ι => ¬ hP.isHermitian.eigenvalues i ≠ 0),
      (hP.isHermitian.eigenvalues i : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  calc ∑ x ∈ Finset.univ.filter (fun i : ι => hP.isHermitian.eigenvalues i ≠ 0),
          (hP.isHermitian.eigenvalues x : ℂ) +
        ∑ x ∈ Finset.univ.filter (fun i : ι => ¬ hP.isHermitian.eigenvalues i ≠ 0),
          (hP.isHermitian.eigenvalues x : ℂ)
      = ∑ x ∈ Finset.univ.filter (fun i : ι => hP.isHermitian.eigenvalues i ≠ 0),
          (hP.isHermitian.eigenvalues x : ℂ) := by rw [hzero, add_zero]
    _ = ∑ x ∈ Finset.univ.filter (fun i : ι => hP.isHermitian.eigenvalues i ≠ 0),
          ((1 : ℕ) : ℂ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hP.eigenvalues_eq_zero_or_one i with h0 | h1
        · exact absurd h0 hi
        · simp [h1]

theorem ne_zero_iff_codeDim_pos [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) : P ≠ 0 ↔ 0 < codeDim P := by
  constructor
  · intro hne
    by_contra h0
    have hdim : codeDim P = 0 := Nat.eq_zero_of_not_pos h0
    have htr : P.trace = 0 := by rw [hP.trace_eq_codeDim, hdim, Nat.cast_zero]
    exact hne ((hP.posSemidef.trace_eq_zero_iff).mp htr)
  · intro hpos h0
    have htr : (codeDim P : ℂ) = 0 := by rw [← hP.trace_eq_codeDim, h0, trace_zero]
    exact Nat.ne_of_gt hpos (Nat.cast_eq_zero.mp htr)

theorem one_sub [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) :
    IsCodeProjector (1 - P) where
  isHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP.conjTranspose_eq]
  idempotent := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      hP.idempotent]
    ext i j
    simp

theorem mul_of_commute [Fintype ι] {P Q : Matrix ι ι ℂ} (hP : IsCodeProjector P)
    (hQ : IsCodeProjector Q) (hPQ : P * Q = Q * P) : IsCodeProjector (P * Q) where
  isHermitian := by
    rw [IsHermitian, conjTranspose_mul, hP.conjTranspose_eq, hQ.conjTranspose_eq, hPQ]
  idempotent := by
    calc (P * Q) * (P * Q) = P * (Q * P) * Q := by simp only [Matrix.mul_assoc]
      _ = P * (P * Q) * Q := by rw [hPQ]
      _ = (P * P) * (Q * Q) := by simp only [Matrix.mul_assoc]
      _ = P * Q := by rw [hP.idempotent, hQ.idempotent]

/-- `(1 + g) / 2` is an orthogonal code projector for any Hermitian involution `g`. -/
theorem of_hermitian_involution [Fintype ι] [DecidableEq ι] {g : Matrix ι ι ℂ}
    (hgH : g.IsHermitian) (hg2 : g * g = 1) :
    IsCodeProjector (((2 : ℂ)⁻¹) • (1 + g)) where
  isHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hgH.eq]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
    rw [h2]
  idempotent := by
    rw [smul_mul_smul_comm, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hg2]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring

/-- A finite sum of pairwise orthogonal code projectors is a code projector. -/
theorem sum_orthogonal [Fintype ι] {α : Type*} (s : Finset α) (P : α → Matrix ι ι ℂ)
    (hP : ∀ a ∈ s, IsCodeProjector (P a))
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → P a * P b = 0) :
    IsCodeProjector (∑ a ∈ s, P a) where
  isHermitian := by
    rw [IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun a ha => (hP a ha).conjTranspose_eq
  idempotent := by
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single a]
    · exact (hP a ha).idempotent
    · intro b hb hba
      exact horth a ha b hb (Ne.symm hba)
    · intro ha'; exact absurd ha ha'

/-- Every code projector `P` admits an orthonormal basis of its code subspace
`v : Fin (codeDim P) → EuclideanSpace ℂ ι` such that `P = ∑ r, pureState (v r)`. -/
theorem exists_orthonormalBasis [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) :
    ∃ v : Fin (codeDim P) → EuclideanSpace ℂ ι,
      Orthonormal ℂ v ∧ (∀ r, P *ᵥ (v r).ofLp = (v r).ofLp) ∧
        P = ∑ r, pureState (v r) := by
  let S : Finset ι := Finset.univ.filter (fun i => hP.isHermitian.eigenvalues i ≠ 0)
  have hcard : S.card = codeDim P := by
    rw [codeDim_eq_rank P, hP.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  let e : Fin (codeDim P) ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let v : Fin (codeDim P) → EuclideanSpace ℂ ι := fun r =>
    hP.isHermitian.eigenvectorBasis (e r).val
  refine ⟨v, ?_, ?_, ?_⟩
  · exact hP.isHermitian.eigenvectorBasis.orthonormal.comp (fun r => (e r).val)
      (Subtype.val_injective.comp e.injective)
  · intro r
    have hmem : (e r).val ∈ S := (e r).property
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have heig : hP.isHermitian.eigenvalues (e r).val = 1 :=
      (hP.eigenvalues_eq_zero_or_one (e r).val).resolve_left hmem
    simpa [v, heig] using hP.isHermitian.mulVec_eigenvectorBasis (e r).val
  · ext i j
    have hspec := congrFun (congrFun hP.isHermitian.spectral_theorem i) j
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Function.comp_def, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      hP.isHermitian.eigenvectorUnitary_apply, RCLike.ofReal_eq_complex_ofReal] at hspec
    rw [hspec]
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : ι => hP.isHermitian.eigenvalues k ≠ 0)
      (fun k => (hP.isHermitian.eigenvectorBasis k).ofLp i *
        (hP.isHermitian.eigenvalues k : ℂ) *
        star ((hP.isHermitian.eigenvectorBasis k).ofLp j))).symm
    rw [hsplit]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : ι => ¬ hP.isHermitian.eigenvalues k ≠ 0),
        (hP.isHermitian.eigenvectorBasis k).ofLp i * (hP.isHermitian.eigenvalues k : ℂ) *
          star ((hP.isHermitian.eigenvectorBasis k).ofLp j) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      simp [hk]
    rw [hzero, add_zero]
    rw [Matrix.sum_apply, ← Finset.sum_attach S]
    refine Fintype.sum_equiv e.symm _ _ fun k => ?_
    have hk : k.val ∈ S := k.property
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have heig : hP.isHermitian.eigenvalues k.val = 1 :=
      (hP.eigenvalues_eq_zero_or_one k.val).resolve_left hk
    simp [v, heig, pureState_apply]

end IsCodeProjector

/-- A density matrix supported on the code subspace `range P`. -/
structure IsCodeState [Fintype ι] (P ρ : Matrix ι ι ℂ) : Prop where
  /-- A code state is a density matrix. -/
  isDensityMatrix : IsDensityMatrix ρ
  /-- A code state is supported on the code subspace. -/
  supported : P * ρ * P = ρ

theorem isCodeState_pureState [Fintype ι] {P : Matrix ι ι ℂ} (hP : IsCodeProjector P)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hmem : P *ᵥ ψ.ofLp = ψ.ofLp) :
    IsCodeState P (pureState ψ) where
  isDensityMatrix := isDensityMatrix_pureState hψ
  supported := by
    ext i j
    have h1 : (P * pureState ψ) i j = ψ.ofLp i * star (ψ.ofLp j) := by
      rw [Matrix.mul_apply]
      calc ∑ k, P i k * pureState ψ k j
          = ∑ k, P i k * (ψ.ofLp k * star (ψ.ofLp j)) := by simp only [pureState_apply]
        _ = (∑ k, P i k * ψ.ofLp k) * star (ψ.ofLp j) := by rw [Finset.sum_mul]; simp [mul_assoc]
        _ = (P *ᵥ ψ.ofLp) i * star (ψ.ofLp j) := rfl
        _ = ψ.ofLp i * star (ψ.ofLp j) := by rw [hmem]
    rw [Matrix.mul_apply]
    calc ∑ k, (P * pureState ψ) i k * P k j
        = ∑ k, (ψ.ofLp i * star (ψ.ofLp k)) * P k j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk : (P * pureState ψ) i k = ψ.ofLp i * star (ψ.ofLp k) := by
            rw [Matrix.mul_apply]
            calc ∑ l, P i l * pureState ψ l k
                = ∑ l, P i l * (ψ.ofLp l * star (ψ.ofLp k)) := by simp only [pureState_apply]
              _ = (∑ l, P i l * ψ.ofLp l) * star (ψ.ofLp k) := by
                  rw [Finset.sum_mul]; simp [mul_assoc]
              _ = (P *ᵥ ψ.ofLp) i * star (ψ.ofLp k) := rfl
              _ = ψ.ofLp i * star (ψ.ofLp k) := by rw [hmem]
          rw [hk]
      _ = ψ.ofLp i * ∑ k, star (ψ.ofLp k) * P k j := by rw [Finset.mul_sum]; simp [mul_assoc]
      _ = ψ.ofLp i * star (∑ k, P j k * ψ.ofLp k) := by
          congr 1
          rw [star_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [star_mul', mul_comm]
          have hH : star (P j k) = P k j := by
            simpa [conjTranspose_apply] using congrFun (congrFun hP.conjTranspose_eq k) j
          rw [hH]
      _ = ψ.ofLp i * star ((P *ᵥ ψ.ofLp) j) := rfl
      _ = pureState ψ i j := by rw [hmem, pureState_apply]

/-- For a unit vector `ψ` in `EuclideanSpace ℂ ι`, `star ψ.ofLp ⬝ᵥ ψ.ofLp = 1`. -/
theorem star_dotProduct_self_eq_one [Fintype ι] {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
  have h1 : star ψ.ofLp ⬝ᵥ ψ.ofLp = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [h1, hψ]
  norm_num

/-- Entries of the Gram matrix of an orthonormal family `v : α → EuclideanSpace ℂ ι` in
`star`-`dotProduct` form: `star (v i).ofLp ⬝ᵥ (v j).ofLp = if i = j then 1 else 0`. -/
theorem orthonormal_star_dotProduct [Fintype ι] {α : Type*} [DecidableEq α]
    {v : α → EuclideanSpace ℂ ι} (hv : Orthonormal ℂ v) (i j : α) :
    star (v i).ofLp ⬝ᵥ (v j).ofLp = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    exact star_dotProduct_self_eq_one (hv.1 i)
  · simp only [hij, ite_false]
    have h : inner ℂ (v i) (v j) = 0 := hv.2 hij
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, mul_comm] using h

/-- Action of a pure-state projector `|ψ⟩⟨ψ|` on a vector `v`:
`(|ψ⟩⟨ψ|) *ᵥ v = (star ψ.ofLp ⬝ᵥ v) • ψ.ofLp`. -/
theorem pureState_mulVec [Fintype ι] (ψ : EuclideanSpace ℂ ι) (v : ι → ℂ) :
    pureState ψ *ᵥ v = (star ψ.ofLp ⬝ᵥ v) • ψ.ofLp := by
  ext i
  simp only [mulVec, dotProduct, pureState_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- If every unit vector in the code subspace `range P` is an eigenvector of `M`, then `M` acts as
a single scalar multiple of the identity on `range P`, i.e., `M * P = μ • P`. -/
theorem exists_smul_of_forall_unit_eigenvector [Fintype ι] {P M : Matrix ι ι ℂ}
    (hP : IsCodeProjector P)
    (heig : ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 → P *ᵥ ψ.ofLp = ψ.ofLp →
      ∃ c : ℂ, M *ᵥ ψ.ofLp = c • ψ.ofLp) :
    ∃ μ : ℂ, M * P = μ • P := by
  classical
  by_cases h0 : P = 0
  · exact ⟨0, by simp [h0]⟩
  · have hvec : ∀ ψ : EuclideanSpace ℂ ι, P *ᵥ ψ.ofLp = ψ.ofLp →
        ∃ c : ℂ, M *ᵥ ψ.ofLp = c • ψ.ofLp := by
      intro ψ hψ
      by_cases hψ0 : ψ = 0
      · exact ⟨0, by simp [hψ0]⟩
      · have hn : (‖ψ‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hψ0
        let u : EuclideanSpace ℂ ι := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
        have hu_norm : ‖u‖ = 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hn]
        have hu_mem : P *ᵥ u.ofLp = u.ofLp := by
          simp only [u, WithLp.ofLp_smul, mulVec_smul, hψ]
        obtain ⟨c, hc⟩ := heig u hu_norm hu_mem
        refine ⟨c, ?_⟩
        have hψ_eq : ψ.ofLp = ((‖ψ‖ : ℝ) : ℂ) • u.ofLp := by
          simp only [u, WithLp.ofLp_smul, smul_smul]
          have h1 : ((‖ψ‖ : ℝ) : ℂ) * ((‖ψ‖⁻¹ : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one]
          rw [h1, one_smul]
        rw [hψ_eq, mulVec_smul, hc, smul_comm]
    obtain ⟨v, hv_orth, hv_mem, hP_eq⟩ := hP.exists_orthonormalBasis
    have hpos : 0 < codeDim P := hP.ne_zero_iff_codeDim_pos.mp h0
    let r0 : Fin (codeDim P) := ⟨0, hpos⟩
    obtain ⟨μ, hμ⟩ := hvec (v r0) (hv_mem r0)
    have hsame : ∀ r : Fin (codeDim P), M *ᵥ (v r).ofLp = μ • (v r).ofLp := by
      intro r
      by_cases hrr0 : r = r0
      · subst hrr0; exact hμ
      · obtain ⟨cr, hcr⟩ := hvec (v r) (hv_mem r)
        have hsum_mem : P *ᵥ (v r0 + v r).ofLp = (v r0 + v r).ofLp := by
          simp only [WithLp.ofLp_add, mulVec_add, hv_mem r0, hv_mem r]
        obtain ⟨cs, hcs⟩ := hvec (v r0 + v r) hsum_mem
        have hlin : (cs - μ) • (v r0).ofLp + (cs - cr) • (v r).ofLp = 0 := by
          have h1 : cs • ((v r0).ofLp + (v r).ofLp) = μ • (v r0).ofLp + cr • (v r).ofLp := by
            rw [← hμ, ← hcr, ← mulVec_add]
            simpa [WithLp.ofLp_add] using hcs.symm
          ext k
          have hk := congrFun h1 k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
          linear_combination hk
        have horth_eq : star (v r0).ofLp ⬝ᵥ (v r).ofLp = 0 := by
          simpa [Ne.symm hrr0] using orthonormal_star_dotProduct hv_orth r0 r
        have hnorm0 : star (v r0).ofLp ⬝ᵥ (v r0).ofLp = 1 :=
          star_dotProduct_self_eq_one (hv_orth.1 r0)
        have hnormr : star (v r).ofLp ⬝ᵥ (v r).ofLp = 1 :=
          star_dotProduct_self_eq_one (hv_orth.1 r)
        have horth_eq' : star (v r).ofLp ⬝ᵥ (v r0).ofLp = 0 := by
          simpa [hrr0] using orthonormal_star_dotProduct hv_orth r r0
        have hcs_eq_μ : cs = μ := by
          have hdot := congrArg (star (v r0).ofLp ⬝ᵥ ·) hlin
          simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul,
            hnorm0, horth_eq, mul_one, mul_zero, add_zero] at hdot
          exact sub_eq_zero.mp hdot
        have hcs_eq_cr : cs = cr := by
          have hdot := congrArg (star (v r).ofLp ⬝ᵥ ·) hlin
          simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul,
            hnormr, horth_eq', mul_one, mul_zero, zero_add] at hdot
          exact sub_eq_zero.mp hdot
        rw [hcr, ← hcs_eq_cr, hcs_eq_μ]
    refine ⟨μ, ?_⟩
    rw [hP_eq, Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, pureState_apply, smul_eq_mul]
    calc ∑ k, M i k * pureState (v r) k j
        = ∑ k, M i k * ((v r).ofLp k * star ((v r).ofLp j)) := by simp only [pureState_apply]
      _ = (∑ k, M i k * (v r).ofLp k) * star ((v r).ofLp j) := by
          rw [Finset.sum_mul]; simp [mul_assoc]
      _ = (M *ᵥ (v r).ofLp) i * star ((v r).ofLp j) := rfl
      _ = μ * ((v r).ofLp i * star ((v r).ofLp j)) := by rw [hsame r]; simp [mul_assoc]

end CodeProjector

/-! ### Kraus channels and CPTP maps -/

section Kraus

variable {ι ι' ι'' α β : Type*}

/-- Application of a `Fintype`-indexed Kraus family `E` to a matrix `ρ`:
`∑ a, E a * ρ * (E a)ᴴ`.

API boundary note: `Cslib.Quantum.krausApply` in
`CslibFrontier.Foundations.Quantum.DensityMatrix.QRACApplications` takes an explicit `Finset β`
index set and lives in a leaf QRAC/Holevo application module; we keep this `Fintype`-indexed
specialization in `ErrorCorrection` so the QECC foundations remain directly atop
`Cslib.Quantum.DensityMatrix` without importing Holevo/QRAC machinery. -/
@[expose] def krausApply [Fintype ι] [Fintype α] (E : α → Matrix ι' ι ℂ) (ρ : Matrix ι ι ℂ) :
    Matrix ι' ι' ℂ :=
  ∑ a, E a * ρ * (E a)ᴴ

/-- Trace-preservation (completeness) condition for a Kraus family: `∑ a, (E a)ᴴ * E a = 1`. -/
@[expose] def IsCPTP [DecidableEq ι] [Fintype ι'] [Fintype α] (E : α → Matrix ι' ι ℂ) : Prop :=
  ∑ a, (E a)ᴴ * E a = 1

theorem krausApply_add [Fintype ι] [Fintype α] (E : α → Matrix ι' ι ℂ) (ρ σ : Matrix ι ι ℂ) :
    krausApply E (ρ + σ) = krausApply E ρ + krausApply E σ := by
  simp only [krausApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem krausApply_smul [Fintype ι] [Fintype α] (E : α → Matrix ι' ι ℂ) (c : ℂ)
    (ρ : Matrix ι ι ℂ) :
    krausApply E (c • ρ) = c • krausApply E ρ := by
  simp only [krausApply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem krausApply_zero [Fintype ι] [Fintype α] (E : α → Matrix ι' ι ℂ) : krausApply E 0 = 0 := by
  simp [krausApply]

theorem posSemidef_krausApply [Fintype ι] [Fintype α] (E : α → Matrix ι' ι ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (krausApply E ρ).PosSemidef :=
  posSemidef_sum _ fun a _ => hρ.mul_mul_conjTranspose_same (E a)

theorem trace_krausApply_of_isCPTP [Fintype ι] [DecidableEq ι] [Fintype ι'] [Fintype α]
    {E : α → Matrix ι' ι ℂ} (hE : IsCPTP E) (ρ : Matrix ι ι ℂ) :
    (krausApply E ρ).trace = ρ.trace := by
  calc (krausApply E ρ).trace
      = ∑ a, (E a * ρ * (E a)ᴴ).trace := by rw [krausApply, trace_sum]
    _ = ∑ a, ((E a)ᴴ * E a * ρ).trace := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ a, (E a)ᴴ * E a) * ρ).trace := by rw [← trace_sum, Matrix.sum_mul]
    _ = ρ.trace := by rw [hE, Matrix.one_mul]

/-- A `Fintype`-indexed CPTP Kraus channel maps density matrices to density matrices (mirroring
`Cslib.Quantum.isDensityMatrix_krausApply` for the `Fintype`-indexed `krausApply` API). -/
theorem IsCPTP.isDensityMatrix [Fintype ι] [DecidableEq ι] [Fintype ι'] [Fintype α]
    {E : α → Matrix ι' ι ℂ} (hE : IsCPTP E) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (krausApply E ρ) :=
  ⟨posSemidef_krausApply E hρ.posSemidef, by rw [trace_krausApply_of_isCPTP hE, hρ.trace_eq_one]⟩

theorem krausApply_comp [Fintype ι] [Fintype ι'] [Fintype α] [Fintype β]
    (R : β → Matrix ι'' ι' ℂ) (E : α → Matrix ι' ι ℂ) (ρ : Matrix ι ι ℂ) :
    krausApply R (krausApply E ρ) =
      ∑ k : β, ∑ a : α, (R k * E a) * ρ * (R k * E a)ᴴ := by
  simp only [krausApply, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]

/-- Unitary recombination of Kraus operators defines the exact same quantum channel. -/
theorem krausApply_unitary_recombine [Fintype ι] [Fintype α] [DecidableEq α]
    (E : α → Matrix ι' ι ℂ) {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ)
    (ρ : Matrix ι ι ℂ) :
    krausApply (fun k => ∑ a, U a k • E a) ρ = krausApply E ρ := by
  have hUU : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp hU)
  simp only [krausApply, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ a : α, (∑ k : α, (star (U b k) * U a k) • (E a * ρ * (E b)ᴴ)) =
      (if a = b then (1 : ℂ) else 0) • (E a * ρ * (E b)ᴴ) := by
    intro a
    rw [← Finset.sum_smul]
    congr 1
    have h := congrFun (congrFun hUU a) b
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp_rw [hinner]
  simp

end Kraus

/-! ### The Knill-Laflamme theorem -/

section KnillLaflamme

variable {ι α : Type*}

/-- The **Knill-Laflamme condition** for a code projector `P` and error family `E`:
there exists a matrix `c` such that `P * (E a)ᴴ * E b * P = c a b • P` for all `a, b`. -/
@[expose] def KnillLaflammeCondition [Fintype ι] (P : Matrix ι ι ℂ) (E : α → Matrix ι ι ℂ) :
    Prop :=
  ∃ c : Matrix α α ℂ, ∀ a b, P * (E a)ᴴ * E b * P = c a b • P

/-- Existence of a CPTP recovery channel `R` inverting `E` on all code states of `P`. -/
@[expose] def ExistsRecoveryChannel [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : Matrix ι ι ℂ) (E : α → Matrix ι ι ℂ) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (R : β → Matrix ι ι ℂ),
    IsCPTP R ∧ ∀ ρ, IsCodeState P ρ → krausApply R (krausApply E ρ) = ρ

/-- Existence of a CPTP recovery channel `R` inverting `E` on all matrices supported on `P`. -/
@[expose] def ExistsRecoveryChannelLinear [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : Matrix ι ι ℂ) (E : α → Matrix ι ι ℂ) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (R : β → Matrix ι ι ℂ),
    IsCPTP R ∧ ∀ ρ, P * ρ * P = ρ → krausApply R (krausApply E ρ) = ρ

/-- The Knill-Laflamme condition is closed under taking finite linear combinations of errors. -/
theorem knillLaflamme_linear_span [Fintype ι] [Fintype α] {β : Type*} {P : Matrix ι ι ℂ}
    {E : α → Matrix ι ι ℂ} (hKL : KnillLaflammeCondition P E)
    (M : β → α → ℂ) : KnillLaflammeCondition P (fun j => ∑ a, M j a • E a) := by
  obtain ⟨c, hc⟩ := hKL
  refine ⟨fun j k => ∑ a, ∑ b, star (M j a) * M k b * c a b, fun j k => ?_⟩
  simp only [conjTranspose_sum, conjTranspose_smul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hc a b, smul_smul]
  congr 1; ring

/-- **Necessity of Knill-Laflamme**: if a CPTP recovery channel `R` recovers all code states of
`P` after `E`, then `E` satisfies the Knill-Laflamme condition on `P`. -/
theorem knillLaflamme_of_exists_recovery [Fintype ι] [DecidableEq ι] [Fintype α]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P) {E : α → Matrix ι ι ℂ}
    (hrec : ExistsRecoveryChannel P E) : KnillLaflammeCondition P E := by
  obtain ⟨β, _, R, hR_cptp, hR_rec⟩ := hrec
  have hscalar : ∀ (k : β) (a : α), ∃ μ : ℂ, (R k * E a) * P = μ • P := by
    intro k a
    refine exists_smul_of_forall_unit_eigenvector hP fun ψ hψ hmem => ?_
    have hst : IsCodeState P (pureState ψ) := isCodeState_pureState hP hψ hmem
    have hrecψ := hR_rec (pureState ψ) hst
    rw [krausApply_comp] at hrecψ
    let w : ι → ℂ := (R k * E a) *ᵥ ψ.ofLp
    have horth : ∀ φ : ι → ℂ, star φ ⬝ᵥ ψ.ofLp = 0 → star φ ⬝ᵥ w = 0 := by
      intro φ hφ
      have hterm : ∀ (k' : β) (a' : α),
          star φ ⬝ᵥ (((R k' * E a') * pureState ψ * (R k' * E a')ᴴ) *ᵥ φ) =
            ((‖star φ ⬝ᵥ ((R k' * E a') *ᵥ ψ.ofLp)‖ ^ 2 : ℝ) : ℂ) := by
        intro k' a'
        let M : Matrix ι ι ℂ := R k' * E a'
        let u := M *ᵥ ψ.ofLp
        have hmat : M * pureState ψ * Mᴴ = vecMulVec u (star u) := by
          ext i j
          simp only [Matrix.mul_apply, pureState_apply, vecMulVec_apply, Pi.star_apply, u, mulVec,
            dotProduct, star_sum, star_mul', conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        change star φ ⬝ᵥ ((M * pureState ψ * Mᴴ) *ᵥ φ) =
          ((‖star φ ⬝ᵥ u‖ ^ 2 : ℝ) : ℂ)
        rw [hmat]
        have hmv : vecMulVec u (star u) *ᵥ φ = (star u ⬝ᵥ φ) • u := by
          ext i
          simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hmv, dotProduct_smul, smul_eq_mul]
        have hconj : star u ⬝ᵥ φ = star (star φ ⬝ᵥ u) := by
          simp [dotProduct, star_sum, star_mul', mul_comm]
        rw [hconj, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have h0 : star φ ⬝ᵥ (pureState ψ *ᵥ φ) = 0 := by
        rw [pureState_mulVec, dotProduct_smul, hφ, smul_zero]
      rw [← hrecψ] at h0
      simp only [sum_mulVec, dotProduct_sum, hterm] at h0
      have hre : ∑ k' : β, ∑ a' : α, ‖star φ ⬝ᵥ ((R k' * E a') *ᵥ ψ.ofLp)‖ ^ 2 = 0 := by
        have h1 : (∑ k' : β, ∑ a' : α, ‖star φ ⬝ᵥ ((R k' * E a') *ᵥ ψ.ofLp)‖ ^ 2 : ℝ) =
            (∑ k' : β, ∑ a' : α,
              ((‖star φ ⬝ᵥ ((R k' * E a') *ᵥ ψ.ofLp)‖ ^ 2 : ℝ) : ℂ)).re := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun a' _ => (Complex.ofReal_re _).symm
        rw [h0, Complex.zero_re] at h1
        exact h1
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ =>
        Finset.sum_nonneg fun a' _ => sq_nonneg _).mp hre k (Finset.mem_univ k)
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => sq_nonneg _).mp hk0 a
        (Finset.mem_univ a)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)
    let c : ℂ := star ψ.ofLp ⬝ᵥ w
    let r : ι → ℂ := w - c • ψ.ofLp
    have hnormψ : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := star_dotProduct_self_eq_one hψ
    have hr_orth : star r ⬝ᵥ ψ.ofLp = 0 := by
      have h1 : star ψ.ofLp ⬝ᵥ r = 0 := by
        simp [r, c, dotProduct_sub, dotProduct_smul, hnormψ]
      have h2 : star r ⬝ᵥ ψ.ofLp = star (star ψ.ofLp ⬝ᵥ r) := by
        simp [dotProduct, star_sum, star_mul', mul_comm]
      rw [h2, h1, star_zero]
    have hrw : star r ⬝ᵥ w = 0 := horth r hr_orth
    have hrr : star r ⬝ᵥ r = 0 := by
      change star r ⬝ᵥ (w - c • ψ.ofLp) = 0
      rw [dotProduct_sub, dotProduct_smul, hrw, hr_orth, smul_zero, sub_self]
    have hr0 : r = 0 := by
      ext i
      have hre : ∑ j : ι, ‖r j‖ ^ 2 = 0 := by
        have h0 : (∑ j : ι, ((‖r j‖ ^ 2 : ℝ) : ℂ)) = 0 := by
          convert hrr using 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have h1 : (∑ j : ι, ‖r j‖ ^ 2 : ℝ) = (∑ j : ι, ((‖r j‖ ^ 2 : ℝ) : ℂ)).re := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => (Complex.ofReal_re _).symm
        rw [h0, Complex.zero_re] at h1
        exact h1
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hre i
        (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    exact ⟨c, sub_eq_zero.mp hr0⟩
  choose μ hμ using hscalar
  refine ⟨fun a b => ∑ k : β, star (μ k a) * μ k b, fun a b => ?_⟩
  have hsum : ∑ k : β, (R k * E a * P)ᴴ * (R k * E b * P) = P * (E a)ᴴ * E b * P := by
    calc ∑ k : β, (R k * E a * P)ᴴ * (R k * E b * P)
        = ∑ k : β, P * (E a)ᴴ * ((R k)ᴴ * R k) * E b * P := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [conjTranspose_mul, hP.conjTranspose_eq, Matrix.mul_assoc]
      _ = P * (E a)ᴴ * (∑ k : β, (R k)ᴴ * R k) * E b * P := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = P * (E a)ᴴ * E b * P := by rw [hR_cptp, Matrix.mul_one]
  rw [← hsum]
  simp_rw [hμ]
  simp only [conjTranspose_smul, hP.conjTranspose_eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hP.idempotent, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]

/-- **Sufficiency of Knill-Laflamme**: for any CPTP error channel `E` satisfying the
Knill-Laflamme condition on a code projector `P`, there exists an explicit CPTP recovery channel
`R` (constructed via spectral diagonalization of `c`) recovering every matrix supported on `P`. -/
theorem exists_recovery_linear_of_knillLaflamme [Fintype ι] [DecidableEq ι] [Fintype α]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P)
    {E : α → Matrix ι ι ℂ} (hE : IsCPTP E) (hKL : KnillLaflammeCondition P E) :
    ExistsRecoveryChannelLinear P E := by
  classical
  by_cases hP0 : P = 0
  · refine ⟨Unit, inferInstance, fun _ => 1, ?_, ?_⟩
    · simp [IsCPTP]
    · intro ρ hρ
      have hρ0 : ρ = 0 := by rw [← hρ, hP0, Matrix.zero_mul, Matrix.zero_mul]
      simp [hρ0, krausApply]
  · obtain ⟨c, hc⟩ := hKL
    have hc_psd : c.PosSemidef := by
      obtain ⟨v, hv_orth, hv_mem, _⟩ := hP.exists_orthonormalBasis
      have hpos : 0 < codeDim P := hP.ne_zero_iff_codeDim_pos.mp hP0
      let ψ := v ⟨0, hpos⟩
      have hψ_norm : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 :=
        star_dotProduct_self_eq_one (hv_orth.1 ⟨0, hpos⟩)
      have hψ_mem : P *ᵥ ψ.ofLp = ψ.ofLp := hv_mem ⟨0, hpos⟩
      let A : Matrix ι α ℂ := fun i a => (E a *ᵥ ψ.ofLp) i
      have hc_eq : c = Aᴴ * A := by
        ext a b
        have hab := congrArg (fun M : Matrix ι ι ℂ => star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp)) (hc a b)
        simp only [smul_mulVec, dotProduct_smul, hψ_mem, smul_eq_mul, hψ_norm, mul_one] at hab
        rw [← hab]
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_assoc, ← mulVec_mulVec, hψ_mem]
        rw [dotProduct_mulVec]
        have h1 : star ψ.ofLp ᵥ* P = star ψ.ofLp := by
          rw [← hP.conjTranspose_eq, ← star_mulVec, hψ_mem]
        rw [h1, dotProduct_mulVec]
        have h2 : star ψ.ofLp ᵥ* (E a)ᴴ = star (E a *ᵥ ψ.ofLp) := by
          rw [← star_mulVec]
        rw [h2]
        rfl
      rw [hc_eq]
      exact posSemidef_conjTranspose_mul_self A
    have hc_tr : c.trace = 1 := by
      have hsum : (∑ a : α, c a a) • P = P := by
        calc (∑ a : α, c a a) • P = ∑ a : α, c a a • P := by rw [Finset.sum_smul]
          _ = ∑ a : α, P * (E a)ᴴ * E a * P := by
              refine Finset.sum_congr rfl fun a _ => (hc a a).symm
          _ = P * (∑ a : α, (E a)ᴴ * E a) * P := by
              simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
          _ = P := by rw [hE, Matrix.mul_one, hP.idempotent]
      have htr_eq : c.trace = ∑ a : α, c a a := by rfl
      have hsub : (c.trace - 1) • P = 0 := by
        rw [sub_smul, one_smul, htr_eq, hsum, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hP0)
    let U : Matrix α α ℂ := hc_psd.isHermitian.eigenvectorUnitary
    have hU : U ∈ unitaryGroup α ℂ := hc_psd.isHermitian.eigenvectorUnitary.property
    let d : α → ℝ := hc_psd.isHermitian.eigenvalues
    have hd_nonneg : ∀ k, 0 ≤ d k := hc_psd.eigenvalues_nonneg
    have hdiag_c : Uᴴ * c * U = diagonal (fun k => (d k : ℂ)) := by
      have hspec := hc_psd.isHermitian.spectral_theorem
      have hUU : Uᴴ * U = 1 := by
        simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
      have h1 : c = U * diagonal (fun k => (d k : ℂ)) * Uᴴ := by
        simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
          using hspec
      calc Uᴴ * c * U = (Uᴴ * U) * diagonal (fun k => (d k : ℂ)) * (Uᴴ * U) := by
            rw [h1]; simp only [Matrix.mul_assoc]
        _ = diagonal (fun k => (d k : ℂ)) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    have hd_sum : (∑ k : α, (d k : ℂ)) = 1 := by
      have h := hc_psd.isHermitian.trace_eq_sum_eigenvalues
      rw [hc_tr] at h
      exact h.symm
    let F : α → Matrix ι ι ℂ := fun k => ∑ a, U a k • E a
    have hF_kl : ∀ k l : α, P * (F k)ᴴ * F l * P = (if k = l then (d k : ℂ) else 0) • P := by
      intro k l
      have h1 : P * (F k)ᴴ * F l * P = (Uᴴ * c * U) k l • P := by
        simp only [F, conjTranspose_sum, conjTranspose_smul, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have hstep : ∀ a b : α,
            (U b l * star (U a k)) • (P * (E a)ᴴ * E b * P) =
              (star (U a k) * c a b * U b l) • P := by
          intro a b
          rw [hc a b, smul_smul]
          congr 1; ring
        have hinner : ∑ a : α, ∑ b : α, (U b l * star (U a k)) • (P * (E a)ᴴ * E b * P) =
            (∑ a : α, ∑ b : α, star (U a k) * c a b * U b l) • P := by
          simp_rw [hstep, ← Finset.sum_smul]
        rw [hinner]
        congr 1
        simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [h1, hdiag_c, diagonal_apply]
    let W : α → Matrix ι ι ℂ := fun k =>
      if 0 < d k then (((Real.sqrt (d k))⁻¹ : ℝ) : ℂ) • (F k * P) else 0
    have hW_orth : ∀ k l : α, (W k)ᴴ * W l = if k = l ∧ 0 < d k then P else 0 := by
      intro k l
      by_cases hk : 0 < d k <;> by_cases hl : 0 < d l
      · simp only [W, hk, hl, ite_true, conjTranspose_smul, conjTranspose_mul, hP.conjTranspose_eq,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hstar : star (((Real.sqrt (d k))⁻¹ : ℝ) : ℂ) = (((Real.sqrt (d k))⁻¹ : ℝ) : ℂ) :=
          Complex.conj_ofReal _
        have hassoc : P * (F k)ᴴ * (F l * P) = P * (F k)ᴴ * F l * P := by
          simp only [Matrix.mul_assoc]
        rw [hstar, hassoc, hF_kl k l, smul_smul]
        by_cases hkl : k = l
        · subst hkl
          simp only [ite_true, and_self]
          have hsq : (((Real.sqrt (d k))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d k))⁻¹ : ℝ) : ℂ) *
              (d k : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
              Real.mul_self_sqrt (le_of_lt hk), inv_mul_cancel₀ (ne_of_gt hk), Complex.ofReal_one]
          rw [hsq, one_smul]
        · simp [hkl]
      · have hne : k ≠ l := fun h => hl (h ▸ hk)
        simp [W, hk, hl, hne]
      · simp [W, hk, hl]
      · simp [W, hk, hl]
    have hW_right : ∀ k : α, W k * P = W k := by
      intro k
      by_cases hk : 0 < d k
      · simp [W, hk, Matrix.mul_assoc, hP.idempotent]
      · simp [W, hk]
    let Q : α → Matrix ι ι ℂ := fun k => W k * (W k)ᴴ
    have hQ_proj : ∀ k : α, IsCodeProjector (Q k) := by
      intro k
      refine ⟨?_, ?_⟩
      · simp [Q, IsHermitian, conjTranspose_mul]
      · simp only [Q, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (W k)ᴴ (W k) (W k)ᴴ, hW_orth k k]
        by_cases hk : 0 < d k
        · simp [hk, ← Matrix.mul_assoc, hW_right k]
        · simp [hk, W]
    have hQ_orth : ∀ k l : α, k ≠ l → Q k * Q l = 0 := by
      intro k l hkl
      simp only [Q, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (W k)ᴴ (W l) (W l)ᴴ, hW_orth k l]
      simp [hkl]
    have hQ_sum_proj : IsCodeProjector (∑ k : α, Q k) :=
      IsCodeProjector.sum_orthogonal Finset.univ Q (fun k _ => hQ_proj k)
        (fun k _ l _ hkl => hQ_orth k l hkl)
    let Qperp : Matrix ι ι ℂ := 1 - ∑ k : α, Q k
    have hQperp_proj : IsCodeProjector Qperp := hQ_sum_proj.one_sub
    have hQperp_W : ∀ l : α, Qperp * W l = 0 := by
      intro l
      have h1 : (∑ k : α, Q k) * W l = W l := by
        rw [Matrix.sum_mul, Finset.sum_eq_single l]
        · simp only [Q, Matrix.mul_assoc, hW_orth l l]
          by_cases hl : 0 < d l
          · simp [hl, hW_right l]
          · simp [hl, W]
        · intro k _ hkl
          simp only [Q, Matrix.mul_assoc, hW_orth k l, hkl, false_and, ite_false,
            Matrix.mul_zero]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      rw [Matrix.sub_mul, Matrix.one_mul, h1, sub_self]
    let R₀ : Option α → Matrix ι ι ℂ
      | none => Qperp
      | some k => (W k)ᴴ
    let eOpt : Fin (Fintype.card (Option α)) ≃ Option α := (Fintype.equivFin (Option α)).symm
    let R : Fin (Fintype.card (Option α)) → Matrix ι ι ℂ := fun j => R₀ (eOpt j)
    refine ⟨Fin (Fintype.card (Option α)), inferInstance, R, ?_, ?_⟩
    · rw [IsCPTP]
      have hsum_eq : ∑ j : Fin (Fintype.card (Option α)), (R j)ᴴ * R j =
          ∑ x : Option α, (R₀ x)ᴴ * R₀ x :=
        Fintype.sum_equiv eOpt _ _ (fun _ => rfl)
      rw [hsum_eq, Fintype.sum_option]
      simp only [R₀, hQperp_proj.conjTranspose_eq, hQperp_proj.idempotent,
        conjTranspose_conjTranspose]
      change (1 - ∑ k : α, Q k) + ∑ k : α, Q k = 1
      ext i j
      simp
    · intro ρ hρ
      have hkraus_eq : krausApply R (krausApply E ρ) = krausApply R₀ (krausApply E ρ) :=
        Fintype.sum_equiv eOpt _ _ (fun _ => rfl)
      rw [hkraus_eq, ← krausApply_unitary_recombine E hU ρ]
      change krausApply R₀ (krausApply F ρ) = ρ
      rw [krausApply_comp, Fintype.sum_option]
      have hFl_eq : ∀ l : α, F l * P = ((Real.sqrt (d l) : ℝ) : ℂ) • W l := by
        intro l
        by_cases hl : 0 < d l
        · simp only [W, hl, ite_true, smul_smul]
          have h1 : ((Real.sqrt (d l) : ℝ) : ℂ) * (((Real.sqrt (d l))⁻¹ : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hl)),
              Complex.ofReal_one]
          rw [h1, one_smul]
        · have hdl0 : d l = 0 := le_antisymm (not_lt.mp hl) (hd_nonneg l)
          have hM : (F l * P)ᴴ * (F l * P) = 0 := by
            have hassoc : (F l * P)ᴴ * (F l * P) = P * (F l)ᴴ * F l * P := by
              rw [conjTranspose_mul, hP.conjTranspose_eq]; simp only [Matrix.mul_assoc]
            rw [hassoc, hF_kl l l]
            simp [hdl0]
          rw [eq_zero_of_conjTranspose_mul_self_eq_zero hM, hdl0]
          simp
      have hnone : ∑ l : α, (R₀ none * F l) * ρ * (R₀ none * F l)ᴴ = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        have hstep : Qperp * F l * P = 0 := by
          rw [Matrix.mul_assoc, hFl_eq l, Matrix.mul_smul, hQperp_W l, smul_zero]
        have h0 : R₀ none * F l * ρ = 0 := by
          rw [← hρ]
          calc R₀ none * F l * (P * ρ * P) = (Qperp * F l * P) * ρ * P := by
                simp only [R₀, Matrix.mul_assoc]
            _ = 0 := by rw [hstep, Matrix.zero_mul, Matrix.zero_mul]
        rw [h0, Matrix.zero_mul]
      rw [hnone, zero_add]
      have hsome : ∀ k l : α,
          (R₀ (some k) * F l) * ρ * (R₀ (some k) * F l)ᴴ =
            (if k = l then (d l : ℂ) else 0) • ρ := by
        intro k l
        have hstep : (W k)ᴴ * F l * P =
            (if k = l then ((Real.sqrt (d l) : ℝ) : ℂ) else 0) • P := by
          rw [Matrix.mul_assoc, hFl_eq l, Matrix.mul_smul, hW_orth k l]
          by_cases hkl : k = l
          · subst hkl
            by_cases hk : 0 < d k
            · simp [hk]
            · have hdk0 : d k = 0 := le_antisymm (not_lt.mp hk) (hd_nonneg k)
              simp [hdk0]
          · simp [hkl]
        have hleft : R₀ (some k) * F l * ρ =
            (if k = l then ((Real.sqrt (d l) : ℝ) : ℂ) else 0) • ρ := by
          calc R₀ (some k) * F l * ρ = ((W k)ᴴ * F l * P) * (ρ * P) := by
                conv_lhs => rw [← hρ]
                simp only [R₀, Matrix.mul_assoc]
            _ = (if k = l then ((Real.sqrt (d l) : ℝ) : ℂ) else 0) • (P * ρ * P) := by
                rw [hstep, Matrix.smul_mul, Matrix.mul_assoc]
            _ = (if k = l then ((Real.sqrt (d l) : ℝ) : ℂ) else 0) • ρ := by rw [hρ]
        have hright : P * (R₀ (some k) * F l)ᴴ =
            (if k = l then ((Real.sqrt (d l) : ℝ) : ℂ) else 0) • P := by
          have h := congrArg conjTranspose hstep
          simp only [conjTranspose_mul, hP.conjTranspose_eq, conjTranspose_smul,
            Matrix.mul_assoc] at h
          have hstar : star (if k = l then ((Real.sqrt (d l) : ℝ) : ℂ) else 0) =
              (if k = l then ((Real.sqrt (d l) : ℝ) : ℂ) else 0) := by
            split_ifs <;> simp
          simpa [R₀, conjTranspose_mul, Matrix.mul_assoc, hstar] using h
        calc (R₀ (some k) * F l) * ρ * (R₀ (some k) * F l)ᴴ
            = (if k = l then ((Real.sqrt (d l) : ℝ) : ℂ) else 0) •
                (ρ * (R₀ (some k) * F l)ᴴ) := by rw [hleft, Matrix.smul_mul]
          _ = (if k = l then ((Real.sqrt (d l) : ℝ) : ℂ) else 0) •
                ((P * ρ) * (P * (R₀ (some k) * F l)ᴴ)) := by
              conv_lhs => rw [← hρ]
              simp only [Matrix.mul_assoc]
          _ = ((if k = l then ((Real.sqrt (d l) : ℝ) : ℂ) else 0) *
                (if k = l then ((Real.sqrt (d l) : ℝ) : ℂ) else 0)) • (P * ρ * P) := by
              rw [hright, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          _ = (if k = l then (d l : ℂ) else 0) • ρ := by
              rw [hρ]
              congr 1
              split_ifs
              · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd_nonneg l)]
              · simp
      simp_rw [hsome]
      calc ∑ k : α, ∑ l : α, (if k = l then (d l : ℂ) else 0) • ρ
          = ∑ k : α, (d k : ℂ) • ρ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k]
            · simp
            · intro l _ hlk; simp [Ne.symm hlk]
            · intro hk; exact absurd (Finset.mem_univ k) hk
        _ = (∑ k : α, (d k : ℂ)) • ρ := by rw [Finset.sum_smul]
        _ = ρ := by rw [hd_sum, one_smul]

/-- **Knill-Laflamme (1997) QECC characterization** ([Nielsen and Chuang][NielsenChuang2010],
Theorem 10.1): a CPTP error channel `E` is recoverable on a code projector `P` if and only if
there exists a scalar matrix `c` such that `P * (E a)ᴴ * E b * P = c a b • P` for all `a, b`. -/
theorem knillLaflamme_iff_exists_recovery [Fintype ι] [DecidableEq ι] [Fintype α]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P)
    {E : α → Matrix ι ι ℂ} (hE : IsCPTP E) :
    KnillLaflammeCondition P E ↔ ExistsRecoveryChannel P E := by
  constructor
  · intro hKL
    obtain ⟨β, hβ, R, hR_cptp, hR_lin⟩ := exists_recovery_linear_of_knillLaflamme hP hE hKL
    exact ⟨β, hβ, R, hR_cptp, fun ρ hρ => hR_lin ρ hρ.supported⟩
  · exact knillLaflamme_of_exists_recovery hP

/-- Bidirectional Knill-Laflamme equivalence with recovery on all matrices supported on `P`. -/
theorem knillLaflamme_iff_exists_recovery_linear [Fintype ι] [DecidableEq ι] [Fintype α]
    {P : Matrix ι ι ℂ} (hP : IsCodeProjector P)
    {E : α → Matrix ι ι ℂ} (hE : IsCPTP E) :
    KnillLaflammeCondition P E ↔ ExistsRecoveryChannelLinear P E := by
  constructor
  · exact exists_recovery_linear_of_knillLaflamme hP hE
  · rintro ⟨β, hβ, R, hR_cptp, hR_lin⟩
    exact knillLaflamme_of_exists_recovery hP
      ⟨β, hβ, R, hR_cptp, fun ρ hρ => hR_lin ρ hρ.supported⟩

end KnillLaflamme

/-! ### Multi-qudit registers, support, distance, and transversal operators -/

section QuditRegister

variable {n q : ℕ}

/-- Computational basis configurations of `n` qudits of local dimension `q`. -/
abbrev QuditConfig (n q : ℕ) := Fin n → Fin q

/-- Linear operators on the `n`-qudit state space `(ℂ^q)^{⊗ n}`. -/
abbrev QuditOp (n q : ℕ) := Matrix (QuditConfig n q) (QuditConfig n q) ℂ

/-- Lift an operator `A` on the subsystem `S ⊆ Fin n` to the full `n`-qudit register by acting
as the identity outside `S`. -/
@[expose] def liftOp (S : Finset (Fin n)) (A : Matrix (S → Fin q) (S → Fin q) ℂ) :
    QuditOp n q :=
  fun x y => if ∀ i, i ∉ S → x i = y i then A (fun i => x i.val) (fun i => y i.val) else 0

/-- An operator `O` is supported on a subset `S ⊆ Fin n` of qudits if it is `A_S ⊗ I_{Sᶜ}` for
some operator `A_S` on `S`. -/
@[expose] def IsSupportedOn (S : Finset (Fin n)) (O : QuditOp n q) : Prop :=
  ∃ A : Matrix (S → Fin q) (S → Fin q) ℂ, O = liftOp S A

/-- A single-qudit operator `A` placed on site `i : Fin n` (acting as `I` on all `j ≠ i`). -/
@[expose] def oneLocalOp (i : Fin n) (A : Matrix (Fin q) (Fin q) ℂ) : QuditOp n q :=
  fun x y => if ∀ j, j ≠ i → x j = y j then A (x i) (y i) else 0

/-- A transversal (tensor-product) operator `⨂_{i : Fin n} U i` on `n` qudits. -/
@[expose] def transversalMatrix (U : Fin n → Matrix (Fin q) (Fin q) ℂ) : QuditOp n q :=
  fun x y => ∏ i : Fin n, U i (x i) (y i)

/-- A quantum code projector `P` on `n` qudits has **distance `d`** if every operator supported on
fewer than `d` qudits acts as a scalar multiple of `P` when sandwiched by `P`. -/
@[expose] def HasDistance (P : QuditOp n q) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card < d → ∀ O : QuditOp n q, IsSupportedOn S O →
    ∃ c : ℂ, P * O * P = c • P

/-- A unitary (or general) operator `U` acts trivially on the code subspace `P` up to a unit
global phase if `U * P = z • P` for some `z : ℂ` with `‖z‖ = 1`. -/
@[expose] def ActsTriviallyOnCode {ι : Type*} [Fintype ι] (P U : Matrix ι ι ℂ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ U * P = z • P

theorem liftOp_apply (S : Finset (Fin n)) (A : Matrix (S → Fin q) (S → Fin q) ℂ)
    (x y : QuditConfig n q) :
    liftOp S A x y =
      if ∀ i, i ∉ S → x i = y i then A (fun i => x i.val) (fun i => y i.val) else 0 := by
  rfl

theorem liftOp_add (S : Finset (Fin n)) (A B : Matrix (S → Fin q) (S → Fin q) ℂ) :
    liftOp S (A + B) = liftOp S A + liftOp S B := by
  ext x y; simp only [liftOp_apply, Matrix.add_apply]; split_ifs <;> simp

theorem liftOp_smul (S : Finset (Fin n)) (c : ℂ) (A : Matrix (S → Fin q) (S → Fin q) ℂ) :
    liftOp S (c • A) = c • liftOp S A := by
  ext x y; simp only [liftOp_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem liftOp_one (S : Finset (Fin n)) : liftOp S (1 : Matrix (S → Fin q) (S → Fin q) ℂ) = 1 := by
  ext x y
  simp only [liftOp_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hout : ∀ i, i ∉ S → x i = y i
    · have hin : (fun i : S => x i.val) ≠ (fun i : S => y i.val) := by
        intro h
        apply hxy; funext i
        by_cases hi : i ∈ S
        · exact congrFun h ⟨i, hi⟩
        · exact hout i hi
      simp only [hxy, hin, ite_false, ite_self]
    · simp only [hout, hxy, ite_false]

theorem liftOp_conjTranspose (S : Finset (Fin n)) (A : Matrix (S → Fin q) (S → Fin q) ℂ) :
    (liftOp S A)ᴴ = liftOp S Aᴴ := by
  ext x y
  dsimp only [conjTranspose_apply, liftOp]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun i hi => (h1 i hi).symm) h2
  · exact absurd (fun i hi => (h2 i hi).symm) h1
  · exact star_zero _

theorem liftOp_mul (S : Finset (Fin n)) (A B : Matrix (S → Fin q) (S → Fin q) ℂ) :
    liftOp S A * liftOp S B = liftOp S (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, liftOp_apply]
  by_cases hout : ∀ i, i ∉ S → x i = y i
  · split_ifs
    let emb : (S → Fin q) → QuditConfig n q := fun w i =>
      if h : i ∈ S then w ⟨i, h⟩ else x i
    have hemb_inj : Function.Injective emb := by
      intro w₁ w₂ h
      funext ⟨i, hi⟩
      have := congrFun h i
      simpa [emb, hi] using this
    let T : Finset (QuditConfig n q) := Finset.univ.image emb
    have hzero : ∀ z ∈ Finset.univ, z ∉ T →
        (if ∀ i, i ∉ S → x i = z i then A (fun i => x i.val) (fun i => z i.val) else 0) *
        (if ∀ i, i ∉ S → z i = y i then B (fun i => z i.val) (fun i => y i.val) else 0) = 0 := by
      intro z _ hzT
      have hne : ¬ ∀ i, i ∉ S → x i = z i := by
        intro hz
        apply hzT
        rw [Finset.mem_image]
        refine ⟨fun i => z i.val, Finset.mem_univ _, ?_⟩
        funext i
        by_cases hi : i ∈ S
        · simp [emb, hi]
        · simp [emb, hi, hz i hi]
      simp only [hne, ite_false, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ T) hzero]
    rw [Finset.sum_image (fun w₁ _ w₂ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h1 : ∀ i, i ∉ S → x i = emb w i := fun i hi => by simp [emb, hi]
    have h2 : ∀ i, i ∉ S → emb w i = y i := fun i hi => by simp [emb, hi, hout i hi]
    have h3 : (fun i : S => emb w i.val) = w := by funext ⟨i, hi⟩; simp [emb, hi]
    split_ifs
    rw [h3]
  · simp only [hout, ite_false]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ i, i ∉ S → x i = z i
    · have h2 : ¬ ∀ i, i ∉ S → z i = y i := by
        intro h2; exact hout fun i hi => (h1 i hi).trans (h2 i hi)
      simp only [h2, ite_false, mul_zero]
    · simp only [h1, ite_false, zero_mul]

theorem isSupportedOn_mono {S T : Finset (Fin n)} (hST : S ⊆ T) {O : QuditOp n q}
    (hO : IsSupportedOn S O) : IsSupportedOn T O := by
  obtain ⟨A, rfl⟩ := hO
  refine ⟨fun u v => if ∀ i : T, i.val ∉ S → u i = v i then
      A (fun i => u ⟨i.val, hST i.property⟩) (fun i => v ⟨i.val, hST i.property⟩) else 0, ?_⟩
  ext x y
  dsimp only [liftOp]
  split_ifs with hS hT hTS hT' hTS'
  · rfl
  · exact absurd (fun (i : T) hi => hS i.val hi) hTS
  · exact absurd (fun i hi => hS i fun h => hi (hST h)) hT
  · exfalso
    apply hS
    intro i hi
    by_cases hiT : i ∈ T
    · exact hTS' ⟨i, hiT⟩ hi
    · exact hT' i hiT
  · rfl
  · rfl

theorem isSupportedOn_conjTranspose {S : Finset (Fin n)} {O : QuditOp n q}
    (hO : IsSupportedOn S O) : IsSupportedOn S Oᴴ := by
  obtain ⟨A, rfl⟩ := hO
  exact ⟨Aᴴ, liftOp_conjTranspose S A⟩

theorem isSupportedOn_mul {S T : Finset (Fin n)} {O₁ O₂ : QuditOp n q}
    (h₁ : IsSupportedOn S O₁) (h₂ : IsSupportedOn T O₂) :
    IsSupportedOn (S ∪ T) (O₁ * O₂) := by
  obtain ⟨A, hA⟩ := isSupportedOn_mono (T := S ∪ T) Finset.subset_union_left h₁
  obtain ⟨B, hB⟩ := isSupportedOn_mono (T := S ∪ T) Finset.subset_union_right h₂
  rw [hA, hB]
  exact ⟨A * B, liftOp_mul (S ∪ T) A B⟩

theorem oneLocalOp_isSupportedOn (i : Fin n) (A : Matrix (Fin q) (Fin q) ℂ) :
    IsSupportedOn {i} (oneLocalOp i A) := by
  refine ⟨fun u v => A (u ⟨i, Finset.mem_singleton_self i⟩) (v ⟨i, Finset.mem_singleton_self i⟩),
    ?_⟩
  ext x y
  dsimp only [oneLocalOp, liftOp]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun j hj => h1 j (Finset.notMem_singleton.mp hj)) h2
  · exact absurd (fun j hj => h2 j (Finset.notMem_singleton.mpr hj)) h1
  · rfl

theorem oneLocalOp_add (i : Fin n) (A B : Matrix (Fin q) (Fin q) ℂ) :
    oneLocalOp i (A + B) = oneLocalOp i A + oneLocalOp i B := by
  ext x y; simp only [oneLocalOp, Matrix.add_apply]; split_ifs <;> simp

theorem oneLocalOp_conjTranspose (i : Fin n) (A : Matrix (Fin q) (Fin q) ℂ) :
    (oneLocalOp i A)ᴴ = oneLocalOp i Aᴴ := by
  ext x y
  dsimp only [conjTranspose_apply, oneLocalOp]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun j hj => (h1 j hj).symm) h2
  · exact absurd (fun j hj => (h2 j hj).symm) h1
  · exact star_zero _

theorem oneLocalOp_mul (i : Fin n) (A B : Matrix (Fin q) (Fin q) ℂ) :
    oneLocalOp i A * oneLocalOp i B = oneLocalOp i (A * B) := by
  ext x y
  rw [Matrix.mul_apply]
  let emb : Fin q → QuditConfig n q := Function.update x i
  have hemb_inj : Function.Injective emb := fun a b h => by
    simpa only [emb, Function.update_self] using congrFun h i
  let T : Finset (QuditConfig n q) := Finset.univ.image emb
  have hzero : ∀ z ∈ Finset.univ, z ∉ T → oneLocalOp i A x z * oneLocalOp i B z y = 0 := by
    intro z _ hzT
    have hne : ¬ ∀ j, j ≠ i → x j = z j := by
      intro hz
      apply hzT
      rw [Finset.mem_image]
      refine ⟨z i, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hji : j = i
      · subst hji; simp [emb]
      · simp [emb, hji, hz j hji]
    simp only [oneLocalOp, hne, ite_false, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ T) hzero]
  rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
  by_cases hout : ∀ j, j ≠ i → x j = y j
  · dsimp only [oneLocalOp]
    split_ifs
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∀ j, j ≠ i → x j = emb a j := fun j hj => by simp [emb, hj]
    have h2 : ∀ j, j ≠ i → emb a j = y j := fun j hj => by simp [emb, hj, hout j hj]
    split_ifs
    simp only [emb, Function.update_self]
  · dsimp only [oneLocalOp]
    split_ifs
    refine Finset.sum_eq_zero fun a _ => ?_
    have h2 : ¬ ∀ j, j ≠ i → emb a j = y j := by
      intro h
      apply hout
      intro j hj
      have h1 : x j = emb a j := by simp [emb, hj]
      exact h1.trans (h j hj)
    split_ifs <;> simp

theorem oneLocalOp_one (i : Fin n) :
    oneLocalOp i (1 : Matrix (Fin q) (Fin q) ℂ) = 1 := by
  ext x y
  simp only [oneLocalOp, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ite_false]
    by_cases hout : ∀ j, j ≠ i → x j = y j
    · have hxi : x i ≠ y i := by
        intro h
        apply hxy
        funext j
        by_cases hji : j = i
        · subst hji; exact h
        · exact hout j hji
      simp [hxi]
    · simp [hout]

theorem transversalMatrix_one :
    transversalMatrix (fun _ : Fin n => (1 : Matrix (Fin q) (Fin q) ℂ)) = 1 := by
  ext x y
  simp only [transversalMatrix, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ite_false]
    have hex : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem transversalMatrix_mul (U V : Fin n → Matrix (Fin q) (Fin q) ℂ) :
    transversalMatrix U * transversalMatrix V = transversalMatrix (fun i => U i * V i) := by
  ext x y
  simp only [Matrix.mul_apply, transversalMatrix]
  calc ∑ z : QuditConfig n q, (∏ i, U i (x i) (z i)) * ∏ i, V i (z i) (y i)
      = ∑ z : QuditConfig n q, ∏ i, U i (x i) (z i) * V i (z i) (y i) := by
        refine Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin n, ∑ k : Fin q, U i (x i) k * V i k (y i) := by
        rw [Fintype.prod_sum]

theorem transversalMatrix_conjTranspose (U : Fin n → Matrix (Fin q) (Fin q) ℂ) :
    (transversalMatrix U)ᴴ = transversalMatrix (fun i => (U i)ᴴ) := by
  ext x y
  simp [conjTranspose_apply, transversalMatrix]

theorem transversalMatrix_mem_unitaryGroup {U : Fin n → Matrix (Fin q) (Fin q) ℂ}
    (hU : ∀ i, U i ∈ unitaryGroup (Fin q) ℂ) :
    transversalMatrix U ∈ unitaryGroup (QuditConfig n q) ℂ := by
  rw [mem_unitaryGroup_iff']
  rw [star_eq_conjTranspose, transversalMatrix_conjTranspose, transversalMatrix_mul]
  have h1 : (fun i => (U i)ᴴ * U i) = fun _ => 1 := by
    funext i
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp (hU i)
  rw [h1, transversalMatrix_one]

theorem HasDistance.mono {P : QuditOp n q} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (hd : HasDistance P d₂) :
    HasDistance P d₁ :=
  fun S hS O hO => hd S (lt_of_lt_of_le hS h) O hO

theorem HasDistance.one {P : QuditOp n q} (hP : IsCodeProjector P) : HasDistance P 1 := by
  intro S hS O hO
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hS)
  subst hS0
  obtain ⟨A, rfl⟩ := hO
  refine ⟨A (fun i => (Finset.notMem_empty i.val i.property).elim)
    (fun i => (Finset.notMem_empty i.val i.property).elim), ?_⟩
  have hA : liftOp (∅ : Finset (Fin n)) A =
      A (fun i => (Finset.notMem_empty i.val i.property).elim)
        (fun i => (Finset.notMem_empty i.val i.property).elim) • (1 : QuditOp n q) := by
    ext x y
    simp only [liftOp_apply, Finset.notMem_empty, not_false_eq_true, forall_const,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hfun : (fun i : (∅ : Finset (Fin n)) => x i.val) =
        fun i => (Finset.notMem_empty i.val i.property).elim := by
      funext ⟨i, hi⟩; exact (Finset.notMem_empty i hi).elim
    by_cases hxy : x = y
    · subst hxy; simp [hfun]
    · have hne : ¬ ∀ i, x i = y i := fun h => hxy (funext h)
      simp [hxy, hne]
  rw [hA, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP.idempotent]

theorem HasDistance.knillLaflamme_of_support_union_lt {α : Type*} {P : QuditOp n q} {d : ℕ}
    (hd : HasDistance P d) (S : α → Finset (Fin n)) (E : α → QuditOp n q)
    (hsupp : ∀ a, IsSupportedOn (S a) (E a))
    (hcard : ∀ a b, (S a ∪ S b).card < d) :
    KnillLaflammeCondition P E := by
  have h : ∀ a b, ∃ c : ℂ, P * (E a)ᴴ * E b * P = c • P := fun a b => by
    have hprod : IsSupportedOn (S a ∪ S b) ((E a)ᴴ * E b) :=
      isSupportedOn_mul (isSupportedOn_conjTranspose (hsupp a)) (hsupp b)
    simpa only [Matrix.mul_assoc] using hd (S a ∪ S b) (hcard a b) _ hprod
  choose c hc using h
  exact ⟨c, hc⟩

theorem HasDistance.proj_mul_oneLocal_mul_proj {P : QuditOp n q} {d : ℕ}
    (hd : HasDistance P d) (hd2 : 2 ≤ d) (i : Fin n) (A : Matrix (Fin q) (Fin q) ℂ) :
    ∃ c : ℂ, P * oneLocalOp i A * P = c • P :=
  hd {i} (by rw [Finset.card_singleton]; omega) (oneLocalOp i A) (oneLocalOp_isSupportedOn i A)

end QuditRegister

end Cslib.Quantum.ErrorCorrection
