/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.Information.MinEntropy
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.PairwiseIndependentHash.Affine
import CslibFrontier.Probability.PairwiseIndependentHash.Universal
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leftover Hash Lemma with Quantum Side Information

This module proves the **Leftover Hash Lemma with Quantum Side Information** (Renner 2005,
*Security of Quantum Key Distribution*, PhD thesis, ETH Zurich; Tomamichel, Schaffner, Smith,
and Renner 2011, *Leftover Hashing Against Quantum Side Information*, IEEE Trans. Inf. Theory;
locators not verified), for any finite two-universal hash family `Cslib.Probability.IsTwoUniversal`
([CarterWegman1979]) and finite-dimensional classical–quantum state `classicalQuantumState p ρ`.

Given a classical–quantum state `ρ_{XE}` and an independent seed `S ~ seed` for a two-universal
hash family `H : S → X → Y`, the post-hashing state `hashedCQState seed H p ρ` (`ρ_{E, S, H(S, X)}`)
is within trace distance
`(1 / 2) * √(|Y| * 2^{-H_min(X | E)_ρ})`
of the ideal uniform-key state `idealHashedCQState seed p ρ` (`ρ_E ⊗ ρ_S ⊗ τ_Y`).
Smoothing over the `ε`-ball of normalized classical–quantum states yields the smooth version
`≤ (1 / 2) * √(|Y| * 2^{-H_min^ε(X | E)_ρ}) + 2 * ε`.

## Proof strategy

Given a witness density matrix `σ` with `(p x).toReal • ρ x ≤ c • σ`, we regularize `σ` to the
strictly positive definite density matrix `σ_δ = (1 - δ) • σ + (δ / |ι|) • 1` for `δ ∈ (0, 1)`.
Continuous functional calculus on `σ_δ` yields strictly positive definite roots `σ_δ^{±1/4}` and
`σ_δ^{±1/2}` without singular-support issues. Applying Frobenius Cauchy–Schwarz twice gives the
weighted trace-norm bound `‖Δ‖₁² ≤ Re Tr(σ_δ) · Re Tr(σ_δ^{-1/2} Δ σ_δ^{-1/2} Δ)`. Averaging over
`(s, y)` via Cauchy–Schwarz, expanding the quadratic form, dropping `x₁ ≠ x₂` cross-terms by
two-universality (each cross-term is nonnegative by `Matrix.PosSemidef.re_trace_mul_nonneg`),
bounding the diagonal by `c / (1 - δ)`, and eliminating `δ ∈ (0, 1)` establishes the exact bound.

## Main definitions

* `Cslib.Crypto.Quantum.Information.hashedBlock`,
  `Cslib.Crypto.Quantum.Information.hashedCQState`: the post-hashing classical–quantum state
  `ρ_{E, S, H(S, X)}`.
* `Cslib.Crypto.Quantum.Information.idealHashedBlock`,
  `Cslib.Crypto.Quantum.Information.idealHashedCQState`: the ideal uniform-key state
  `ρ_E ⊗ ρ_S ⊗ τ_Y`.

## Main results

* `Cslib.Crypto.Quantum.Information.quantumLeftoverHashLemma`: the Quantum Leftover Hash Lemma
  in terms of `condMinEntropy p ρ`.
* `Cslib.Crypto.Quantum.Information.quantumLeftoverHashLemma_of_card_eq_two_pow`: bit-length
  specialization for any output type `Y` of cardinality `2 ^ m`.
* `Cslib.Crypto.Quantum.Information.quantumLeftoverHashLemma_smooth`,
  `Cslib.Crypto.Quantum.Information.quantumLeftoverHashLemma_smooth_of_card_eq_two_pow`: smooth
  Quantum Leftover Hash Lemma in terms of `smoothMinEntropy ε p ρ`.

## References

* [J. L. Carter, M. N. Wegman, *Universal Classes of Hash Functions*][CarterWegman1979]
* R. Renner, *Security of Quantum Key Distribution*, PhD thesis, ETH Zurich, 2005
  (locator not verified).
* M. Tomamichel, C. Schaffner, A. Smith, R. Renner, *Leftover Hashing Against Quantum Side
  Information*, IEEE Trans. Inf. Theory 57(8), 2011 (locator not verified).
-/

public section

namespace Cslib.Crypto.Quantum.Information

open Matrix Finset Cslib.Quantum Cslib.Probability
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Post-hashing and ideal classical–quantum states -/

section Definitions

variable {ι S X Y : Type*} [Fintype X] [DecidableEq Y]

/-- The unnormalized quantum block at `(s, y)` in the post-hashing state `ρ_{E, S, H(S, X)}`. -/
@[expose] noncomputable def hashedBlock (seed : PMF S) (H : S → X → Y) (p : PMF X)
    (ρ : X → Matrix ι ι ℂ) (sy : S × Y) : Matrix ι ι ℂ :=
  (seed sy.1).toReal • ∑ x ∈ Finset.univ.filter (fun x => H sy.1 x = sy.2), (p x).toReal • ρ x

/-- The post-hashing classical–quantum state `ρ_{E, S, H(S, X)}` with quantum register `ι` first
and classical pair `(s, y) : S × Y` second. -/
@[expose] noncomputable def hashedCQState [DecidableEq S] (seed : PMF S) (H : S → X → Y)
    (p : PMF X) (ρ : X → Matrix ι ι ℂ) : Matrix (ι × (S × Y)) (ι × (S × Y)) ℂ :=
  Matrix.blockDiagonal (hashedBlock seed H p ρ)

/-- The unnormalized quantum block at `(s, y)` in the ideal uniform-key state `ρ_E ⊗ ρ_S ⊗ τ_Y`. -/
@[expose] noncomputable def idealHashedBlock [DecidableEq X] [Fintype Y] (seed : PMF S)
    (p : PMF X) (ρ : X → Matrix ι ι ℂ) (sy : S × Y) : Matrix ι ι ℂ :=
  ((seed sy.1).toReal * (Fintype.card Y : ℝ)⁻¹) • partialTraceRight (classicalQuantumState p ρ)

/-- The ideal uniform-key classical–quantum state `ρ_E ⊗ ρ_S ⊗ τ_Y` on `ι × (S × Y)`. -/
@[expose] noncomputable def idealHashedCQState [DecidableEq S] [DecidableEq X] [Fintype Y]
    (seed : PMF S) (p : PMF X) (ρ : X → Matrix ι ι ℂ) : Matrix (ι × (S × Y)) (ι × (S × Y)) ℂ :=
  Matrix.blockDiagonal (idealHashedBlock (Y := Y) seed p ρ)

/-- The post-hashing state `hashedCQState` is a density matrix. -/
theorem isDensityMatrix_hashedCQState [Fintype ι] [Fintype S] [DecidableEq S] [Fintype Y]
    (seed : PMF S) (H : S → X → Y) (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    IsDensityMatrix (hashedCQState seed H p ρ) := by
  refine ⟨Matrix.posSemidef_blockDiagonal fun sy => ?_, ?_⟩
  · exact (Matrix.posSemidef_sum _ fun x _ =>
      (hρ x).posSemidef.smul ENNReal.toReal_nonneg).smul ENNReal.toReal_nonneg
  · rw [hashedCQState, Matrix.trace_blockDiagonal, Fintype.sum_prod_type]
    have hinner (s : S) : ∑ y : Y, (hashedBlock seed H p ρ (s, y)).trace =
        ((seed s).toReal : ℂ) := by
      simp only [hashedBlock, Matrix.trace_smul, Matrix.trace_sum, Complex.real_smul,
        (hρ _).trace_eq_one, mul_one]
      rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
      have hsum : (∑ x : X, ((p x).toReal : ℂ)) = 1 := by
        exact_mod_cast Cslib.Probability.PMF.sum_toReal p
      rw [hsum, mul_one]
    rw [Finset.sum_congr rfl fun s _ => hinner s]
    exact_mod_cast Cslib.Probability.PMF.sum_toReal seed

/-- The ideal uniform-key state `idealHashedCQState` is a density matrix when `Y` is nonempty. -/
theorem isDensityMatrix_idealHashedCQState [Fintype ι] [Fintype S] [DecidableEq S]
    [DecidableEq X] [Fintype Y] [Nonempty Y] (seed : PMF S) (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    IsDensityMatrix (idealHashedCQState (Y := Y) seed p ρ) := by
  have hmarg : IsDensityMatrix (partialTraceRight (classicalQuantumState p ρ)) :=
    (isDensityMatrix_classicalQuantumState p hρ).partialTraceRight
  refine ⟨Matrix.posSemidef_blockDiagonal fun sy =>
    hmarg.posSemidef.smul (mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))),
    ?_⟩
  rw [idealHashedCQState, Matrix.trace_blockDiagonal, Fintype.sum_prod_type]
  have hY_ne : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hinner (s : S) : ∑ y : Y, (idealHashedBlock (Y := Y) seed p ρ (s, y)).trace =
      ((seed s).toReal : ℂ) := by
    simp only [idealHashedBlock, Matrix.trace_smul, hmarg.trace_eq_one, Complex.real_smul, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    field_simp [hY_ne]
  rw [Finset.sum_congr rfl fun s _ => hinner s]
  exact_mod_cast Cslib.Probability.PMF.sum_toReal seed

end Definitions

/-! ### Weighted trace-norm Cauchy–Schwarz inequality -/

section WeightedCauchySchwarz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem continuousOn_spectrum (A : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) := by
  rw [continuousOn_iff_continuous_domRestrict]
  fun_prop

/-- **Weighted trace-norm Cauchy–Schwarz inequality** (Renner 2005; locator not verified):
for any strictly positive definite matrix `σ` and any Hermitian matrix `Δ`,
`‖Δ‖₁² ≤ Re Tr(σ) · Re Tr(σ^{-1/2} Δ σ^{-1/2} Δ)`. -/
private theorem traceNorm_sq_le_re_trace_mul_inv_sqrt {σ Δ : Matrix ι ι ℂ}
    (hσ : σ.PosDef) (hΔ : Δ.IsHermitian) :
    Δ.traceNorm ^ 2 ≤
      σ.trace.re *
        (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) σ * Δ *
          cfc (fun t : ℝ => (Real.sqrt t)⁻¹) σ * Δ).trace.re := by
  have hσH : σ.IsHermitian := hσ.isHermitian
  have hσSA : IsSelfAdjoint σ := hσH.isSelfAdjoint
  have hspec_pos : ∀ t ∈ spectrum ℝ σ, 0 < t := fun t ht => by
    rw [hσH.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    exact hσ.eigenvalues_pos i
  let Q : Matrix ι ι ℂ := cfc (fun t : ℝ => Real.sqrt (Real.sqrt t)) σ
  let Qinv : Matrix ι ι ℂ := cfc (fun t : ℝ => (Real.sqrt (Real.sqrt t))⁻¹) σ
  let R : Matrix ι ι ℂ := cfc (fun t : ℝ => Real.sqrt t) σ
  let Rinv : Matrix ι ι ℂ := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) σ
  have hQ_herm : Q.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ σ)
  have hQinv_herm : Qinv.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ σ)
  have hR_herm : R.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ σ)
  have hQQ : Q * Q = R := by
    dsimp only [Q, R]
    rw [← cfc_mul _ _ σ (continuousOn_spectrum σ _) (continuousOn_spectrum σ _)]
    exact cfc_congr fun t ht => Real.mul_self_sqrt (Real.sqrt_nonneg t)
  have hRR : R * R = σ := by
    dsimp only [R]
    rw [← cfc_mul _ _ σ (continuousOn_spectrum σ _) (continuousOn_spectrum σ _)]
    exact (cfc_congr fun t ht => Real.mul_self_sqrt (hspec_pos t ht).le).trans
      (cfc_id' ℝ σ (ha := hσSA))
  have hQQinv : Q * Qinv = 1 := by
    dsimp only [Q, Qinv]
    rw [← cfc_mul _ _ σ (continuousOn_spectrum σ _) (continuousOn_spectrum σ _)]
    refine (cfc_congr fun t ht => ?_).trans (cfc_const_one ℝ σ (ha := hσSA))
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hspec_pos t ht))).ne'
  have hQinvQ : Qinv * Q = 1 := by
    dsimp only [Q, Qinv]
    rw [← cfc_mul _ _ σ (continuousOn_spectrum σ _) (continuousOn_spectrum σ _)]
    refine (cfc_congr fun t ht => ?_).trans (cfc_const_one ℝ σ (ha := hσSA))
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hspec_pos t ht))).ne'
  have hQinv2 : Qinv * Qinv = Rinv := by
    dsimp only [Qinv, Rinv]
    rw [← cfc_mul _ _ σ (continuousOn_spectrum σ _) (continuousOn_spectrum σ _)]
    exact cfc_congr fun t ht => by
      rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg t)]
  obtain ⟨U, hU, hU_eq, _⟩ := Matrix.traceNorm_eq_max_re_trace Δ
  let M : Matrix ι ι ℂ := Q * Uᴴ * Q
  let N : Matrix ι ι ℂ := Qinv * Δ * Qinv
  have hN_herm : Nᴴ = N := by
    dsimp only [N]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQinv_herm.eq, hΔ.eq,
      Matrix.mul_assoc]
  have htrace_eq : (Uᴴ * Δ).trace = (M * Nᴴ).trace := by
    rw [hN_herm]
    dsimp only [M, N]
    calc (Uᴴ * Δ).trace
        = (Uᴴ * (Q * Qinv) * Δ * (Qinv * Q)).trace := by
          rw [hQQinv, hQinvQ, Matrix.mul_one, Matrix.mul_one]
      _ = ((Uᴴ * Q * Qinv * Δ * Qinv) * Q).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Q * (Uᴴ * Q * Qinv * Δ * Qinv)).trace := Matrix.trace_mul_comm _ Q
      _ = (Q * Uᴴ * Q * (Qinv * Δ * Qinv)).trace := by
          simp only [Matrix.mul_assoc]
  have hcs1 : Δ.traceNorm ^ 2 ≤ (M * Mᴴ).trace.re * (N * Nᴴ).trace.re := by
    rw [← hU_eq, htrace_eq]
    simpa only [RCLike.re_to_complex] using Matrix.sq_re_trace_mul_conjTranspose_le M N
  have hMM : (M * Mᴴ).trace = (R * (Uᴴ * R * U)).trace := by
    dsimp only [M]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hQ_herm.eq]
    calc (Q * Uᴴ * Q * (Q * (U * Q))).trace
        = ((Q * Uᴴ * (Q * Q) * U) * Q).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Q * (Q * Uᴴ * (Q * Q) * U)).trace := Matrix.trace_mul_comm _ Q
      _ = ((Q * Q) * (Uᴴ * (Q * Q) * U)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (R * (Uᴴ * R * U)).trace := by rw [hQQ]
  have hMM_le : (M * Mᴴ).trace.re ≤ σ.trace.re := by
    have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
    let W : Matrix ι ι ℂ := Uᴴ * R * U
    have hW_herm : Wᴴ = W := by
      dsimp only [W]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hR_herm.eq, Matrix.mul_assoc]
    have hcs2 := Matrix.sq_re_trace_mul_conjTranspose_le R W
    rw [RCLike.re_to_complex, RCLike.re_to_complex, RCLike.re_to_complex, hW_herm, hR_herm.eq,
      hRR] at hcs2
    have hWW : (W * W).trace = σ.trace := by
      dsimp only [W]
      calc (Uᴴ * R * U * (Uᴴ * R * U)).trace
          = (Uᴴ * R * (U * Uᴴ) * R * U).trace := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (R * R) * U).trace := by
            rw [hUU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = ((Uᴴ * σ) * U).trace := by rw [hRR]
        _ = (U * (Uᴴ * σ)).trace := Matrix.trace_mul_comm _ U
        _ = ((U * Uᴴ) * σ).trace := by simp only [Matrix.mul_assoc]
        _ = σ.trace := by rw [hUU, Matrix.one_mul]
    rw [hWW] at hcs2
    have hσ_tr_nn : 0 ≤ σ.trace.re := (Complex.nonneg_iff.mp hσ.posSemidef.trace_nonneg).1
    have hRW : (R * W).trace.re ≤ σ.trace.re := by
      nlinarith [sq_nonneg ((R * W).trace.re - σ.trace.re)]
    rw [hMM]
    exact hRW
  have hNN : (N * Nᴴ).trace = (Rinv * Δ * Rinv * Δ).trace := by
    rw [hN_herm]
    dsimp only [N]
    calc (Qinv * Δ * Qinv * (Qinv * Δ * Qinv)).trace
        = ((Qinv * Δ * (Qinv * Qinv) * Δ) * Qinv).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Qinv * (Qinv * Δ * (Qinv * Qinv) * Δ)).trace := Matrix.trace_mul_comm _ Qinv
      _ = ((Qinv * Qinv) * Δ * (Qinv * Qinv) * Δ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Rinv * Δ * Rinv * Δ).trace := by rw [hQinv2]
  have hNN_nn : 0 ≤ (N * Nᴴ).trace.re :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose N).trace_nonneg).1
  rw [hNN] at hcs1 hNN_nn
  exact hcs1.trans (mul_le_mul_of_nonneg_right hMM_le hNN_nn)

end WeightedCauchySchwarz

/-! ### Contractivity of hashing and idealization under trace distance -/

section Contractivity

variable {ι S X Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private theorem traceNorm_finset_sum_le {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ) :
    (∑ a ∈ s, f a).traceNorm ≤ ∑ a ∈ s, (f a).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Matrix.traceNorm_zero, le_refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add_right ih _)

/-- Hashing a classical–quantum state with an independent public seed cannot increase trace
distance. -/
private theorem traceDistance_hashedCQState_le (seed : PMF S) (H : S → X → Y) (p p' : PMF X)
    (ρ ρ' : X → Matrix ι ι ℂ) :
    traceDistance (hashedCQState seed H p ρ) (hashedCQState seed H p' ρ') ≤
      traceDistance (classicalQuantumState p ρ) (classicalQuantumState p' ρ') := by
  rw [hashedCQState, hashedCQState, traceDistance_blockDiagonal, Fintype.sum_prod_type,
    traceDistance_classicalQuantumState]
  have hinner (s : S) :
      ∑ y : Y, traceDistance (hashedBlock seed H p ρ (s, y)) (hashedBlock seed H p' ρ' (s, y)) ≤
        (seed s).toReal *
          ∑ x : X, traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) := by
    have hterm (y : Y) :
        traceDistance (hashedBlock seed H p ρ (s, y)) (hashedBlock seed H p' ρ' (s, y)) ≤
          (seed s).toReal *
            ∑ x ∈ Finset.univ.filter (fun x => H s x = y),
              traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) := by
      unfold traceDistance hashedBlock
      rw [← smul_sub, ← Finset.sum_sub_distrib, ← Complex.coe_smul, Matrix.traceNorm_smul,
        Complex.norm_of_nonneg ENNReal.toReal_nonneg, ← Finset.sum_div, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (traceNorm_finset_sum_le _ _) (by norm_num))
        ENNReal.toReal_nonneg
    calc ∑ y : Y, traceDistance (hashedBlock seed H p ρ (s, y)) (hashedBlock seed H p' ρ' (s, y))
        ≤ ∑ y : Y, (seed s).toReal *
            ∑ x ∈ Finset.univ.filter (fun x => H s x = y),
              traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) :=
          Finset.sum_le_sum fun y _ => hterm y
      _ = (seed s).toReal *
            ∑ y : Y, ∑ x ∈ Finset.univ.filter (fun x => H s x = y),
              traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) := by
          rw [Finset.mul_sum]
      _ = (seed s).toReal *
            ∑ x : X, traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) := by
          rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  calc ∑ s : S, ∑ y : Y,
        traceDistance (hashedBlock seed H p ρ (s, y)) (hashedBlock seed H p' ρ' (s, y))
      ≤ ∑ s : S, (seed s).toReal *
          ∑ x : X, traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) :=
        Finset.sum_le_sum fun s _ => hinner s
    _ = (∑ s : S, (seed s).toReal) *
          ∑ x : X, traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) := by
        rw [Finset.sum_mul]
    _ = ∑ x : X, traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) := by
        rw [Cslib.Probability.PMF.sum_toReal seed, one_mul]

/-- Replacing `ρ_{XE}` by `ρ'_{XE}` in the ideal state `ρ_E ⊗ ρ_S ⊗ τ_Y` changes the state by
at most `traceDistance (classicalQuantumState p ρ) (classicalQuantumState p' ρ')`. -/
private theorem traceDistance_idealHashedCQState_le [Nonempty Y] (seed : PMF S) (p p' : PMF X)
    (ρ ρ' : X → Matrix ι ι ℂ) :
    traceDistance (idealHashedCQState (Y := Y) seed p ρ) (idealHashedCQState (Y := Y) seed p' ρ') ≤
      traceDistance (classicalQuantumState p ρ) (classicalQuantumState p' ρ') := by
  rw [idealHashedCQState, idealHashedCQState, traceDistance_blockDiagonal, Fintype.sum_prod_type]
  have hY_ne : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hblock (s : S) (y : Y) :
      traceDistance (idealHashedBlock (Y := Y) seed p ρ (s, y))
          (idealHashedBlock (Y := Y) seed p' ρ' (s, y)) =
        (seed s).toReal * (Fintype.card Y : ℝ)⁻¹ *
          traceDistance (partialTraceRight (classicalQuantumState p ρ))
            (partialTraceRight (classicalQuantumState p' ρ')) := by
    unfold traceDistance idealHashedBlock
    rw [← smul_sub, ← Complex.coe_smul, Matrix.traceNorm_smul,
      Complex.norm_of_nonneg
        (mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))),
      mul_div_assoc]
  simp_rw [hblock]
  have hsum : (∑ s : S, ∑ _y : Y,
      (seed s).toReal * (Fintype.card Y : ℝ)⁻¹ *
        traceDistance (partialTraceRight (classicalQuantumState p ρ))
          (partialTraceRight (classicalQuantumState p' ρ'))) =
      traceDistance (partialTraceRight (classicalQuantumState p ρ))
        (partialTraceRight (classicalQuantumState p' ρ')) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul,
      ← Finset.mul_sum]
    have h1 : (∑ s : S, (seed s).toReal) = 1 := Cslib.Probability.PMF.sum_toReal seed
    rw [h1]
    field_simp [hY_ne]
  rw [hsum]
  exact traceDistance_partialTraceRight_le _ _

end Contractivity

/-! ### Leftover Hash Lemma with Quantum Side Information -/

section QuantumLHL

variable {ι S X Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **Witness-form Quantum Leftover Hash Lemma (squared)**: for any two-universal hash family
`H : S → X → Y` with seed law `seed` and any PSD witness `σ` (`IsDensityMatrix σ`, `c > 0`,
`∀ x, (p x).toReal • ρ x ≤ c • σ`),
`4 * traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ) ^ 2 ≤ |Y| * c`. -/
private theorem quantumLeftoverHashLemma_of_witness [Nonempty Y] {seed : PMF S} {H : S → X → Y}
    (hH : IsTwoUniversal seed H) (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) {c : ℝ} (hc : 0 < c) {σ : Matrix ι ι ℂ}
    (hσ : IsDensityMatrix σ) (hle : ∀ x, (p x).toReal • ρ x ≤ c • σ) :
    4 * traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ) ^ 2 ≤
      Fintype.card Y * c := by
  have hι : Nonempty ι := nonempty_of_isDensityMatrix hσ
  have hι_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hY_pos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  set td := traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ)
  let A (x : X) : Matrix ι ι ℂ := (p x).toReal • ρ x
  have hA_psd (x : X) : (A x).PosSemidef := (hρ x).posSemidef.smul ENNReal.toReal_nonneg
  let ρE : Matrix ι ι ℂ := partialTraceRight (classicalQuantumState p ρ)
  have hρE_eq : ρE = ∑ x : X, A x := partialTraceRight_classicalQuantumState p ρ
  have hρE_psd : ρE.PosSemidef :=
    (isDensityMatrix_classicalQuantumState p hρ).partialTraceRight.posSemidef
  let B (s : S) (y : Y) : Matrix ι ι ℂ := ∑ x ∈ Finset.univ.filter (fun x => H s x = y), A x
  let Δ (s : S) (y : Y) : Matrix ι ι ℂ := B s y - (Fintype.card Y : ℝ)⁻¹ • ρE
  have hΔ_herm (s : S) (y : Y) : (Δ s y).IsHermitian :=
    (Matrix.posSemidef_sum _ fun x _ => hA_psd x).isHermitian.sub
      (hρE_psd.smul (inv_nonneg.mpr hY_pos.le)).isHermitian
  -- Express `2 * td` as the sum over `(s, y)` of `(seed s).toReal * ‖Δ s y‖₁`.
  have h2td : 2 * td = ∑ s : S, ∑ y : Y, (seed s).toReal * (Δ s y).traceNorm := by
    have htd_eq : td = ∑ s : S, ∑ y : Y, (seed s).toReal * ((Δ s y).traceNorm / 2) := by
      dsimp only [td]
      rw [hashedCQState, idealHashedCQState, traceDistance_blockDiagonal, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => ?_
      unfold traceDistance hashedBlock idealHashedBlock
      have hdiff : (seed s).toReal • B s y - ((seed s).toReal * (Fintype.card Y : ℝ)⁻¹) • ρE =
          ((seed s).toReal : ℂ) • Δ s y := by
        dsimp only [Δ]
        rw [mul_smul, ← smul_sub, Complex.coe_smul]
      change ((seed s).toReal • B s y -
          ((seed s).toReal * (Fintype.card Y : ℝ)⁻¹) • ρE).traceNorm / 2 = _
      rw [hdiff, Matrix.traceNorm_smul, Complex.norm_of_nonneg ENNReal.toReal_nonneg,
        mul_div_assoc]
    rw [htd_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  -- Cauchy–Schwarz over `(s, y) ∈ S × Y`.
  have h4td_sq : 4 * td ^ 2 ≤
      Fintype.card Y * ∑ s : S, (seed s).toReal * ∑ y : Y, (Δ s y).traceNorm ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (S × Y))
      (fun sy => Real.sqrt (seed sy.1).toReal)
      (fun sy => Real.sqrt (seed sy.1).toReal * (Δ sy.1 sy.2).traceNorm)
    have hlhs : (∑ sy : S × Y,
        Real.sqrt (seed sy.1).toReal * (Real.sqrt (seed sy.1).toReal * (Δ sy.1 sy.2).traceNorm)) =
        2 * td := by
      rw [h2td, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hrhs1 : (∑ sy : S × Y, Real.sqrt (seed sy.1).toReal ^ 2) = Fintype.card Y := by
      rw [Fintype.sum_prod_type]
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal seed, mul_one]
    have hrhs2 : (∑ sy : S × Y, (Real.sqrt (seed sy.1).toReal * (Δ sy.1 sy.2).traceNorm) ^ 2) =
        ∑ s : S, (seed s).toReal * ∑ y : Y, (Δ s y).traceNorm ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [hlhs, hrhs1, hrhs2] at hcs
    linarith
  -- Regularize `σ` with `δ ∈ (0, 1)` to obtain `4 * td^2 ≤ |Y| * (c / (1 - δ))`.
  have hreg : ∀ δ : ℝ, 0 < δ → δ < 1 → 4 * td ^ 2 ≤ Fintype.card Y * (c / (1 - δ)) := by
    intro δ hδ0 hδ1
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    let σδ : Matrix ι ι ℂ := (1 - δ) • σ + (δ / Fintype.card ι) • (1 : Matrix ι ι ℂ)
    have hσδ_pd : σδ.PosDef := by
      have h1 : ((1 - δ) • σ).PosSemidef := hσ.posSemidef.smul h1δ.le
      have h2 : ((δ / Fintype.card ι) • (1 : Matrix ι ι ℂ)).PosDef := by
        rw [← Complex.coe_smul]
        have hpos : (0 : ℂ) < ((δ / Fintype.card ι : ℝ) : ℂ) :=
          RCLike.ofReal_pos.mpr (div_pos hδ0 hι_pos)
        exact Matrix.PosDef.one.smul hpos
      simpa only [σδ, add_comm] using h2.add_posSemidef h1
    have hσδ_tr : σδ.trace.re = 1 := by
      have htr : σδ.trace = 1 := by
        simp only [σδ, Matrix.trace_add, Matrix.trace_smul, hσ.trace_eq_one, Matrix.trace_one,
          Complex.real_smul, mul_one]
        have hι_ne : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hι_pos.ne'
        push_cast
        field_simp [hι_ne]
        ring
      rw [htr, Complex.one_re]
    have hA_le_σδ (x : X) : A x ≤ (c / (1 - δ)) • σδ := by
      refine (hle x).trans ?_
      rw [Matrix.le_iff]
      have hsub : (c / (1 - δ)) • σδ - c • σ =
          (c / (1 - δ) * (δ / Fintype.card ι)) • (1 : Matrix ι ι ℂ) := by
        dsimp only [σδ]
        rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ c h1δ.ne', add_sub_cancel_left]
      rw [hsub]
      exact Matrix.PosSemidef.one.smul (mul_nonneg (div_nonneg hc.le h1δ.le)
        (div_nonneg hδ0.le hι_pos.le))
    let Rinv : Matrix ι ι ℂ := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) σδ
    let Qinv : Matrix ι ι ℂ := cfc (fun t : ℝ => (Real.sqrt (Real.sqrt t))⁻¹) σδ
    have hRinv_herm : Rinv.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ σδ)
    have hQinv_herm : Qinv.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ σδ)
    have hspec_pos : ∀ t ∈ spectrum ℝ σδ, 0 < t := fun t ht => by
      rw [hσδ_pd.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
      obtain ⟨i, rfl⟩ := ht
      exact hσδ_pd.eigenvalues_pos i
    have hQinv2 : Qinv * Qinv = Rinv := by
      dsimp only [Qinv, Rinv]
      rw [← cfc_mul _ _ σδ (continuousOn_spectrum σδ _) (continuousOn_spectrum σδ _)]
      exact cfc_congr fun t _ => by rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg t)]
    have hRinv_σδ_Rinv : Rinv * σδ * Rinv = 1 := by
      have h1 : Rinv * σδ = cfc (fun t : ℝ => (Real.sqrt t)⁻¹ * t) σδ := by
        dsimp only [Rinv]
        conv_lhs =>
          arg 2
          rw [← cfc_id' ℝ σδ (ha := hσδ_pd.isHermitian.isSelfAdjoint)]
        exact (cfc_mul _ _ σδ (continuousOn_spectrum σδ _) (continuousOn_spectrum σδ _)).symm
      rw [h1]
      dsimp only [Rinv]
      rw [← cfc_mul _ _ σδ (continuousOn_spectrum σδ _) (continuousOn_spectrum σδ _)]
      refine (cfc_congr fun t ht => ?_).trans
        (cfc_const_one ℝ σδ (ha := hσδ_pd.isHermitian.isSelfAdjoint))
      have ht_pos : 0 < t := hspec_pos t ht
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
      have hsne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      calc (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹
          = (Real.sqrt t)⁻¹ * (Real.sqrt t * Real.sqrt t) * (Real.sqrt t)⁻¹ := by rw [hsq]
        _ = 1 := by field_simp [hsne]
    -- Bilinear form `b M N = Re Tr(Rinv * M * Rinv * N)`.
    let b (M N : Matrix ι ι ℂ) : ℝ := (Rinv * M * Rinv * N).trace.re
    have hb_symm (M N : Matrix ι ι ℂ) : b M N = b N M := by
      dsimp only [b]
      congr 1
      calc (Rinv * M * Rinv * N).trace
          = ((Rinv * M) * (Rinv * N)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Rinv * N) * (Rinv * M)).trace := Matrix.trace_mul_comm _ _
        _ = (Rinv * N * Rinv * M).trace := by simp only [Matrix.mul_assoc]
    have hb_nonneg (x₁ x₂ : X) : 0 ≤ b (A x₁) (A x₂) := by
      dsimp only [b]
      have hrew : (Rinv * A x₁ * Rinv * A x₂).trace =
          ((Qinv * A x₁ * Qinv) * (Qinv * A x₂ * Qinv)).trace := by
        calc (Rinv * A x₁ * Rinv * A x₂).trace
            = (Qinv * (Qinv * A x₁ * (Qinv * Qinv) * A x₂)).trace := by
              rw [← hQinv2]
              simp only [Matrix.mul_assoc]
          _ = ((Qinv * A x₁ * Qinv) * (Qinv * A x₂ * Qinv)).trace := by
              rw [Matrix.trace_mul_comm Qinv]
              simp only [Matrix.mul_assoc]
      rw [hrew]
      have h1 : (Qinv * A x₁ * Qinv).PosSemidef := by
        simpa only [hQinv_herm.eq] using (hA_psd x₁).mul_mul_conjTranspose_same Qinv
      have h2 : (Qinv * A x₂ * Qinv).PosSemidef := by
        simpa only [hQinv_herm.eq] using (hA_psd x₂).mul_mul_conjTranspose_same Qinv
      simpa only [RCLike.re_to_complex] using h1.re_trace_mul_nonneg h2
    have hb_sub (M N : Matrix ι ι ℂ) : b (M - N) (M - N) = b M M - 2 * b M N + b N N := by
      have h1 : b (M - N) (M - N) = b M M - b M N - b N M + b N N := by
        dsimp only [b]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
        ring
      rw [h1, hb_symm N M]
      ring
    have hb_smul_right (r : ℝ) (M N : Matrix ι ι ℂ) : b M (r • N) = r * b M N := by
      dsimp only [b]
      simp only [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    have hb_smul_left (r : ℝ) (M N : Matrix ι ι ℂ) : b (r • M) N = r * b M N := by
      rw [hb_symm, hb_smul_right, hb_symm]
    have hb_sum_left_Y (u : Finset Y) (f : Y → Matrix ι ι ℂ) (N : Matrix ι ι ℂ) :
        b (∑ a ∈ u, f a) N = ∑ a ∈ u, b (f a) N := by
      dsimp only [b]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    have hb_sum_left_X (u : Finset X) (f : X → Matrix ι ι ℂ) (N : Matrix ι ι ℂ) :
        b (∑ a ∈ u, f a) N = ∑ a ∈ u, b (f a) N := by
      dsimp only [b]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    have hb_sum_right_X (u : Finset X) (M : Matrix ι ι ℂ) (f : X → Matrix ι ι ℂ) :
        b M (∑ a ∈ u, f a) = ∑ a ∈ u, b M (f a) := by
      rw [hb_symm, hb_sum_left_X]
      exact Finset.sum_congr rfl fun a _ => hb_symm (f a) M
    -- Step 1: Apply weighted Cauchy–Schwarz to every `Δ s y`.
    have hstep1 : ∑ s : S, (seed s).toReal * ∑ y : Y, (Δ s y).traceNorm ^ 2 ≤
        ∑ s : S, (seed s).toReal * ∑ y : Y, b (Δ s y) (Δ s y) := by
      refine Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) ENNReal.toReal_nonneg
      have hcs := traceNorm_sq_le_re_trace_mul_inv_sqrt hσδ_pd (hΔ_herm s y)
      rw [hσδ_tr, one_mul] at hcs
      exact hcs
    -- Step 2: Expand `∑ y, b (Δ s y) (Δ s y) = (∑ y, b (B s y) (B s y)) - |Y|⁻¹ * b ρE ρE`.
    have hsum_B (s : S) : ∑ y : Y, B s y = ρE := by
      rw [hρE_eq]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hstep2 (s : S) : ∑ y : Y, b (Δ s y) (Δ s y) =
        (∑ y : Y, b (B s y) (B s y)) - (Fintype.card Y : ℝ)⁻¹ * b ρE ρE := by
      have hexp (y : Y) : b (Δ s y) (Δ s y) =
          b (B s y) (B s y) - 2 * (Fintype.card Y : ℝ)⁻¹ * b (B s y) ρE +
            ((Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹) * b ρE ρE := by
        dsimp only [Δ]
        rw [hb_sub, hb_smul_right, hb_smul_left, hb_smul_right]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← hb_sum_left_Y, hsum_B s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hY_pos.ne']
      ring
    -- Step 3: Expand `∑ y, b (B s y) (B s y)` into pairs `(x₁, x₂)` and average over `s`.
    have hstep3 (s : S) : ∑ y : Y, b (B s y) (B s y) =
        ∑ x₁ : X, ∑ x₂ : X, if H s x₁ = H s x₂ then b (A x₁) (A x₂) else 0 := by
      have h1 : ∑ y : Y, b (B s y) (B s y) =
          ∑ y : Y, ∑ x₁ ∈ Finset.univ.filter (fun x => H s x = y),
            ∑ x₂ ∈ Finset.univ.filter (fun x => H s x = y), b (A x₁) (A x₂) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [B]
        rw [hb_sum_left_X]
        exact Finset.sum_congr rfl fun x₁ _ => hb_sum_right_X _ _ _
      rw [h1]
      have h2 (y : Y) :
          (∑ x₁ ∈ Finset.univ.filter (fun x => H s x = y),
            ∑ x₂ ∈ Finset.univ.filter (fun x => H s x = y), b (A x₁) (A x₂)) =
          ∑ x₁ ∈ Finset.univ.filter (fun x => H s x = y),
            ∑ x₂ : X, if H s x₁ = H s x₂ then b (A x₁) (A x₂) else 0 := by
        refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
        have hy : H s x₁ = y := (Finset.mem_filter.mp hx₁).2
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [hy]
        simp only [eq_comm]
      rw [Finset.sum_congr rfl fun y _ => h2 y]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hstep4 :
        (∑ s : S, (seed s).toReal * ∑ y : Y, b (Δ s y) (Δ s y)) =
          (∑ x₁ : X, ∑ x₂ : X,
            (∑ s : S, if H s x₁ = H s x₂ then (seed s).toReal else 0) * b (A x₁) (A x₂)) -
            (Fintype.card Y : ℝ)⁻¹ * b ρE ρE := by
      simp_rw [hstep2, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Cslib.Probability.PMF.sum_toReal seed, one_mul, hstep3, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    -- Step 4: Use 2-universality to cancel the `|Y|⁻¹ * b ρE ρE` term and retain the diagonal.
    have hstep5 :
        (∑ x₁ : X, ∑ x₂ : X,
          (∑ s : S, if H s x₁ = H s x₂ then (seed s).toReal else 0) * b (A x₁) (A x₂)) -
          (Fintype.card Y : ℝ)⁻¹ * b ρE ρE ≤ ∑ x : X, b (A x) (A x) := by
      have hpair (x₁ x₂ : X) :
          (∑ s : S, if H s x₁ = H s x₂ then (seed s).toReal else 0) * b (A x₁) (A x₂) ≤
            ((if x₁ = x₂ then (1 : ℝ) else 0) + (Fintype.card Y : ℝ)⁻¹) * b (A x₁) (A x₂) := by
        refine mul_le_mul_of_nonneg_right ?_ (hb_nonneg x₁ x₂)
        by_cases h12 : x₁ = x₂
        · subst h12
          simp only [ite_true, Cslib.Probability.PMF.sum_toReal seed, le_add_iff_nonneg_right]
          exact inv_nonneg.mpr hY_pos.le
        · simp only [h12, ite_false, zero_add]
          convert hH.sum_ite_le h12
      have hsum_le := Finset.sum_le_sum fun x₁ (_ : x₁ ∈ Finset.univ) =>
        Finset.sum_le_sum fun x₂ (_ : x₂ ∈ Finset.univ) => hpair x₁ x₂
      have hsplit : (∑ x₁ : X, ∑ x₂ : X,
          ((if x₁ = x₂ then (1 : ℝ) else 0) + (Fintype.card Y : ℝ)⁻¹) * b (A x₁) (A x₂)) =
          (∑ x : X, b (A x) (A x)) + (Fintype.card Y : ℝ)⁻¹ * b ρE ρE := by
        have hterm (x₁ x₂ : X) :
            ((if x₁ = x₂ then (1 : ℝ) else 0) + (Fintype.card Y : ℝ)⁻¹) * b (A x₁) (A x₂) =
            (if x₁ = x₂ then b (A x₁) (A x₂) else 0) +
              (Fintype.card Y : ℝ)⁻¹ * b (A x₁) (A x₂) := by
          split_ifs <;> ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          ← Finset.mul_sum]
        congr 2
        rw [hρE_eq, hb_sum_left_X]
        exact Finset.sum_congr rfl fun x₁ _ => (hb_sum_right_X _ _ _).symm
      linarith
    -- Step 5: Bound each diagonal term `b (A x) (A x) ≤ (c / (1 - δ)) * Re Tr(A x)`.
    have hstep6 : ∑ x : X, b (A x) (A x) ≤ c / (1 - δ) := by
      have hdiag (x : X) : b (A x) (A x) ≤ (c / (1 - δ)) * (A x).trace.re := by
        have hpsd1 : ((c / (1 - δ)) • (1 : Matrix ι ι ℂ) - Rinv * A x * Rinv).PosSemidef := by
          have hrew : (c / (1 - δ)) • (1 : Matrix ι ι ℂ) - Rinv * A x * Rinv =
              Rinv * ((c / (1 - δ)) • σδ - A x) * Rinvᴴ := by
            rw [hRinv_herm.eq]
            simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
              hRinv_σδ_Rinv]
          rw [hrew]
          exact (Matrix.le_iff.mp (hA_le_σδ x)).mul_mul_conjTranspose_same Rinv
        have hnn := hpsd1.re_trace_mul_nonneg (hA_psd x)
        rw [RCLike.re_to_complex, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
          Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re,
          smul_eq_mul] at hnn
        dsimp only [b]
        linarith
      calc ∑ x : X, b (A x) (A x)
          ≤ ∑ x : X, (c / (1 - δ)) * (A x).trace.re := Finset.sum_le_sum fun x _ => hdiag x
        _ = (c / (1 - δ)) * ∑ x : X, (p x).toReal := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [A, Matrix.trace_smul, (hρ x).trace_eq_one, Complex.real_smul, mul_one,
              Complex.ofReal_re]
        _ = c / (1 - δ) := by rw [Cslib.Probability.PMF.sum_toReal p, mul_one]
    have hall : ∑ s : S, (seed s).toReal * ∑ y : Y, (Δ s y).traceNorm ^ 2 ≤ c / (1 - δ) := by
      calc ∑ s : S, (seed s).toReal * ∑ y : Y, (Δ s y).traceNorm ^ 2
          ≤ ∑ s : S, (seed s).toReal * ∑ y : Y, b (Δ s y) (Δ s y) := hstep1
        _ = (∑ x₁ : X, ∑ x₂ : X,
              (∑ s : S, if H s x₁ = H s x₂ then (seed s).toReal else 0) * b (A x₁) (A x₂)) -
              (Fintype.card Y : ℝ)⁻¹ * b ρE ρE := hstep4
        _ ≤ ∑ x : X, b (A x) (A x) := hstep5
        _ ≤ c / (1 - δ) := hstep6
    exact h4td_sq.trans (mul_le_mul_of_nonneg_left hall hY_pos.le)
  -- Eliminate `δ ∈ (0, 1)` without taking limits.
  by_contra hlt
  push Not at hlt
  have h4pos : 0 < 4 * td ^ 2 := lt_of_le_of_lt (mul_nonneg hY_pos.le hc.le) hlt
  let δ : ℝ := min (1 / 2) ((4 * td ^ 2 - Fintype.card Y * c) / (8 * td ^ 2))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hbound := hreg δ hδ0 hδ1
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hmul : (1 - δ) * (4 * td ^ 2) ≤ Fintype.card Y * c := by
    have h := mul_le_mul_of_nonneg_left hbound h1δ.le
    have hrhs : (1 - δ) * (Fintype.card Y * (c / (1 - δ))) = Fintype.card Y * c := by
      field_simp [h1δ.ne']
    linarith
  have hδ_le : δ ≤ (4 * td ^ 2 - Fintype.card Y * c) / (8 * td ^ 2) := min_le_right _ _
  have hδ_mul : δ * (8 * td ^ 2) ≤ 4 * td ^ 2 - Fintype.card Y * c :=
    (le_div_iff₀ (by linarith)).mp hδ_le
  nlinarith

/-- **Leftover Hash Lemma with Quantum Side Information** (Renner 2005; Tomamichel, Schaffner,
Smith, and Renner 2011; locators not verified): hashing a classical–quantum state `ρ_{XE}` with
an independent two-universal hash family `H : S → X → Y` produces a key within trace distance
`(1 / 2) * √(|Y| * 2^{-H_min(X | E)_ρ})` of uniform independent of `(S, E)`. -/
theorem quantumLeftoverHashLemma [Nonempty Y] {seed : PMF S} {H : S → X → Y}
    (hH : IsTwoUniversal seed H) (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ) ≤
      (1 / 2 : ℝ) * Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-condMinEntropy p ρ)) := by
  obtain ⟨σ, hσ, hle⟩ := exists_witness_condMinEntropy p hρ
  have hsq := quantumLeftoverHashLemma_of_witness hH p hρ
    (Real.rpow_pos_of_pos two_pos _) hσ hle
  have hnn : 0 ≤ traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ) :=
    traceDistance_nonneg _ _
  have hle_sqrt :
      2 * traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ) ≤
        Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-condMinEntropy p ρ)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  linarith

/-- Bit-length specialization of the Quantum Leftover Hash Lemma for any output type `Y` of
cardinality `2 ^ m`. -/
theorem quantumLeftoverHashLemma_of_card_eq_two_pow {m : ℕ} (hY : Fintype.card Y = 2 ^ m)
    {seed : PMF S} {H : S → X → Y} (hH : IsTwoUniversal seed H) (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ) ≤
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((m : ℝ) - condMinEntropy p ρ)) := by
  have hY_pos : 0 < Fintype.card Y := by
    rw [hY]
    positivity
  have hne : Nonempty Y := Fintype.card_pos_iff.mp hY_pos
  have h := quantumLeftoverHashLemma hH p hρ
  have hcard : (Fintype.card Y : ℝ) * (2 : ℝ) ^ (-condMinEntropy p ρ) =
      (2 : ℝ) ^ ((m : ℝ) - condMinEntropy p ρ) := by
    rw [hY, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_add two_pos,
      sub_eq_add_neg]
  rwa [hcard] at h

/-- **Smooth Leftover Hash Lemma with Quantum Side Information** (Renner 2005; Tomamichel,
Schaffner, Smith, and Renner 2011; locators not verified): for any `0 ≤ ε`, the trace distance
between `hashedCQState seed H p ρ` and `idealHashedCQState seed p ρ` is at most
`(1 / 2) * √(|Y| * 2^{-H_min^ε}) + 2 * ε`. -/
theorem quantumLeftoverHashLemma_smooth [Nonempty Y] {ε : ℝ} (hε : 0 ≤ ε)
    {seed : PMF S} {H : S → X → Y} (hH : IsTwoUniversal seed H) (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ) ≤
      (1 / 2 : ℝ) * Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-smoothMinEntropy ε p ρ)) + 2 * ε := by
  set td := traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ)
  have hY_nn : (0 : ℝ) ≤ Fintype.card Y := Nat.cast_nonneg _
  -- For any `h' < smoothMinEntropy ε p ρ`, we get the bound with `h'`.
  have happrox : ∀ h' : ℝ, h' < smoothMinEntropy ε p ρ →
      td ≤ (1 / 2 : ℝ) * Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-h')) + 2 * ε := by
    intro h' hh'
    obtain ⟨p', ρ', hρ', hd, hh_gt⟩ := exists_lt_smoothMinEntropy hε p hρ hh'
    have htri1 := traceDistance_triangle
      (hashedCQState seed H p ρ) (hashedCQState seed H p' ρ') (idealHashedCQState seed p ρ)
    have htri2 := traceDistance_triangle
      (hashedCQState seed H p' ρ') (idealHashedCQState seed p' ρ') (idealHashedCQState seed p ρ)
    have hd1 : traceDistance (hashedCQState seed H p ρ) (hashedCQState seed H p' ρ') ≤ ε :=
      (traceDistance_hashedCQState_le seed H p p' ρ ρ').trans hd
    have hd2 : traceDistance (hashedCQState seed H p' ρ') (idealHashedCQState seed p' ρ') ≤
        (1 / 2 : ℝ) * Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-condMinEntropy p' ρ')) :=
      quantumLeftoverHashLemma hH p' hρ'
    have hd3 : traceDistance (idealHashedCQState (Y := Y) seed p' ρ')
        (idealHashedCQState (Y := Y) seed p ρ) ≤ ε := by
      rw [traceDistance_comm]
      exact (traceDistance_idealHashedCQState_le (Y := Y) seed p p' ρ ρ').trans hd
    have hmono : Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-condMinEntropy p' ρ')) ≤
        Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-h')) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hh_gt.le)) hY_nn)
    linarith
  -- Pass to the limit `h' ↑ smoothMinEntropy ε p ρ` by continuity.
  let g : ℝ → ℝ := fun x => (1 / 2 : ℝ) * Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-x)) + 2 * ε
  have hg_cont : Continuous g := by
    dsimp only [g]
    refine Continuous.add (continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.mul (Continuous.rpow continuous_const continuous_neg
        (fun _ => Or.inl (by norm_num)))))) continuous_const
  have hseq : Filter.Tendsto (fun n : ℕ => smoothMinEntropy ε p ρ - (1 : ℝ) / ((n : ℝ) + 1))
      Filter.atTop (nhds (smoothMinEntropy ε p ρ)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  exact ge_of_tendsto (hg_cont.continuousAt.tendsto.comp hseq)
    (Filter.Eventually.of_forall fun n => happrox _ (by
      have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith))

/-- Bit-length specialization of the smooth Quantum Leftover Hash Lemma for any output type `Y`
of cardinality `2 ^ m`. -/
theorem quantumLeftoverHashLemma_smooth_of_card_eq_two_pow {m : ℕ} (hY : Fintype.card Y = 2 ^ m)
    {ε : ℝ} (hε : 0 ≤ ε) {seed : PMF S} {H : S → X → Y} (hH : IsTwoUniversal seed H)
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ) ≤
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((m : ℝ) - smoothMinEntropy ε p ρ)) + 2 * ε := by
  have hY_pos : 0 < Fintype.card Y := by
    rw [hY]
    positivity
  have hne : Nonempty Y := Fintype.card_pos_iff.mp hY_pos
  have h := quantumLeftoverHashLemma_smooth hε hH p hρ
  have hcard : (Fintype.card Y : ℝ) * (2 : ℝ) ^ (-smoothMinEntropy ε p ρ) =
      (2 : ℝ) ^ ((m : ℝ) - smoothMinEntropy ε p ρ) := by
    rw [hY, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_add two_pos,
      sub_eq_add_neg]
  rwa [hcard] at h

end QuantumLHL

/-! ### Inline concrete non-vacuity witness -/

/-- Witness: applying the concrete two-universal affine hash family `affineHash` over `ZMod 2`
from `8` bits to `2` bits on a uniform independent classical–quantum state yields an explicit
trace-distance bound `≤ 1 / 16 < 1`. -/
private example :
    let seed := PMF.uniformOfFintype (Matrix (Fin 2) (Fin 8) (ZMod 2) × (Fin 2 → ZMod 2))
    let p := PMF.uniformOfFintype (Fin 8 → ZMod 2)
    let ρ : (Fin 8 → ZMod 2) → Matrix (Fin 2) (Fin 2) ℂ := fun _ => pureState (ket (0 : Fin 2))
    traceDistance (hashedCQState seed affineHash p ρ)
      (idealHashedCQState (Y := Fin 2 → ZMod 2) seed p ρ) ≤ 1 / 16 := by
  intro seed p ρ
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hH : IsTwoUniversal seed
      (affineHash : Matrix (Fin 2) (Fin 8) (ZMod 2) × (Fin 2 → ZMod 2) →
        (Fin 8 → ZMod 2) → Fin 2 → ZMod 2) :=
    (isPairwiseIndependentHash_affineHash (F := ZMod 2) (m := Fin 2) (n := Fin 8)).isTwoUniversal
  have hcardY : Fintype.card (Fin 2 → ZMod 2) = 2 ^ 2 := by
    simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcardX : Fintype.card (Fin 8 → ZMod 2) = 2 ^ 8 := by
    simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hρ : ∀ x, IsDensityMatrix (ρ x) := fun _ => isDensityMatrix_pureState (norm_ket (0 : Fin 2))
  have hlhl := quantumLeftoverHashLemma_of_card_eq_two_pow hcardY hH p hρ
  have hent : condMinEntropy p ρ = 8 := by
    rw [condMinEntropy_const p (isDensityMatrix_pureState (norm_ket (0 : Fin 2))),
      Cslib.Probability.PMF.minEntropy_uniformOfFintype, hcardX, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num
  rw [hent] at hlhl
  have heval : (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((2 : ℝ) - 8)) = 1 / 16 := by
    have hpow : (2 : ℝ) ^ ((2 : ℝ) - 8) = (1 / 8 : ℝ) ^ 2 := by
      have : (2 : ℝ) - 8 = ((-6 : ℤ) : ℝ) := by norm_num
      rw [this, Real.rpow_intCast]
      norm_num
    rw [hpow, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    norm_num
  linarith

end Cslib.Crypto.Quantum.Information
