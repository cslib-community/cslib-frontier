/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
public import CslibFrontier.Computability.Complexity.Classes.QIP.Amplification.PrimalChannels
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Tactic.SumRing

/-!
# Hahn–Banach SDP Strong Duality and Dual Certificates for 3-Message QIP

This module establishes the single-copy semidefinite-programming dual certificate
`Cslib.Quantum.QIP3DualCertificate` for a fixed finite-dimensional 3-message verifier `V`
([KitaevWatrous2000], [Watrous2008]).

Building on the primal feasibility bound `re_trace_le_sqrt_of_block_posSemidef` in
`CslibFrontier/Computability/Complexity/Classes/QIP/Amplification/PrimalChannels.lean`, we prove
that the block-SDP cone `qip3BlockCone` is closed and convex while `K₁ × K₂ × {λ}` is compact and
convex. For every `λ > √s`, geometric Hahn–Banach separation produces a separating real linear
functional; Riesz representation on Hermitian matrices and a Schur-complement shift upgrade it to
strictly positive definite matrices `(Z₁, Z₂)` with `Z₂⁻¹ ≼ Z₁` and `μ₁ * μ₂ ≤ λ ^ 2`.

## Main definitions

* `Cslib.Quantum.QIP3DualCertificate`: strictly positive definite SDP dual certificate
  `(Z₁, Z₂, μ₁, μ₂)` with `Z₂⁻¹ ≼ Z₁`.

## Main results

* `Cslib.Quantum.exists_dual_witness`: whenever `qipUnitaryValue V ≤ s` and `√s < λ`, there
  exists `w : QIP3DualCertificate V` with `w.μ₁ * w.μ₂ ≤ λ ^ 2`.

## Implementation notes

The separating functional on `(VReg → VReg → ℂ) × (VReg → VReg → ℂ) × ℝ` is decomposed via
`LinearMap.inl` and `LinearMap.inr` rather than ad-hoc linear-map constructors, and its
Hermitian Riesz weights are bundled into `BlockConeRieszWeights` to avoid deeply nested
existential tuples. Matrix inverses and positive-definite perturbation lemmas reuse Mathlib's
`Matrix.PosDef.inv`, `Matrix.PosDef.isUnit`, and `Matrix.PosDef.posSemidef_add` directly.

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

section HahnBanachDual

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- Compactness of the set of density matrices in `ι → ι → ℂ`. -/
private theorem isCompact_densityMatrices {ι : Type*} [Fintype ι] :
    IsCompact {ρ : ι → ι → ℂ | IsDensityMatrix (Matrix.of ρ)} := by
  have htr : IsClosed {ρ : ι → ι → ℂ | (Matrix.of ρ).trace = 1} := by
    have hcont : Continuous (fun ρ : ι → ι → ℂ => (Matrix.of ρ).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact isClosed_eq hcont continuous_const
  have hclosed : IsClosed {ρ : ι → ι → ℂ | IsDensityMatrix (Matrix.of ρ)} := by
    have heq : {ρ : ι → ι → ℂ | IsDensityMatrix (Matrix.of ρ)} =
        {ρ : ι → ι → ℂ | (Matrix.of ρ).PosSemidef} ∩
        {ρ : ι → ι → ℂ | (Matrix.of ρ).trace = 1} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h => ⟨h.posSemidef, h.trace_eq_one⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    rw [heq]
    exact isClosed_setOfPred_posSemidef.inter htr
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
          hρ.posSemidef.norm_apply_le_sqrt_mul_sqrt i j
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
  -- Expand `A` in the real basis `{E_{ij}, i E_{ij}}`.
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
      · intro h
        exact absurd (mem_univ j) h
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun j' _ => by
        simp [Matrix.single, hi']
    · intro h
      exact absurd (mem_univ i) h
  have hgA : g (fun i j => A i j) =
      ∑ i : ι, ∑ j : ι,
        ((A i j).re * g (fun a b => Matrix.single i j (1 : ℂ) a b) +
         (A i j).im * g (fun a b => Matrix.single i j Complex.I a b)) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
  -- Exploit Hermitian symmetry of `A` to combine the symmetrized basis terms.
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
    rw [Finset.sum_comm]
    refine (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [(hsym i j).2]).trans ?_
    sum_ring
  have hsplit :
      (∑ i : ι, ∑ j : ι,
        ((g (Matrix.single j i 1) + g (Matrix.single i j 1)) / 2 * (A i j).re +
         (g (Matrix.single i j Complex.I) - g (Matrix.single j i Complex.I)) / 2 * (A i j).im)) =
      (∑ i : ι, ∑ j : ι, g (Matrix.single j i 1) * (A i j).re +
       ∑ i : ι, ∑ j : ι, g (Matrix.single i j 1) * (A i j).re) / 2 +
      (∑ i : ι, ∑ j : ι, g (Matrix.single i j Complex.I) * (A i j).im -
       ∑ i : ι, ∑ j : ι, g (Matrix.single j i Complex.I) * (A i j).im) / 2 := by
    sum_ring
  rw [hsplit, hswap1, hswap2]
  sum_ring

/-- Cone of triples `(A₁, A₂, t)` admitting an off-diagonal block `X` with `[[A₁, X], [Xᴴ, A₂]] ≥ 0`
and `t ≤ Re Tr(X)`. -/
private def qip3BlockCone (VReg : Type*) [Fintype VReg] :
    Set ((VReg → VReg → ℂ) × (VReg → VReg → ℂ) × ℝ) :=
  {p | match p with
    | (A₁, A₂, t) =>
      ∃ X : Matrix VReg VReg ℂ,
        (block2x2 (Matrix.of A₁) (Matrix.of A₂) X).PosSemidef ∧ t ≤ X.trace.re}

omit [Fintype VReg] [DecidableEq VReg] in
private theorem zero_block2x2_posSemidef :
    (block2x2 (Matrix.of (0 : VReg → VReg → ℂ))
      (Matrix.of (0 : VReg → VReg → ℂ)) 0).PosSemidef := by
  change (block2x2 (0 : Matrix VReg VReg ℂ) 0 0).PosSemidef
  rw [block2x2_zero]
  exact PosSemidef.zero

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
      Complex.re_ofReal_mul]
    nlinarith

omit [DecidableEq VReg] in
private theorem isClosed_qip3BlockCone : IsClosed (qip3BlockCone VReg) := by
  rw [← isSeqClosed_iff_isClosed]
  rintro seq ⟨A₁, A₂, t⟩ hseq htend
  let seqA₁ : ℕ → VReg → VReg → ℂ := fun n => match seq n with | (a₁, _, _) => a₁
  let seqA₂ : ℕ → VReg → VReg → ℂ := fun n => match seq n with | (_, a₂, _) => a₂
  let seqt : ℕ → ℝ := fun n => match seq n with | (_, _, tn) => tn
  have hseq' : ∀ n, ∃ X : Matrix VReg VReg ℂ,
      (block2x2 (Matrix.of (seqA₁ n)) (Matrix.of (seqA₂ n)) X).PosSemidef ∧
        seqt n ≤ X.trace.re := fun n => by
    rcases h : seq n with ⟨a₁, a₂, tn⟩
    simpa only [seqA₁, seqA₂, seqt, h, qip3BlockCone, Set.mem_ofPred_eq] using hseq n
  choose Xseq hXpsd hXt using hseq'
  have hA1_tend : Filter.Tendsto seqA₁ Filter.atTop (nhds A₁) :=
    continuous_fst.continuousAt.tendsto.comp htend
  have hA2_tend : Filter.Tendsto seqA₂ Filter.atTop (nhds A₂) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp htend
  have ht_tend : Filter.Tendsto seqt Filter.atTop (nhds t) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp htend
  -- Bound the off-diagonal blocks `Xseq n` via entrywise Cauchy–Schwarz and extract a limit.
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
    have hle := (hXpsd n).norm_apply_le_sqrt_mul_sqrt (false, i) (true, j)
    simp only [block2x2, Matrix.of_apply, RCLike.re_to_complex] at hle
    have hi1 : (seqA₁ n i i).re ≤ M₁ :=
      (Complex.re_le_norm _).trans ((norm_le_pi_norm _ i).trans
        ((norm_le_pi_norm _ i).trans (hM₁ n)))
    have hj2 : (seqA₂ n j j).re ≤ M₂ :=
      (Complex.re_le_norm _).trans ((norm_le_pi_norm _ j).trans
        ((norm_le_pi_norm _ j).trans (hM₂ n)))
    exact hle.trans (mul_le_mul (Real.sqrt_le_sqrt hi1) (Real.sqrt_le_sqrt hj2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  obtain ⟨Xlim, -, φ, hφ_mono, hX_tend⟩ :=
    (isCompact_closedBall (0 : VReg → VReg → ℂ) M).tendsto_subseq hX_mem
  -- Pass PSD and trace inequalities to the subsequence limit.
  refine ⟨Matrix.of Xlim, ?_, ?_⟩
  · have hblk_cont :
        Continuous (fun q : (VReg → VReg → ℂ) × (VReg → VReg → ℂ) × (VReg → VReg → ℂ) =>
          (match q with
            | (B₁, B₂, X) =>
              (block2x2 (Matrix.of B₁) (Matrix.of B₂) (Matrix.of X) :
                (Bool × VReg) → (Bool × VReg) → ℂ))) := by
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
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto
      (hblk_cont.continuousAt.tendsto.comp hsub_tend)
      (Filter.Eventually.of_forall fun n => hXpsd (φ n))
  · have htr_cont : Continuous (fun X : VReg → VReg → ℂ => (Matrix.of X).trace.re) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.re_sum]
      exact continuous_finsetSum _ fun i _ =>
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
  refine continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun x₂ _ => ?_
  exact Continuous.mul (continuous_finsetSum _ fun (x₁ : VReg × MReg) _ =>
    continuous_const.mul (continuous_const.mul
      ((continuous_apply x₂.snd).comp (continuous_apply x₁.snd)))) continuous_const

private theorem isCompact_qip3StateSet2 (V : QIPVerifier 3 VReg MReg) :
    IsCompact {ρ : VReg → VReg → ℂ | Matrix.of ρ ∈ qip3StateSet2 V} := by
  have hacc_closed :
      IsClosed {τ : (VReg × MReg) → (VReg × MReg) → ℂ |
        qip3AccProj V * Matrix.of τ * qip3AccProj V = Matrix.of τ} := by
    have hcont : Continuous (fun τ : (VReg × MReg) → (VReg × MReg) → ℂ =>
        ((qip3AccProj V * Matrix.of τ * qip3AccProj V) :
          (VReg × MReg) → (VReg × MReg) → ℂ)) := by
      refine continuous_pi fun x₁ => continuous_pi fun x₂ => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply]
      refine continuous_finsetSum _ fun y₂ _ => ?_
      exact Continuous.mul (continuous_finsetSum _ fun y₁ _ =>
        continuous_const.mul ((continuous_apply y₂).comp (continuous_apply y₁))) continuous_const
    exact isClosed_eq hcont continuous_id
  have hdom_comp : IsCompact {τ : (VReg × MReg) → (VReg × MReg) → ℂ |
      IsAcceptingDensity V (Matrix.of τ)} := by
    have heq : {τ : (VReg × MReg) → (VReg × MReg) → ℂ | IsAcceptingDensity V (Matrix.of τ)} =
        {τ : (VReg × MReg) → (VReg × MReg) → ℂ | IsDensityMatrix (Matrix.of τ)} ∩
        {τ : (VReg × MReg) → (VReg × MReg) → ℂ |
          qip3AccProj V * Matrix.of τ * qip3AccProj V = Matrix.of τ} := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h => ⟨h.isDensityMatrix, h.fixed_by_acc⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    rw [heq]
    exact isCompact_densityMatrices.inter_right hacc_closed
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
  refine continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun x₂ _ => ?_
  exact Continuous.mul (continuous_finsetSum _ fun x₁ _ =>
    continuous_const.mul ((continuous_apply x₂).comp (continuous_apply x₁))) continuous_const

/-- Positive semidefinite Riesz weights `(W₁, W₂, α)` representing a linear functional
nonpositive on `qip3BlockCone VReg`. -/
private structure BlockConeRieszWeights (VReg : Type*) [Fintype VReg]
    (f : ((VReg → VReg → ℂ) × (VReg → VReg → ℂ) × ℝ) →ₗ[ℝ] ℝ) where
  W₁ : Matrix VReg VReg ℂ
  W₂ : Matrix VReg VReg ℂ
  α : ℝ
  posSemidef₁ : W₁.PosSemidef
  posSemidef₂ : W₂.PosSemidef
  alpha_nonneg : 0 ≤ α
  eval_hermitian :
    ∀ {A₁ A₂ : VReg → VReg → ℂ},
      (Matrix.of A₁).IsHermitian → (Matrix.of A₂).IsHermitian → ∀ t : ℝ,
      f (A₁, A₂, t) = α * t - (W₁ * Matrix.of A₁).trace.re - (W₂ * Matrix.of A₂).trace.re
  quad_bound :
    ∀ x y : VReg → ℂ,
      α * (star y ⬝ᵥ x).re ≤ (star x ⬝ᵥ (W₁ *ᵥ x)).re + (star y ⬝ᵥ (W₂ *ᵥ y)).re

omit [DecidableEq VReg] in
/-- Extract positive semidefinite Riesz weights `(W₁, W₂, α)` representing a real linear functional
that is nonpositive on `qip3BlockCone VReg`. -/
private theorem riesz_of_blockCone_functional
    (f : ((VReg → VReg → ℂ) × (VReg → VReg → ℂ) × ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ a ∈ qip3BlockCone VReg, f a ≤ 0) :
    Nonempty (BlockConeRieszWeights VReg f) := by
  classical
  let E₁ := VReg → VReg → ℂ
  let g₁ : E₁ →ₗ[ℝ] ℝ := -f.comp (LinearMap.inl ℝ E₁ (E₁ × ℝ))
  let g₂ : E₁ →ₗ[ℝ] ℝ := -f.comp ((LinearMap.inr ℝ E₁ (E₁ × ℝ)).comp (LinearMap.inl ℝ E₁ ℝ))
  let α : ℝ := f (0, 0, 1)
  let W₁ : Matrix VReg VReg ℂ := rieszHermitian g₁
  let W₂ : Matrix VReg VReg ℂ := rieszHermitian g₂
  -- Represent `f` on pairs of Hermitian matrices via `W₁`, `W₂`, and `α`.
  have hf_eval {A₁ A₂ : E₁} (hA₁ : (Matrix.of A₁).IsHermitian)
      (hA₂ : (Matrix.of A₂).IsHermitian) (t : ℝ) :
      f (A₁, A₂, t) = α * t - (W₁ * Matrix.of A₁).trace.re - (W₂ * Matrix.of A₂).trace.re := by
    have hsplit : (A₁, A₂, t) =
        (A₁, (0 : E₁), (0 : ℝ)) + ((0 : E₁), A₂, (0 : ℝ)) +
        t • ((0 : E₁), (0 : E₁), (1 : ℝ)) :=
      Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    rw [hsplit, map_add, map_add, map_smul, smul_eq_mul]
    have h1 : (W₁ * Matrix.of A₁).trace.re = -f (A₁, 0, 0) :=
      re_trace_rieszHermitian_mul g₁ hA₁
    have h2 : (W₂ * Matrix.of A₂).trace.re = -f (0, A₂, 0) :=
      re_trace_rieszHermitian_mul g₂ hA₂
    dsimp only [α]
    linarith [mul_comm t (f (0, 0, 1))]
  -- Evaluate `f` on rank-1 PSD blocks `(x xᴴ, y yᴴ, Re⟨y, x⟩)` to obtain the quadratic inequality.
  have htr_outer (W : Matrix VReg VReg ℂ) (x : VReg → ℂ) :
      (W * vecMulVec x (star x)).trace = star x ⬝ᵥ (W *ᵥ x) := by
    sum_ring [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply]
  have hquad (x y : VReg → ℂ) :
      α * (star y ⬝ᵥ x).re ≤ (star x ⬝ᵥ (W₁ *ᵥ x)).re + (star y ⬝ᵥ (W₂ *ᵥ y)).re := by
    have hmem : ((vecMulVec x (star x) : E₁), (vecMulVec y (star y) : E₁), (star y ⬝ᵥ x).re) ∈
        qip3BlockCone VReg := by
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
  have hW1_psd : W₁.PosSemidef :=
    Matrix.PosSemidef.of_re_dotProduct_mulVec_nonneg (rieszHermitian_isHermitian g₁)
      fun x => by simpa using hquad x 0
  have hW2_psd : W₂.PosSemidef :=
    Matrix.PosSemidef.of_re_dotProduct_mulVec_nonneg (rieszHermitian_isHermitian g₂)
      fun y => by simpa using hquad 0 y
  have hα_nonneg : 0 ≤ α := by
    have hmem : ((0 : E₁), (0 : E₁), (-1 : ℝ)) ∈ qip3BlockCone VReg :=
      ⟨0, zero_block2x2_posSemidef, by simp⟩
    have hle := hf _ hmem
    have hneg : ((0 : E₁), (0 : E₁), (-1 : ℝ)) = (-1 : ℝ) • ((0 : E₁), (0 : E₁), (1 : ℝ)) :=
      Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    rw [hneg, map_smul, smul_eq_mul] at hle
    dsimp only [α]
    linarith
  exact ⟨⟨W₁, W₂, α, hW1_psd, hW2_psd, hα_nonneg, fun h1 h2 t => hf_eval h1 h2 t, hquad⟩⟩

/-- Schur-complement domination: if `Y₁, Y₂` are positive definite and
`Re⟨y, x⟩ ≤ Re⟨x, Y₁ x⟩ + Re⟨y, Y₂ y⟩` for all `x, y`, then `2 Y₁ - (2 Y₂)⁻¹ ≽ 0`. -/
private theorem posDef_double_sub_inv_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y₁ Y₂ : Matrix ι ι ℂ} (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef)
    (hquad : ∀ x y : ι → ℂ,
      (star y ⬝ᵥ x).re ≤ (star x ⬝ᵥ (Y₁ *ᵥ x)).re + (star y ⬝ᵥ (Y₂ *ᵥ y)).re) :
    ((2 : ℂ) • Y₁ - ((2 : ℂ) • Y₂)⁻¹).PosSemidef := by
  have hZ₁ : ((2 : ℂ) • Y₁).PosDef :=
    hY₁.smul (Complex.zero_lt_real.mpr (by norm_num : (0 : ℝ) < 2))
  have hZ₂ : ((2 : ℂ) • Y₂).PosDef :=
    hY₂.smul (Complex.zero_lt_real.mpr (by norm_num : (0 : ℝ) < 2))
  refine Matrix.PosSemidef.of_re_dotProduct_mulVec_nonneg
    (hZ₁.isHermitian.sub hZ₂.inv.isHermitian) fun x => ?_
  let y : ι → ℂ := ((2 : ℂ) • Y₂)⁻¹ *ᵥ x
  have hZ2y : ((2 : ℂ) • Y₂) *ᵥ y = x := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ₂.isUnit), Matrix.one_mulVec]
  have hY2y : (star y ⬝ᵥ (Y₂ *ᵥ y)).re = (1 / 2) * (star y ⬝ᵥ x).re := by
    have h1 : Y₂ *ᵥ y = ((1 / 2 : ℝ) : ℂ) • x := by
      have h2 : (2 : ℂ) • (Y₂ *ᵥ y) = x := by
        rw [← Matrix.smul_mulVec]
        exact hZ2y
      simpa [smul_smul] using congrArg (((1 / 2 : ℝ) : ℂ) • ·) h2
    rw [h1, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hZ1x : (star x ⬝ᵥ (((2 : ℂ) • Y₁) *ᵥ x)).re = 2 * (star x ⬝ᵥ (Y₁ *ᵥ x)).re := by
    have htwo : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, htwo, Complex.re_ofReal_mul]
  have hyx : star y ⬝ᵥ x = star x ⬝ᵥ (((2 : ℂ) • Y₂)⁻¹ *ᵥ x) := by
    rw [Matrix.star_mulVec, dotProduct_mulVec, hZ₂.inv.isHermitian.eq]
  rw [RCLike.re_to_complex, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hZ1x, ← hyx]
  linarith [hquad x y]

/-- A strictly positive definite SDP dual certificate for a 3-message QIP verifier `V`,
witnessing `qipUnitaryValue V ≤ μ₁ * μ₂` and lifting multiplicatively to `k`-fold parallel
repetition. -/
structure QIP3DualCertificate (V : QIPVerifier 3 VReg MReg) where
  /-- Dual weight on the round-1 verifier state set `qip3StateSet1 V`. -/
  Z₁ : Matrix VReg VReg ℂ
  /-- Dual weight on the accepting-round verifier state set `qip3StateSet2 V`. -/
  Z₂ : Matrix VReg VReg ℂ
  /-- Strict positive definiteness of `Z₁`. -/
  posDef₁ : Z₁.PosDef
  /-- Strict positive definiteness of `Z₂`. -/
  posDef₂ : Z₂.PosDef
  /-- Upper bound on `Re Tr(Z₁ ρ₁)` over `qip3StateSet1 V`. -/
  μ₁ : ℝ
  /-- Upper bound on `Re Tr(Z₂ ρ₂)` over `qip3StateSet2 V`. -/
  μ₂ : ℝ
  /-- Strict positivity of `μ₁`. -/
  pos₁ : 0 < μ₁
  /-- Strict positivity of `μ₂`. -/
  pos₂ : 0 < μ₂
  /-- Operator domination `Z₂⁻¹ ≼ Z₁`. -/
  dom : (Z₁ - Z₂⁻¹).PosSemidef
  /-- Dual feasibility on `qip3StateSet1 V`. -/
  bound₁ : ∀ ρ₁ ∈ qip3StateSet1 V, (Z₁ * ρ₁).trace.re ≤ μ₁
  /-- Dual feasibility on `qip3StateSet2 V`. -/
  bound₂ : ∀ ρ₂ ∈ qip3StateSet2 V, (Z₂ * ρ₂).trace.re ≤ μ₂

/-- Construct a strictly positive definite `QIP3DualCertificate` with `μ₁ * μ₂ ≤ lam ^ 2` from
separating PSD weights `(W₁, W₂, α)` with `0 < α` and strict separation margin `0 < v`. -/
private theorem dualWitness_of_separating_weights (V : QIPVerifier 3 VReg MReg)
    {W₁ W₂ : Matrix VReg VReg ℂ} (hW1 : W₁.PosSemidef) (hW2 : W₂.PosSemidef)
    {α v lam : ℝ} (hα : 0 < α) (hv : 0 < v)
    {ρ₁₀ ρ₂₀ : Matrix VReg VReg ℂ} (h1₀ : ρ₁₀ ∈ qip3StateSet1 V) (h2₀ : ρ₂₀ ∈ qip3StateSet2 V)
    (hquad : ∀ x y : VReg → ℂ,
      α * (star y ⬝ᵥ x).re ≤ (star x ⬝ᵥ (W₁ *ᵥ x)).re + (star y ⬝ᵥ (W₂ *ᵥ y)).re)
    (hsep : ∀ ρ₁ ∈ qip3StateSet1 V, ∀ ρ₂ ∈ qip3StateSet2 V,
      v < α * lam - (W₁ * ρ₁).trace.re - (W₂ * ρ₂).trace.re) :
    ∃ w : QIP3DualCertificate V, w.μ₁ * w.μ₂ ≤ lam ^ 2 := by
  -- Normalize by `α⁻¹` and shift by `ε • 1` (`ε = v / (4 α)`) to obtain strictly PD matrices.
  let ε : ℝ := (v / α) / 4
  have hε_pos : 0 < ε := div_pos (div_pos hv hα) (by norm_num)
  let Y₁ : Matrix VReg VReg ℂ := ((α⁻¹ : ℝ) : ℂ) • W₁ + (ε : ℂ) • 1
  let Y₂ : Matrix VReg VReg ℂ := ((α⁻¹ : ℝ) : ℂ) • W₂ + (ε : ℂ) • 1
  have hpd (W : Matrix VReg VReg ℂ) (hW : W.PosSemidef) :
      (((α⁻¹ : ℝ) : ℂ) • W + (ε : ℂ) • (1 : Matrix VReg VReg ℂ)).PosDef :=
    Matrix.PosDef.posSemidef_add
      (hW.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hα.le)))
      (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hε_pos))
  have hY₁_pd : Y₁.PosDef := hpd W₁ hW1
  have hY₂_pd : Y₂.PosDef := hpd W₂ hW2
  let Z₁ : Matrix VReg VReg ℂ := (2 : ℂ) • Y₁
  let Z₂ : Matrix VReg VReg ℂ := (2 : ℂ) • Y₂
  have hZ₁_pd : Z₁.PosDef := hY₁_pd.smul (Complex.zero_lt_real.mpr (by norm_num))
  have hZ₂_pd : Z₂.PosDef := hY₂_pd.smul (Complex.zero_lt_real.mpr (by norm_num))
  have hshift_quad (W : Matrix VReg VReg ℂ) (x : VReg → ℂ) :
      α⁻¹ * (star x ⬝ᵥ (W *ᵥ x)).re ≤
        (star x ⬝ᵥ ((((α⁻¹ : ℝ) : ℂ) • W + (ε : ℂ) • 1) *ᵥ x)).re := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    have hxx : 0 ≤ (star x ⬝ᵥ x).re := by
      simpa only [Matrix.one_mulVec, RCLike.re_to_complex] using
        Matrix.PosSemidef.one.re_dotProduct_nonneg x
    nlinarith
  have hshift_tr (W ρ : Matrix VReg VReg ℂ) (hρ : IsDensityMatrix ρ) :
      ((((α⁻¹ : ℝ) : ℂ) • W + (ε : ℂ) • 1) * ρ).trace.re = α⁻¹ * (W * ρ).trace.re + ε := by
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, hρ.trace_eq_one, mul_one, Complex.add_re, Complex.re_ofReal_mul,
      Complex.ofReal_re]
  -- Deduce Schur domination `Z₂⁻¹ ≼ Z₁` and the joint trace upper bound `≤ lam`.
  have hZ_dom : (Z₁ - Z₂⁻¹).PosSemidef :=
    posDef_double_sub_inv_posSemidef hY₁_pd hY₂_pd fun x y => by
      have h1 := mul_le_mul_of_nonneg_left (hquad x y) (inv_nonneg.mpr hα.le)
      rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul, mul_add] at h1
      linarith [hshift_quad W₁ x, hshift_quad W₂ y]
  have hY_sum_le : ∀ ρ₁ ∈ qip3StateSet1 V, ∀ ρ₂ ∈ qip3StateSet2 V,
      (Y₁ * ρ₁).trace.re + (Y₂ * ρ₂).trace.re ≤ lam := by
    rintro ρ₁ ⟨σ, hσ, rfl⟩ ρ₂ ⟨τ, ⟨hτ, hacc⟩, rfl⟩
    rw [hshift_tr W₁ _ (isDensityMatrix_qip3Channel1 V hσ),
      hshift_tr W₂ _ (isDensityMatrix_qip3Channel2 V hτ)]
    have hlt := hsep _ ⟨σ, hσ, rfl⟩ _ ⟨τ, ⟨hτ, hacc⟩, rfl⟩
    have hsum_le : (W₁ * qip3Channel1 V σ).trace.re + (W₂ * qip3Channel2 V τ).trace.re ≤
        α * lam - v := by linarith
    have h1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hα.le)
    rw [mul_add, mul_sub, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at h1
    have hpos : 0 < α⁻¹ * v := mul_pos (inv_pos.mpr hα) hv
    dsimp only [ε]
    rw [div_eq_inv_mul v α]
    linarith
  -- Split `lam = s₁ + s₂` via `s₁ = sup_{K₁} Re Tr(Y₁ ρ₁)` and apply AM–GM `4 s₁ s₂ ≤ lam²`.
  have hdm1₀ : IsDensityMatrix ρ₁₀ :=
    let ⟨_, hσ₀, hρ₁₀⟩ := h1₀
    hρ₁₀ ▸ isDensityMatrix_qip3Channel1 V hσ₀
  have hdm2₀ : IsDensityMatrix ρ₂₀ :=
    let ⟨_, ⟨hτ₀, _⟩, hρ₂₀⟩ := h2₀
    hρ₂₀ ▸ isDensityMatrix_qip3Channel2 V hτ₀
  let S₁ : Set ℝ := (fun ρ₁ => (Y₁ * ρ₁).trace.re) '' qip3StateSet1 V
  have hS₁_bdd : BddAbove S₁ := ⟨lam, by
    rintro _ ⟨ρ₁, h1, rfl⟩
    have hnn : 0 ≤ (Y₂ * ρ₂₀).trace.re := hY₂_pd.posSemidef.re_trace_mul_nonneg hdm2₀.posSemidef
    linarith [hY_sum_le ρ₁ h1 ρ₂₀ h2₀]⟩
  let s₁ : ℝ := sSup S₁
  have hs₁_ge : ∀ ρ₁ ∈ qip3StateSet1 V, (Y₁ * ρ₁).trace.re ≤ s₁ :=
    fun ρ₁ h1 => le_csSup hS₁_bdd ⟨ρ₁, h1, rfl⟩
  let s₂ : ℝ := lam - s₁
  have hs₂_ge : ∀ ρ₂ ∈ qip3StateSet2 V, (Y₂ * ρ₂).trace.re ≤ s₂ := fun ρ₂ h2 => by
    have hle : s₁ ≤ lam - (Y₂ * ρ₂).trace.re :=
      csSup_le ⟨_, ρ₁₀, h1₀, rfl⟩ fun _ ⟨ρ₁, h1, hr⟩ =>
        hr ▸ by linarith [hY_sum_le ρ₁ h1 ρ₂ h2]
    dsimp only [s₂]
    linarith
  have hs₁_pos : 0 < s₁ := by
    have h1 := hs₁_ge ρ₁₀ h1₀
    rw [hshift_tr W₁ ρ₁₀ hdm1₀] at h1
    have hnn : 0 ≤ (W₁ * ρ₁₀).trace.re := hW1.re_trace_mul_nonneg hdm1₀.posSemidef
    nlinarith [inv_nonneg.mpr hα.le]
  have hs₂_pos : 0 < s₂ := by
    have h2 := hs₂_ge ρ₂₀ h2₀
    rw [hshift_tr W₂ ρ₂₀ hdm2₀] at h2
    have hnn : 0 ≤ (W₂ * ρ₂₀).trace.re := hW2.re_trace_mul_nonneg hdm2₀.posSemidef
    nlinarith [inv_nonneg.mpr hα.le]
  have htwo_tr (Y ρ : Matrix VReg VReg ℂ) :
      (((2 : ℂ) • Y) * ρ).trace.re = 2 * (Y * ρ).trace.re := by
    have htwo : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htwo, Complex.re_ofReal_mul]
  refine ⟨⟨Z₁, Z₂, hZ₁_pd, hZ₂_pd, 2 * s₁, 2 * s₂, by linarith, by linarith, hZ_dom,
    fun ρ₁ h1 => (htwo_tr Y₁ ρ₁).trans_le (by linarith [hs₁_ge ρ₁ h1]),
    fun ρ₂ h2 => (htwo_tr Y₂ ρ₂).trans_le (by linarith [hs₂_ge ρ₂ h2])⟩, ?_⟩
  dsimp only [s₂]
  nlinarith [sq_nonneg (2 * s₁ - lam)]

/-- **Hahn–Banach dual certificate for a 3-message QIP verifier**: if `qipUnitaryValue V ≤ s`,
then for every `λ > √s` there exists a strictly positive definite dual certificate
`w : QIP3DualCertificate V` with `w.μ₁ * w.μ₂ ≤ λ ^ 2`. -/
theorem exists_dual_witness (V : QIPVerifier 3 VReg MReg)
    {s lam : ℝ} (hs : qipUnitaryValue V ≤ s) (hlam : Real.sqrt s < lam) :
    ∃ w : QIP3DualCertificate V, w.μ₁ * w.μ₂ ≤ lam ^ 2 := by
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
  -- Separate the closed convex cone `qip3BlockCone` from the compact convex set `K₁ × K₂ × {lam}`.
  obtain ⟨f, u, v, hfA, huv, hfB⟩ :=
    geometric_hahn_banach_closed_compact (convex_qip3BlockCone (VReg := VReg))
      (isClosed_qip3BlockCone (VReg := VReg)) hB_conv hB_comp hdisj
  have hfA_le_zero : ∀ a ∈ qip3BlockCone VReg, f a ≤ 0 := by
    rintro ⟨A₁, A₂, t⟩ ha
    by_contra hpos
    push Not at hpos
    let r : ℝ := max 1 ((|u| + 1) / f (A₁, A₂, t))
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hra : r • (A₁, A₂, t) ∈ qip3BlockCone VReg := by
      obtain ⟨X, hX, ht⟩ := ha
      refine ⟨(r : ℂ) • X, ?_, ?_⟩
      · change (block2x2 ((r : ℂ) • Matrix.of A₁) ((r : ℂ) • Matrix.of A₂)
          ((r : ℂ) • X)).PosSemidef
        rw [block2x2_smul]
        exact hX.smul (Complex.zero_le_real.mpr hr_pos.le)
      · change r * t ≤ ((r : ℂ) • X).trace.re
        simp only [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        exact mul_le_mul_of_nonneg_left ht hr_pos.le
    have hlt := hfA (r • (A₁, A₂, t)) hra
    rw [map_smul, smul_eq_mul] at hlt
    have hge : |u| + 1 ≤ r * f (A₁, A₂, t) := (div_le_iff₀ hpos).mp (le_max_right _ _)
    linarith [le_abs_self u]
  have hv_pos : 0 < v := by
    have h0_mem : (0 : E) ∈ qip3BlockCone VReg := ⟨0, zero_block2x2_posSemidef, by simp⟩
    have h0 := hfA 0 h0_mem
    rw [map_zero] at h0
    exact h0.trans huv
  -- Extract Riesz weights `(W₁, W₂, α)` and handle the nonempty vs. empty `K₂` cases.
  obtain ⟨rw_w⟩ := riesz_of_blockCone_functional f.toLinearMap hfA_le_zero
  by_cases hBne : Bset.Nonempty
  · obtain ⟨⟨ρ₁₀, ρ₂₀, t₀⟩, h1₀, h2₀, ht₀⟩ := hBne
    have hsep : ∀ ρ₁ ∈ qip3StateSet1 V, ∀ ρ₂ ∈ qip3StateSet2 V,
        v < rw_w.α * lam - (rw_w.W₁ * ρ₁).trace.re - (rw_w.W₂ * ρ₂).trace.re := by
      intro ρ₁ ⟨σ, hσ, h1⟩ ρ₂ ⟨τ, ⟨hτ, hacc⟩, h2⟩
      have hfb := hfB (ρ₁, ρ₂, lam) ⟨⟨σ, hσ, h1⟩, ⟨τ, ⟨hτ, hacc⟩, h2⟩, rfl⟩
      have hdm1 : IsDensityMatrix ρ₁ := h1 ▸ isDensityMatrix_qip3Channel1 V hσ
      have hdm2 : IsDensityMatrix ρ₂ := h2 ▸ isDensityMatrix_qip3Channel2 V hτ
      have hev := rw_w.eval_hermitian hdm1.posSemidef.isHermitian hdm2.posSemidef.isHermitian lam
      change v < f (ρ₁, ρ₂, lam) at hfb
      change f (ρ₁, ρ₂, lam) =
        rw_w.α * lam - (rw_w.W₁ * ρ₁).trace.re - (rw_w.W₂ * ρ₂).trace.re at hev
      linarith
    have hα_pos : 0 < rw_w.α := by
      by_contra hle
      have hα0 : rw_w.α = 0 := le_antisymm (not_lt.mp hle) rw_w.alpha_nonneg
      obtain ⟨σ, hσ, h1⟩ := h1₀
      obtain ⟨τ, ⟨hτ, hacc⟩, h2⟩ := h2₀
      have hdm1 : IsDensityMatrix (Matrix.of ρ₁₀) := h1 ▸ isDensityMatrix_qip3Channel1 V hσ
      have hdm2 : IsDensityMatrix (Matrix.of ρ₂₀) := h2 ▸ isDensityMatrix_qip3Channel2 V hτ
      have hlt := hsep _ ⟨σ, hσ, h1⟩ _ ⟨τ, ⟨hτ, hacc⟩, h2⟩
      rw [hα0, zero_mul] at hlt
      have hnn1 : 0 ≤ (rw_w.W₁ * Matrix.of ρ₁₀).trace.re :=
        rw_w.posSemidef₁.re_trace_mul_nonneg hdm1.posSemidef
      have hnn2 : 0 ≤ (rw_w.W₂ * Matrix.of ρ₂₀).trace.re :=
        rw_w.posSemidef₂.re_trace_mul_nonneg hdm2.posSemidef
      linarith
    exact dualWitness_of_separating_weights V rw_w.posSemidef₁ rw_w.posSemidef₂ hα_pos hv_pos
      h1₀ h2₀ rw_w.quad_bound hsep
  · -- When `K₂` is empty (no accepting state exists), the identity certificate `Z₁ = Z₂ = 1` works.
    have hK2_empty : qip3StateSet2 V = ∅ := by
      ext ρ₂
      simp only [Set.mem_empty_iff_false, iff_false]
      intro h2
      have h1 : qip3Channel1 V (pureState (ket V.m0)) ∈ qip3StateSet1 V :=
        ⟨pureState (ket V.m0), isDensityMatrix_pureState (norm_ket _), rfl⟩
      exact hBne ⟨(qip3Channel1 V (pureState (ket V.m0)), ρ₂, lam), h1, h2, rfl⟩
    have h1_pd : (1 : Matrix VReg VReg ℂ).PosDef := Matrix.PosDef.one
    refine ⟨⟨1, 1, h1_pd, h1_pd, 1, lam ^ 2, zero_lt_one,
      sq_pos_of_pos (lt_of_le_of_lt (Real.sqrt_nonneg s) hlam), ?_, ?_, ?_⟩, by rw [one_mul]⟩
    · rw [inv_one, sub_self]
      exact PosSemidef.zero
    · intro ρ₁ ⟨σ, hσ, h1⟩
      rw [← h1, Matrix.one_mul, (isDensityMatrix_qip3Channel1 V hσ).trace_eq_one, Complex.one_re]
    · intro ρ₂ h2
      rw [hK2_empty] at h2
      exact False.elim h2

end HahnBanachDual

end Cslib.Quantum
