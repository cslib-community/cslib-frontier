/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Conditional Min-Entropy, Guessing Probability, and Smoothing

This module formalizes **quantum conditional min-entropy** `H_min(X | E)_ρ`, its operational
equivalence with optimal POVM guessing probability, its data-processing inequality under CPTP
Kraus channels, its chain rule under classical side information and leakage, and **ε-smooth
conditional min-entropy** `H_min^ε(X | E)_ρ` over finite-dimensional classical–quantum states
`Cslib.Quantum.classicalQuantumState p ρ`.

Following Renner's operator-inequality formulation (Renner 2005, *Security of Quantum Key
Distribution*, PhD thesis, ETH Zurich; locator not verified), `condMinEntropy p ρ` is defined
as `-log₂ (minEntropyFactor p ρ)`, where `minEntropyFactor p ρ` is the infimum of all `c > 0`
admitting a density matrix `σ` on `E` such that `ρ_{XE} ≤ c • (σ ⊗ 1_X)` (equivalently
`(p x).toReal • ρ x ≤ c • σ` for every `x : X`).

## Main definitions

* `Cslib.Crypto.Quantum.Information.condMinEntropy`: Renner's operator-inequality quantum
  conditional min-entropy `H_min(X | E)_ρ` in bits.
* `Cslib.Crypto.Quantum.Information.guessingProbOf`,
  `Cslib.Crypto.Quantum.Information.guessingProb`: guessing probability of a POVM and optimal
  guessing probability `p_guess(X | E)_ρ`.
* `Cslib.Crypto.Quantum.Information.leakState`,
  `Cslib.Crypto.Quantum.Information.classicalSideInfoState`: augmenting a classical–quantum state
  with deterministic classical leakage or correlated classical side information.
* `Cslib.Crypto.Quantum.Information.smoothMinEntropy`: ε-smooth quantum conditional min-entropy
  `H_min^ε(X | E)_ρ` over normalized classical–quantum states within trace distance `ε`.

## Main results

* `Cslib.Crypto.Quantum.Information.exists_witness_condMinEntropy`,
  `Cslib.Crypto.Quantum.Information.le_condMinEntropy_iff`,
  `Cslib.Crypto.Quantum.Information.le_condMinEntropy_iff_kronecker`: compactness attainment of
  the optimal witness density matrix and exact characterization of min-entropy lower bounds.
* `Cslib.Crypto.Quantum.Information.guessingProb_eq_rpow_neg_condMinEntropy`,
  `Cslib.Crypto.Quantum.Information.condMinEntropy_eq_neg_logb_guessingProb`,
  `Cslib.Crypto.Quantum.Information.condMinEntropy_ket`: full strong duality
  `p_guess(X | E)_ρ = 2^{-H_min(X | E)_ρ}` (König, Renner, and Schaffner 2009, *The Operational
  Meaning of Min- and Max-Entropy*, IEEE Trans. Inf. Theory; locator not verified), proved via
  finite-dimensional Hahn–Banach separation, and exact zero min-entropy for orthogonal basis
  states.
* `Cslib.Crypto.Quantum.Information.condMinEntropy_le_krausApply`,
  `Cslib.Crypto.Quantum.Information.smoothMinEntropy_le_krausApply`: data-processing inequality
  under arbitrary CPTP Kraus channels on `E`.
* `Cslib.Crypto.Quantum.Information.condMinEntropy_leakage_ge`,
  `Cslib.Crypto.Quantum.Information.condMinEntropy_classical_side_info_ge`,
  `Cslib.Crypto.Quantum.Information.smoothMinEntropy_leakage_ge`: chain rules showing that
  revealing a classical register `Z` reduces conditional (and smooth) min-entropy by at most
  `log₂ |Z|`.
* `Cslib.Crypto.Quantum.Information.condMinEntropy_le_smoothMinEntropy_of_traceDistance_le`,
  `Cslib.Crypto.Quantum.Information.condMinEntropy_le_smoothMinEntropy`,
  `Cslib.Crypto.Quantum.Information.smoothMinEntropy_mono`,
  `Cslib.Crypto.Quantum.Information.smoothMinEntropy_zero`: introduction, monotonicity, and
  zero-smoothing identity for `smoothMinEntropy`.

## References

* R. Renner, *Security of Quantum Key Distribution*, PhD thesis, ETH Zurich, 2005
  (locator not verified).
* R. König, R. Renner, C. Schaffner, *The Operational Meaning of Min- and Max-Entropy*,
  IEEE Trans. Inf. Theory 55(9), 2009 (locator not verified).
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

namespace Cslib.Crypto.Quantum.Information

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Block-diagonal and classical–quantum trace-distance helpers -/

section TraceNormHelpers

variable {ι κ X Z : Type*}

/-- Any register carrying a density matrix is nonempty. -/
theorem nonempty_of_isDensityMatrix [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : ρ.trace = 0 := by
    simp only [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty]
  have h1 := hρ.trace_eq_one
  rw [h0] at h1
  exact zero_ne_one h1

/-- The trace norm of a block-diagonal matrix is the sum of the trace norms of its blocks. -/
private theorem traceNorm_blockDiagonal [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    (A : X → Matrix ι ι ℂ) :
    (Matrix.blockDiagonal A).traceNorm = ∑ x, (A x).traceNorm := by
  unfold Matrix.traceNorm
  have hgram : (Matrix.blockDiagonal A)ᴴ * Matrix.blockDiagonal A =
      Matrix.blockDiagonal fun x => (A x)ᴴ * A x := by
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  let B (x : X) : Matrix ι ι ℂ := CFC.sqrt ((A x)ᴴ * A x)
  have hB_psd (x : X) : (B x).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hB_sq (x : X) : B x * B x = (A x)ᴴ * A x :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self (A x)).nonneg
  have hsqrt : CFC.sqrt (Matrix.blockDiagonal fun x => (A x)ᴴ * A x) =
      Matrix.blockDiagonal B := by
    refine CFC.sqrt_unique (b := Matrix.blockDiagonal B) ?_
      (Matrix.posSemidef_blockDiagonal hB_psd).nonneg
    have hmul : Matrix.blockDiagonal B * Matrix.blockDiagonal B =
        Matrix.blockDiagonal (fun x => B x * B x) := (Matrix.blockDiagonal_mul B B).symm
    rw [hmul]
    exact congrArg Matrix.blockDiagonal (funext hB_sq)
  rw [hgram, hsqrt, Matrix.trace_blockDiagonal, Complex.re_sum]

/-- The trace distance between two block-diagonal matrices is the sum of blockwise trace
distances. -/
@[simp, scoped grind =]
theorem traceDistance_blockDiagonal [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    (A B : X → Matrix ι ι ℂ) :
    traceDistance (Matrix.blockDiagonal A) (Matrix.blockDiagonal B) =
      ∑ x, traceDistance (A x) (B x) := by
  unfold traceDistance
  rw [← Matrix.blockDiagonal_sub, traceNorm_blockDiagonal, Finset.sum_div]
  rfl

/-- Trace distance between classical–quantum states decomposes blockwise over the classical
register. -/
theorem traceDistance_classicalQuantumState [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    (p q : PMF X) (ρ σ : X → Matrix ι ι ℂ) :
    traceDistance (classicalQuantumState p ρ) (classicalQuantumState q σ) =
      ∑ x, traceDistance ((p x).toReal • ρ x) ((q x).toReal • σ x) :=
  traceDistance_blockDiagonal _ _

/-- Relabeling both matrix coordinates by an equivalence preserves trace distance. -/
@[simp, scoped grind =]
theorem traceDistance_submatrix_equiv [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (ρ σ : Matrix ι ι ℂ) :
    traceDistance (ρ.submatrix e e) (σ.submatrix e e) = traceDistance ρ σ := by
  let V : Matrix κ ι ℂ := Matrix.of fun k i => if e k = i then (1 : ℂ) else 0
  have hV_apply (k : κ) (i : ι) : V k i = if e k = i then 1 else 0 := rfl
  have hV : Vᴴ * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k : κ, Vᴴ i k * V k j =
        ∑ k : κ, if k = e.symm i then (if e k = j then (1 : ℂ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [conjTranspose_apply, hV_apply, hV_apply]
      by_cases hk : e k = i
      · have hke : k = e.symm i := by rw [← hk, e.symm_apply_apply]
        rw [hk]
        simp only [ite_true, star_one, one_mul, hke]
      · have hke : k ≠ e.symm i := fun h => hk (by rw [h, e.apply_symm_apply])
        simp only [hk, hke, ite_false, star_zero, zero_mul]
    rw [hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, e.apply_symm_apply]
  have hconj (M : Matrix ι ι ℂ) : densityConj V M = M.submatrix e e := by
    rw [densityConj_apply]
    ext k l
    rw [Matrix.mul_apply, submatrix_apply]
    have h1 : ∀ j : ι, (V * M) k j = M (e k) j := fun j => by
      rw [Matrix.mul_apply]
      simp_rw [hV_apply, ite_mul, one_mul, zero_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [h1]
    have h2 : ∑ j : ι, M (e k) j * Vᴴ j l =
        ∑ j : ι, if e l = j then M (e k) j else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [conjTranspose_apply, hV_apply]
      by_cases hj : e l = j <;> simp [hj]
    rw [h2]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← hconj ρ, ← hconj σ]
  exact traceDistance_densityConj hV ρ σ

/-- Tensoring a matrix on the right with a computational basis projector `|z⟩⟨z|` preserves the
trace norm. -/
private theorem traceNorm_kronecker_pureState_ket [Fintype ι] [DecidableEq ι] [Fintype Z]
    [DecidableEq Z] (A : Matrix ι ι ℂ) (z : Z) :
    (A ⊗ₖ pureState (ket z)).traceNorm = A.traceNorm := by
  have heq : A ⊗ₖ pureState (ket z) =
      Matrix.blockDiagonal (fun z' : Z => if z' = z then A else 0) := by
    ext ⟨i, z₁⟩ ⟨j, z₂⟩
    simp only [kroneckerMap_apply, pureState_apply, ket_apply, Matrix.blockDiagonal_apply]
    by_cases h1 : z₁ = z
    · subst h1
      by_cases h2 : z₂ = z₁
      · subst h2
        simp
      · simp [h2, Ne.symm h2]
    · by_cases h12 : z₁ = z₂
      · subst h12
        simp [h1]
      · simp [h1, h12]
  rw [heq, traceNorm_blockDiagonal]
  rw [Finset.sum_eq_single z (fun z' _ hz' => by simp [hz']) (by simp)]
  simp only [ite_true]

/-- Tensoring two matrices on the right with the same computational basis projector `|z⟩⟨z|`
preserves trace distance. -/
private theorem traceDistance_kronecker_pureState_ket [Fintype ι] [DecidableEq ι]
    [Fintype Z] [DecidableEq Z] (A B : Matrix ι ι ℂ) (z : Z) :
    traceDistance (A ⊗ₖ pureState (ket z)) (B ⊗ₖ pureState (ket z)) = traceDistance A B := by
  unfold traceDistance
  have hsub : A ⊗ₖ pureState (ket z) - B ⊗ₖ pureState (ket z) = (A - B) ⊗ₖ pureState (ket z) := by
    ext ⟨i, z₁⟩ ⟨j, z₂⟩
    simp only [Matrix.sub_apply, kroneckerMap_apply]
    ring
  rw [hsub, traceNorm_kronecker_pureState_ket]

/-- Renner's global operator inequality `ρ_{XE} ≤ c • (σ ⊗ 1_X)` is equivalent to the blockwise
inequality `∀ x, (p x).toReal • ρ x ≤ c • σ`. -/
private theorem classicalQuantumState_le_kronecker_one_iff [Finite ι] [Finite X] [DecidableEq X]
    (p : PMF X) (ρ : X → Matrix ι ι ℂ) (c : ℝ) (σ : Matrix ι ι ℂ) :
    classicalQuantumState p ρ ≤ c • (σ ⊗ₖ (1 : Matrix X X ℂ)) ↔
      ∀ x, (p x).toReal • ρ x ≤ c • σ := by
  have h1 : c • (σ ⊗ₖ (1 : Matrix X X ℂ)) = Matrix.blockDiagonal (fun _ : X => c • σ) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.blockDiagonal_apply]
    by_cases h : x = y <;> simp [h]
  rw [classicalQuantumState, h1]
  constructor
  · intro hle x
    have hpsd : (Matrix.blockDiagonal (fun y : X => c • σ - (p y).toReal • ρ y)).PosSemidef := by
      have hsub_bd : Matrix.blockDiagonal (fun y : X => c • σ - (p y).toReal • ρ y) =
          Matrix.blockDiagonal (fun _ : X => c • σ) -
            Matrix.blockDiagonal (fun y : X => (p y).toReal • ρ y) :=
        Matrix.blockDiagonal_sub (fun _ : X => c • σ) (fun y : X => (p y).toReal • ρ y)
      rw [hsub_bd]
      exact Matrix.le_iff.mp hle
    rw [Matrix.le_iff]
    have hsub : c • σ - (p x).toReal • ρ x =
        (Matrix.blockDiagonal (fun y : X => c • σ - (p y).toReal • ρ y)).submatrix
          (fun i => (i, x)) (fun i => (i, x)) := by
      ext i j
      simp only [submatrix_apply, Matrix.blockDiagonal_apply_eq]
    rw [hsub]
    exact hpsd.submatrix _
  · intro h
    exact Matrix.blockDiagonal_mono h

end TraceNormHelpers

/-! ### Compactness of PSD slices and density matrices -/

section Compactness

variable {ι : Type*} [Fintype ι]

/-- Real trace of a matrix on `ι → ι → ℂ` is continuous. -/
private theorem continuous_re_trace_of :
    Continuous (fun M : ι → ι → ℂ => (Matrix.of M).trace.re) := by
  have h : (fun M : ι → ι → ℂ => (Matrix.of M).trace.re) =
      fun M => ∑ i : ι, (M i i).re := by
    funext M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.re_sum]
  rw [h]
  exact continuous_finsetSum _ fun i _ =>
    Complex.continuous_re.comp ((continuous_apply i).comp (continuous_apply i))

/-- The set `{M : ι → ι → ℂ | (Matrix.of M).PosSemidef ∧ (Matrix.of M).trace.re ≤ t}` is
compact for every real bound `t`. -/
private theorem isCompact_posSemidef_re_trace_le (t : ℝ) :
    IsCompact {M : ι → ι → ℂ | (Matrix.of M).PosSemidef ∧ (Matrix.of M).trace.re ≤ t} := by
  have htr : IsClosed {M : ι → ι → ℂ | (Matrix.of M).trace.re ≤ t} :=
    isClosed_le continuous_re_trace_of continuous_const
  have hclosed : IsClosed {M : ι → ι → ℂ | (Matrix.of M).PosSemidef ∧ (Matrix.of M).trace.re ≤ t} :=
    isClosed_setOfPred_posSemidef.inter htr
  have hsub : {M : ι → ι → ℂ | (Matrix.of M).PosSemidef ∧ (Matrix.of M).trace.re ≤ t} ⊆
      Metric.closedBall 0 (max t 0) := by
    intro M ⟨hpsd, htle⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right t 0)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (le_max_right t 0)]
    intro j
    have hdiag_nonneg (k : ι) : 0 ≤ (M k k).re :=
      (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := k))).1
    have hsum : ∑ l : ι, (M l l).re = (Matrix.of M).trace.re := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.re_sum]
    have hdiag_le (k : ι) : (M k k).re ≤ max t 0 := by
      calc (M k k).re ≤ ∑ l : ι, (M l l).re :=
            Finset.single_le_sum (fun l _ => hdiag_nonneg l) (mem_univ k)
        _ = (Matrix.of M).trace.re := hsum
        _ ≤ t := htle
        _ ≤ max t 0 := le_max_left t 0
    calc ‖M i j‖ ≤ Real.sqrt (M i i).re * Real.sqrt (M j j).re :=
          hpsd.norm_apply_le_sqrt_mul_sqrt i j
      _ ≤ Real.sqrt (max t 0) * Real.sqrt (max t 0) :=
          mul_le_mul (Real.sqrt_le_sqrt (hdiag_le i)) (Real.sqrt_le_sqrt (hdiag_le j))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = max t 0 := Real.mul_self_sqrt (le_max_right t 0)
  exact (isCompact_closedBall (0 : ι → ι → ℂ) (max t 0)).of_isClosed_subset hclosed hsub

/-- The set of density matrices in `ι → ι → ℂ` is compact. -/
private theorem isCompact_densityMatrices :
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
  have hsub : {ρ : ι → ι → ℂ | IsDensityMatrix (Matrix.of ρ)} ⊆
      {ρ : ι → ι → ℂ | (Matrix.of ρ).PosSemidef ∧ (Matrix.of ρ).trace.re ≤ 1} := by
    intro ρ hρ
    refine ⟨hρ.posSemidef, ?_⟩
    rw [hρ.trace_eq_one, Complex.one_re]
  exact (isCompact_posSemidef_re_trace_le 1).of_isClosed_subset hclosed hsub

end Compactness

/-! ### Quantum conditional min-entropy -/

section CondMinEntropy

variable {ι X : Type*} [Fintype ι]

/-- The set of positive real factors `c` admitting a density matrix `σ` such that
`(p x).toReal • ρ x ≤ c • σ` for all `x` (equivalently `ρ_{XE} ≤ c • (σ ⊗ 1_X)`). -/
private def minEntropyWitnessSet (p : PMF X) (ρ : X → Matrix ι ι ℂ) : Set ℝ :=
  {c : ℝ | 0 < c ∧ ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧ ∀ x, (p x).toReal • ρ x ≤ c • σ}

/-- The infimal factor `c = 2^{-H_min(X | E)_ρ}` in Renner's operator-inequality definition of
quantum conditional min-entropy. -/
private noncomputable def minEntropyFactor (p : PMF X) (ρ : X → Matrix ι ι ℂ) : ℝ :=
  sInf (minEntropyWitnessSet p ρ)

/-- **Quantum conditional min-entropy** `H_min(X | E)_ρ` (in bits) of the classical–quantum
state `classicalQuantumState p ρ`, defined via Renner's PSD operator inequality
`ρ_{XE} ≤ 2^{-λ} • (σ_E ⊗ 1_X)` over density matrices `σ_E` (Renner 2005; locator not verified). -/
noncomputable def condMinEntropy (p : PMF X) (ρ : X → Matrix ι ι ℂ) : ℝ :=
  -Real.logb 2 (minEntropyFactor p ρ)

/-- Helper: trace comparison from a Loewner inequality. -/
private theorem re_trace_le_of_le {A B : Matrix ι ι ℂ} (h : A ≤ B) :
    A.trace.re ≤ B.trace.re := by
  have hnn : 0 ≤ (B - A).trace.re :=
    (Complex.nonneg_iff.mp (Matrix.le_iff.mp h).trace_nonneg).1
  rw [Matrix.trace_sub, Complex.sub_re] at hnn
  linarith

/-- For any classical–quantum state of density matrices, `1` belongs to `minEntropyWitnessSet`,
witnessed by the quantum marginal `∑ x, (p x).toReal • ρ x`. -/
private theorem one_mem_minEntropyWitnessSet [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    (1 : ℝ) ∈ minEntropyWitnessSet p ρ := by
  classical
  let _ := Fintype.ofFinite X
  let σ := partialTraceRight (classicalQuantumState p ρ)
  have hσ : IsDensityMatrix σ := (isDensityMatrix_classicalQuantumState p hρ).partialTraceRight
  refine ⟨one_pos, σ, hσ, fun x => ?_⟩
  rw [one_smul, Matrix.le_iff]
  have hsub : σ - (p x).toReal • ρ x = ∑ y ∈ Finset.univ.erase x, (p y).toReal • ρ y := by
    have hσ_eq : σ = ∑ y : X, (p y).toReal • ρ y := partialTraceRight_classicalQuantumState p ρ
    rw [hσ_eq, ← Finset.add_sum_erase Finset.univ (fun y => (p y).toReal • ρ y) (Finset.mem_univ x),
      add_sub_cancel_left]
  rw [hsub]
  exact Matrix.posSemidef_sum _ fun y _ => (hρ y).posSemidef.smul ENNReal.toReal_nonneg

/-- Every witness factor bounds each classical probability `(p x).toReal` from above. -/
private theorem toReal_le_of_mem_minEntropyWitnessSet (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) {c : ℝ} (hc : c ∈ minEntropyWitnessSet p ρ) (x : X) :
    (p x).toReal ≤ c := by
  obtain ⟨_, σ, hσ, hle⟩ := hc
  have htr := re_trace_le_of_le (hle x)
  rw [Matrix.trace_smul, Matrix.trace_smul, (hρ x).trace_eq_one, hσ.trace_eq_one,
    Complex.real_smul, Complex.real_smul, mul_one, mul_one, Complex.ofReal_re,
    Complex.ofReal_re] at htr
  exact htr

/-- Every witness factor is at least `(|X| : ℝ)⁻¹`. -/
private theorem inv_card_le_of_mem_minEntropyWitnessSet [Fintype X] (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) {c : ℝ}
    (hc : c ∈ minEntropyWitnessSet p ρ) :
    (Fintype.card X : ℝ)⁻¹ ≤ c := by
  have hX : Nonempty X := ⟨p.support_nonempty.some⟩
  have hcard : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [inv_le_iff_one_le_mul₀' hcard]
  calc (1 : ℝ) = ∑ x : X, (p x).toReal := (Cslib.Probability.PMF.sum_toReal p).symm
    _ ≤ ∑ _x : X, c := Finset.sum_le_sum fun x _ => toReal_le_of_mem_minEntropyWitnessSet p hρ hc x
    _ = Fintype.card X * c := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The witness set is bounded below by a positive constant. -/
private theorem bddBelow_minEntropyWitnessSet [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    BddBelow (minEntropyWitnessSet p ρ) := by
  let _ := Fintype.ofFinite X
  exact ⟨(Fintype.card X : ℝ)⁻¹, fun _ hc => inv_card_le_of_mem_minEntropyWitnessSet p hρ hc⟩

/-- `minEntropyFactor p ρ` is at least `(|X| : ℝ)⁻¹`. -/
private theorem inv_card_le_minEntropyFactor [Fintype X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    (Fintype.card X : ℝ)⁻¹ ≤ minEntropyFactor p ρ :=
  le_csInf ⟨1, one_mem_minEntropyWitnessSet p hρ⟩
    fun _ hc => inv_card_le_of_mem_minEntropyWitnessSet p hρ hc

/-- `minEntropyFactor p ρ` is strictly positive. -/
private theorem minEntropyFactor_pos [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    0 < minEntropyFactor p ρ := by
  let _ := Fintype.ofFinite X
  have hX : Nonempty X := ⟨p.support_nonempty.some⟩
  have hcard : (0 : ℝ) < (Fintype.card X : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact lt_of_lt_of_le hcard (inv_card_le_minEntropyFactor p hρ)

/-- `minEntropyFactor p ρ` is at most `1`. -/
private theorem minEntropyFactor_le_one [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    minEntropyFactor p ρ ≤ 1 :=
  csInf_le (bddBelow_minEntropyWitnessSet p hρ) (one_mem_minEntropyWitnessSet p hρ)

/-- Every classical probability `(p x).toReal` is at most `minEntropyFactor p ρ`. -/
private theorem toReal_le_minEntropyFactor [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (x : X) :
    (p x).toReal ≤ minEntropyFactor p ρ :=
  le_csInf ⟨1, one_mem_minEntropyWitnessSet p hρ⟩
    fun _ hc => toReal_le_of_mem_minEntropyWitnessSet p hρ hc x

/-- Compactness attainment: the infimum `minEntropyFactor p ρ` is attained by an optimal witness
density matrix `σ`. -/
private theorem exists_witness_minEntropyFactor [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧
      ∀ x, (p x).toReal • ρ x ≤ minEntropyFactor p ρ • σ := by
  have hseq : ∀ n : ℕ, ∃ c ∈ minEntropyWitnessSet p ρ,
      c < minEntropyFactor p ρ + (1 : ℝ) / (n + 1 : ℝ) := fun n => by
    have hlt : minEntropyFactor p ρ < minEntropyFactor p ρ + (1 : ℝ) / (n + 1 : ℝ) := by
      linarith [show (0 : ℝ) < (1 : ℝ) / (n + 1 : ℝ) by positivity]
    obtain ⟨c, hc, hclt⟩ := exists_lt_of_csInf_lt ⟨1, one_mem_minEntropyWitnessSet p hρ⟩ hlt
    exact ⟨c, hc, hclt⟩
  choose c hc_mem hc_lt using hseq
  choose σ hσ_dm hσ_le using fun n => (hc_mem n).2
  have hc_ge : ∀ n : ℕ, minEntropyFactor p ρ ≤ c n := fun n =>
    csInf_le (bddBelow_minEntropyWitnessSet p hρ) (hc_mem n)
  have hc_tendsto : Filter.Tendsto c Filter.atTop (nhds (minEntropyFactor p ρ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hc_ge
      (fun n => (hc_lt n).le)
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using h0.const_add (minEntropyFactor p ρ)
  let σf : ℕ → ι → ι → ℂ := fun n i j => σ n i j
  obtain ⟨σ₀, hσ₀_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_densityMatrices.tendsto_subseq (x := σf) hσ_dm
  refine ⟨Matrix.of σ₀, hσ₀_mem, fun x => ?_⟩
  rw [Matrix.le_iff]
  let Ax : ι → ι → ℂ := fun i j => ((p x).toReal • ρ x) i j
  have hsub_tendsto : Filter.Tendsto
      (fun n : ℕ => c (φ n) • σf (φ n) - Ax)
      Filter.atTop
      (nhds (minEntropyFactor p ρ • σ₀ - Ax)) :=
    ((hc_tendsto.comp hφ_mono.tendsto_atTop).smul hφ_tendsto).sub tendsto_const_nhds
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto hsub_tendsto
    (Filter.Eventually.of_forall fun n => Matrix.le_iff.mp (hσ_le (φ n) x))

/-- `2 ^ (-condMinEntropy p ρ) = minEntropyFactor p ρ`. -/
private theorem rpow_neg_condMinEntropy [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    (2 : ℝ) ^ (-condMinEntropy p ρ) = minEntropyFactor p ρ := by
  unfold condMinEntropy
  rw [neg_neg, Real.rpow_logb two_pos (by norm_num) (minEntropyFactor_pos p hρ)]

/-- Compactness attainment: there exists an optimal witness density matrix `σ` attaining
`(p x).toReal • ρ x ≤ 2^{-H_min(X | E)_ρ} • σ` for every `x`. -/
theorem exists_witness_condMinEntropy [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧
      ∀ x, (p x).toReal • ρ x ≤ (2 : ℝ) ^ (-condMinEntropy p ρ) • σ := by
  rw [rpow_neg_condMinEntropy p hρ]
  exact exists_witness_minEntropyFactor p hρ

/-- Exact characterization of conditional min-entropy lower bounds via a density-matrix witness. -/
theorem le_condMinEntropy_iff [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) {h : ℝ} :
    h ≤ condMinEntropy p ρ ↔
      ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧ ∀ x, (p x).toReal • ρ x ≤ (2 : ℝ) ^ (-h) • σ := by
  have hpos : 0 < minEntropyFactor p ρ := minEntropyFactor_pos p hρ
  constructor
  · intro hle
    have hfac : minEntropyFactor p ρ ≤ (2 : ℝ) ^ (-h) := by
      rw [← rpow_neg_condMinEntropy p hρ]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hle)
    obtain ⟨σ, hσ, hσ_le⟩ := exists_witness_minEntropyFactor p hρ
    refine ⟨σ, hσ, fun x => (hσ_le x).trans ?_⟩
    rw [Matrix.le_iff, ← sub_smul]
    exact hσ.posSemidef.smul (sub_nonneg.mpr hfac)
  · rintro ⟨σ, hσ, hle⟩
    have hmem : (2 : ℝ) ^ (-h) ∈ minEntropyWitnessSet p ρ := ⟨by positivity, σ, hσ, hle⟩
    have hfac : minEntropyFactor p ρ ≤ (2 : ℝ) ^ (-h) :=
      csInf_le (bddBelow_minEntropyWitnessSet p hρ) hmem
    unfold condMinEntropy
    rw [le_neg, Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos]
    exact hfac

/-- Exact characterization of conditional min-entropy lower bounds in global tensor-product form
`ρ_{XE} ≤ 2^{-h} • (σ ⊗ 1_X)`. -/
theorem le_condMinEntropy_iff_kronecker [Finite X] [DecidableEq X] (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) {h : ℝ} :
    h ≤ condMinEntropy p ρ ↔
      ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧
        classicalQuantumState p ρ ≤ (2 : ℝ) ^ (-h) • (σ ⊗ₖ (1 : Matrix X X ℂ)) := by
  rw [le_condMinEntropy_iff p hρ]
  exact exists_congr fun σ => and_congr_right fun _ =>
    (classicalQuantumState_le_kronecker_one_iff p ρ _ σ).symm

/-- Quantum conditional min-entropy is nonnegative. -/
theorem condMinEntropy_nonneg [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    0 ≤ condMinEntropy p ρ := by
  rw [le_condMinEntropy_iff p hρ, neg_zero, Real.rpow_zero]
  exact (one_mem_minEntropyWitnessSet p hρ).2

/-- Quantum conditional min-entropy is at most `log₂ |X|`. -/
theorem condMinEntropy_le_logb_card [Fintype X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    condMinEntropy p ρ ≤ Real.logb 2 (Fintype.card X) := by
  have hX : Nonempty X := ⟨p.support_nonempty.some⟩
  have hcard_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hinv := inv_card_le_minEntropyFactor p hρ
  unfold condMinEntropy
  have hlog : Real.logb 2 (Fintype.card X : ℝ)⁻¹ ≤ Real.logb 2 (minEntropyFactor p ρ) :=
    Real.logb_le_logb_of_le (by norm_num) (inv_pos.mpr hcard_pos) hinv
  rw [Real.logb_inv] at hlog
  linarith

/-- Quantum side information cannot increase min-entropy above classical min-entropy:
`H_min(X | E)_ρ ≤ H_∞(X)`. -/
theorem condMinEntropy_le_minEntropy [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    condMinEntropy p ρ ≤ Cslib.Probability.PMF.minEntropy p := by
  rw [Cslib.Probability.PMF.le_minEntropy_iff, rpow_neg_condMinEntropy p hρ]
  exact toReal_le_minEntropyFactor p hρ

/-- For a product classical–quantum state (`ρ x = σ` independent of `x`), quantum conditional
min-entropy equals classical min-entropy `H_∞(X)`. -/
theorem condMinEntropy_const [Finite X] (p : PMF X) {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    condMinEntropy p (fun _ => σ) = Cslib.Probability.PMF.minEntropy p := by
  apply le_antisymm (condMinEntropy_le_minEntropy p fun _ => hσ)
  rw [le_condMinEntropy_iff p (fun _ => hσ)]
  refine ⟨σ, hσ, fun x => ?_⟩
  rw [Matrix.le_iff, ← sub_smul]
  exact hσ.posSemidef.smul
    (sub_nonneg.mpr (Cslib.Probability.PMF.toReal_apply_le_rpow_neg_minEntropy p x))

/-- A deterministic classical value has zero conditional min-entropy regardless of `E`. -/
@[simp] theorem condMinEntropy_pure [Finite X] (x₀ : X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    condMinEntropy (PMF.pure x₀) ρ = 0 := by
  apply le_antisymm _ (condMinEntropy_nonneg _ hρ)
  exact (condMinEntropy_le_minEntropy _ hρ).trans_eq (Cslib.Probability.PMF.minEntropy_pure x₀)

/-- Equal classical–quantum states have equal `condMinEntropy`. -/
private theorem condMinEntropy_eq_of_classicalQuantumState_eq [DecidableEq X]
    {p q : PMF X} {ρ σ : X → Matrix ι ι ℂ}
    (h : classicalQuantumState p ρ = classicalQuantumState q σ) :
    condMinEntropy p ρ = condMinEntropy q σ := by
  have hblock (x : X) : (p x).toReal • ρ x = (q x).toReal • σ x := by
    ext i j
    have he := congrArg (fun M : Matrix (ι × X) (ι × X) ℂ => M (i, x) (j, x)) h
    simpa only [classicalQuantumState, Matrix.blockDiagonal_apply_eq] using he
  have hset : minEntropyWitnessSet p ρ = minEntropyWitnessSet q σ := by
    ext c
    simp only [minEntropyWitnessSet, Set.mem_ofPred_eq, hblock]
  simp only [condMinEntropy, minEntropyFactor, hset]

end CondMinEntropy

/-! ### Operational guessing probability and strong duality -/

section GuessingProbability

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]

/-- The guessing probability achieved by a POVM `M : POVM X ι` on the classical–quantum state
`classicalQuantumState p ρ`: `∑ x, (p x).toReal * Re Tr(M_x ρ_x)`. -/
noncomputable def guessingProbOf (p : PMF X) (ρ : X → Matrix ι ι ℂ) (M : POVM X ι) : ℝ :=
  ∑ x : X, (p x).toReal * M.densityProb (ρ x) x

/-- Definitional equation for `guessingProbOf`. -/
@[simp] theorem guessingProbOf_eq (p : PMF X) (ρ : X → Matrix ι ι ℂ) (M : POVM X ι) :
    guessingProbOf p ρ M = ∑ x : X, (p x).toReal * M.densityProb (ρ x) x := by rfl

/-- The optimal **guessing probability** `p_guess(X | E)_ρ` over all POVMs `M : POVM X ι`. -/
noncomputable def guessingProb (p : PMF X) (ρ : X → Matrix ι ι ℂ) : ℝ :=
  sSup {r : ℝ | ∃ M : POVM X ι, r = guessingProbOf p ρ M}

/-- Every POVM achieves nonnegative guessing probability on a classical–quantum state. -/
private theorem guessingProbOf_nonneg (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : POVM X ι) :
    0 ≤ guessingProbOf p ρ M :=
  Finset.sum_nonneg fun x _ =>
    mul_nonneg ENNReal.toReal_nonneg (M.densityProb_nonneg (hρ x).posSemidef x)

/-- **Weak duality** between guessing probability and quantum conditional min-entropy:
every POVM achieves guessing probability at most `minEntropyFactor p ρ`. -/
private theorem guessingProbOf_le_minEntropyFactor (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : POVM X ι) :
    guessingProbOf p ρ M ≤ minEntropyFactor p ρ := by
  obtain ⟨σ, hσ, hle⟩ := exists_witness_minEntropyFactor p hρ
  calc guessingProbOf p ρ M
      = ∑ x : X, M.densityProb ((p x).toReal • ρ x) x := by
        refine Finset.sum_congr rfl fun x _ => (M.densityProb_smul (p x).toReal (ρ x) x).symm
    _ ≤ ∑ x : X, M.densityProb (minEntropyFactor p ρ • σ) x := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hnn := (M.posSemidef x).re_trace_mul_nonneg (Matrix.le_iff.mp (hle x))
        rw [RCLike.re_to_complex, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnn
        simp only [POVM.densityProb]
        linarith
    _ = minEntropyFactor p ρ * ∑ x : X, M.densityProb σ x := by
        simp_rw [M.densityProb_smul, ← Finset.mul_sum]
    _ = minEntropyFactor p ρ := by
        rw [M.sum_densityProb, hσ.trace_eq_one, Complex.one_re, mul_one]

/-- Every POVM achieves guessing probability at most `1`. -/
private theorem guessingProbOf_le_one (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : POVM X ι) :
    guessingProbOf p ρ M ≤ 1 :=
  (guessingProbOf_le_minEntropyFactor p hρ M).trans (minEntropyFactor_le_one p hρ)

private theorem bddAbove_guessingProbSet (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    BddAbove {r : ℝ | ∃ M : POVM X ι, r = guessingProbOf p ρ M} := by
  refine ⟨1, ?_⟩
  rintro r ⟨M, rfl⟩
  exact guessingProbOf_le_one p hρ M

private theorem nonempty_guessingProbSet (p : PMF X) (ρ : X → Matrix ι ι ℂ) :
    {r : ℝ | ∃ M : POVM X ι, r = guessingProbOf p ρ M}.Nonempty := by
  classical
  exact ⟨_, POVM.const p.support_nonempty.some, rfl⟩

/-- The optimal guessing probability bounds every POVM's guessing probability from above. -/
theorem guessingProbOf_le_guessingProb (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : POVM X ι) :
    guessingProbOf p ρ M ≤ guessingProb p ρ :=
  le_csSup (bddAbove_guessingProbSet p hρ) ⟨M, rfl⟩

/-- Optimal guessing probability is nonnegative. -/
private theorem guessingProb_nonneg (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    0 ≤ guessingProb p ρ := by
  classical
  let M : POVM X ι := POVM.const p.support_nonempty.some
  exact (guessingProbOf_nonneg p hρ M).trans (guessingProbOf_le_guessingProb p hρ M)

/-- Weak duality: `p_guess(X | E)_ρ ≤ 2^{-H_min(X | E)_ρ}`. -/
private theorem guessingProb_le_rpow_neg_condMinEntropy (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    guessingProb p ρ ≤ (2 : ℝ) ^ (-condMinEntropy p ρ) := by
  rw [rpow_neg_condMinEntropy p hρ]
  refine csSup_le (nonempty_guessingProbSet p ρ) ?_
  rintro r ⟨M, rfl⟩
  exact guessingProbOf_le_minEntropyFactor p hρ M

/-- Real Riesz representation for a continuous real linear functional on `ι → ι → ℂ`,
symmetrized to a Hermitian matrix representing `g` on all Hermitian inputs. -/
private noncomputable def rieszHerm (g : (ι → ι → ℂ) →ₗ[ℝ] ℝ) : Matrix ι ι ℂ :=
  fun i j =>
    (((g (Matrix.single j i (1 : ℂ)) + g (Matrix.single i j (1 : ℂ))) / 2 : ℝ) : ℂ) +
      Complex.I *
        (((g (Matrix.single i j Complex.I) - g (Matrix.single j i Complex.I)) / 2 : ℝ) : ℂ)

omit [Fintype ι] in
private theorem rieszHerm_isHermitian (g : (ι → ι → ℂ) →ₗ[ℝ] ℝ) :
    (rieszHerm g).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, rieszHerm, star_add, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  apply Complex.ext <;> simp <;> ring

private theorem rieszHerm_re_trace_eq (g : (ι → ι → ℂ) →ₗ[ℝ] ℝ) {B : ι → ι → ℂ}
    (hB : (Matrix.of B).IsHermitian) :
    (rieszHerm g * Matrix.of B).trace.re = g B := by
  have hB_sym (i j : ι) : B j i = star (B i j) := by
    have h := congrFun (congrFun hB.eq j) i
    simpa only [conjTranspose_apply, Matrix.of_apply] using h.symm
  have hB_re (i j : ι) : (B j i).re = (B i j).re := by
    rw [hB_sym, Complex.star_def, Complex.conj_re]
  have hB_im (i j : ι) : (B j i).im = -(B i j).im := by
    rw [hB_sym, Complex.star_def, Complex.conj_im]
  let E1 (i j : ι) : ι → ι → ℂ := fun a b => Matrix.single i j (1 : ℂ) a b
  let EI (i j : ι) : ι → ι → ℂ := fun a b => Matrix.single i j Complex.I a b
  have hB_decomp : B =
      ∑ i : ι, ∑ j : ι, ((B i j).re • E1 i j + (B i j).im • EI i j) := by
    funext a b
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, E1, EI, Matrix.single_apply]
    rw [Finset.sum_eq_single a
      (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [hi]) (by simp)]
    rw [Finset.sum_eq_single b (fun j _ hj => by simp [hj]) (by simp)]
    simp only [and_self, ite_true, Complex.real_smul, mul_one]
    exact (Complex.re_add_im (B a b)).symm
  have hgB : g B = ∑ i : ι, ∑ j : ι, ((B i j).re * g (E1 i j) + (B i j).im * g (EI i j)) := by
    conv_lhs => rw [hB_decomp]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
  rw [hgB]
  have htr : (rieszHerm g * Matrix.of B).trace.re = ∑ i : ι, ∑ j : ι,
      ((B i j).re * ((g (E1 i j) + g (E1 j i)) / 2) -
        (B i j).im * ((g (EI j i) - g (EI i j)) / 2)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, rieszHerm,
      Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, one_mul, zero_add, add_zero,
      Complex.add_im, Complex.mul_im]
    ring
  rw [htr]
  have hswap1 : ∑ i : ι, ∑ j : ι, (B i j).re * g (E1 j i) =
      ∑ i : ι, ∑ j : ι, (B i j).re * g (E1 i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hB_re]
  have hswap2 : ∑ i : ι, ∑ j : ι, (B i j).im * g (EI j i) =
      -∑ i : ι, ∑ j : ι, (B i j).im * g (EI i j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hB_im]
    ring
  have hsplit : (∑ i : ι, ∑ j : ι,
      ((B i j).re * ((g (E1 i j) + g (E1 j i)) / 2) -
        (B i j).im * ((g (EI j i) - g (EI i j)) / 2))) =
      (∑ i : ι, ∑ j : ι, (B i j).re * g (E1 i j)) / 2 +
      (∑ i : ι, ∑ j : ι, (B i j).re * g (E1 j i)) / 2 -
      (∑ i : ι, ∑ j : ι, (B i j).im * g (EI j i)) / 2 +
      (∑ i : ι, ∑ j : ι, (B i j).im * g (EI i j)) / 2 := by
    have hterm (i j : ι) :
        (B i j).re * ((g (E1 i j) + g (E1 j i)) / 2) -
          (B i j).im * ((g (EI j i) - g (EI i j)) / 2) =
        (B i j).re * g (E1 i j) / 2 + (B i j).re * g (E1 j i) / 2 -
          (B i j).im * g (EI j i) / 2 + (B i j).im * g (EI i j) / 2 := by ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [hsplit, hswap1, hswap2]
  have hadd : ∑ i : ι, ∑ j : ι, ((B i j).re * g (E1 i j) + (B i j).im * g (EI i j)) =
      (∑ i : ι, ∑ j : ι, (B i j).re * g (E1 i j)) +
        ∑ i : ι, ∑ j : ι, (B i j).im * g (EI i j) := by
    simp only [Finset.sum_add_distrib]
  rw [hadd]
  ring

omit [DecidableEq ι] [Fintype X] in
/-- Helper: an unnormalized PSD upper bound `Y` with `Re Tr(Y) ≤ t` (`t > 0`) implies
`t ∈ minEntropyWitnessSet p ρ`. -/
private theorem mem_minEntropyWitnessSet_of_posSemidef_le (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) {t : ℝ} (ht : 0 < t)
    {Y : Matrix ι ι ℂ} (hY : Y.PosSemidef) (htr : Y.trace.re ≤ t)
    (hle : ∀ x, (p x).toReal • ρ x ≤ Y) :
    t ∈ minEntropyWitnessSet p ρ := by
  classical
  have hι : Nonempty ι := nonempty_of_isDensityMatrix (hρ p.support_nonempty.some)
  have hcard_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let r : ℝ := t - Y.trace.re
  have hr : 0 ≤ r := sub_nonneg.mpr htr
  let Y' : Matrix ι ι ℂ := Y + (r / Fintype.card ι) • (1 : Matrix ι ι ℂ)
  have hY'_psd : Y'.PosSemidef := hY.add (Matrix.PosSemidef.one.smul (div_nonneg hr hcard_pos.le))
  have hY'_tr : Y'.trace = (t : ℂ) := by
    have hY_tr : ((Y.trace.re : ℝ) : ℂ) = Y.trace := hY.isHermitian.ofReal_re_trace
    have htr1 : Y'.trace = Y.trace + ((r / Fintype.card ι : ℝ) : ℂ) * (Fintype.card ι : ℂ) := by
      simp only [Y', Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Complex.real_smul]
    rw [htr1, ← hY_tr]
    have hne : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
    dsimp only [r]
    push_cast
    field_simp [hne]
    ring
  let σ : Matrix ι ι ℂ := t⁻¹ • Y'
  have hσ : IsDensityMatrix σ := by
    refine ⟨hY'_psd.smul (inv_nonneg.mpr ht.le), ?_⟩
    rw [Matrix.trace_smul, hY'_tr, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne',
      Complex.ofReal_one]
  refine ⟨ht, σ, hσ, fun x => (hle x).trans ?_⟩
  have hts : t • σ = Y' := by
    dsimp only [σ]
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [hts, Matrix.le_iff]
  simpa only [Y', add_sub_cancel_left] using
    Matrix.PosSemidef.one.smul (div_nonneg hr hcard_pos.le)

/-- **Strong duality (König–Renner–Schaffner 2009; locator not verified)**:
the optimal POVM guessing probability equals `2^{-H_min(X | E)_ρ}` for every finite-dimensional
classical–quantum state. Proved via finite-dimensional Hahn–Banach separation on the closed
convex set of tuples dominated by a bounded-trace positive semidefinite matrix. -/
theorem guessingProb_eq_rpow_neg_condMinEntropy (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    guessingProb p ρ = (2 : ℝ) ^ (-condMinEntropy p ρ) := by
  classical
  apply le_antisymm (guessingProb_le_rpow_neg_condMinEntropy p hρ)
  rw [rpow_neg_condMinEntropy p hρ]
  by_contra hlt
  push Not at hlt
  set cStar := minEntropyFactor p ρ
  set t : ℝ := (guessingProb p ρ + cStar) / 2 with ht_def
  have hg_nn : 0 ≤ guessingProb p ρ := guessingProb_nonneg p hρ
  have hcStar_pos : 0 < cStar := minEntropyFactor_pos p hρ
  have ht_pos : 0 < t := by linarith
  have ht_lt : t < cStar := by linarith
  have ht_gt : guessingProb p ρ < t := by linarith
  let K : Set (X → ι → ι → ℂ) :=
    {B | ∃ Y : ι → ι → ℂ, (Matrix.of Y).PosSemidef ∧ (Matrix.of Y).trace.re ≤ t ∧
      ∀ x, Matrix.of (B x) ≤ Matrix.of Y}
  have hK_conv : Convex ℝ K := by
    rintro B₁ ⟨Y₁, hY₁, ht₁, hle₁⟩ B₂ ⟨Y₂, hY₂, ht₂, hle₂⟩ a b ha hb hab
    refine ⟨a • Y₁ + b • Y₂, (hY₁.smul ha).add (hY₂.smul hb), ?_, fun x => ?_⟩
    · have htr : (Matrix.of (a • Y₁ + b • Y₂)).trace.re =
          a * (Matrix.of Y₁).trace.re + b * (Matrix.of Y₂).trace.re := by
        change (a • Matrix.of Y₁ + b • Matrix.of Y₂).trace.re = _
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re,
          Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
      rw [htr]
      nlinarith
    · rw [Matrix.le_iff]
      have heq : Matrix.of (a • Y₁ + b • Y₂) - Matrix.of ((a • B₁ + b • B₂) x) =
          a • (Matrix.of Y₁ - Matrix.of (B₁ x)) + b • (Matrix.of Y₂ - Matrix.of (B₂ x)) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
          Pi.add_apply, Pi.smul_apply, Complex.real_smul]
        ring
      rw [heq]
      exact ((Matrix.le_iff.mp (hle₁ x)).smul ha).add ((Matrix.le_iff.mp (hle₂ x)).smul hb)
  have hK_closed : IsClosed K := by
    rw [← isSeqClosed_iff_isClosed]
    intro Bn B hBn hlim
    choose Yn hYn_psd hYn_tr hYn_le using hBn
    obtain ⟨Y, ⟨hY_psd, hY_tr⟩, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_posSemidef_re_trace_le t).tendsto_subseq (x := Yn) (fun n => ⟨hYn_psd n, hYn_tr n⟩)
    refine ⟨Y, hY_psd, hY_tr, fun x => ?_⟩
    rw [Matrix.le_iff]
    have hBx : Filter.Tendsto (fun n => Bn (φ n) x) Filter.atTop (nhds (B x)) :=
      ((continuous_apply x).tendsto B).comp (hlim.comp hφ_mono.tendsto_atTop)
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto (hφ_lim.sub hBx)
      (Filter.Eventually.of_forall fun n => Matrix.le_iff.mp (hYn_le (φ n) x))
  let A : X → ι → ι → ℂ := fun x i j => ((p x).toReal • ρ x) i j
  have hA_not : A ∉ K := by
    rintro ⟨Y, hY_psd, hY_tr, hY_le⟩
    have hmem : t ∈ minEntropyWitnessSet p ρ :=
      mem_minEntropyWitnessSet_of_posSemidef_le p hρ ht_pos hY_psd hY_tr hY_le
    exact ht_lt.not_ge (csInf_le (bddBelow_minEntropyWitnessSet p hρ) hmem)
  obtain ⟨f, u, hfu_lt, hfu_gt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hA_not
  let coord (x : X) : (ι → ι → ℂ) →ₗ[ℝ] ℝ :=
    f.toLinearMap.comp (LinearMap.single ℝ (fun _ : X => ι → ι → ℂ) x)
  let H (x : X) : Matrix ι ι ℂ := rieszHerm (coord x)
  have hH_herm (x : X) : (H x).IsHermitian := rieszHerm_isHermitian (coord x)
  have hf_eq (B : X → ι → ι → ℂ) (hB : ∀ x, (Matrix.of (B x)).IsHermitian) :
      f B = ∑ x : X, (H x * Matrix.of (B x)).trace.re := by
    have hdecomp : B = ∑ x : X, LinearMap.single ℝ (fun _ : X => ι → ι → ℂ) x (B x) := by
      funext x
      simp only [Finset.sum_apply, LinearMap.single_apply]
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp only [Pi.single_eq_same]
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => (rieszHerm_re_trace_eq (coord x) (hB x)).symm
  have h0_mem : (0 : X → ι → ι → ℂ) ∈ K := by
    refine ⟨0, Matrix.PosSemidef.zero, ?_, fun _ => le_rfl⟩
    simp only [Matrix.of_zero, Matrix.trace_zero, Complex.zero_re]
    exact ht_pos.le
  have hu_pos : 0 < u := by
    have h0 := hfu_lt 0 h0_mem
    rwa [map_zero] at h0
  have hH_psd (x₀ : X) : (H x₀).PosSemidef := by
    refine Matrix.PosSemidef.of_re_dotProduct_mulVec_nonneg (hH_herm x₀) fun v => ?_
    by_contra hneg
    push Not at hneg
    let P : Matrix ι ι ℂ := pureState (WithLp.toLp 2 v)
    have hP_psd : P.PosSemidef := posSemidef_pureState _
    have htrP : (H x₀ * P).trace.re = (star v ⬝ᵥ (H x₀ *ᵥ v)).re := by
      dsimp only [P]
      rw [trace_mul_pureState]
    have hnegP : (H x₀ * P).trace.re < 0 := htrP.symm ▸ hneg
    let r : ℝ := (u + 1) / (-(H x₀ * P).trace.re)
    have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
    let Pf : ι → ι → ℂ := fun i j => P i j
    let B : X → ι → ι → ℂ := fun x => if x = x₀ then -(r • Pf) else 0
    have hB_mem : B ∈ K := by
      refine ⟨0, Matrix.PosSemidef.zero, ?_, fun x => ?_⟩
      · simp only [Matrix.of_zero, Matrix.trace_zero, Complex.zero_re]
        exact ht_pos.le
      · rw [Matrix.le_iff]
        by_cases hx : x = x₀
        · have hBx : Matrix.of (B x) = -(r • P) := by
            ext i j
            simp only [B, hx, ite_true, Matrix.of_apply, Pi.neg_apply, Pi.smul_apply, Pf,
              Matrix.neg_apply, Matrix.smul_apply]
          rw [Matrix.of_zero, hBx, zero_sub, neg_neg]
          exact hP_psd.smul hr_pos.le
        · have hBx : Matrix.of (B x) = 0 := by
            ext i j
            simp only [B, hx, ite_false, Matrix.of_apply, Pi.zero_apply, Matrix.zero_apply]
          rw [Matrix.of_zero, hBx, sub_self]
          exact Matrix.PosSemidef.zero
    have hB_herm (x : X) : (Matrix.of (B x)).IsHermitian := by
      by_cases hx : x = x₀
      · have hBx : Matrix.of (B x) = -(r • P) := by
          ext i j
          simp only [B, hx, ite_true, Matrix.of_apply, Pi.neg_apply, Pi.smul_apply, Pf,
            Matrix.neg_apply, Matrix.smul_apply]
        rw [hBx]
        exact (hP_psd.isHermitian.smul (IsSelfAdjoint.all r)).neg
      · have hBx : Matrix.of (B x) = 0 := by
          ext i j
          simp only [B, hx, ite_false, Matrix.of_apply, Pi.zero_apply, Matrix.zero_apply]
        rw [hBx]
        exact isHermitian_zero
    have hfB : f B = -r * (H x₀ * P).trace.re := by
      rw [hf_eq B hB_herm, Finset.sum_eq_single x₀
        (fun y _ hy => by
          have hBy : Matrix.of (B y) = 0 := by
            ext i j
            simp only [B, hy, ite_false, Matrix.of_apply, Pi.zero_apply, Matrix.zero_apply]
          rw [hBy, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]) (by simp)]
      have hBx0 : Matrix.of (B x₀) = -(r • P) := by
        ext i j
        simp only [B, ite_true, Matrix.of_apply, Pi.neg_apply, Pi.smul_apply, Pf,
          Matrix.neg_apply, Matrix.smul_apply]
      rw [hBx0, Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul,
        Complex.neg_re, Complex.smul_re, smul_eq_mul]
      ring
    have hlt_u : f B < u := hfu_lt B hB_mem
    rw [hfB] at hlt_u
    have heval : -r * (H x₀ * P).trace.re = u + 1 := by
      dsimp only [r]
      have hne : -(H x₀ * P).trace.re ≠ 0 := by linarith
      calc -((u + 1) / -(H x₀ * P).trace.re) * (H x₀ * P).trace.re
          = (u + 1) / -(H x₀ * P).trace.re * -(H x₀ * P).trace.re := by ring
        _ = u + 1 := div_mul_cancel₀ (u + 1) hne
    linarith
  let S : Matrix ι ι ℂ := ∑ x : X, H x
  have hS_herm : S.IsHermitian := by
    simpa only [S, Matrix.IsHermitian, Matrix.conjTranspose_sum] using
      Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => (hH_herm x).eq
  have hS_le : S ≤ (u / t) • (1 : Matrix ι ι ℂ) := by
    rw [hS_herm.le_smul_one_iff_eigenvalues_le]
    intro k
    let v : EuclideanSpace ℂ ι := hS_herm.eigenvectorBasis k
    have hv_norm : ‖v‖ = 1 := hS_herm.eigenvectorBasis.orthonormal.1 k
    let Y : Matrix ι ι ℂ := t • pureState v
    have hY_psd : Y.PosSemidef := (posSemidef_pureState v).smul ht_pos.le
    have hY_tr : Y.trace.re ≤ t := by
      simp only [Y, Matrix.trace_smul, trace_pureState, hv_norm, one_pow, Complex.ofReal_one,
        Complex.real_smul, mul_one, Complex.ofReal_re, le_refl]
    let Yf : ι → ι → ℂ := fun i j => Y i j
    let B : X → ι → ι → ℂ := fun _ => Yf
    have hB_mem : B ∈ K := ⟨Yf, hY_psd, hY_tr, fun _ => le_rfl⟩
    have hfB_lt : f B < u := hfu_lt B hB_mem
    have hfB_eq : f B = t * hS_herm.eigenvalues k := by
      rw [hf_eq B fun _ => hY_psd.isHermitian]
      calc (∑ x : X, (H x * Y).trace.re)
          = (S * Y).trace.re := by
            simp only [S, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        _ = t * (S * pureState v).trace.re := by
            simp only [Y, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
        _ = t * (star v.ofLp ⬝ᵥ (S *ᵥ v.ofLp)).re := by
            rw [trace_mul_pureState]
        _ = t * hS_herm.eigenvalues k := by
            have heig : S *ᵥ v.ofLp = (hS_herm.eigenvalues k : ℂ) • v.ofLp :=
              hS_herm.mulVec_eigenvectorBasis k
            have hvv : (star v.ofLp ⬝ᵥ v.ofLp).re = 1 := by
              have hre := Matrix.re_star_dotProduct_self v.ofLp
              rw [RCLike.re_to_complex, ← EuclideanSpace.norm_sq_eq, hv_norm, one_pow] at hre
              exact hre
            rw [heig, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hvv, mul_one]
    rw [hfB_eq] at hfB_lt
    exact ((lt_div_iff₀' ht_pos).mpr hfB_lt).le
  let x₀ : X := p.support_nonempty.some
  let Slack : Matrix ι ι ℂ := 1 - (t / u) • S
  have hSlack_psd : Slack.PosSemidef := by
    have htu_pos : 0 < t / u := div_pos ht_pos hu_pos
    have hmul_one : (t / u) * (u / t) = 1 := by field_simp [ht_pos.ne', hu_pos.ne']
    have hrew : Slack = (t / u) • ((u / t) • (1 : Matrix ι ι ℂ) - S) := by
      dsimp only [Slack]
      rw [smul_sub, smul_smul, hmul_one, one_smul]
    rw [hrew]
    exact (Matrix.le_iff.mp hS_le).smul htu_pos.le
  let M : POVM X ι :=
    { effect x := (t / u) • H x + if x = x₀ then Slack else 0
      posSemidef x := by
        refine ((hH_psd x).smul (div_pos ht_pos hu_pos).le).add ?_
        split_ifs
        · exact hSlack_psd
        · exact Matrix.PosSemidef.zero
      sum_effect := by
        rw [Finset.sum_add_distrib, ← Finset.smul_sum]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        change (t / u) • S + (1 - (t / u) • S) = 1
        abel }
  have hA_herm (x : X) : (Matrix.of (A x)).IsHermitian :=
    ((hρ x).posSemidef.smul ENNReal.toReal_nonneg).isHermitian
  have hM_ge : t < guessingProbOf p ρ M := by
    have hslack_nn : 0 ≤ (Slack * ((p x₀).toReal • ρ x₀)).trace.re := by
      simpa only [RCLike.re_to_complex] using
        hSlack_psd.re_trace_mul_nonneg ((hρ x₀).posSemidef.smul ENNReal.toReal_nonneg)
    have hM_eq : guessingProbOf p ρ M =
        (t / u) * f A + (Slack * ((p x₀).toReal • ρ x₀)).trace.re := by
      rw [hf_eq A hA_herm, Finset.mul_sum]
      have hterm (x : X) : (p x).toReal * M.densityProb (ρ x) x =
          (t / u) * (H x * ((p x).toReal • ρ x)).trace.re +
            if x = x₀ then (Slack * ((p x₀).toReal • ρ x₀)).trace.re else 0 := by
        rw [← M.densityProb_smul, POVM.densityProb]
        change (((t / u) • H x + if x = x₀ then Slack else 0) * ((p x).toReal • ρ x)).trace.re = _
        rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.smul_mul, Matrix.trace_smul,
          Complex.smul_re, smul_eq_mul]
        congr 1
        split_ifs with hx
        · subst hx
          rfl
        · simp only [Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
      unfold guessingProbOf
      rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    rw [hM_eq]
    have htu_fA : t < (t / u) * f A := by
      have h1 : (t / u) * u < (t / u) * f A :=
        mul_lt_mul_of_pos_left hfu_gt (div_pos ht_pos hu_pos)
      rwa [div_mul_cancel₀ t hu_pos.ne'] at h1
    linarith
  have hM_le : guessingProbOf p ρ M ≤ guessingProb p ρ := guessingProbOf_le_guessingProb p hρ M
  linarith

/-- Operational formula `H_min(X | E)_ρ = -log₂ (p_guess(X | E)_ρ)`
(König–Renner–Schaffner 2009; locator not verified). -/
theorem condMinEntropy_eq_neg_logb_guessingProb (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    condMinEntropy p ρ = -Real.logb 2 (guessingProb p ρ) := by
  rw [guessingProb_eq_rpow_neg_condMinEntropy p hρ, rpow_neg_condMinEntropy p hρ, condMinEntropy]

/-- When the quantum side information perfectly encodes `X` in an orthonormal basis
(`ρ x = |x⟩⟨x|`), guessing probability is `1`. -/
private theorem guessingProb_ket [DecidableEq X] (p : PMF X) :
    guessingProb p (fun x : X => pureState (ket x)) = 1 := by
  have hρ : ∀ x : X, IsDensityMatrix (pureState (ket x)) :=
    fun x => isDensityMatrix_pureState (norm_ket x)
  apply le_antisymm
  · exact (guessingProb_le_rpow_neg_condMinEntropy p hρ).trans
      ((rpow_neg_condMinEntropy p hρ).le.trans (minEntropyFactor_le_one p hρ))
  · have hbasis : guessingProbOf p (fun x : X => pureState (ket x)) POVM.basis = 1 := by
      unfold guessingProbOf
      have hterm (x : X) : (p x).toReal * POVM.basis.densityProb (pureState (ket x)) x =
          (p x).toReal := by
        simp only [POVM.densityProb_pureState, POVM.prob_basis, ket_apply, ite_true, norm_one,
          one_pow, mul_one]
      rw [Finset.sum_congr rfl fun x _ => hterm x]
      exact Cslib.Probability.PMF.sum_toReal p
    exact hbasis ▸ guessingProbOf_le_guessingProb p hρ POVM.basis

/-- Perfectly correlated orthogonal basis states yield zero quantum conditional min-entropy. -/
theorem condMinEntropy_ket [DecidableEq X] (p : PMF X) :
    condMinEntropy p (fun x : X => pureState (ket x)) = 0 := by
  have hρ : ∀ x : X, IsDensityMatrix (pureState (ket x)) :=
    fun x => isDensityMatrix_pureState (norm_ket x)
  rw [condMinEntropy_eq_neg_logb_guessingProb p hρ, guessingProb_ket, Real.logb_one, neg_zero]

end GuessingProbability

/-! ### Data-processing inequality under CPTP Kraus channels -/

section DataProcessing

variable {ι ι' α X : Type*} [Fintype ι]

/-- Kraus channels commute with real scalar multiplication. -/
private theorem kraus_smul (s : Finset α) (K : α → Matrix ι' ι ℂ) (c : ℝ)
    (A : Matrix ι ι ℂ) :
    ∑ j ∈ s, K j * (c • A) * (K j)ᴴ = c • ∑ j ∈ s, K j * A * (K j)ᴴ := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Kraus channels are monotone in the Loewner order. -/
private theorem kraus_mono (s : Finset α) (K : α → Matrix ι' ι ℂ) {A B : Matrix ι ι ℂ}
    (h : A ≤ B) :
    ∑ j ∈ s, K j * A * (K j)ᴴ ≤ ∑ j ∈ s, K j * B * (K j)ᴴ := by
  rw [Matrix.le_iff]
  have hsub : (∑ j ∈ s, K j * B * (K j)ᴴ) - (∑ j ∈ s, K j * A * (K j)ᴴ) =
      ∑ j ∈ s, K j * (B - A) * (K j)ᴴ := by
    simp only [← Finset.sum_sub_distrib, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact Matrix.posSemidef_sum s fun j _ => (Matrix.le_iff.mp h).mul_mul_conjTranspose_same (K j)

/-- A CPTP Kraus family (`∑ j ∈ s, (K j)ᴴ * K j = 1`) maps density matrices to density matrices. -/
private theorem isDensityMatrix_kraus [Fintype ι'] [DecidableEq ι] (s : Finset α)
    (K : α → Matrix ι' ι ℂ) (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (∑ j ∈ s, K j * ρ * (K j)ᴴ) := by
  refine ⟨Matrix.posSemidef_sum s fun j _ => hρ.posSemidef.mul_mul_conjTranspose_same (K j), ?_⟩
  simp only [Matrix.trace_sum]
  have hcyc : ∀ j ∈ s, (K j * ρ * (K j)ᴴ).trace = ((K j)ᴴ * K j * ρ).trace := fun j _ => by
    rw [Matrix.trace_mul_cycle]
  rw [Finset.sum_congr rfl hcyc, ← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul,
    hρ.trace_eq_one]

/-- **Data-processing inequality for quantum conditional min-entropy**: local CPTP Kraus
processing on Eve's register `E` cannot decrease `H_min(X | E)_ρ`. -/
theorem condMinEntropy_le_krausApply [Fintype ι'] [DecidableEq ι] [Finite X] (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) (s : Finset α)
    (K : α → Matrix ι' ι ℂ) (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1) :
    condMinEntropy p ρ ≤ condMinEntropy p (fun x => ∑ j ∈ s, K j * ρ x * (K j)ᴴ) := by
  have hKρ : ∀ x, IsDensityMatrix (∑ j ∈ s, K j * ρ x * (K j)ᴴ) :=
    fun x => isDensityMatrix_kraus s K hK (hρ x)
  rw [le_condMinEntropy_iff p hKρ, rpow_neg_condMinEntropy p hρ]
  obtain ⟨σ, hσ, hle⟩ := exists_witness_minEntropyFactor p hρ
  refine ⟨∑ j ∈ s, K j * σ * (K j)ᴴ, isDensityMatrix_kraus s K hK hσ, fun x => ?_⟩
  rw [← kraus_smul, ← kraus_smul]
  exact kraus_mono s K (hle x)

end DataProcessing

/-! ### Classical leakage and side-information chain rules -/

section ChainRule

variable {ι X Z : Type*} [Fintype ι] [Fintype Z] [DecidableEq Z]

/-- Augmenting Eve's quantum state `ρ x` with a deterministic classical leakage value
`f x : Z` encoded in the computational basis: `ρ x ⊗ |f x⟩⟨f x|`. -/
@[expose] noncomputable def leakState (f : X → Z) (ρ : X → Matrix ι ι ℂ) (x : X) :
    Matrix (ι × Z) (ι × Z) ℂ :=
  ρ x ⊗ₖ pureState (ket (f x))

/-- Augmenting a family of density matrices with a classical leakage register yields density
matrices. -/
theorem isDensityMatrix_leakState (f : X → Z) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (x : X) :
    IsDensityMatrix (leakState f ρ x) :=
  (hρ x).kronecker (isDensityMatrix_pureState (norm_ket (f x)))

omit [Fintype Z] in
/-- Any computational basis projector `|z⟩⟨z|` is bounded above by the identity matrix `1`. -/
private theorem pureState_ket_le_one (z : Z) :
    pureState (ket z) ≤ (1 : Matrix Z Z ℂ) := by
  rw [Matrix.le_iff]
  have hdiag : (1 : Matrix Z Z ℂ) - pureState (ket z) =
      Matrix.diagonal fun z' : Z => if z' = z then (0 : ℂ) else 1 := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.one_apply, pureState_apply, ket_apply,
      Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      by_cases haz : a = z <;> simp [haz]
    · by_cases haz : a = z
      · subst haz
        simp [hab, Ne.symm hab]
      · simp [hab, haz]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro z'
  split_ifs <;> norm_num

/-- **Chain rule for deterministic classical leakage**: revealing a classical register `f : X → Z`
to Eve reduces quantum conditional min-entropy by at most `log₂ |Z|`. -/
theorem condMinEntropy_leakage_ge [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (f : X → Z) :
    condMinEntropy p ρ - Real.logb 2 (Fintype.card Z) ≤ condMinEntropy p (leakState f ρ) := by
  have hZ : Nonempty Z := ⟨f p.support_nonempty.some⟩
  have hZ_pos : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hleak := isDensityMatrix_leakState f hρ
  rw [le_condMinEntropy_iff p hleak]
  obtain ⟨σ, hσ, hle⟩ := exists_witness_minEntropyFactor p hρ
  let τ : Matrix Z Z ℂ := (Fintype.card Z : ℂ)⁻¹ • (1 : Matrix Z Z ℂ)
  have hτ : IsDensityMatrix τ := isDensityMatrix_invCard_smul_one
  refine ⟨σ ⊗ₖ τ, hσ.kronecker hτ, fun x => ?_⟩
  have hrpow : (2 : ℝ) ^ (-(condMinEntropy p ρ - Real.logb 2 (Fintype.card Z))) =
      minEntropyFactor p ρ * Fintype.card Z := by
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add two_pos,
      Real.rpow_logb two_pos (by norm_num) hZ_pos, rpow_neg_condMinEntropy p hρ, mul_comm]
  rw [hrpow]
  have hscale : (minEntropyFactor p ρ * Fintype.card Z) • (σ ⊗ₖ τ) =
      (minEntropyFactor p ρ • σ) ⊗ₖ (1 : Matrix Z Z ℂ) := by
    ext ⟨i, z₁⟩ ⟨j, z₂⟩
    simp only [τ, Matrix.smul_apply, kroneckerMap_apply, Complex.real_smul, smul_eq_mul]
    have hZ_ne : (Fintype.card Z : ℂ) ≠ 0 := by exact_mod_cast hZ_pos.ne'
    push_cast
    field_simp [hZ_ne]
  rw [hscale, leakState, Matrix.le_iff]
  have hsplit : (minEntropyFactor p ρ • σ) ⊗ₖ (1 : Matrix Z Z ℂ) -
      (p x).toReal • (ρ x ⊗ₖ pureState (ket (f x))) =
      (minEntropyFactor p ρ • σ - (p x).toReal • ρ x) ⊗ₖ pureState (ket (f x)) +
      (minEntropyFactor p ρ • σ) ⊗ₖ ((1 : Matrix Z Z ℂ) - pureState (ket (f x))) := by
    ext ⟨i, z₁⟩ ⟨j, z₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
      Complex.real_smul]
    ring
  rw [hsplit]
  exact ((Matrix.le_iff.mp (hle x)).kronecker (posSemidef_pureState _)).add
    ((hσ.posSemidef.smul (minEntropyFactor_pos p hρ).le).kronecker
      (Matrix.le_iff.mp (pureState_ket_le_one (f x))))

/-- Conditional quantum state on `E × Z` given `X`, for a joint classical–quantum state
`p : PMF (X × Z)` and `ρ : X × Z → Matrix ι ι ℂ`. -/
@[expose] noncomputable def classicalSideInfoState (p : PMF (X × Z))
    (ρ : X × Z → Matrix ι ι ℂ) (x : X) : Matrix (ι × Z) (ι × Z) ℂ :=
  classicalQuantumState (Cslib.Probability.PMF.conditionalSnd p x) (fun z => ρ (x, z))

/-- `classicalSideInfoState` consists of density matrices. -/
theorem isDensityMatrix_classicalSideInfoState (p : PMF (X × Z))
    {ρ : X × Z → Matrix ι ι ℂ} (hρ : ∀ xz, IsDensityMatrix (ρ xz)) (x : X) :
    IsDensityMatrix (classicalSideInfoState p ρ x) :=
  isDensityMatrix_classicalQuantumState _ fun z => hρ (x, z)

/-- **General classical side-information chain rule**: conditioning on an arbitrary (possibly
correlated or randomized) classical register `Z` alongside `E` reduces `H_min(X | E)` by at most
`log₂ |Z|`: `H_min(X | E Z) ≥ H_min(X | E) - log₂ |Z|`. -/
theorem condMinEntropy_classical_side_info_ge [Finite X] (p : PMF (X × Z))
    {ρ : X × Z → Matrix ι ι ℂ} (hρ : ∀ xz, IsDensityMatrix (ρ xz)) :
    condMinEntropy (p.map Prod.fst) (quantumMarginalGiven p ρ) - Real.logb 2 (Fintype.card Z) ≤
      condMinEntropy (p.map Prod.fst) (classicalSideInfoState p ρ) := by
  have hZ : Nonempty Z := ⟨p.support_nonempty.some.2⟩
  have hZ_pos : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hmarg := isDensityMatrix_quantumMarginalGiven p hρ
  have hside := isDensityMatrix_classicalSideInfoState p hρ
  rw [le_condMinEntropy_iff (p.map Prod.fst) hside]
  obtain ⟨σ, hσ, hle⟩ := exists_witness_minEntropyFactor (p.map Prod.fst) hmarg
  let τ : Matrix Z Z ℂ := (Fintype.card Z : ℂ)⁻¹ • (1 : Matrix Z Z ℂ)
  have hτ : IsDensityMatrix τ := isDensityMatrix_invCard_smul_one
  refine ⟨σ ⊗ₖ τ, hσ.kronecker hτ, fun x => ?_⟩
  have hrpow : (2 : ℝ) ^ (-(condMinEntropy (p.map Prod.fst) (quantumMarginalGiven p ρ) -
      Real.logb 2 (Fintype.card Z))) =
      minEntropyFactor (p.map Prod.fst) (quantumMarginalGiven p ρ) * Fintype.card Z := by
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add two_pos,
      Real.rpow_logb two_pos (by norm_num) hZ_pos,
      rpow_neg_condMinEntropy (p.map Prod.fst) hmarg, mul_comm]
  rw [hrpow]
  have hscale : (minEntropyFactor (p.map Prod.fst) (quantumMarginalGiven p ρ) * Fintype.card Z) •
      (σ ⊗ₖ τ) =
      Matrix.blockDiagonal (fun _ : Z =>
        minEntropyFactor (p.map Prod.fst) (quantumMarginalGiven p ρ) • σ) := by
    ext ⟨i, z₁⟩ ⟨j, z₂⟩
    simp only [τ, Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply,
      Matrix.blockDiagonal_apply, Complex.real_smul, smul_eq_mul]
    have hZ_ne : (Fintype.card Z : ℂ) ≠ 0 := by exact_mod_cast hZ_pos.ne'
    by_cases hz : z₁ = z₂
    · subst hz
      simp only [ite_true]
      push_cast
      field_simp [hZ_ne]
    · simp only [hz, ite_false, mul_zero]
  have hlhs : ((p.map Prod.fst) x).toReal • classicalSideInfoState p ρ x =
      Matrix.blockDiagonal (fun z : Z => (p (x, z)).toReal • ρ (x, z)) := by
    rw [classicalSideInfoState, classicalQuantumState, ← Matrix.blockDiagonal_smul]
    congr 1
    funext z
    change ((p.map Prod.fst) x).toReal •
      ((Cslib.Probability.PMF.conditionalSnd p x z).toReal • ρ (x, z)) = _
    rw [smul_smul, ← ENNReal.toReal_mul, Cslib.Probability.PMF.marginal_mul_conditionalSnd]
  rw [hlhs, hscale]
  refine Matrix.blockDiagonal_mono fun z => ?_
  have hblock_le : (p (x, z)).toReal • ρ (x, z) ≤
      ((p.map Prod.fst) x).toReal • quantumMarginalGiven p ρ x := by
    rw [smul_quantumMarginalGiven p ρ x, Matrix.le_iff]
    have hsub : (∑ z' : Z, (p (x, z')).toReal • ρ (x, z')) - (p (x, z)).toReal • ρ (x, z) =
        ∑ z' ∈ Finset.univ.erase z, (p (x, z')).toReal • ρ (x, z') := by
      rw [← Finset.add_sum_erase Finset.univ (fun z' => (p (x, z')).toReal • ρ (x, z'))
        (Finset.mem_univ z), add_sub_cancel_left]
    rw [hsub]
    exact Matrix.posSemidef_sum _ fun z' _ => (hρ (x, z')).posSemidef.smul ENNReal.toReal_nonneg
  exact hblock_le.trans (hle x)

end ChainRule

/-! ### ε-Smooth quantum conditional min-entropy -/

section SmoothMinEntropy

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

/-- The set of conditional min-entropies achieved by normalized classical–quantum states
`(p', ρ')` within trace distance `ε` of `classicalQuantumState p ρ`. -/
private def smoothMinEntropySet (ε : ℝ) (p : PMF X) (ρ : X → Matrix ι ι ℂ) : Set ℝ :=
  {h : ℝ | ∃ (p' : PMF X) (ρ' : X → Matrix ι ι ℂ),
    (∀ x, IsDensityMatrix (ρ' x)) ∧
    traceDistance (classicalQuantumState p ρ) (classicalQuantumState p' ρ') ≤ ε ∧
    h = condMinEntropy p' ρ'}

/-- The **ε-smooth quantum conditional min-entropy** `H_min^ε(X | E)_ρ` (in bits), defined as
the supremum of `condMinEntropy p' ρ'` over all normalized classical–quantum states within
trace distance `ε` of `classicalQuantumState p ρ` (Renner 2005; locator not verified). -/
noncomputable def smoothMinEntropy (ε : ℝ) (p : PMF X) (ρ : X → Matrix ι ι ℂ) : ℝ :=
  sSup (smoothMinEntropySet ε p ρ)

/-- The smoothing ball is nonempty whenever `0 ≤ ε`. -/
private theorem condMinEntropy_mem_smoothMinEntropySet {ε : ℝ} (hε : 0 ≤ ε) (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    condMinEntropy p ρ ∈ smoothMinEntropySet ε p ρ :=
  ⟨p, ρ, hρ, by simpa only [traceDistance_self] using hε, rfl⟩

/-- Every element of `smoothMinEntropySet` is bounded above by `log₂ |X|`. -/
private theorem bddAbove_smoothMinEntropySet (ε : ℝ) (p : PMF X) (ρ : X → Matrix ι ι ℂ) :
    BddAbove (smoothMinEntropySet ε p ρ) :=
  ⟨Real.logb 2 (Fintype.card X), by
    rintro h ⟨p', ρ', hρ', _, rfl⟩
    exact condMinEntropy_le_logb_card p' hρ'⟩

/-- Any normalized classical–quantum state `(p', ρ')` within trace distance `ε` of `(p, ρ)`
yields a lower bound `H_min(X | E)_{ρ'} ≤ H_min^ε(X | E)_ρ`. -/
theorem condMinEntropy_le_smoothMinEntropy_of_traceDistance_le {ε : ℝ} {p p' : PMF X}
    {ρ ρ' : X → Matrix ι ι ℂ} (hρ' : ∀ x, IsDensityMatrix (ρ' x))
    (hd : traceDistance (classicalQuantumState p ρ) (classicalQuantumState p' ρ') ≤ ε) :
    condMinEntropy p' ρ' ≤ smoothMinEntropy ε p ρ :=
  le_csSup (bddAbove_smoothMinEntropySet ε p ρ) ⟨p', ρ', hρ', hd, rfl⟩

/-- Smooth conditional min-entropy is at least the unsmooth conditional min-entropy for `0 ≤ ε`. -/
theorem condMinEntropy_le_smoothMinEntropy {ε : ℝ} (hε : 0 ≤ ε) (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    condMinEntropy p ρ ≤ smoothMinEntropy ε p ρ :=
  condMinEntropy_le_smoothMinEntropy_of_traceDistance_le hρ
    (by simpa only [traceDistance_self] using hε)

/-- Approximation witness for `smoothMinEntropy`: for every `h' < H_min^ε(X | E)_ρ`, there is a
normalized classical–quantum state `(p', ρ')` within trace distance `ε` of `(p, ρ)` whose
conditional min-entropy strictly exceeds `h'`. -/
theorem exists_lt_smoothMinEntropy {ε : ℝ} (hε : 0 ≤ ε) (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) {h' : ℝ} (hh' : h' < smoothMinEntropy ε p ρ) :
    ∃ (p' : PMF X) (ρ' : X → Matrix ι ι ℂ),
      (∀ x, IsDensityMatrix (ρ' x)) ∧
      traceDistance (classicalQuantumState p ρ) (classicalQuantumState p' ρ') ≤ ε ∧
      h' < condMinEntropy p' ρ' := by
  obtain ⟨h, ⟨p', ρ', hρ', hd, rfl⟩, hh_gt⟩ :=
    exists_lt_of_lt_csSup ⟨_, condMinEntropy_mem_smoothMinEntropySet hε p hρ⟩ hh'
  exact ⟨p', ρ', hρ', hd, hh_gt⟩

/-- Monotonicity of smooth conditional min-entropy in the smoothing radius `ε`. -/
theorem smoothMinEntropy_mono {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    smoothMinEntropy ε₁ p ρ ≤ smoothMinEntropy ε₂ p ρ :=
  csSup_le_csSup (bddAbove_smoothMinEntropySet ε₂ p ρ)
    ⟨_, condMinEntropy_mem_smoothMinEntropySet hε₁ p hρ⟩
    (fun _ ⟨p', ρ', hρ', hd, hh⟩ => ⟨p', ρ', hρ', hd.trans hε, hh⟩)

/-- Zero smoothing recovers exact conditional min-entropy: `H_min^0(X | E)_ρ = H_min(X | E)_ρ`. -/
@[simp] theorem smoothMinEntropy_zero (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    smoothMinEntropy 0 p ρ = condMinEntropy p ρ := by
  apply le_antisymm _ (condMinEntropy_le_smoothMinEntropy le_rfl p hρ)
  refine csSup_le ⟨_, condMinEntropy_mem_smoothMinEntropySet le_rfl p hρ⟩ ?_
  rintro h ⟨p', ρ', _, hd, rfl⟩
  have h0 : traceDistance (classicalQuantumState p ρ) (classicalQuantumState p' ρ') = 0 :=
    le_antisymm hd (traceDistance_nonneg _ _)
  have heq : classicalQuantumState p ρ = classicalQuantumState p' ρ' :=
    (traceDistance_eq_zero_iff _ _).mp h0
  exact (condMinEntropy_eq_of_classicalQuantumState_eq heq).ge

/-- **Data-processing inequality for smooth min-entropy**: local CPTP Kraus processing on `E`
cannot decrease `H_min^ε(X | E)_ρ`. -/
theorem smoothMinEntropy_le_krausApply {ι' α : Type*} [Fintype ι'] [DecidableEq ι']
    {ε : ℝ} (hε : 0 ≤ ε) (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (s : Finset α) (K : α → Matrix ι' ι ℂ)
    (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1) :
    smoothMinEntropy ε p ρ ≤
      smoothMinEntropy ε p (fun x => ∑ j ∈ s, K j * ρ x * (K j)ᴴ) := by
  refine csSup_le ⟨_, condMinEntropy_mem_smoothMinEntropySet hε p hρ⟩ ?_
  rintro h ⟨p', ρ', hρ', hd, rfl⟩
  have hKρ' : ∀ x, IsDensityMatrix (∑ j ∈ s, K j * ρ' x * (K j)ᴴ) :=
    fun x => isDensityMatrix_kraus s K hK (hρ' x)
  have hd' : traceDistance (classicalQuantumState p (fun x => ∑ j ∈ s, K j * ρ x * (K j)ᴴ))
      (classicalQuantumState p' (fun x => ∑ j ∈ s, K j * ρ' x * (K j)ᴴ)) ≤ ε := by
    rw [traceDistance_classicalQuantumState] at hd ⊢
    refine (Finset.sum_le_sum fun x _ => ?_).trans hd
    rw [← kraus_smul, ← kraus_smul]
    exact traceDistance_kraus_le s K hK _ _
  exact (condMinEntropy_le_krausApply p' hρ' s K hK).trans
    (condMinEntropy_le_smoothMinEntropy_of_traceDistance_le hKρ' hd')

/-- **Smooth chain rule for deterministic classical leakage**: revealing `f : X → Z` reduces
ε-smooth min-entropy by at most `log₂ |Z|` without increasing the smoothing parameter `ε`. -/
theorem smoothMinEntropy_leakage_ge {Z : Type*} [Fintype Z] [DecidableEq Z]
    {ε : ℝ} (hε : 0 ≤ ε) (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (f : X → Z) :
    smoothMinEntropy ε p ρ - Real.logb 2 (Fintype.card Z) ≤
      smoothMinEntropy ε p (leakState f ρ) := by
  rw [sub_le_iff_le_add]
  refine csSup_le ⟨_, condMinEntropy_mem_smoothMinEntropySet hε p hρ⟩ ?_
  rintro h ⟨p', ρ', hρ', hd, rfl⟩
  rw [← sub_le_iff_le_add]
  have hd_leak : traceDistance (classicalQuantumState p (leakState f ρ))
      (classicalQuantumState p' (leakState f ρ')) ≤ ε := by
    rw [traceDistance_classicalQuantumState] at hd ⊢
    have hterm (x : X) : traceDistance ((p x).toReal • leakState f ρ x)
        ((p' x).toReal • leakState f ρ' x) =
        traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) := by
      have h1 (r : ℝ) (M : Matrix ι ι ℂ) :
          r • (M ⊗ₖ pureState (ket (f x))) = (r • M) ⊗ₖ pureState (ket (f x)) := by
        ext ⟨i, z₁⟩ ⟨j, z₂⟩
        simp only [Matrix.smul_apply, kroneckerMap_apply, Complex.real_smul, mul_assoc]
      simp only [leakState, h1]
      exact traceDistance_kronecker_pureState_ket _ _ (f x)
    rw [Finset.sum_congr rfl fun x _ => hterm x]
    exact hd
  exact (condMinEntropy_leakage_ge p' hρ' f).trans
    (le_csSup (bddAbove_smoothMinEntropySet ε p (leakState f ρ))
      ⟨p', leakState f ρ', isDensityMatrix_leakState f hρ', hd_leak, rfl⟩)

end SmoothMinEntropy

/-! ### Inline boundary and non-commuting witnesses -/

/-- Witness: uniform independent classical–quantum state on `Fin 4` has `H_min = 2`. -/
private example :
    condMinEntropy (Cslib.Probability.PMF.uniformOfFintype (Fin 4))
      (fun _ => pureState (ket (0 : Fin 2))) = 2 := by
  rw [condMinEntropy_const _ (isDensityMatrix_pureState (norm_ket (0 : Fin 2))),
    Cslib.Probability.PMF.minEntropy_uniformOfFintype, Fintype.card_fin]
  have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  norm_num

/-- Witness: non-commuting qubit side information (`|0⟩⟨0|` vs `|+⟩⟨+|` on a uniform bit) has
optimal guessing probability at least `3 / 4 > 1 / 2` (and hence `H_min < 1`), witnessed by the
computational-basis measurement. -/
private example :
    let p : PMF Bool := Cslib.Probability.PMF.uniformOfFintype Bool
    let ρ : Bool → Matrix (Fin 2) (Fin 2) ℂ :=
      fun b => if b then (1 / 2 : ℝ) • pureState (WithLp.toLp 2 ![(1 : ℂ), 1])
        else pureState (ket (0 : Fin 2))
    (3 / 4 : ℝ) ≤ guessingProb p ρ ∧ condMinEntropy p ρ < 1 := by
  intro p ρ
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hρ_dm : ∀ b, IsDensityMatrix (ρ b) := fun b => by
    cases b
    · exact isDensityMatrix_pureState (norm_ket (0 : Fin 2))
    · refine ⟨(posSemidef_pureState _).smul (by norm_num), ?_⟩
      simp only [ρ, ite_true, Matrix.trace_smul, trace_pureState, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul]
      norm_num
  have hp : ∀ b : Bool, (p b).toReal = 1 / 2 := fun _ => by
    simp only [p, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    norm_num
  let M : POVM Bool (Fin 2) :=
    { effect b := pureState (ket (if b then (1 : Fin 2) else 0))
      posSemidef b := posSemidef_pureState _
      sum_effect := by
        rw [Fintype.sum_bool]
        ext i j
        revert i j
        simp only [Fin.forall_fin_two, Matrix.add_apply, Matrix.one_apply, pureState_apply,
          ket_apply, h01, h01.symm, Bool.false_eq_true, ite_true, ite_false, star_zero, star_one,
          mul_zero, mul_one, add_zero, zero_add, and_self] }
  have hge : (3 / 4 : ℝ) ≤ guessingProb p ρ := by
    have hM : guessingProbOf p ρ M = 3 / 4 := by
      simp only [guessingProbOf, Fintype.sum_bool, hp, M, POVM.densityProb, ρ, ite_true, ite_false,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two,
        pureState_apply, ket_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h01, star_zero,
        star_one, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, Complex.real_smul,
        Complex.add_re, Complex.ofReal_re, Complex.zero_re]
      norm_num
    exact hM ▸ guessingProbOf_le_guessingProb p hρ_dm M
  have hlt_one : condMinEntropy p ρ < 1 := by
    rw [condMinEntropy_eq_neg_logb_guessingProb p hρ_dm]
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (by linarith : (1 / 2 : ℝ) < guessingProb p ρ)
    have hhalf : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    linarith
  exact ⟨hge, hlt_one⟩

/-- Witness: non-commuting qubit side information (`|0⟩⟨0|` vs `|+⟩⟨+|` on a uniform bit) has
optimal guessing probability at most `15 / 17 < 1` (and hence `0 < H_min`), witnessed by an
explicit rational density matrix `σ`. -/
private example :
    let p : PMF Bool := Cslib.Probability.PMF.uniformOfFintype Bool
    let ρ : Bool → Matrix (Fin 2) (Fin 2) ℂ :=
      fun b => if b then (1 / 2 : ℝ) • pureState (WithLp.toLp 2 ![(1 : ℂ), 1])
        else pureState (ket (0 : Fin 2))
    guessingProb p ρ ≤ 15 / 17 ∧ 0 < condMinEntropy p ρ := by
  intro p ρ
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hρ_dm : ∀ b, IsDensityMatrix (ρ b) := fun b => by
    cases b
    · exact isDensityMatrix_pureState (norm_ket (0 : Fin 2))
    · refine ⟨(posSemidef_pureState _).smul (by norm_num), ?_⟩
      simp only [ρ, ite_true, Matrix.trace_smul, trace_pureState, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul]
      norm_num
  have hp : ∀ b : Bool, (p b).toReal = 1 / 2 := fun _ => by
    simp only [p, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    norm_num
  let σ : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 / 30 : ℝ) • pureState (WithLp.toLp 2 ![(2 : ℂ), 3]) +
      (17 / 30 : ℝ) • pureState (ket (0 : Fin 2))
  have hσ_dm : IsDensityMatrix σ := by
    refine ⟨((posSemidef_pureState _).smul (by norm_num)).add
      ((posSemidef_pureState _).smul (by norm_num)), ?_⟩
    simp only [σ, Matrix.trace_add, Matrix.trace_smul, trace_pureState, norm_ket,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.real_smul]
    norm_num
  have hlog : -Real.logb 2 (15 / 17 : ℝ) ≤ condMinEntropy p ρ := by
    rw [le_condMinEntropy_iff p hρ_dm, neg_neg,
      Real.rpow_logb two_pos (by norm_num) (by norm_num : (0 : ℝ) < 15 / 17)]
    refine ⟨σ, hσ_dm, fun b => ?_⟩
    rw [hp b, Matrix.le_iff]
    cases b
    · have heq : (15 / 17 : ℝ) • σ - (1 / 2 : ℝ) • ρ false =
          (1 / 34 : ℝ) • pureState (WithLp.toLp 2 ![(2 : ℂ), 3]) := by
        ext i j
        revert i j
        simp only [Fin.forall_fin_two, σ, ρ, ite_false, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, pureState_apply, ket_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          h01.symm, ite_true, star_zero, star_one, star_ofNat, Complex.real_smul]
        norm_num
      exact heq ▸ (posSemidef_pureState _).smul (by norm_num)
    · have heq : (15 / 17 : ℝ) • σ - (1 / 2 : ℝ) • ρ true =
          (1 / 68 : ℝ) • pureState (WithLp.toLp 2 ![(5 : ℂ), -1]) := by
        ext i j
        revert i j
        simp only [Fin.forall_fin_two, σ, ρ, ite_true, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, pureState_apply, ket_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          h01.symm, ite_false, star_zero, star_one, star_neg, star_ofNat, Complex.real_smul]
        norm_num
      exact heq ▸ (posSemidef_pureState _).smul (by norm_num)
  refine ⟨?_, by
    linarith [Real.logb_neg (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 15 / 17) (by norm_num)]⟩
  rw [guessingProb_eq_rpow_neg_condMinEntropy p hρ_dm]
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hlog)
  rwa [neg_neg, Real.rpow_logb two_pos (by norm_num) (by norm_num : (0 : ℝ) < 15 / 17)] at hpow

end Cslib.Crypto.Quantum.Information
