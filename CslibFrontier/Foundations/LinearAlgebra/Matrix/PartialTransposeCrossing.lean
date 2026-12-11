/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choi, Partial-Transpose, and Realignment Crossing-Rank Barriers

This module formalizes the standalone linear-algebraic, spectral, and positive-semidefinite
theory of two-cut matrix transpose decompositions via bipartite partial transposition and
Choi–Liouville realignment.

## Overview

Given dimensions `dX, dY` and rank budgets `RA, RB`, an asymmetric two-cut transpose
decomposition writes the matrix transpose map `M ↦ Mᵀ` on `dY × dX` matrices as the sum of
`RA` two-sided multiplications `U α * M * V α` and `RB` rank-one trace projections
`tr(Q βᵀ * M) • P β`.

1. **Operators and the naive `SWAP` partial-transpose barrier:**
   `partialTransposeRight` transposes the second tensor factor of a bipartite matrix
   (`(Z^{T₂})_{(i,j),(i',j')} = Z_{(i,j'),(i',j)}`), and `realign` performs Choi–Liouville
   realignment (`realign Z (a,c) (b,e) = Z (a,b) (c,e)`). Because
   `partialTransposeRight (swapMatrix K ι) = vec(1) * vec(1)ᵀ` has rank `1` for every nonempty
   `ι`, the naive equation `SWAP = Z^{T₂} + W` collapses to rank `1` with `W = 0`.
2. **Exact algebraic triality:**
   Over any field `K`, an asymmetric `(RA, RB)` transpose split (`HasTransposeSplit`) is
   equivalent to:
   - the partial-transpose identity `1 = X + partialTransposeRight Y` with
     `X.rank ≤ RA`, `Y.rank ≤ RB` (`HasPartialTransposeSplit`),
   - for `dX = dY = d`, the realignment equation `swapMatrix K (Fin d) = X' + realign Z`
     with `X'.rank ≤ RA`, `Z.rank ≤ RB` (`HasRealignSwapSplit`), and
   - the elementary-operator residual rank bound
     `finrank K (range (M ↦ Mᵀ - ∑ α, U α * M * V α)) ≤ RB`.
3. **Exact all-field `RA ≤ 1` lower bound and tightness:**
   Over every field `K` (of arbitrary characteristic), if `RA ≤ 1` then `d.choose 2 ≤ RB`,
   proved by reducing `U` to a diagonal matrix and showing that the kernel of
   `M ↦ Mᵀ - D * M * W` has trivial intersection with strictly upper-triangular matrices.
   Conversely, `HasTransposeSplit R d d 1 (d.choose 2)` holds over every commutative ring `R`.
4. **Frobenius and operator-norm (Schatten-`∞`) lower bounds over `ℝ` and `ℂ`:**
   For any `X + partialTransposeRight Y = 1` over `[RCLike 𝕜]` with `X.rank ≤ RA`, `Y.rank ≤ RB`:
   - `dX * dY ≤ RA * opNorm X + RB * opNorm Y ≤ max RA RB * (opNorm X + opNorm Y)`,
   - `(dX * dY) ^ 2 ≤ (RA + RB) * (frobSq X + frobSq Y)`, with equality (for `0 < dX, dY`)
     iff `X` and `Y` are `((dX * dY) / (RA + RB))` times Hermitian orthogonal projectors of
     ranks `RA` and `RB`.
5. **Real, complex, and unscaled-integer PSD crossing sandwich:**
   Restricting `X, Y` to positive-semidefinite matrices locks the PSD crossing rank between
   bilinear sum-of-squares composition rank (`minBilinearSosRank`, after
   [HrubesWigdersonYehudayoff2010], §1):
   `minBilinearSosRank ℝ d ≤ 2 * minPsdCrossingRank ℝ d`,
   `minPsdCrossingRank ℝ d ≤ minBilinearSosRank ℝ d`,
   `minBilinearSosRank ℝ d ≤ 4 * minPsdCrossingRank ℂ d`, and
   `minPsdCrossingRank ℂ d ≤ minBilinearSosRank ℝ d`.
   Over `ℤ`, any unscaled integer outer-square crossing decomposition
   `∑ u_α u_αᵀ + (∑ p_β p_βᵀ)^{T₂} = 1` (`IsIntPsdCrossingDecomp d RA RB`, strictly narrower
   than arbitrary integer-entry or rational-scaled integer PSD splits) yields an integer
   bilinear sum-of-squares decomposition of size `RA + RB`, hence
   `minBilinearSosRank ℤ d ≤ RA + RB`.
6. **Exact saturation witnesses:**
   Explicit orthogonal outer-product families saturate both the Frobenius and operator-norm
   bounds at `(2, 2; 1, 1)` (also proving `minPsdCrossingRank ℝ 2 = 1` and
   `minBilinearSosRank ℝ 2 = 2`), quaternion `(4, 4; 4, 4)` (`frobSq X + frobSq Y = 32`), and
   Koszul `(4, 6; 4, 4)` (`frobSq X + frobSq Y = 72`).

## Main definitions

* `Cslib.Matrix.PartialTransposeCrossing.partialTransposeRight`,
  `Cslib.Matrix.PartialTransposeCrossing.partialTransposeLeft`: right- and left-factor partial
  transposes.
* `Cslib.Matrix.PartialTransposeCrossing.realign`: Choi–Liouville realignment.
* `Cslib.Matrix.PartialTransposeCrossing.swapMatrix`: bipartite swap matrix.
* `Cslib.Matrix.PartialTransposeCrossing.vecMat`: row-major matrix vectorization.
* `Cslib.Matrix.PartialTransposeCrossing.TransposeSplit`,
  `Cslib.Matrix.PartialTransposeCrossing.HasTransposeSplit`,
  `Cslib.Matrix.PartialTransposeCrossing.HasPartialTransposeSplit`,
  `Cslib.Matrix.PartialTransposeCrossing.HasRealignSwapSplit`: the three crossing-split forms.
* `Cslib.Matrix.PartialTransposeCrossing.transposeResidual`: elementary-operator residual map.
* `Cslib.Matrix.PartialTransposeCrossing.frobSq`,
  `Cslib.Matrix.PartialTransposeCrossing.opNorm`: squared Frobenius norm and Euclidean operator
  norm.
* `Cslib.Matrix.PartialTransposeCrossing.IsBilinearSosDecomp`,
  `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank`: bilinear sum-of-squares rank.
* `Cslib.Matrix.PartialTransposeCrossing.IsPsdCrossingDecomp`,
  `Cslib.Matrix.PartialTransposeCrossing.minPsdCrossingRank`,
  `Cslib.Matrix.PartialTransposeCrossing.IsIntPsdCrossingDecomp`: real/complex PSD and unscaled
  integer outer-square crossing decompositions.

## Main results

* `Cslib.Matrix.PartialTransposeCrossing.rank_partialTransposeRight_swapMatrix`:
  the partial transpose of `SWAP` has rank `1`.
* `Cslib.Matrix.PartialTransposeCrossing.hasPartialTransposeSplit_iff_hasTransposeSplit`,
  `Cslib.Matrix.PartialTransposeCrossing.hasPartialTransposeSplit_iff_hasRealignSwapSplit`,
  `Cslib.Matrix.PartialTransposeCrossing.hasTransposeSplit_iff_exists_residual_finrank_le`:
  exact algebraic equivalence among all four crossing-rank formulations.
* `Cslib.Matrix.PartialTransposeCrossing.choose_two_le_of_hasTransposeSplit_le_one`,
  `Cslib.Matrix.PartialTransposeCrossing.hasTransposeSplit_one_choose_two`:
  exact all-field `RA ≤ 1 → d.choose 2 ≤ RB` lower bound and all-ring tightness.
* `Cslib.Matrix.PartialTransposeCrossing.mul_le_max_mul_opNorm_add`,
  `Cslib.Matrix.PartialTransposeCrossing.sq_mul_le_add_mul_frobSq_add`,
  `Cslib.Matrix.PartialTransposeCrossing.sq_mul_eq_add_mul_frobSq_add_iff`:
  operator-norm and Frobenius lower bounds with exact projector-saturation characterization.
* `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank_le_two_mul_minPsdCrossingRank_real`,
  `Cslib.Matrix.PartialTransposeCrossing.minPsdCrossingRank_real_le_minBilinearSosRank`,
  `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank_le_four_mul_minPsdCrossingRank_complex`,
  `Cslib.Matrix.PartialTransposeCrossing.minPsdCrossingRank_complex_le_minBilinearSosRank`,
  `Cslib.Matrix.PartialTransposeCrossing.isBilinearSosDecomp_of_isIntPsdCrossingDecomp`,
  `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank_int_le_of_isIntPsdCrossingDecomp`:
  real, complex, and unscaled-integer PSD-to-SoS crossing bounds.

## References

* [P. Hrubeš, A. Wigderson, and A. Yehudayoff, *Non-commutative Circuits and the Sum-of-Squares
  Problem*][HrubesWigdersonYehudayoff2010], §1
-/

public section

namespace Cslib.Matrix.PartialTransposeCrossing

open Finset
open scoped BigOperators ComplexOrder Kronecker _root_.Matrix

/-! ### Section 1: Partial transpose, realignment, swap matrix, and rank-1 barrier -/

section Operators

variable {ι κ R : Type*}

/-- Right-factor partial transpose of a bipartite matrix:
`(partialTransposeRight Z) (i, j) (i', j') = Z (i, j') (i', j)`. -/
@[expose] def partialTransposeRight (Z : Matrix (ι × κ) (ι × κ) R) :
    Matrix (ι × κ) (ι × κ) R :=
  Matrix.of fun p q => Z (p.1, q.2) (q.1, p.2)

/-- Left-factor partial transpose of a bipartite matrix:
`(partialTransposeLeft Z) (i, j) (i', j') = Z (i', j) (i, j')`. -/
@[expose] def partialTransposeLeft (Z : Matrix (ι × κ) (ι × κ) R) :
    Matrix (ι × κ) (ι × κ) R :=
  Matrix.of fun p q => Z (q.1, p.2) (p.1, q.2)

/-- Choi–Liouville realignment of a bipartite matrix:
`(realign Z) (a, c) (b, e) = Z (a, b) (c, e)`. -/
@[expose] def realign (Z : Matrix (κ × ι) (ι × κ) R) :
    Matrix (κ × ι) (ι × κ) R :=
  Matrix.of fun p q => Z (p.1, q.1) (p.2, q.2)

/-- Bipartite swap matrix on `ι × ι`:
`swapMatrix R ι (i, j) (i', j') = 1` iff `i = j' ∧ j = i'`. -/
@[expose] def swapMatrix (R : Type*) [Zero R] [One R] (ι : Type*) [DecidableEq ι] :
    Matrix (ι × ι) (ι × ι) R :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Row-major vectorization of a matrix `A : Matrix ι κ R` into `(ι × κ) → R`. -/
@[expose] def vecMat (A : Matrix ι κ R) : (ι × κ) → R :=
  fun p => A p.1 p.2

@[simp] theorem partialTransposeRight_apply (Z : Matrix (ι × κ) (ι × κ) R)
    (p q : ι × κ) :
    partialTransposeRight Z p q = Z (p.1, q.2) (q.1, p.2) := rfl

@[simp] theorem partialTransposeLeft_apply (Z : Matrix (ι × κ) (ι × κ) R)
    (p q : ι × κ) :
    partialTransposeLeft Z p q = Z (q.1, p.2) (p.1, q.2) := rfl

theorem partialTransposeLeft_eq_transpose_partialTransposeRight (Z : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeLeft Z = (partialTransposeRight Z)ᵀ := rfl

theorem partialTransposeRight_kronecker [Mul R] (A : Matrix ι ι R) (B : Matrix κ κ R) :
    partialTransposeRight (A ⊗ₖ B) = A ⊗ₖ Bᵀ := rfl

@[simp] theorem partialTransposeLeft_sub [Sub R] (A B : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeLeft (A - B) = partialTransposeLeft A - partialTransposeLeft B := rfl

@[simp] theorem partialTransposeLeft_smul {S : Type*} [SMul S R] (c : S)
    (A : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeLeft (c • A) = c • partialTransposeLeft A := rfl

theorem partialTransposeLeft_sum {α : Type*} [AddCommMonoid R] (s : Finset α)
    (f : α → Matrix (ι × κ) (ι × κ) R) :
    partialTransposeLeft (∑ a ∈ s, f a) = ∑ a ∈ s, partialTransposeLeft (f a) := by
  ext p q; simp only [partialTransposeLeft_apply, Matrix.sum_apply]

@[simp] theorem realign_apply (Z : Matrix (κ × ι) (ι × κ) R)
    (p : κ × ι) (q : ι × κ) :
    realign Z p q = Z (p.1, q.1) (p.2, q.2) := rfl

@[simp] theorem swapMatrix_apply [Zero R] [One R] [DecidableEq ι] (p q : ι × ι) :
    swapMatrix R ι p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := rfl

@[simp] theorem vecMat_apply (A : Matrix ι κ R) (p : ι × κ) :
    vecMat A p = A p.1 p.2 := rfl

@[simp] theorem partialTransposeRight_partialTransposeRight (Z : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (partialTransposeRight Z) = Z := by
  ext p q
  rfl

theorem partialTransposeRight_involutive :
    Function.Involutive (partialTransposeRight (ι := ι) (κ := κ) (R := R)) :=
  partialTransposeRight_partialTransposeRight

@[simp] theorem realign_realign (Z : Matrix (κ × ι) (ι × κ) R) :
    realign (realign Z) = Z := by
  ext p q
  rfl

theorem realign_involutive :
    Function.Involutive (realign (ι := ι) (κ := κ) (R := R)) :=
  realign_realign

@[simp] theorem partialTransposeRight_zero [Zero R] :
    partialTransposeRight (0 : Matrix (ι × κ) (ι × κ) R) = 0 := rfl

@[simp] theorem partialTransposeRight_add [Add R] (A B : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (A + B) = partialTransposeRight A + partialTransposeRight B := rfl

@[simp] theorem partialTransposeRight_sub [Sub R] (A B : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (A - B) = partialTransposeRight A - partialTransposeRight B := rfl

@[simp] theorem partialTransposeRight_neg [Neg R] (A : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (-A) = -partialTransposeRight A := rfl

@[simp] theorem partialTransposeRight_smul {S : Type*} [SMul S R] (c : S)
    (A : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (c • A) = c • partialTransposeRight A := rfl

theorem partialTransposeRight_sum {α : Type*} [AddCommMonoid R] (s : Finset α)
    (f : α → Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (∑ a ∈ s, f a) = ∑ a ∈ s, partialTransposeRight (f a) := by
  ext p q
  simp only [partialTransposeRight_apply, Matrix.sum_apply]

@[simp] theorem partialTransposeRight_one [Zero R] [One R] [DecidableEq ι] [DecidableEq κ] :
    partialTransposeRight (1 : Matrix (ι × κ) (ι × κ) R) = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [partialTransposeRight_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj, eq_comm]

@[simp] theorem partialTransposeLeft_one [Zero R] [One R] [DecidableEq ι] [DecidableEq κ] :
    partialTransposeLeft (1 : Matrix (ι × κ) (ι × κ) R) = 1 := by
  rw [partialTransposeLeft_eq_transpose_partialTransposeRight, partialTransposeRight_one,
    Matrix.transpose_one]

theorem partialTransposeRight_trace [Fintype ι] [Fintype κ] [AddCommMonoid R]
    (Z : Matrix (ι × κ) (ι × κ) R) :
    (partialTransposeRight Z).trace = Z.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTransposeRight_apply]

theorem partialTransposeRight_transpose (Z : Matrix (ι × κ) (ι × κ) R) :
    (partialTransposeRight Z)ᵀ = partialTransposeRight Zᵀ := rfl

theorem partialTransposeRight_conjTranspose [Star R] (Z : Matrix (ι × κ) (ι × κ) R) :
    (partialTransposeRight Z)ᴴ = partialTransposeRight Zᴴ := rfl

theorem isHermitian_partialTransposeRight [Star R] {Z : Matrix (ι × κ) (ι × κ) R}
    (hZ : Z.IsHermitian) : (partialTransposeRight Z).IsHermitian := by
  rw [Matrix.IsHermitian, partialTransposeRight_conjTranspose, hZ.eq]

@[simp] theorem realign_zero [Zero R] :
    realign (0 : Matrix (κ × ι) (ι × κ) R) = 0 := rfl

@[simp] theorem realign_add [Add R] (A B : Matrix (κ × ι) (ι × κ) R) :
    realign (A + B) = realign A + realign B := rfl

@[simp] theorem realign_sub [Sub R] (A B : Matrix (κ × ι) (ι × κ) R) :
    realign (A - B) = realign A - realign B := rfl

@[simp] theorem realign_neg [Neg R] (A : Matrix (κ × ι) (ι × κ) R) :
    realign (-A) = -realign A := rfl

@[simp] theorem realign_smul {S : Type*} [SMul S R] (c : S)
    (A : Matrix (κ × ι) (ι × κ) R) :
    realign (c • A) = c • realign A := rfl

theorem realign_sum {α : Type*} [AddCommMonoid R] (s : Finset α)
    (f : α → Matrix (κ × ι) (ι × κ) R) :
    realign (∑ a ∈ s, f a) = ∑ a ∈ s, realign (f a) := by
  ext p q
  simp only [realign_apply, Matrix.sum_apply]

theorem swapMatrix_transpose [Zero R] [One R] [DecidableEq ι] :
    (swapMatrix R ι)ᵀ = swapMatrix R ι := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.transpose_apply, swapMatrix_apply]
  by_cases h1 : i = j' <;> by_cases h2 : j = i' <;> simp [h1, h2, eq_comm]

theorem swapMatrix_conjTranspose [NonAssocSemiring R] [StarRing R] [DecidableEq ι] :
    (swapMatrix R ι)ᴴ = swapMatrix R ι := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.conjTranspose_apply, swapMatrix_apply]
  by_cases h1 : i = j' <;> by_cases h2 : j = i' <;> simp [h1, h2, eq_comm]

theorem swapMatrix_mul_self [Semiring R] [Fintype ι] [DecidableEq ι] :
    swapMatrix R ι * swapMatrix R ι = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, swapMatrix_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single (b, a)]
  · simp only [and_self, ↓reduceIte, one_mul, and_comm]
  · intro q _ hq
    have hne : ¬ (a = q.2 ∧ b = q.1) := fun ⟨h1, h2⟩ => hq (Prod.ext h2.symm h1.symm)
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The partial transpose of `SWAP` is the rank-one outer product `vec(1) * vec(1)ᵀ`. -/
theorem partialTransposeRight_swapMatrix_eq_vecMulVec_one [Semiring R] [DecidableEq ι] :
    partialTransposeRight (swapMatrix R ι) =
      Matrix.vecMulVec (vecMat (1 : Matrix ι ι R)) (vecMat (1 : Matrix ι ι R)) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [partialTransposeRight_apply, swapMatrix_apply, Matrix.vecMulVec_apply,
    vecMat_apply, Matrix.one_apply]
  by_cases hi : i = j <;> by_cases hj : i' = j' <;> simp [hi, hj, eq_comm]

/-- Sum of `r` outer products has matrix rank at most `r`. -/
private theorem rank_sum_vecMulVec_le {m n K : Type*} [Finite n] [Field K] {r : ℕ}
    (u : Fin r → m → K) (v : Fin r → n → K) :
    (∑ α : Fin r, Matrix.vecMulVec (u α) (v α)).rank ≤ r := by
  cases nonempty_fintype n
  have hfac : (∑ α : Fin r, Matrix.vecMulVec (u α) (v α)) =
      Matrix.of (fun i (α : Fin r) => u α i) * Matrix.of (fun (α : Fin r) j => v α j) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans (by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width
      (Matrix.of (fun i (α : Fin r) => u α i)))

/-- Rank of a nonzero outer product `vecMulVec u v` over a field is `1`. -/
private theorem rank_vecMulVec_of_ne_zero {m n K : Type*} [Finite n] [Field K]
    {u : m → K} {v : n → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    (Matrix.vecMulVec u v).rank = 1 := by
  classical
  cases nonempty_fintype n
  have hle : (Matrix.vecMulVec u v).rank ≤ 1 := by
    have h1 := rank_sum_vecMulVec_le (fun _ : Fin 1 => u) (fun _ : Fin 1 => v)
    simpa only [Finset.univ_unique, Finset.sum_singleton] using h1
  have hne : Matrix.vecMulVec u v ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    intro h0
    have hij := congrArg (fun M : Matrix m n K => M i j) h0
    simp only [Matrix.vecMulVec_apply, Matrix.zero_apply, mul_eq_zero] at hij
    exact hij.elim hi hj
  have hpos : 0 < (Matrix.vecMulVec u v).rank :=
    Nat.pos_of_ne_zero fun h0 => hne (Matrix.rank_eq_zero_iff.mp h0)
  omega

/-- **Rank-1 partial-transpose barrier for `SWAP`**: for any nonempty finite index type `ι`
and any field `K`, `partialTransposeRight (swapMatrix K ι)` has matrix rank `1`. -/
theorem rank_partialTransposeRight_swapMatrix {K : Type*} [Field K]
    [Finite ι] [DecidableEq ι] [Nonempty ι] :
    (partialTransposeRight (swapMatrix K ι)).rank = 1 := by
  rw [partialTransposeRight_swapMatrix_eq_vecMulVec_one]
  have hne : vecMat (1 : Matrix ι ι K) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    intro h
    have hi := congrFun h (i, i)
    simp only [vecMat_apply, Matrix.one_apply_eq, Pi.zero_apply, one_ne_zero] at hi
  exact rank_vecMulVec_of_ne_zero hne hne

/-- The naive partial-transpose decomposition `SWAP = Z^{T₂} + W` collapses to `rank Z = 1`
and `W = 0` for every dimension `d ≥ 1` and every field `K`. -/
theorem exists_swapMatrix_eq_partialTransposeRight_rank_one {K : Type*} [Field K]
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ Z : Matrix (Fin d × Fin d) (Fin d × Fin d) K,
      Z.rank = 1 ∧ swapMatrix K (Fin d) = partialTransposeRight Z := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨partialTransposeRight (swapMatrix K (Fin d)),
    rank_partialTransposeRight_swapMatrix, ?_⟩
  rw [partialTransposeRight_partialTransposeRight]

end Operators

/-! ### Section 2: Standalone transpose split and exact algebraic triality -/

section Triality

/-- Explicit witness for an asymmetric `(RA, RB)` two-cut transpose decomposition:
`Mᵀ = ∑ α, leftMat α * M * rightMat α + ∑ β, ((traceIn β)ᵀ * M).trace • traceOut β`
for all `M : Matrix (Fin dY) (Fin dX) R`. -/
structure TransposeSplit (R : Type*) [CommRing R] (dX dY RA RB : ℕ) where
  /-- Left multiplication matrices `U_α` in the first cut. -/
  leftMat : Fin RA → Matrix (Fin dX) (Fin dY) R
  /-- Right multiplication matrices `V_α` in the first cut. -/
  rightMat : Fin RA → Matrix (Fin dX) (Fin dY) R
  /-- Output matrices `P_β` in the second (trace-projection) cut. -/
  traceOut : Fin RB → Matrix (Fin dX) (Fin dY) R
  /-- Input dual matrices `Q_β` in the second (trace-projection) cut. -/
  traceIn : Fin RB → Matrix (Fin dY) (Fin dX) R
  /-- The transpose identity holds for every `dY × dX` matrix `M`. -/
  transpose_eq : ∀ M : Matrix (Fin dY) (Fin dX) R,
    Mᵀ = (∑ α : Fin RA, leftMat α * M * rightMat α) +
      ∑ β : Fin RB, ((traceIn β)ᵀ * M).trace • traceOut β

/-- Existence of an asymmetric `(RA, RB)` two-cut transpose decomposition over `R`. -/
@[expose] def HasTransposeSplit (R : Type*) [CommRing R] (dX dY RA RB : ℕ) : Prop :=
  Nonempty (TransposeSplit R dX dY RA RB)

/-- Existence of a partial-transpose crossing decomposition `X + Y^{T₂} = 1` with
`X.rank ≤ RA` and `Y.rank ≤ RB`. -/
@[expose] def HasPartialTransposeSplit (K : Type*) [Field K] (dX dY RA RB : ℕ) : Prop :=
  ∃ X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) K,
    X.rank ≤ RA ∧ Y.rank ≤ RB ∧ X + partialTransposeRight Y = 1

/-- Existence of a Choi–SWAP realignment decomposition `X + realign Z = SWAP` with
`X.rank ≤ RA` and `Z.rank ≤ RB`. -/
@[expose] def HasRealignSwapSplit (K : Type*) [Field K] (d RA RB : ℕ) : Prop :=
  ∃ X Z : Matrix (Fin d × Fin d) (Fin d × Fin d) K,
    X.rank ≤ RA ∧ Z.rank ≤ RB ∧ X + realign Z = swapMatrix K (Fin d)

/-- The elementary-operator residual map `M ↦ Mᵀ - ∑ α, U α * M * V α`. -/
@[expose] def transposeResidual {R : Type*} [CommRing R] {dX dY RA : ℕ}
    (U V : Fin RA → Matrix (Fin dX) (Fin dY) R) :
    Matrix (Fin dY) (Fin dX) R →ₗ[R] Matrix (Fin dX) (Fin dY) R where
  toFun M := Mᵀ - ∑ α : Fin RA, U α * M * V α
  map_add' M N := by
    simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    abel
  map_smul' c M := by
    simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
      RingHom.id_apply, smul_sub]

@[simp] theorem transposeResidual_apply {R : Type*} [CommRing R] {dX dY RA : ℕ}
    (U V : Fin RA → Matrix (Fin dX) (Fin dY) R) (M : Matrix (Fin dY) (Fin dX) R) :
    transposeResidual U V M = Mᵀ - ∑ α : Fin RA, U α * M * V α := rfl

/-- Symmetry of partial-transpose crossing splits under swapping the two rank budgets. -/
theorem hasPartialTransposeSplit_comm {K : Type*} [Field K] {dX dY RA RB : ℕ} :
    HasPartialTransposeSplit K dX dY RA RB ↔ HasPartialTransposeSplit K dX dY RB RA := by
  have hsym : ∀ {a b : ℕ},
      HasPartialTransposeSplit K dX dY a b → HasPartialTransposeSplit K dX dY b a := by
    rintro a b ⟨X, Y, hX, hY, hEq⟩
    refine ⟨Y, X, hY, hX, ?_⟩
    have h := congrArg partialTransposeRight hEq
    rw [partialTransposeRight_add, partialTransposeRight_partialTransposeRight,
      partialTransposeRight_one, add_comm] at h
    exact h
  exact ⟨hsym, hsym⟩

/-- Entrywise characterization of `TransposeSplit`. -/
private theorem transpose_eq_iff_entry {R : Type*} [CommRing R] {dX dY RA RB : ℕ}
    (U V : Fin RA → Matrix (Fin dX) (Fin dY) R)
    (P : Fin RB → Matrix (Fin dX) (Fin dY) R) (Q : Fin RB → Matrix (Fin dY) (Fin dX) R) :
    (∀ M : Matrix (Fin dY) (Fin dX) R,
      Mᵀ = (∑ α : Fin RA, U α * M * V α) + ∑ β : Fin RB, ((Q β)ᵀ * M).trace • P β) ↔
    (∀ (i i' : Fin dX) (j j' : Fin dY),
      (∑ α : Fin RA, U α i j * V α i' j') + (∑ β : Fin RB, P β i j' * Q β j i') =
        if i = i' ∧ j = j' then 1 else 0) := by
  constructor
  · intro h i i' j j'
    have hM := congrArg (fun M : Matrix (Fin dX) (Fin dY) R => M i j')
      (h (Matrix.single j i' (1 : R)))
    simp only [Matrix.transpose_apply, Matrix.single_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul] at hM
    have h1 : ∀ α : Fin RA,
        (U α * Matrix.single j i' (1 : R) * V α) i j' = U α i j * V α i' j' := by
      intro α
      simp only [Matrix.mul_apply, Matrix.single_apply]
      have hinner : ∀ x : Fin dX,
          (∑ k : Fin dY, U α i k * (if j = k ∧ i' = x then (1 : R) else 0)) =
            if i' = x then U α i j else 0 := by
        intro x
        by_cases hx : i' = x
        · subst hx
          simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
        · simp only [hx, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      simp only [hinner, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h2 : ∀ β : Fin RB, ((Q β)ᵀ * Matrix.single j i' (1 : R)).trace = Q β j i' := by
      intro β
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.single_apply]
      have hinner : ∀ x : Fin dX,
          (∑ k : Fin dY, Q β k x * (if j = k ∧ i' = x then (1 : R) else 0)) =
            if i' = x then Q β j i' else 0 := by
        intro x
        by_cases hx : i' = x
        · subst hx
          simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
        · simp only [hx, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [h1, h2] at hM
    have hlhs : (if j = j' ∧ i' = i then (1 : R) else 0) =
        if i = i' ∧ j = j' then 1 else 0 := by
      by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj, eq_comm]
    rw [hlhs] at hM
    calc (∑ α : Fin RA, U α i j * V α i' j') + (∑ β : Fin RB, P β i j' * Q β j i')
        = (∑ α : Fin RA, U α i j * V α i' j') + (∑ β : Fin RB, Q β j i' * P β i j') := by
            congr 1; exact Finset.sum_congr rfl fun β _ => mul_comm _ _
      _ = if i = i' ∧ j = j' then 1 else 0 := hM.symm
  · intro hentry M
    ext i j'
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply]
    have hswap : ∀ {n : ℕ} (g : Fin n → Fin dX → Fin dY → R),
        ∑ a : Fin n, ∑ i' : Fin dX, ∑ j : Fin dY, M j i' * g a i' j =
          ∑ i' : Fin dX, ∑ j : Fin dY, M j i' * ∑ a : Fin n, g a i' j := by
      intro n g
      calc ∑ a : Fin n, ∑ i' : Fin dX, ∑ j : Fin dY, M j i' * g a i' j
          = ∑ i' : Fin dX, ∑ j : Fin dY, ∑ a : Fin n, M j i' * g a i' j := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i' _ => Finset.sum_comm
        _ = ∑ i' : Fin dX, ∑ j : Fin dY, M j i' * ∑ a : Fin n, g a i' j := by
              refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
    have hA : ∑ α : Fin RA, ∑ i' : Fin dX, (∑ j : Fin dY, U α i j * M j i') * V α i' j' =
        ∑ i' : Fin dX, ∑ j : Fin dY, M j i' * ∑ α : Fin RA, U α i j * V α i' j' := by
      rw [← hswap (fun α i' j => U α i j * V α i' j')]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hB : ∑ β : Fin RB, (∑ i' : Fin dX, ∑ j : Fin dY, Q β j i' * M j i') * P β i j' =
        ∑ i' : Fin dX, ∑ j : Fin dY, M j i' * ∑ β : Fin RB, P β i j' * Q β j i' := by
      rw [← hswap (fun β i' j => P β i j' * Q β j i')]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hA, hB, ← Finset.sum_add_distrib]
    have hcomb : ∀ i' : Fin dX,
        (∑ j : Fin dY, M j i' * ∑ α : Fin RA, U α i j * V α i' j') +
        (∑ j : Fin dY, M j i' * ∑ β : Fin RB, P β i j' * Q β j i') =
        if i = i' then M j' i else 0 := by
      intro i'
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin dY,
          M j i' * (∑ α : Fin RA, U α i j * V α i' j') +
          M j i' * (∑ β : Fin RB, P β i j' * Q β j i') =
          if i = i' ∧ j = j' then M j i' else 0 := by
        intro j
        rw [← mul_add, hentry i i' j j', mul_ite, mul_one, mul_zero]
      simp only [hterm]
      by_cases hi : i = i'
      · subst hi
        simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp only [hi, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp only [hcomb, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Padding a sum over `Fin m` into `Fin r` (`m ≤ r`) with zeros. -/
private theorem sum_fin_pad_zero {M : Type*} [AddCommMonoid M] {m r : ℕ} (hmr : m ≤ r)
    (f : Fin m → M) :
    (∑ k : Fin r, if hk : (k : ℕ) < m then f ⟨k.val, hk⟩ else 0) = ∑ k : Fin m, f k := by
  symm
  refine Finset.sum_of_injOn (Fin.castLE hmr) (fun _ _ _ _ h => Fin.castLE_injective hmr h)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_
  · intro k _ hk
    have hge : ¬ (k : ℕ) < m := by
      intro hlt
      apply hk
      exact ⟨⟨k.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by ext; rfl⟩
    simp only [hge, ↓reduceDIte]
  · intro k _
    simp only [Fin.val_castLE, k.isLt, ↓reduceDIte, Fin.eta]

/-- A matrix over a field of rank at most `r` factors as `C * D` through `Fin r`. -/
private theorem exists_mul_factor_of_rank_le {m n K : Type*} [Finite n] [Field K]
    {A : Matrix m n K} {r : ℕ} (hr : A.rank ≤ r) :
    ∃ (C : Matrix m (Fin r) K) (D : Matrix (Fin r) n K), A = C * D := by
  classical
  cases nonempty_fintype n
  have : Module.Finite K (Submodule.span K (Set.range A.col)) :=
    Module.Finite.span_of_finite K (Set.finite_range A.col)
  let b : Module.Basis (Fin A.rank) K (Submodule.span K (Set.range A.col)) :=
    (Module.finBasis K (Submodule.span K (Set.range A.col))).reindex
      (finCongr A.finrank_span_range_col)
  let colVec (j : n) : Submodule.span K (Set.range A.col) :=
    ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨Matrix.of fun i (k : Fin r) =>
      if hk : (k : ℕ) < A.rank then (b ⟨k.val, hk⟩ : m → K) i else 0,
    Matrix.of fun (k : Fin r) j =>
      if hk : (k : ℕ) < A.rank then b.repr (colVec j) ⟨k.val, hk⟩ else 0, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hmul : ∀ k : Fin r,
      (if hk : (k : ℕ) < A.rank then (b ⟨k.val, hk⟩ : m → K) i else 0) *
        (if hk : (k : ℕ) < A.rank then b.repr (colVec j) ⟨k.val, hk⟩ else 0) =
      if hk : (k : ℕ) < A.rank then
        (b ⟨k.val, hk⟩ : m → K) i * b.repr (colVec j) ⟨k.val, hk⟩
      else 0 := by
    intro k
    split_ifs <;> simp
  simp only [hmul]
  rw [sum_fin_pad_zero hr (fun k : Fin A.rank => (b k : m → K) i * b.repr (colVec j) k)]
  have hrep := congrFun (congrArg Subtype.val (b.sum_repr (colVec j))) i
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, colVec, Matrix.col_apply] at hrep
  rw [← hrep]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Permuting rows and columns does not increase matrix rank. -/
private theorem rank_submatrix_le_of_field {m n m' n' K : Type*} [Finite n] [Finite n'] [Field K]
    (A : Matrix m n K) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).rank ≤ A.rank := by
  cases nonempty_fintype n
  cases nonempty_fintype n'
  obtain ⟨C, D, hCD⟩ := exists_mul_factor_of_rank_le (le_refl A.rank)
  have hsub : A.submatrix f g = C.submatrix f id * D.submatrix id g := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, hCD, Matrix.mul_apply]
  rw [hsub]
  exact (Matrix.rank_mul_le_left _ _).trans (by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width (C.submatrix f id))

/-- Transposing a matrix over a field does not increase its rank. -/
private theorem rank_transpose_le_of_field {m n K : Type*} [Finite m] [Finite n] [Field K]
    (A : Matrix m n K) : Aᵀ.rank ≤ A.rank := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  let r := A.rank
  obtain ⟨C, D, hCD⟩ := exists_mul_factor_of_rank_le (r := r) (le_refl r)
  calc Aᵀ.rank = (Dᵀ * Cᵀ).rank := by rw [hCD, Matrix.transpose_mul]
    _ ≤ Dᵀ.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width Dᵀ
    _ = r := Fintype.card_fin r

/-- **Triality (1 ↔ 2)**: over any field `K`, a partial-transpose crossing split
`X + Y^{T₂} = 1` with `rank X ≤ RA`, `rank Y ≤ RB` is equivalent to an asymmetric
`(RA, RB)` two-cut transpose decomposition. -/
theorem hasPartialTransposeSplit_iff_hasTransposeSplit {K : Type*} [Field K]
    {dX dY RA RB : ℕ} :
    HasPartialTransposeSplit K dX dY RA RB ↔ HasTransposeSplit K dX dY RA RB := by
  constructor
  · rintro ⟨X, Y, hX, hY, hEq⟩
    obtain ⟨CX, DX, rfl⟩ := exists_mul_factor_of_rank_le hX
    obtain ⟨CY, DY, rfl⟩ := exists_mul_factor_of_rank_le hY
    refine ⟨⟨fun α => Matrix.of fun i j => CX (i, j) α,
      fun α => Matrix.of fun i' j' => DX α (i', j'),
      fun β => Matrix.of fun i j => CY (i, j) β,
      fun β => Matrix.of fun j' i' => DY β (i', j'), ?_⟩⟩
    rw [transpose_eq_iff_entry]
    intro i i' j j'
    have h := congrArg (fun M : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) K => M (i, j) (i', j'))
      hEq
    simpa only [Matrix.add_apply, Matrix.mul_apply, partialTransposeRight_apply,
      Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq] using h
  · rintro ⟨⟨U, V, P, Q, hEq⟩⟩
    rw [transpose_eq_iff_entry] at hEq
    refine ⟨∑ α : Fin RA, Matrix.vecMulVec (vecMat (U α)) (vecMat (V α)),
      ∑ β : Fin RB, Matrix.vecMulVec (vecMat (P β)) (vecMat (Q β)ᵀ),
      rank_sum_vecMulVec_le _ _, rank_sum_vecMulVec_le _ _, ?_⟩
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, vecMat_apply,
      partialTransposeRight_apply, Matrix.transpose_apply, Matrix.one_apply, Prod.mk.injEq]
    exact hEq i i' j j'

/-- **Triality (1 ↔ 3)**: over any field `K`, a partial-transpose crossing split
`X + Y^{T₂} = 1` on `Fin d × Fin d` is equivalent to a Choi–SWAP realignment split
`X' + realign Z = swapMatrix K (Fin d)` with the same rank bounds `(RA, RB)`. -/
theorem hasPartialTransposeSplit_iff_hasRealignSwapSplit {K : Type*} [Field K]
    {d RA RB : ℕ} :
    HasPartialTransposeSplit K d d RA RB ↔ HasRealignSwapSplit K d RA RB := by
  constructor
  · rintro ⟨X, Y, hX, hY, hEq⟩
    refine ⟨X.submatrix Prod.swap id, (Y.submatrix id Prod.swap)ᵀ,
      (rank_submatrix_le_of_field X Prod.swap id).trans hX,
      (rank_transpose_le_of_field _).trans
        ((rank_submatrix_le_of_field Y id Prod.swap).trans hY), ?_⟩
    ext ⟨j, i⟩ ⟨i', j'⟩
    have h := congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) K => M (i, j) (i', j')) hEq
    simp only [Matrix.add_apply, Matrix.submatrix_apply, Prod.swap_prod_mk, id_eq, realign_apply,
      Matrix.transpose_apply, swapMatrix_apply]
    simp only [Matrix.add_apply, partialTransposeRight_apply, Matrix.one_apply, Prod.mk.injEq] at h
    rw [h]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  · rintro ⟨X', Z, hX', hZ, hEq⟩
    refine ⟨X'.submatrix Prod.swap id, Zᵀ.submatrix id Prod.swap,
      (rank_submatrix_le_of_field X' Prod.swap id).trans hX',
      (rank_submatrix_le_of_field Zᵀ id Prod.swap).trans
        ((rank_transpose_le_of_field Z).trans hZ), ?_⟩
    ext ⟨i, j⟩ ⟨i', j'⟩
    have h := congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) K => M (j, i) (i', j')) hEq
    simp only [Matrix.add_apply, Matrix.submatrix_apply, Prod.swap_prod_mk, id_eq,
      partialTransposeRight_apply, Matrix.transpose_apply, Matrix.one_apply, Prod.mk.injEq]
    simp only [Matrix.add_apply, realign_apply, swapMatrix_apply] at h
    rw [h]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

/-- **Triality (2 ↔ 3)**: over any field `K`, an asymmetric `(RA, RB)` transpose split is
equivalent to a Choi–SWAP realignment split with matching ranks. -/
theorem hasTransposeSplit_iff_hasRealignSwapSplit {K : Type*} [Field K] {d RA RB : ℕ} :
    HasTransposeSplit K d d RA RB ↔ HasRealignSwapSplit K d RA RB :=
  hasPartialTransposeSplit_iff_hasTransposeSplit.symm.trans
    hasPartialTransposeSplit_iff_hasRealignSwapSplit

/-- **Elementary-operator Calkin form (2 ↔ 4)**: over any field `K`,
`HasTransposeSplit K dX dY RA RB` holds iff there exist
`U, V : Fin RA → Matrix (Fin dX) (Fin dY) K` whose residual map
`M ↦ Mᵀ - ∑ α, U α * M * V α` has range dimension at most `RB`. -/
theorem hasTransposeSplit_iff_exists_residual_finrank_le {K : Type*} [Field K]
    {dX dY RA RB : ℕ} :
    HasTransposeSplit K dX dY RA RB ↔
      ∃ U V : Fin RA → Matrix (Fin dX) (Fin dY) K,
        Module.finrank K (LinearMap.range (transposeResidual U V)) ≤ RB := by
  classical
  constructor
  · rintro ⟨⟨U, V, P, Q, hEq⟩⟩
    refine ⟨U, V, ?_⟩
    have hle : LinearMap.range (transposeResidual U V) ≤ Submodule.span K (Set.range P) := by
      rintro _ ⟨M, rfl⟩
      have hM : transposeResidual U V M = ∑ β : Fin RB, ((Q β)ᵀ * M).trace • P β := by
        rw [transposeResidual_apply, hEq M, add_sub_cancel_left]
      rw [hM]
      exact Submodule.sum_mem _ fun β _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
    calc Module.finrank K (LinearMap.range (transposeResidual U V))
        ≤ Module.finrank K (Submodule.span K (Set.range P)) := Submodule.finrank_mono hle
      _ ≤ (Set.range P).toFinset.card := finrank_span_le_card (Set.range P)
      _ ≤ (Finset.univ : Finset (Fin RB)).card := by
          rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = RB := by rw [Finset.card_univ, Fintype.card_fin]
  · rintro ⟨U, V, hr⟩
    let L := transposeResidual U V
    let r := Module.finrank K (LinearMap.range L)
    let b : Module.Basis (Fin r) K (LinearMap.range L) := Module.finBasis K (LinearMap.range L)
    let P : Fin RB → Matrix (Fin dX) (Fin dY) K := fun β =>
      if hβ : (β : ℕ) < r then (b ⟨β.val, hβ⟩ : Matrix (Fin dX) (Fin dY) K) else 0
    let Q : Fin RB → Matrix (Fin dY) (Fin dX) K := fun β =>
      Matrix.of fun j i' =>
        if hβ : (β : ℕ) < r then
          b.repr ⟨L (Matrix.single j i' 1), LinearMap.mem_range_self L _⟩ ⟨β.val, hβ⟩
        else 0
    refine ⟨⟨U, V, P, Q, fun M => ?_⟩⟩
    have hMdecomp : M = ∑ j : Fin dY, ∑ i' : Fin dX, M j i' • Matrix.single j i' (1 : K) := by
      ext j₀ i₀
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      have hinner : ∀ j : Fin dY,
          (∑ i' : Fin dX, if j = j₀ ∧ i' = i₀ then M j i' else 0) =
            if j = j₀ then M j i₀ else 0 := by
        intro j
        by_cases hj : j = j₀
        · subst hj
          simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · simp only [hj, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcoeff : ∀ (β : Fin RB) (hβ : (β : ℕ) < r),
        ((Q β)ᵀ * M).trace = b.repr ⟨L M, LinearMap.mem_range_self L M⟩ ⟨β.val, hβ⟩ := by
      intro β hβ
      have htr : ((Q β)ᵀ * M).trace = ∑ j : Fin dY, ∑ i' : Fin dX, M j i' * Q β j i' := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i' _ => mul_comm _ _
      rw [htr]
      have hlin : (⟨L M, LinearMap.mem_range_self L M⟩ : LinearMap.range L) =
          ∑ j : Fin dY, ∑ i' : Fin dX, M j i' •
            (⟨L (Matrix.single j i' 1), LinearMap.mem_range_self L _⟩ : LinearMap.range L) := by
        apply Subtype.ext
        conv_lhs => rw [hMdecomp]
        simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
      have heval := congrArg (Finsupp.lapply (R := K) ⟨β.val, hβ⟩)
        (congrArg b.repr hlin)
      simpa only [Finsupp.lapply_apply, map_sum, map_smul, smul_eq_mul, Q, Matrix.of_apply,
        hβ, ↓reduceDIte] using heval.symm
    have hsum : ∑ β : Fin RB, ((Q β)ᵀ * M).trace • P β = L M := by
      have hterm : ∀ β : Fin RB, ((Q β)ᵀ * M).trace • P β =
          if hβ : (β : ℕ) < r then
            b.repr ⟨L M, LinearMap.mem_range_self L M⟩ ⟨β.val, hβ⟩ •
              (b ⟨β.val, hβ⟩ : Matrix (Fin dX) (Fin dY) K)
          else 0 := by
        intro β
        by_cases hβ : (β : ℕ) < r
        · simp only [hβ, ↓reduceDIte, P, hcoeff β hβ]
        · simp only [hβ, ↓reduceDIte, P, smul_zero]
      simp only [hterm]
      rw [sum_fin_pad_zero hr (fun k : Fin r =>
        b.repr ⟨L M, LinearMap.mem_range_self L M⟩ k • (b k : Matrix (Fin dX) (Fin dY) K))]
      have hrep := congrArg Subtype.val (b.sum_repr ⟨L M, LinearMap.mem_range_self L M⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hrep
    rw [hsum, transposeResidual_apply]
    abel

end Triality

/-! ### Section 3: Exact all-field `RA ≤ 1` lower bound (`RB ≥ d.choose 2`) and tightness -/

section RankOneLowerBound

/-- Elementary skew-symmetric matrix `E_{p,q} - E_{q,p}`. -/
@[expose] def skewPairMat (R : Type*) [CommRing R] {d : ℕ} (p q : Fin d) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.single p q 1 - Matrix.single q p 1

/-- Number of strictly ordered pairs `(p, q)` in `Fin d × Fin d` is `d.choose 2`. -/
private theorem card_strictPairs_fin (d : ℕ) :
    Fintype.card {pq : Fin d × Fin d // pq.1 < pq.2} = d.choose 2 := by
  let e : {pq : Fin d × Fin d // pq.1 < pq.2} ≃ Σ q : Fin d, Fin q.val :=
    { toFun := fun ⟨⟨p, q⟩, h⟩ => ⟨q, ⟨p.val, h⟩⟩
      invFun := fun ⟨q, p⟩ => ⟨(⟨p.val, lt_trans p.isLt q.isLt⟩, q), p.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id,
    Nat.choose_two_right]

/-- **All-ring tightness witness for `RA = 1`**: for every commutative ring `R` and every `d`,
`HasTransposeSplit R d d 1 (d.choose 2)` holds via `Mᵀ = M - ∑_{p < q} tr(S_{pq}ᵀ M) S_{pq}`. -/
theorem hasTransposeSplit_one_choose_two (R : Type*) [CommRing R] (d : ℕ) :
    HasTransposeSplit R d d 1 (d.choose 2) := by
  classical
  let e : Fin (d.choose 2) ≃ {pq : Fin d × Fin d // pq.1 < pq.2} :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_strictPairs_fin])).symm
  let U : Fin 1 → Matrix (Fin d) (Fin d) R := fun _ => 1
  let V : Fin 1 → Matrix (Fin d) (Fin d) R := fun _ => 1
  let P : Fin (d.choose 2) → Matrix (Fin d) (Fin d) R :=
    fun β => skewPairMat R (e β).val.1 (e β).val.2
  let Q : Fin (d.choose 2) → Matrix (Fin d) (Fin d) R :=
    fun β => -skewPairMat R (e β).val.1 (e β).val.2
  refine ⟨⟨U, V, P, Q, ?_⟩⟩
  rw [transpose_eq_iff_entry]
  intro i i' j j'
  have hsum : (∑ β : Fin (d.choose 2), P β i j' * Q β j i') =
      ∑ x : {pq : Fin d × Fin d // pq.1 < pq.2},
        skewPairMat R x.val.1 x.val.2 i j' * (-skewPairMat R x.val.1 x.val.2 j i') :=
    Equiv.sum_comp e fun x =>
        skewPairMat R x.val.1 x.val.2 i j' * (-skewPairMat R x.val.1 x.val.2 j i')
  rw [hsum]
  simp only [Finset.univ_unique, Finset.sum_singleton, U, V, Matrix.one_apply]
  have hterm_eq : ∀ (hne : i ≠ j'),
      ((if i = j then (1 : R) else 0) * (if i' = j' then 1 else 0)) +
        ((if j = j' ∧ i' = i then 1 else 0) - (if j = i ∧ i' = j' then 1 else 0)) =
      if i = i' ∧ j = j' then 1 else 0 := by
    intro hne
    by_cases h1 : i = j <;> by_cases h2 : i' = j'
    · subst h1; subst h2
      have hne1 : ¬ (i = i' ∧ i' = i) := fun h => hne h.1
      have hne2 : ¬ (i = i' ∧ i = i') := fun h => hne h.1
      simp only [↓reduceIte, mul_one, hne1, hne2, and_self]
      ring
    · subst h1
      have h3 : ¬ (i = j' ∧ i' = i) := fun h => hne h.1
      have h4 : ¬ (i = i' ∧ i = j') := fun h => hne h.2
      simp [h2, h3, h4]
    · subst h2
      simp [h1, Ne.symm h1, hne, hne.symm]
    · have hba : ¬ (j = i ∧ i' = j') := fun h => h1 h.1.symm
      simp only [h1, ↓reduceIte, zero_mul, hba, sub_zero, zero_add]
      by_cases h3 : i = i' <;> by_cases h4 : j = j' <;> simp [h3, h4, eq_comm]
  have hite_swap : ∀ (a b c e : Fin d),
      (if a = b ∧ c = e then (1 : R) else 0) = if b = a ∧ e = c then 1 else 0 := by
    intro a b c e
    congr 1
    exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  have honly_pair : ∀ (a b : Fin d) (hab : a < b),
      (i = a ∧ j' = b) ∨ (i = b ∧ j' = a) →
      (∑ x : {pq : Fin d × Fin d // pq.1 < pq.2},
        skewPairMat R x.val.1 x.val.2 i j' * (-skewPairMat R x.val.1 x.val.2 j i')) =
        skewPairMat R a b i j' * (-skewPairMat R a b j i') := by
    intro a b hab hor
    refine Finset.sum_eq_single (⟨(a, b), hab⟩ : {pq : Fin d × Fin d // pq.1 < pq.2})
      ?_ (fun h => (h (Finset.mem_univ _)).elim)
    intro ⟨⟨p, q⟩, hpq⟩ _ hne
    have h0 : skewPairMat R p q i j' = 0 := by
      simp only [skewPairMat, Matrix.sub_apply, Matrix.single_apply]
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 : ¬ (p = i ∧ q = j') := fun ⟨h1, h2⟩ => hne (by subst h1; subst h2; rfl)
        have h2 : ¬ (q = i ∧ p = j') := fun ⟨h1, h2⟩ => lt_asymm hab (h1 ▸ h2 ▸ hpq)
        simp [h1, h2]
      · have h1 : ¬ (p = i ∧ q = j') := fun ⟨h1, h2⟩ => lt_asymm hab (h1 ▸ h2 ▸ hpq)
        have h2 : ¬ (q = i ∧ p = j') := fun ⟨h1, h2⟩ => hne (by subst h1; subst h2; rfl)
        simp [h1, h2]
    rw [h0, zero_mul]
  rcases lt_trichotomy i j' with hij | rfl | hji
  · rw [honly_pair i j' hij (Or.inl ⟨rfl, rfl⟩)]
    have hne : i ≠ j' := ne_of_lt hij
    have hs1 : skewPairMat R i j' i j' = 1 := by
      simp only [skewPairMat, Matrix.sub_apply, Matrix.single_apply, and_self, ↓reduceIte,
        hne.symm, false_and, sub_zero]
    have hs2 : -skewPairMat R i j' j i' =
        (if j = j' ∧ i' = i then (1 : R) else 0) - (if j = i ∧ i' = j' then 1 else 0) := by
      simp only [skewPairMat, Matrix.sub_apply, Matrix.single_apply, neg_sub]
      rw [hite_swap j' j i i', hite_swap i j j' i']
    rw [hs1, one_mul, hs2]
    exact hterm_eq hne
  · have hzero : (∑ x : {pq : Fin d × Fin d // pq.1 < pq.2},
        skewPairMat R x.val.1 x.val.2 i i * (-skewPairMat R x.val.1 x.val.2 j i')) = 0 := by
      refine Finset.sum_eq_zero fun ⟨⟨p, q⟩, hpq⟩ _ => ?_
      have h0 : skewPairMat R p q i i = 0 := by
        simp only [skewPairMat, Matrix.sub_apply, Matrix.single_apply]
        have h1 : ¬ (p = i ∧ q = i) := fun ⟨h1, h2⟩ => (ne_of_lt hpq) (h1.trans h2.symm)
        have h2 : ¬ (q = i ∧ p = i) := fun ⟨h1, h2⟩ => (ne_of_lt hpq) (h2.trans h1.symm)
        simp [h1, h2]
      rw [h0, zero_mul]
    rw [hzero, add_zero]
    by_cases h1 : i = j <;> by_cases h2 : i' = i <;> simp [h1, h2, eq_comm]
  · rw [honly_pair j' i hji (Or.inr ⟨rfl, rfl⟩)]
    have hne : j' ≠ i := ne_of_lt hji
    have hs1 : skewPairMat R j' i i j' = -1 := by
      simp only [skewPairMat, Matrix.sub_apply, Matrix.single_apply, and_self, ↓reduceIte,
        hne, false_and, zero_sub]
    have hs2 : (-1 : R) * (-skewPairMat R j' i j i') =
        (if j = j' ∧ i' = i then (1 : R) else 0) - (if j = i ∧ i' = j' then 1 else 0) := by
      simp only [skewPairMat, Matrix.sub_apply, Matrix.single_apply, neg_mul, one_mul, neg_neg]
      rw [hite_swap j' j i i', hite_swap i j j' i']
    rw [hs1, hs2]
    exact hterm_eq hne.symm

/-- Submodule of strictly upper-triangular `d × d` matrices over `K`. -/
private def strictUpperSubmodule (K : Type*) [Field K] (d : ℕ) :
    Submodule K (Matrix (Fin d) (Fin d) K) where
  carrier := {M | ∀ i j : Fin d, ¬ i < j → M i j = 0}
  add_mem' hA hB i j hij := by simp only [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ hA i j hij := by simp only [Matrix.smul_apply, hA i j hij, smul_zero]

/-- The strictly upper-triangular subspace has dimension `d.choose 2`. -/
private theorem finrank_strictUpperSubmodule (K : Type*) [Field K] (d : ℕ) :
    Module.finrank K (strictUpperSubmodule K d) = d.choose 2 := by
  classical
  let e : {pq : Fin d × Fin d // pq.1 < pq.2} → strictUpperSubmodule K d :=
    fun x => ⟨Matrix.single x.val.1 x.val.2 1, fun i j hij => by
      simp only [Matrix.single_apply]
      split_ifs with h
      · exact (hij (h.1.symm ▸ h.2.symm ▸ x.property)).elim
      · rfl⟩
  have hli : LinearIndependent K e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    have h0 := congrArg (fun M : Matrix (Fin d) (Fin d) K => M x.val.1 x.val.2)
      (congrArg Subtype.val hc)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, e, Matrix.single_apply] at h0
    have hsingle : (∑ y : {pq : Fin d × Fin d // pq.1 < pq.2},
        c y * if y.val.1 = x.val.1 ∧ y.val.2 = x.val.2 then (1 : K) else 0) = c x := by
      rw [Finset.sum_eq_single x]
      · simp only [and_self, ↓reduceIte, mul_one]
      · intro y _ hy
        have hne : ¬ (y.val.1 = x.val.1 ∧ y.val.2 = x.val.2) := by
          rintro ⟨h1, h2⟩
          apply hy
          exact Subtype.ext (Prod.ext h1 h2)
        simp only [hne, ↓reduceIte, mul_zero]
      · intro hx; exact (hx (Finset.mem_univ _)).elim
    exact hsingle.symm.trans h0
  have hspan : ⊤ ≤ Submodule.span K (Set.range e) := by
    intro ⟨M, hM⟩ _
    have hEq : (⟨M, hM⟩ : strictUpperSubmodule K d) =
        ∑ x : {pq : Fin d × Fin d // pq.1 < pq.2}, M x.val.1 x.val.2 • e x := by
      apply Subtype.ext
      ext i j
      simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, e, Matrix.single_apply]
      by_cases hij : i < j
      · symm
        rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
        · simp only [and_self, ↓reduceIte, mul_one]
        · intro y _ hy
          have hne : ¬ (y.val.1 = i ∧ y.val.2 = j) := by
            rintro ⟨h1, h2⟩
            exact hy (Subtype.ext (Prod.ext h1 h2))
          simp only [hne, ↓reduceIte, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [hM i j hij]
        symm
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : ¬ (y.val.1 = i ∧ y.val.2 = j) := by
          rintro ⟨rfl, rfl⟩; exact hij y.property
        simp only [hne, ↓reduceIte, mul_zero]
    rw [hEq]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  let b := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis b, card_strictPairs_fin]

/-- For any diagonal `D` and matrix `W`, `{M | Mᵀ = D * M * W}` has trivial intersection with
the strictly upper-triangular matrices. -/
private theorem inf_strictUpperSubmodule_eq_bot {K : Type*} [Field K] {d : ℕ}
    (δ : Fin d → K) (W : Matrix (Fin d) (Fin d) K) :
    LinearMap.ker (transposeResidual (fun _ : Fin 1 => Matrix.diagonal δ) (fun _ : Fin 1 => W)) ⊓
      strictUpperSubmodule K d = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  rintro M ⟨hker, htri⟩
  by_contra hne
  have hS : Mᵀ = Matrix.diagonal δ * M * W := by
    have hker' : M ∈ LinearMap.ker
        (transposeResidual (fun _ : Fin 1 => Matrix.diagonal δ) (fun _ : Fin 1 => W)) := hker
    rw [LinearMap.mem_ker, transposeResidual_apply, Finset.univ_unique, Finset.sum_singleton,
      sub_eq_zero] at hker'
    exact hker'
  let rows : Finset (Fin d) := Finset.univ.filter fun i => ∃ j : Fin d, M i j ≠ 0
  have hrows : rows.Nonempty := by
    have hex : ∃ i j : Fin d, M i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Matrix.ext fun i j => hall i j)
    obtain ⟨i, j, hij⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hij⟩⟩
  let p₀ := rows.max' hrows
  obtain ⟨q₀, hq₀⟩ := (Finset.mem_filter.mp (Finset.max'_mem rows hrows)).2
  have hpq : p₀ < q₀ := by
    by_contra hnot
    exact hq₀ (htri p₀ q₀ hnot)
  have hrow0 : ∀ k : Fin d, M q₀ k = 0 := by
    intro k
    by_contra hk
    have hqmem : q₀ ∈ rows := Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, k, hk⟩
    exact not_le_of_gt hpq (Finset.le_max' rows q₀ hqmem)
  have hentry := congrArg (fun N : Matrix (Fin d) (Fin d) K => N q₀ p₀) hS
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply] at hentry
  have hrhs : ∑ x : Fin d, (∑ l : Fin d, (if q₀ = l then δ q₀ else 0) * M l x) * W x p₀ = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hinner : ∑ l : Fin d, (if q₀ = l then δ q₀ else 0) * M l x = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : q₀ = l
      · subst hl; simp only [↓reduceIte, hrow0 x, mul_zero]
      · simp only [hl, ↓reduceIte, zero_mul]
    rw [hinner, zero_mul]
  rw [hrhs] at hentry
  exact hq₀ hentry

/-- Every square matrix `U` over a field is equivalent via invertible `P, Q` (`IsUnit det`) to a
diagonal matrix `diagonal δ`: `P * U * Q = diagonal δ`. -/
private theorem exists_isUnit_mul_mul_eq_diagonal {K : Type*} [Field K] {d : ℕ}
    (U : Matrix (Fin d) (Fin d) K) :
    ∃ (P Q : Matrix (Fin d) (Fin d) K) (δ : Fin d → K),
      IsUnit P.det ∧ IsUnit Q.det ∧ P * U * Q = Matrix.diagonal δ := by
  classical
  let f := U.mulVecLin
  obtain ⟨Win, hWin⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨Wout, hWout⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let r := Module.finrank K Win
  let k := Module.finrank K (LinearMap.ker f)
  let w := Module.finrank K Wout
  let bWin := Module.finBasis K Win
  let bKer := Module.finBasis K (LinearMap.ker f)
  let bWout := Module.finBasis K Wout
  have hfin_in : r + k = d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Win (LinearMap.ker f)
    rw [hWin.symm.sup_eq_top, hWin.symm.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at h
    exact h.symm
  have hfin_rng : Module.finrank K (LinearMap.range f) = r := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_fin_fun] at h
    omega
  have hfin_out : r + w = d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) Wout
    rw [hWout.sup_eq_top, hWout.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun, hfin_rng] at h
    exact h.symm
  have hf_inj : Function.Injective (fun x : Win => f x.val) := by
    intro x y hxy
    have hsub : x.val - y.val ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr hxy
    have hmem : x.val - y.val ∈ Win ⊓ LinearMap.ker f := ⟨Win.sub_mem x.property y.property, hsub⟩
    rw [hWin.symm.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
    exact Subtype.ext hmem
  let eIn : Fin r ⊕ Fin k ≃ Fin d := finSumFinEquiv.trans (finCongr hfin_in)
  let eOut : Fin r ⊕ Fin w ≃ Fin d := finSumFinEquiv.trans (finCongr hfin_out)
  let vIn : Fin r ⊕ Fin k → (Fin d → K) :=
    Sum.elim (fun i => (bWin i : Fin d → K)) (fun j => (bKer j : Fin d → K))
  let vOut : Fin r ⊕ Fin w → (Fin d → K) :=
    Sum.elim (fun i => f (bWin i : Fin d → K)) (fun j => (bWout j : Fin d → K))
  have hli_in : LinearIndependent K vIn := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    simp only [vIn, Sum.elim_inl, Sum.elim_inr] at hc
    have h1 : (∑ i : Fin r, c (Sum.inl i) • (bWin i : Fin d → K)) ∈ Win :=
      Submodule.sum_mem _ fun i _ => Win.smul_mem _ (bWin i).property
    have h2 : (∑ j : Fin k, c (Sum.inr j) • (bKer j : Fin d → K)) ∈ LinearMap.ker f :=
      Submodule.sum_mem _ fun j _ => (LinearMap.ker f).smul_mem _ (bKer j).property
    have hboth : (∑ i : Fin r, c (Sum.inl i) • (bWin i : Fin d → K)) = 0 ∧
        (∑ j : Fin k, c (Sum.inr j) • (bKer j : Fin d → K)) = 0 := by
      have hneg : (∑ i : Fin r, c (Sum.inl i) • (bWin i : Fin d → K)) =
          -(∑ j : Fin k, c (Sum.inr j) • (bKer j : Fin d → K)) := eq_neg_of_add_eq_zero_left hc
      have hmem1 : (∑ i : Fin r, c (Sum.inl i) • (bWin i : Fin d → K)) ∈
          Win ⊓ LinearMap.ker f := ⟨h1, hneg ▸ (LinearMap.ker f).neg_mem h2⟩
      rw [hWin.symm.inf_eq_bot, Submodule.mem_bot] at hmem1
      exact ⟨hmem1, by rw [hmem1, zero_add] at hc; exact hc⟩
    rintro (i | j)
    · exact (Fintype.linearIndependent_iff.mp bWin.linearIndependent) (fun i => c (Sum.inl i))
        (Subtype.ext (by simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
          using hboth.1)) i
    · exact (Fintype.linearIndependent_iff.mp bKer.linearIndependent) (fun j => c (Sum.inr j))
        (Subtype.ext (by simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
          using hboth.2)) j
  have hli_out : LinearIndependent K vOut := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    simp only [vOut, Sum.elim_inl, Sum.elim_inr] at hc
    have h1 : (∑ i : Fin r, c (Sum.inl i) • f (bWin i : Fin d → K)) ∈ LinearMap.range f :=
      Submodule.sum_mem _ fun i _ =>
        (LinearMap.range f).smul_mem _ (LinearMap.mem_range_self f _)
    have h2 : (∑ j : Fin w, c (Sum.inr j) • (bWout j : Fin d → K)) ∈ Wout :=
      Submodule.sum_mem _ fun j _ => Wout.smul_mem _ (bWout j).property
    have hboth : (∑ i : Fin r, c (Sum.inl i) • f (bWin i : Fin d → K)) = 0 ∧
        (∑ j : Fin w, c (Sum.inr j) • (bWout j : Fin d → K)) = 0 := by
      have hneg : (∑ i : Fin r, c (Sum.inl i) • f (bWin i : Fin d → K)) =
          -(∑ j : Fin w, c (Sum.inr j) • (bWout j : Fin d → K)) := eq_neg_of_add_eq_zero_left hc
      have hmem1 : (∑ i : Fin r, c (Sum.inl i) • f (bWin i : Fin d → K)) ∈
          LinearMap.range f ⊓ Wout := ⟨h1, hneg ▸ Wout.neg_mem h2⟩
      rw [hWout.inf_eq_bot, Submodule.mem_bot] at hmem1
      exact ⟨hmem1, by rw [hmem1, zero_add] at hc; exact hc⟩
    rintro (i | j)
    · have hsum_f : f ((∑ i : Fin r, c (Sum.inl i) • bWin i : Win) : Fin d → K) = 0 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] using hboth.1
      have hzero : (∑ i : Fin r, c (Sum.inl i) • bWin i : Win) = 0 :=
        hf_inj (by dsimp only; rw [hsum_f, Submodule.coe_zero, map_zero])
      exact (Fintype.linearIndependent_iff.mp bWin.linearIndependent)
        (fun i => c (Sum.inl i)) hzero i
    · exact (Fintype.linearIndependent_iff.mp bWout.linearIndependent) (fun j => c (Sum.inr j))
        (Subtype.ext (by simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
          using hboth.2)) j
  have hspan_of_sum : ∀ {m : ℕ} {v : Fin r ⊕ Fin m → (Fin d → K)},
      LinearIndependent K v → r + m = d → ⊤ ≤ Submodule.span K (Set.range v) := by
    intro m v hli hrm
    have hcard : Module.finrank K (Submodule.span K (Set.range v)) =
        Module.finrank K (Fin d → K) := by
      rw [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        Module.finrank_fin_fun, hrm]
    exact (Submodule.eq_top_of_finrank_eq hcard).ge
  have hspan_in : ⊤ ≤ Submodule.span K (Set.range vIn) := hspan_of_sum hli_in hfin_in
  have hspan_out : ⊤ ≤ Submodule.span K (Set.range vOut) := hspan_of_sum hli_out hfin_out
  let Bin : Module.Basis (Fin d) K (Fin d → K) := (Module.Basis.mk hli_in hspan_in).reindex eIn
  let Bout : Module.Basis (Fin d) K (Fin d → K) := (Module.Basis.mk hli_out hspan_out).reindex eOut
  let Q : Matrix (Fin d) (Fin d) K := (Pi.basisFun K (Fin d)).toMatrix Bin
  let Pinv : Matrix (Fin d) (Fin d) K := (Pi.basisFun K (Fin d)).toMatrix Bout
  have hQ_unit : IsUnit Q.det :=
    Matrix.isUnit_det_of_left_inverse (B := Bin.toMatrix (Pi.basisFun K (Fin d)))
      (Module.Basis.toMatrix_mul_toMatrix_flip Bin (Pi.basisFun K (Fin d)))
  have hPinv_unit : IsUnit Pinv.det :=
    Matrix.isUnit_det_of_left_inverse (B := Bout.toMatrix (Pi.basisFun K (Fin d)))
      (Module.Basis.toMatrix_mul_toMatrix_flip Bout (Pi.basisFun K (Fin d)))
  let P : Matrix (Fin d) (Fin d) K := Pinv⁻¹
  have hP_unit : IsUnit P.det := by
    rw [Matrix.det_nonsing_inv]
    exact hPinv_unit.ringInverse
  let δ : Fin d → K := fun j => if (j : ℕ) < r then 1 else 0
  refine ⟨P, Q, δ, hP_unit, hQ_unit, ?_⟩
  have hUQ : U * Q = Pinv * Matrix.diagonal δ := by
    ext i j
    have hcolQ : (U * Q) i j = (f (Bin j)) i := by
      simp only [Matrix.mul_apply, f, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Q,
        Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    have hcolP : (Pinv * Matrix.diagonal δ) i j = δ j * (Bout j) i := by
      simp only [Matrix.mul_diagonal, Pinv, Module.Basis.toMatrix_apply, Pi.basisFun_repr,
        mul_comm]
    rw [hcolQ, hcolP]
    by_cases hj : (j : ℕ) < r
    · have hje1 : eIn.symm j = Sum.inl ⟨j.val, hj⟩ := by
        apply eIn.injective
        simp only [Equiv.apply_symm_apply, eIn, Equiv.trans_apply, finSumFinEquiv_apply_left,
          finCongr_apply]
        ext; rfl
      have hje2 : eOut.symm j = Sum.inl ⟨j.val, hj⟩ := by
        apply eOut.injective
        simp only [Equiv.apply_symm_apply, eOut, Equiv.trans_apply, finSumFinEquiv_apply_left,
          finCongr_apply]
        ext; rfl
      have hBin : Bin j = (bWin ⟨j.val, hj⟩ : Fin d → K) := by
        simp only [Bin, Module.Basis.reindex_apply, hje1, Module.Basis.coe_mk, vIn, Sum.elim_inl]
      have hBout : Bout j = f (bWin ⟨j.val, hj⟩ : Fin d → K) := by
        simp only [Bout, Module.Basis.reindex_apply, hje2, Module.Basis.coe_mk, vOut, Sum.elim_inl]
      simp only [hBin, hBout, δ, hj, ↓reduceIte, one_mul]
    · have hjk : j.val - r < k := by omega
      have hje1 : eIn.symm j = Sum.inr ⟨j.val - r, hjk⟩ := by
        apply eIn.injective
        simp only [Equiv.apply_symm_apply, eIn, Equiv.trans_apply, finSumFinEquiv_apply_right,
          finCongr_apply]
        ext; simp only [Fin.val_cast, Fin.val_natAdd]; omega
      have hBin : Bin j = (bKer ⟨j.val - r, hjk⟩ : Fin d → K) := by
        simp only [Bin, Module.Basis.reindex_apply, hje1, Module.Basis.coe_mk, vIn, Sum.elim_inr]
      have hf0 : f (Bin j) = 0 := by
        rw [hBin]
        exact LinearMap.mem_ker.mp (bKer ⟨j.val - r, hjk⟩).property
      simp only [hf0, Pi.zero_apply, δ, hj, ↓reduceIte, zero_mul]
  rw [Matrix.mul_assoc, hUQ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPinv_unit,
    Matrix.one_mul]

/-- **All-field `RA = 1` residual rank lower bound**: for every field `K`, every `d : ℕ`, and
every `U, V : Matrix (Fin d) (Fin d) K`, the linear map `M ↦ Mᵀ - U * M * V` has rank at
least `d.choose 2`. -/
theorem choose_two_le_finrank_range_transposeResidual_one {K : Type*} [Field K] {d : ℕ}
    (U V : Matrix (Fin d) (Fin d) K) :
    d.choose 2 ≤ Module.finrank K
      (LinearMap.range (transposeResidual (fun _ : Fin 1 => U) (fun _ : Fin 1 => V))) := by
  classical
  obtain ⟨P, Q, δ, hP, hQ, hPUQ⟩ := exists_isUnit_mul_mul_eq_diagonal U
  let Pinv := P⁻¹
  have hPinv : IsUnit Pinv.det := by
    rw [Matrix.det_nonsing_inv]; exact hP.ringInverse
  have hQt : IsUnit Qᵀ.det := by rw [Matrix.det_transpose]; exact hQ
  have hPinvt : IsUnit Pinvᵀ.det := by rw [Matrix.det_transpose]; exact hPinv
  let W : Matrix (Fin d) (Fin d) K := Pinvᵀ * V * (Qᵀ)⁻¹
  let Φ : Matrix (Fin d) (Fin d) K ≃ₗ[K] Matrix (Fin d) (Fin d) K :=
    { toFun := fun M' => Q * M' * Pinvᵀ
      invFun := fun M => Q⁻¹ * M * (Pinvᵀ)⁻¹
      map_add' := fun A B => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
      left_inv := fun M' => by
        calc Q⁻¹ * (Q * M' * Pinvᵀ) * (Pinvᵀ)⁻¹
            = (Q⁻¹ * Q) * M' * (Pinvᵀ * (Pinvᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
          _ = M' := by
              rw [Matrix.nonsing_inv_mul _ hQ, Matrix.mul_nonsing_inv _ hPinvt,
                Matrix.one_mul, Matrix.mul_one]
      right_inv := fun M => by
        calc Q * (Q⁻¹ * M * (Pinvᵀ)⁻¹) * Pinvᵀ
            = (Q * Q⁻¹) * M * ((Pinvᵀ)⁻¹ * Pinvᵀ) := by simp only [Matrix.mul_assoc]
          _ = M := by
              rw [Matrix.mul_nonsing_inv _ hQ, Matrix.nonsing_inv_mul _ hPinvt,
                Matrix.one_mul, Matrix.mul_one] }
  let L := transposeResidual (fun _ : Fin 1 => U) (fun _ : Fin 1 => V)
  let L' := transposeResidual (fun _ : Fin 1 => Matrix.diagonal δ) (fun _ : Fin 1 => W)
  have hker_eq : ∀ M' : Matrix (Fin d) (Fin d) K,
      Φ M' ∈ LinearMap.ker L ↔ M' ∈ LinearMap.ker L' := by
    intro M'
    simp only [LinearMap.mem_ker, L, L', transposeResidual_apply, Finset.univ_unique,
      Finset.sum_singleton, sub_eq_zero, Φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hUQ : U * Q = Pinv * Matrix.diagonal δ := by
      calc U * Q = Pinv * (P * U * Q) := by
            simp only [← Matrix.mul_assoc, Pinv, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
        _ = Pinv * Matrix.diagonal δ := by rw [hPUQ]
    constructor
    · intro h
      have h1 : Pinv * M'ᵀ * Qᵀ = Pinv * (Matrix.diagonal δ * M' * Pinvᵀ * V) := by
        calc Pinv * M'ᵀ * Qᵀ = (Q * M' * Pinvᵀ)ᵀ := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = U * (Q * M' * Pinvᵀ) * V := h
          _ = (U * Q) * M' * Pinvᵀ * V := by simp only [Matrix.mul_assoc]
          _ = Pinv * (Matrix.diagonal δ * M' * Pinvᵀ * V) := by
              rw [hUQ]; simp only [Matrix.mul_assoc]
      have h2 := congrArg (fun X => P * X * (Qᵀ)⁻¹) h1
      have hl : P * (Pinv * M'ᵀ * Qᵀ) * (Qᵀ)⁻¹ = M'ᵀ := by
        calc P * (Pinv * M'ᵀ * Qᵀ) * (Qᵀ)⁻¹
            = (P * Pinv) * M'ᵀ * (Qᵀ * (Qᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
          _ = M'ᵀ := by
              rw [Matrix.mul_nonsing_inv _ hP, Matrix.mul_nonsing_inv _ hQt,
                Matrix.one_mul, Matrix.mul_one]
      have hr : P * (Pinv * (Matrix.diagonal δ * M' * Pinvᵀ * V)) * (Qᵀ)⁻¹ =
          Matrix.diagonal δ * M' * W := by
        calc P * (Pinv * (Matrix.diagonal δ * M' * Pinvᵀ * V)) * (Qᵀ)⁻¹
            = (P * Pinv) * (Matrix.diagonal δ * M' * (Pinvᵀ * V * (Qᵀ)⁻¹)) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal δ * M' * W := by
                rw [Matrix.mul_nonsing_inv _ hP, Matrix.one_mul]
      exact hl.symm.trans (h2.trans hr)
    · intro h
      calc (Q * M' * Pinvᵀ)ᵀ
          = Pinv * M'ᵀ * Qᵀ := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = Pinv * (Matrix.diagonal δ * M' * W) * Qᵀ := by rw [h]
        _ = (Pinv * Matrix.diagonal δ) * M' * Pinvᵀ * V * ((Qᵀ)⁻¹ * Qᵀ) := by
              simp only [W, Matrix.mul_assoc]
        _ = (U * Q) * M' * Pinvᵀ * V := by
              rw [hUQ, Matrix.nonsing_inv_mul _ hQt, Matrix.mul_one]
        _ = U * (Q * M' * Pinvᵀ) * V := by simp only [Matrix.mul_assoc]
  have hker_dim : Module.finrank K (LinearMap.ker L) = Module.finrank K (LinearMap.ker L') := by
    let eKer : LinearMap.ker L' ≃ₗ[K] LinearMap.ker L :=
      { toFun := fun x => ⟨Φ x.val, (hker_eq x.val).mpr x.property⟩
        invFun := fun y => ⟨Φ.symm y.val, (hker_eq (Φ.symm y.val)).mp (by
          rw [Φ.apply_symm_apply]; exact y.property)⟩
        map_add' := fun a b => Subtype.ext (Φ.map_add a.val b.val)
        map_smul' := fun c a => Subtype.ext (Φ.map_smul c a.val)
        left_inv := fun x => Subtype.ext (Φ.symm_apply_apply x.val)
        right_inv := fun y => Subtype.ext (Φ.apply_symm_apply y.val) }
    exact eKer.finrank_eq.symm
  have hsum_inf := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker L')
    (strictUpperSubmodule K d)
  rw [inf_strictUpperSubmodule_eq_bot δ W, finrank_bot, add_zero,
    finrank_strictUpperSubmodule] at hsum_inf
  have hle_total : Module.finrank K (LinearMap.ker L') + d.choose 2 ≤
      Module.finrank K (Matrix (Fin d) (Fin d) K) :=
    hsum_inf ▸ Submodule.finrank_le _
  have hrn : Module.finrank K (LinearMap.range L) + Module.finrank K (LinearMap.ker L') =
      Module.finrank K (Matrix (Fin d) (Fin d) K) := by
    rw [← hker_dim]
    exact LinearMap.finrank_range_add_finrank_ker L
  change d.choose 2 ≤ Module.finrank K (LinearMap.range L)
  omega

/-- **Exact all-field `RA ≤ 1` lower bound** (transpose-split form): over every field `K`,
if `HasTransposeSplit K d d RA RB` holds with `RA ≤ 1`, then `d.choose 2 ≤ RB`. -/
theorem choose_two_le_of_hasTransposeSplit_le_one {K : Type*} [Field K] {d RA RB : ℕ}
    (hRA : RA ≤ 1) (h : HasTransposeSplit K d d RA RB) : d.choose 2 ≤ RB := by
  rw [hasTransposeSplit_iff_exists_residual_finrank_le] at h
  obtain ⟨U, V, hRB⟩ := h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hRA with rfl | rfl
  · have htr : transposeResidual U V =
        transposeResidual (fun _ : Fin 1 => (0 : Matrix (Fin d) (Fin d) K))
          (fun _ : Fin 1 => 0) := by
      ext M i j
      simp only [transposeResidual_apply, Finset.univ_eq_empty, Finset.sum_empty,
        Finset.univ_unique, Finset.sum_singleton, Matrix.zero_mul]
    rw [htr] at hRB
    exact (choose_two_le_finrank_range_transposeResidual_one 0 0).trans hRB
  · have hUV : transposeResidual U V =
        transposeResidual (fun _ : Fin 1 => U 0) (fun _ : Fin 1 => V 0) := by
      ext M i j
      simp only [transposeResidual_apply, Finset.univ_unique, Finset.sum_singleton,
        Fin.default_eq_zero]
    rw [hUV] at hRB
    exact (choose_two_le_finrank_range_transposeResidual_one (U 0) (V 0)).trans hRB

/-- **Exact all-field `RA ≤ 1` lower bound** (partial-transpose form): over every field `K`,
if `X + partialTransposeRight Y = 1` with `X.rank ≤ 1` and `Y.rank ≤ RB`, then
`d.choose 2 ≤ RB`. -/
theorem choose_two_le_of_hasPartialTransposeSplit_le_one {K : Type*} [Field K] {d RA RB : ℕ}
    (hRA : RA ≤ 1) (h : HasPartialTransposeSplit K d d RA RB) : d.choose 2 ≤ RB :=
  choose_two_le_of_hasTransposeSplit_le_one hRA
    (hasPartialTransposeSplit_iff_hasTransposeSplit.mp h)

/-- At `RA = 1`, `d.choose 2` is the exact minimum value of `RB` over every field `K`. -/
theorem exact_min_RB_of_RA_one (K : Type*) [Field K] (d : ℕ) :
    (∀ RB, HasTransposeSplit K d d 1 RB → d.choose 2 ≤ RB) ∧
      HasTransposeSplit K d d 1 (d.choose 2) :=
  ⟨fun _ h => choose_two_le_of_hasTransposeSplit_le_one le_rfl h,
    hasTransposeSplit_one_choose_two K d⟩

end RankOneLowerBound

/-! ### Section 4: Frobenius and operator-norm (Schatten-`∞`) lower bounds over `ℝ` and `ℂ` -/

section SchattenBounds

variable {ι κ 𝕜 : Type*}

/-- Squared Frobenius (Hilbert–Schmidt) norm `∑ i, ∑ j, ‖A i j‖ ^ 2`. -/
@[expose] noncomputable def frobSq [Fintype ι] [Fintype κ] [RCLike 𝕜] (A : Matrix ι κ 𝕜) : ℝ :=
  ∑ i : ι, ∑ j : κ, ‖A i j‖ ^ 2

/-- Euclidean operator norm (Schatten-`∞` norm) `‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖`. -/
@[expose] noncomputable def opNorm [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖

theorem frobSq_nonneg [Fintype ι] [Fintype κ] [RCLike 𝕜] (A : Matrix ι κ 𝕜) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem opNorm_nonneg [Fintype ι] [DecidableEq ι] [RCLike 𝕜] (A : Matrix ι ι 𝕜) :
    0 ≤ opNorm A :=
  norm_nonneg _

theorem frobSq_eq_zero_iff [Fintype ι] [Fintype κ] [RCLike 𝕜] (A : Matrix ι κ 𝕜) :
    frobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => sq_nonneg ‖A x y‖).mp h i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
      sq_nonneg ‖A i y‖).mp h1 j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · rintro rfl
    simp only [frobSq, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]

theorem frobSq_eq_re_trace_conjTranspose_mul_self [Fintype ι] [Fintype κ] [RCLike 𝕜]
    (A : Matrix ι κ 𝕜) :
    frobSq A = RCLike.re (Aᴴ * A).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h1 : star (A i j) * A i j = ((‖A i j‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← starRingEnd_apply, RCLike.conj_mul, RCLike.ofReal_pow]
  rw [h1, RCLike.ofReal_re]

/-- Trace of `A : Matrix ι ι 𝕜` equals `∑ k, inner 𝕜 (b k) (A.toEuclideanLin (b k))` for any
orthonormal basis `b` of `EuclideanSpace 𝕜 ι`. -/
private theorem trace_eq_sum_inner_orthonormalBasis [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {α : Type*} [Fintype α]
    (b : OrthonormalBasis α 𝕜 (EuclideanSpace 𝕜 ι)) (A : Matrix ι ι 𝕜) :
    A.trace = ∑ k : α, inner 𝕜 (b k) (A.toEuclideanLin (b k)) := by
  classical
  have h1 : A.trace = LinearMap.trace 𝕜 (EuclideanSpace 𝕜 ι) A.toEuclideanLin := by
    have htoLin : A.toEuclideanLin =
        Matrix.toLin (EuclideanSpace.basisFun ι 𝕜).toBasis
          (EuclideanSpace.basisFun ι 𝕜).toBasis A :=
      congrFun (congrArg DFunLike.coe Matrix.toEuclideanLin_eq_toLin_orthonormal) A
    rw [htoLin, LinearMap.trace_eq_matrix_trace 𝕜 (EuclideanSpace.basisFun ι 𝕜).toBasis,
      LinearMap.toMatrix_toLin]
  rw [h1, LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.repr_apply_apply]

/-- Squared Frobenius norm equals `∑ k, ‖A.toEuclideanLin (b k)‖ ^ 2` for any orthonormal
basis `b`. -/
private theorem frobSq_eq_sum_norm_sq_orthonormalBasis [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {α : Type*} [Fintype α]
    (b : OrthonormalBasis α 𝕜 (EuclideanSpace 𝕜 ι)) (A : Matrix ι ι 𝕜) :
    frobSq A = ∑ k : α, ‖A.toEuclideanLin (b k)‖ ^ 2 := by
  classical
  rw [frobSq_eq_re_trace_conjTranspose_mul_self, trace_eq_sum_inner_orthonormalBasis b, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmul : (Aᴴ * A).toEuclideanLin (b k) =
      (Aᴴ).toEuclideanLin (A.toEuclideanLin (b k)) := by
    ext i
    change ((Aᴴ * A) *ᵥ (b k).ofLp) i = (Aᴴ *ᵥ (A *ᵥ (b k).ofLp)) i
    rw [Matrix.mulVec_mulVec]
  rw [hmul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq]

/-- Helper constructing an orthonormal basis of `EuclideanSpace 𝕜 ι` adapted to `S ⊕ Sᗮ`. -/
private theorem exists_orthonormalBasis_range [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) :
    ∃ (b₁ : OrthonormalBasis (Fin A.rank) 𝕜 (LinearMap.range A.toEuclideanLin))
      (b₂ : OrthonormalBasis (Fin (Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin)ᗮ)) 𝕜
        (LinearMap.range A.toEuclideanLin)ᗮ)
      (b : OrthonormalBasis
        (Fin A.rank ⊕ Fin (Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin)ᗮ)) 𝕜
        (EuclideanSpace 𝕜 ι)),
      (∀ i, b (Sum.inl i) = (b₁ i : EuclideanSpace 𝕜 ι)) ∧
      (∀ j, b (Sum.inr j) = (b₂ j : EuclideanSpace 𝕜 ι)) := by
  let S := LinearMap.range A.toEuclideanLin
  have hrank : Module.finrank 𝕜 S = A.rank := by
    let e : (ι → 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 ι := (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).symm
    have hcomp : A.toEuclideanLin = e.toLinearMap.comp (A.mulVecLin.comp e.symm.toLinearMap) := by
      ext x i; rfl
    have hmap : S = (LinearMap.range A.mulVecLin).map e.toLinearMap := by
      ext y
      simp only [S, hcomp, LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
        LinearMap.comp_apply]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨A.mulVecLin (e.symm x), ⟨e.symm x, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
        exact ⟨e w, by simp only [LinearEquiv.symm_apply_apply]⟩
    rw [hmap, LinearEquiv.finrank_map_eq, Matrix.finrank_range_mulVecLin]
  let b₁ : OrthonormalBasis (Fin A.rank) 𝕜 S :=
    (stdOrthonormalBasis 𝕜 S).reindex (finCongr hrank)
  let b₂ : OrthonormalBasis (Fin (Module.finrank 𝕜 Sᗮ)) 𝕜 Sᗮ := stdOrthonormalBasis 𝕜 Sᗮ
  let v : Fin A.rank ⊕ Fin (Module.finrank 𝕜 Sᗮ) → EuclideanSpace 𝕜 ι :=
    Sum.elim (fun i => (b₁ i : EuclideanSpace 𝕜 ι)) (fun j => (b₂ j : EuclideanSpace 𝕜 ι))
  have horth : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]
    rintro (i | j) (i' | j')
    · simpa only [v, Sum.elim_inl, Sum.inl.injEq, Submodule.coe_inner] using
        (orthonormal_iff_ite.mp b₁.orthonormal) i i'
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (b₁ i).property (b₂ j').property
    · simp only [v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal (b₁ i').property (b₂ j).property
    · simpa only [v, Sum.elim_inr, Sum.inr.injEq, Submodule.coe_inner] using
        (orthonormal_iff_ite.mp b₂.orthonormal) j j'
  have hspan : ⊤ ≤ Submodule.span 𝕜 (Set.range v) := by
    have hcard : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) =
        Module.finrank 𝕜 (EuclideanSpace 𝕜 ι) := by
      rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, ← hrank, Submodule.finrank_add_finrank_orthogonal]
    exact (Submodule.eq_top_of_finrank_eq hcard).ge
  let b : OrthonormalBasis (Fin A.rank ⊕ Fin (Module.finrank 𝕜 Sᗮ)) 𝕜 (EuclideanSpace 𝕜 ι) :=
    (Module.Basis.mk horth.linearIndependent hspan).toOrthonormalBasis
      (by simpa only [Module.Basis.coe_mk] using horth)
  refine ⟨b₁, b₂, b, fun i => ?_, fun j => ?_⟩
  · simp only [b, Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk, v, Sum.elim_inl]
  · simp only [b, Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk, v, Sum.elim_inr]

/-- **Trace–operator-norm inequality**: `‖A.trace‖ ≤ A.rank * opNorm A` for any square matrix
over `ℝ` or `ℂ`. -/
theorem norm_trace_le_rank_mul_opNorm [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) :
    ‖A.trace‖ ≤ (A.rank : ℝ) * opNorm A := by
  obtain ⟨_, b₂, b, _, hb₂⟩ := exists_orthonormalBasis_range A
  rw [trace_eq_sum_inner_orthonormalBasis b, Fintype.sum_sum_type]
  have hzero : ∑ j, inner 𝕜 (b (Sum.inr j)) (A.toEuclideanLin (b (Sum.inr j))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hb₂ j]
    exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) (b₂ j).property
  rw [hzero, add_zero]
  calc ‖∑ i : Fin A.rank, inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖
      ≤ ∑ i : Fin A.rank, ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin A.rank, opNorm A := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hbn : ‖b (Sum.inl i)‖ = 1 := b.orthonormal.1 (Sum.inl i)
        calc ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖
            ≤ ‖b (Sum.inl i)‖ * ‖A.toEuclideanLin (b (Sum.inl i))‖ := norm_inner_le_norm _ _
          _ = ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) A) (b (Sum.inl i))‖ := by
              rw [hbn, one_mul]; rfl
          _ ≤ opNorm A * ‖b (Sum.inl i)‖ := (Matrix.toEuclideanCLM (𝕜 := 𝕜) A).le_opNorm _
          _ = opNorm A := by rw [hbn, mul_one]
    _ = (A.rank : ℝ) * opNorm A := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Trace–Frobenius Cauchy–Schwarz inequality**: `‖A.trace‖ ^ 2 ≤ A.rank * frobSq A` for any
square matrix over `ℝ` or `ℂ`. -/
theorem norm_trace_sq_le_rank_mul_frobSq [Fintype ι] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) :
    ‖A.trace‖ ^ 2 ≤ (A.rank : ℝ) * frobSq A := by
  classical
  obtain ⟨_, b₂, b, _, hb₂⟩ := exists_orthonormalBasis_range A
  rw [trace_eq_sum_inner_orthonormalBasis b, frobSq_eq_sum_norm_sq_orthonormalBasis b,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hzero : ∑ j, inner 𝕜 (b (Sum.inr j)) (A.toEuclideanLin (b (Sum.inr j))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hb₂ j]
    exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) (b₂ j).property
  rw [hzero, add_zero]
  have h1 : ‖∑ i : Fin A.rank, inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖ ^ 2 ≤
      (∑ i : Fin A.rank, ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have h2 : (∑ i : Fin A.rank, ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖) ^ 2 ≤
      (A.rank : ℝ) * ∑ i : Fin A.rank,
        ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖ ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : Fin A.rank =>
          ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖))
  have h3 : ∑ i : Fin A.rank,
      ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖ ^ 2 ≤
      ∑ i : Fin A.rank, ‖A.toEuclideanLin (b (Sum.inl i))‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hbn : ‖b (Sum.inl i)‖ = 1 := b.orthonormal.1 (Sum.inl i)
    calc ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖ ^ 2
        ≤ (‖b (Sum.inl i)‖ * ‖A.toEuclideanLin (b (Sum.inl i))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖A.toEuclideanLin (b (Sum.inl i))‖ ^ 2 := by rw [hbn, one_mul]
  have h4 : ∑ i : Fin A.rank, ‖A.toEuclideanLin (b (Sum.inl i))‖ ^ 2 ≤
      (∑ i : Fin A.rank, ‖A.toEuclideanLin (b (Sum.inl i))‖ ^ 2) +
        ∑ j, ‖A.toEuclideanLin (b (Sum.inr j))‖ ^ 2 :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) (Nat.cast_nonneg _)))

/-- Trace identity for `X + partialTransposeRight Y = 1`: `X.trace + Y.trace = dX * dY`. -/
theorem trace_add_trace_of_partialTranspose_eq_one [RCLike 𝕜] {dX dY : ℕ}
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hEq : X + partialTransposeRight Y = 1) :
    X.trace + Y.trace = ((dX * dY : ℕ) : 𝕜) := by
  have htr := congrArg Matrix.trace hEq
  rw [Matrix.trace_add, partialTransposeRight_trace, Matrix.trace_one, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at htr
  exact htr

/-- **Asymmetric operator-norm (Schatten-`∞`) lower bound**:
if `X + partialTransposeRight Y = 1` over `ℝ` or `ℂ` with `X.rank ≤ RA`, `Y.rank ≤ RB`, then
`dX * dY ≤ RA * opNorm X + RB * opNorm Y`. -/
theorem mul_le_rank_mul_opNorm_add [RCLike 𝕜] {dX dY RA RB : ℕ}
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hX : X.rank ≤ RA) (hY : Y.rank ≤ RB) (hEq : X + partialTransposeRight Y = 1) :
    ((dX * dY : ℕ) : ℝ) ≤ (RA : ℝ) * opNorm X + (RB : ℝ) * opNorm Y := by
  have htr := trace_add_trace_of_partialTranspose_eq_one hEq
  have hnorm : ((dX * dY : ℕ) : ℝ) ≤ ‖X.trace‖ + ‖Y.trace‖ := by
    have h1 : ‖((dX * dY : ℕ) : 𝕜)‖ = ((dX * dY : ℕ) : ℝ) := RCLike.norm_natCast _
    rw [← h1, ← htr]
    exact norm_add_le _ _
  have h1 : ‖X.trace‖ ≤ (RA : ℝ) * opNorm X :=
    (norm_trace_le_rank_mul_opNorm X).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hX) (opNorm_nonneg X))
  have h2 : ‖Y.trace‖ ≤ (RB : ℝ) * opNorm Y :=
    (norm_trace_le_rank_mul_opNorm Y).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hY) (opNorm_nonneg Y))
  linarith

/-- **Operator-norm (Schatten-`∞`) lower bound**:
`dX * dY ≤ max RA RB * (opNorm X + opNorm Y)` whenever `X + partialTransposeRight Y = 1`
with `X.rank ≤ RA` and `Y.rank ≤ RB`. -/
theorem mul_le_max_mul_opNorm_add [RCLike 𝕜] {dX dY RA RB : ℕ}
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hX : X.rank ≤ RA) (hY : Y.rank ≤ RB) (hEq : X + partialTransposeRight Y = 1) :
    ((dX * dY : ℕ) : ℝ) ≤ (max RA RB : ℝ) * (opNorm X + opNorm Y) := by
  have h := mul_le_rank_mul_opNorm_add hX hY hEq
  have hA : (RA : ℝ) ≤ (max RA RB : ℕ) := Nat.cast_le.mpr (le_max_left RA RB)
  have hB : (RB : ℝ) ≤ (max RA RB : ℕ) := Nat.cast_le.mpr (le_max_right RA RB)
  have h1 : (RA : ℝ) * opNorm X ≤ (max RA RB : ℝ) * opNorm X :=
    mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_max] using hA) (opNorm_nonneg X)
  have h2 : (RB : ℝ) * opNorm Y ≤ (max RA RB : ℝ) * opNorm Y :=
    mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_max] using hB) (opNorm_nonneg Y)
  linarith

/-- Elementary two-term Cauchy–Schwarz inequality without square roots. -/
private theorem sq_add_le_add_mul_add {a b r₁ r₂ f₁ f₂ : ℝ}
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (h1 : a ^ 2 ≤ r₁ * f₁) (h2 : b ^ 2 ≤ r₂ * f₂) :
    (a + b) ^ 2 ≤ (r₁ + r₂) * (f₁ + f₂) := by
  have hcross_sq : (2 * a * b) ^ 2 ≤ (r₁ * f₂ + r₂ * f₁) ^ 2 := by
    have hprod : a ^ 2 * b ^ 2 ≤ (r₁ * f₁) * (r₂ * f₂) :=
      mul_le_mul h1 h2 (sq_nonneg b) (mul_nonneg hr₁ hf₁)
    nlinarith [sq_nonneg (r₁ * f₂ - r₂ * f₁)]
  have hcross : 2 * a * b ≤ r₁ * f₂ + r₂ * f₁ := by
    nlinarith [mul_nonneg hr₁ hf₂, mul_nonneg hr₂ hf₁, mul_nonneg _ha _hb]
  nlinarith

/-- Monotone rank bound `‖A.trace‖ ^ 2 ≤ R * frobSq A` from `A.rank ≤ R`. -/
private theorem norm_trace_sq_le_of_rank_le [Fintype ι] [RCLike 𝕜] {R : ℕ}
    {A : Matrix ι ι 𝕜} (hA : A.rank ≤ R) :
    ‖A.trace‖ ^ 2 ≤ (R : ℝ) * frobSq A :=
  (norm_trace_sq_le_rank_mul_frobSq A).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) (frobSq_nonneg A))

/-- **Frobenius lower bound**:
`(dX * dY) ^ 2 ≤ (RA + RB) * (frobSq X + frobSq Y)` whenever `X + partialTransposeRight Y = 1`
with `X.rank ≤ RA` and `Y.rank ≤ RB`. -/
theorem sq_mul_le_add_mul_frobSq_add [RCLike 𝕜] {dX dY RA RB : ℕ}
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hX : X.rank ≤ RA) (hY : Y.rank ≤ RB) (hEq : X + partialTransposeRight Y = 1) :
    ((dX * dY : ℕ) : ℝ) ^ 2 ≤ ((RA + RB : ℕ) : ℝ) * (frobSq X + frobSq Y) := by
  have htr := trace_add_trace_of_partialTranspose_eq_one hEq
  have hnorm : ((dX * dY : ℕ) : ℝ) ≤ ‖X.trace‖ + ‖Y.trace‖ := by
    have h1 : ‖((dX * dY : ℕ) : 𝕜)‖ = ((dX * dY : ℕ) : ℝ) := RCLike.norm_natCast _
    rw [← h1, ← htr]
    exact norm_add_le _ _
  have hsq := sq_add_le_add_mul_add (norm_nonneg _) (norm_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (frobSq_nonneg _) (frobSq_nonneg _)
    (norm_trace_sq_le_of_rank_le hX) (norm_trace_sq_le_of_rank_le hY)
  rw [Nat.cast_add]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hnorm 2).trans hsq

/-- General properties of a scaled orthogonal outer-product sum
`M = (s : 𝕜) • ∑ a : Fin r, vecMulVec (v a) (star (v a))` when the vectors `v a` are pairwise
orthogonal with constant squared norm `c > 0`. -/
theorem scaledOrthogonalOuterSum_props [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {r : ℕ}
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (v : Fin r → ι → 𝕜)
    (horth : ∀ a b : Fin r, ∑ x : ι, star (v a x) * v b x = if a = b then (c : 𝕜) else 0) :
    let M : Matrix ι ι 𝕜 := (s : 𝕜) • ∑ a : Fin r, Matrix.vecMulVec (v a) (star (v a))
    M.PosSemidef ∧ M.IsHermitian ∧ M * M = ((s * c : ℝ) : 𝕜) • M ∧
      M.trace = (((r : ℝ) * (s * c) : ℝ) : 𝕜) ∧
      frobSq M = (r : ℝ) * (s * c) ^ 2 ∧ M.rank = r ∧
      (0 < r → opNorm M = s * c) := by
  intro M
  let C : Matrix ι (Fin r) 𝕜 := Matrix.of fun x a => ((Real.sqrt s : ℝ) : 𝕜) * v a x
  have hM_eq_CC : M = C * Cᴴ := by
    ext x y
    simp only [M, C, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      RCLike.star_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsq : ((Real.sqrt s : ℝ) : 𝕜) * ((Real.sqrt s : ℝ) : 𝕜) = (s : 𝕜) := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hs.le]
    calc (s : 𝕜) * (v a x * starRingEnd 𝕜 (v a y))
        = (((Real.sqrt s : ℝ) : 𝕜) * ((Real.sqrt s : ℝ) : 𝕜)) *
            (v a x * starRingEnd 𝕜 (v a y)) := by rw [hsq]
      _ = ((Real.sqrt s : ℝ) : 𝕜) * v a x *
            (((Real.sqrt s : ℝ) : 𝕜) * starRingEnd 𝕜 (v a y)) := by ring
      _ = ((Real.sqrt s : ℝ) : 𝕜) * v a x *
            (starRingEnd 𝕜 (((Real.sqrt s : ℝ) : 𝕜) * v a y)) := by
            rw [map_mul, RCLike.conj_ofReal]
  have hpsd : M.PosSemidef := hM_eq_CC ▸ Matrix.posSemidef_self_mul_conjTranspose C
  have hherm : M.IsHermitian := hpsd.isHermitian
  have hmul : M * M = ((s * c : ℝ) : 𝕜) • M := by
    have hCtC : Cᴴ * C = ((s * c : ℝ) : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜) := by
      ext a b
      simp only [C, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, RCLike.star_def, map_mul,
        RCLike.conj_ofReal]
      have hsq : ((Real.sqrt s : ℝ) : 𝕜) * ((Real.sqrt s : ℝ) : 𝕜) = (s : 𝕜) := by
        rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hs.le]
      have hsum : ∑ x : ι, (((Real.sqrt s : ℝ) : 𝕜) * starRingEnd 𝕜 (v a x)) *
            (((Real.sqrt s : ℝ) : 𝕜) * v b x) =
          (s : 𝕜) * ∑ x : ι, star (v a x) * v b x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        calc (((Real.sqrt s : ℝ) : 𝕜) * starRingEnd 𝕜 (v a x)) *
              (((Real.sqrt s : ℝ) : 𝕜) * v b x)
            = (((Real.sqrt s : ℝ) : 𝕜) * ((Real.sqrt s : ℝ) : 𝕜)) *
                (starRingEnd 𝕜 (v a x) * v b x) := by ring
          _ = (s : 𝕜) * (star (v a x) * v b x) := by rw [hsq, RCLike.star_def]
      rw [hsum, horth a b]
      split_ifs <;> ring
    calc M * M = C * (Cᴴ * C) * Cᴴ := by rw [hM_eq_CC]; simp only [Matrix.mul_assoc]
      _ = C * (((s * c : ℝ) : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜)) * Cᴴ := by rw [hCtC]
      _ = ((s * c : ℝ) : 𝕜) • (C * Cᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = ((s * c : ℝ) : 𝕜) • M := by rw [hM_eq_CC]
  have htr : M.trace = (((r : ℝ) * (s * c) : ℝ) : 𝕜) := by
    simp only [M, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have htr1 : ∀ a : Fin r, (Matrix.vecMulVec (v a) (star (v a))).trace = (c : 𝕜) := by
      intro a
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      have h := horth a a
      simp only [↓reduceIte] at h
      rw [← h]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    simp only [htr1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      RCLike.ofReal_mul, RCLike.ofReal_natCast]
    ring
  have hfrob : frobSq M = (r : ℝ) * (s * c) ^ 2 := by
    rw [frobSq_eq_re_trace_conjTranspose_mul_self, hherm.eq, hmul, Matrix.trace_smul, htr,
      smul_eq_mul, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    ring
  have hrank : M.rank = r := by
    have hle : M.rank ≤ r := by
      rw [hM_eq_CC]
      exact (Matrix.rank_mul_le_left C Cᴴ).trans (by
        simpa only [Fintype.card_fin] using Matrix.rank_le_card_width C)
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact Nat.le_zero.mp hle
    · have hge : r ≤ M.rank := by
        have hcs := norm_trace_sq_le_rank_mul_frobSq M
        rw [htr, hfrob, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at hcs
        have hpos : 0 < (r : ℝ) * (s * c) ^ 2 := by positivity
        have hcast : (r : ℝ) ≤ (M.rank : ℝ) := by nlinarith
        exact Nat.cast_le.mp hcast
      exact le_antisymm hle hge
  have hop : 0 < r → opNorm M = s * c := by
    intro hr
    have hle : opNorm M ≤ s * c := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hs.le hc.le) fun u => ?_
      by_cases hMu : ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u‖ = 0
      · rw [hMu]; exact mul_nonneg (mul_nonneg hs.le hc.le) (norm_nonneg u)
      · have hpos : 0 < ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hMu)
        have hsq : ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u‖ ^ 2 ≤
            (s * c) * ‖u‖ * ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u‖ := by
          have h1 : ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u‖ ^ 2 =
              RCLike.re (inner 𝕜 u (((s * c : ℝ) : 𝕜) • (Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u)) := by
            rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
            congr 1
            change inner 𝕜 (M.toEuclideanLin u) (M.toEuclideanLin u) = _
            rw [← LinearMap.adjoint_inner_right M.toEuclideanLin,
              ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hherm.eq]
            have hMM : M.toEuclideanLin (M.toEuclideanLin u) =
                ((s * c : ℝ) : 𝕜) • (Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u := by
              ext i
              change (M *ᵥ (M *ᵥ u.ofLp)) i = (((s * c : ℝ) : 𝕜) • (M *ᵥ u.ofLp)) i
              rw [Matrix.mulVec_mulVec, hmul, Matrix.smul_mulVec]
            rw [hMM]
          rw [h1, inner_smul_right, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
          have hcs : RCLike.re (inner 𝕜 u ((Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u)) ≤
              ‖u‖ * ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u‖ :=
            (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
          nlinarith [mul_nonneg hs.le hc.le]
        nlinarith
    have hge : s * c ≤ opNorm M := by
      have htr_le := norm_trace_le_rank_mul_opNorm M
      rw [htr, hrank, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at htr_le
      have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      nlinarith
    exact le_antisymm hle hge
  exact ⟨hpsd, hherm, hmul, htr, hfrob, hrank, hop⟩

/-- Equality condition for the two-term Cauchy–Schwarz inequality. -/
private theorem sq_add_eq_add_mul_add_imp {a b r₁ r₂ f₁ f₂ : ℝ}
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (h1 : a ^ 2 ≤ r₁ * f₁) (h2 : b ^ 2 ≤ r₂ * f₂)
    (heq : (a + b) ^ 2 = (r₁ + r₂) * (f₁ + f₂)) :
    r₁ * f₂ = r₂ * f₁ ∧ a ^ 2 = r₁ * f₁ ∧ b ^ 2 = r₂ * f₂ := by
  have hprod : a ^ 2 * b ^ 2 ≤ (r₁ * f₁) * (r₂ * f₂) :=
    mul_le_mul h1 h2 (sq_nonneg b) (mul_nonneg hr₁ hf₁)
  have hcross_sq : (2 * a * b) ^ 2 ≤ (r₁ * f₂ + r₂ * f₁) ^ 2 := by
    nlinarith [sq_nonneg (r₁ * f₂ - r₂ * f₁)]
  have hcross : 2 * a * b ≤ r₁ * f₂ + r₂ * f₁ := by
    nlinarith [mul_nonneg hr₁ hf₂, mul_nonneg hr₂ hf₁, mul_nonneg _ha _hb]
  have h2eq : 2 * a * b = r₁ * f₂ + r₂ * f₁ := by linarith
  have h1eq : a ^ 2 = r₁ * f₁ := by linarith
  have h2eq' : b ^ 2 = r₂ * f₂ := by linarith
  have hdiff : (r₁ * f₂ - r₂ * f₁) ^ 2 = 0 := by nlinarith
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff), h1eq, h2eq'⟩

private theorem eq_of_sq_eq_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith

/-- Any matrix with `A.rank ≤ R`, `Re(tr A) = R * c`, and `frobSq A = R * c ^ 2` (`c > 0`) is
`c` times a rank-`R` Hermitian orthogonal projector. -/
private theorem eq_smul_projector_of_rank_trace_frobSq [Fintype ι] [RCLike 𝕜]
    {R : ℕ} {c : ℝ} (hc : 0 < c) {A : Matrix ι ι 𝕜}
    (hA_rk : A.rank ≤ R) (hA_re : RCLike.re A.trace = (R : ℝ) * c)
    (hA_frob : frobSq A = (R : ℝ) * c ^ 2) :
    ∃ P : Matrix ι ι 𝕜, P.IsHermitian ∧ P * P = P ∧ P.rank = R ∧ A = (c : 𝕜) • P := by
  classical
  have hRk_eq : A.rank = R := by
    rcases Nat.eq_zero_or_pos R with rfl | hRpos
    · exact Nat.le_zero.mp hA_rk
    · have hcsA := norm_trace_sq_le_rank_mul_frobSq A
      have hnorm_ge : (R : ℝ) * c ≤ ‖A.trace‖ := hA_re ▸ RCLike.re_le_norm A.trace
      have hsqA : ((R : ℝ) * c) ^ 2 ≤ (A.rank : ℝ) * ((R : ℝ) * c ^ 2) :=
        (pow_le_pow_left₀ (by positivity) hnorm_ge 2).trans (hA_frob ▸ hcsA)
      have hRge : R ≤ A.rank := by
        have hpos : 0 < (R : ℝ) * c ^ 2 := by positivity
        exact Nat.cast_le.mp (by nlinarith : (R : ℝ) ≤ (A.rank : ℝ))
      exact le_antisymm hA_rk hRge
  obtain ⟨b₁, _, _, _, _⟩ := exists_orthonormalBasis_range A
  let v : Fin A.rank → ι → 𝕜 := fun i => (b₁ i : EuclideanSpace 𝕜 ι).ofLp
  have horth : ∀ a b : Fin A.rank,
      ∑ x, star (v a x) * v b x = if a = b then ((1 : ℝ) : 𝕜) else 0 := by
    intro a b
    have hi := (orthonormal_iff_ite.mp b₁.orthonormal) a b
    simpa only [Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply, ← starRingEnd_apply,
      RCLike.ofReal_one, v, mul_comm] using hi
  have hPprops := scaledOrthogonalOuterSum_props zero_lt_one zero_lt_one v horth
  set P : Matrix ι ι 𝕜 := ((1 : ℝ) : 𝕜) • ∑ a : Fin A.rank, Matrix.vecMulVec (v a) (star (v a))
  have hP_herm : P.IsHermitian := hPprops.2.1
  have hP_idem : P * P = P := by
    simpa only [mul_one, RCLike.ofReal_one, one_smul] using hPprops.2.2.1
  have hP_frob : frobSq P = (R : ℝ) := by
    simpa only [mul_one, one_pow, hRk_eq] using hPprops.2.2.2.2.1
  have hP_rank : P.rank = R := hPprops.2.2.2.2.2.1.trans hRk_eq
  have hPA : P * A = A := by
    ext p q
    have hcol : A.toEuclideanLin (EuclideanSpace.single q 1) ∈
        LinearMap.range A.toEuclideanLin := LinearMap.mem_range_self _ _
    let colS : LinearMap.range A.toEuclideanLin := ⟨_, hcol⟩
    have hcol_at : ∀ r : ι, (colS : EuclideanSpace 𝕜 ι).ofLp r = A r q := by
      intro r
      change (A *ᵥ (EuclideanSpace.single q (1 : 𝕜)).ofLp) r = A r q
      simp only [PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply]
    have hrep := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val (b₁.sum_repr' colS))) p
    rw [hcol_at p] at hrep
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrep
    rw [← hrep]
    simp only [P, RCLike.ofReal_one, one_smul, Matrix.mul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Submodule.coe_inner, PiLp.inner_apply,
      RCLike.inner_apply, v]
    have hlhs : ∑ x : ι, (∑ a : Fin A.rank, (b₁ a : EuclideanSpace 𝕜 ι).ofLp p *
          star ((b₁ a : EuclideanSpace 𝕜 ι).ofLp x)) * A x q =
        ∑ x : ι, ∑ a : Fin A.rank, (b₁ a : EuclideanSpace 𝕜 ι).ofLp p *
          star ((b₁ a : EuclideanSpace 𝕜 ι).ofLp x) * A x q :=
      Finset.sum_congr rfl fun x _ => Finset.sum_mul _ _ _
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hcol_at r, RCLike.star_def]
    ring
  have hdiff0 : frobSq (A - (c : 𝕜) • P) = 0 := by
    rw [frobSq_eq_re_trace_conjTranspose_mul_self]
    have hexp : (A - (c : 𝕜) • P)ᴴ * (A - (c : 𝕜) • P) =
        Aᴴ * A - (c : 𝕜) • (Aᴴ * P) - (c : 𝕜) • (Pᴴ * A) + ((c ^ 2 : ℝ) : 𝕜) • (Pᴴ * P) := by
      ext p q
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, RCLike.star_def,
        RCLike.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, RCLike.ofReal_pow]
      ring
    have hAP_re : RCLike.re (Aᴴ * P).trace = RCLike.re A.trace := by
      have h1 : (Aᴴ * P)ᴴ = P * A := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP_herm.eq]
      have h2 : (Aᴴ * P).trace = star A.trace := by
        calc (Aᴴ * P).trace = star ((Aᴴ * P)ᴴ).trace := by
              rw [Matrix.trace_conjTranspose, star_star]
          _ = star A.trace := by rw [h1, hPA]
      rw [h2, RCLike.star_def, RCLike.conj_re]
    have hsmul_re : ∀ (r : ℝ) (z : 𝕜), RCLike.re ((r : 𝕜) * z) = r * RCLike.re z := by
      intro r z
      rw [← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, map_add, map_sub, map_sub, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hsmul_re, hsmul_re, hsmul_re,
      ← frobSq_eq_re_trace_conjTranspose_mul_self A,
      ← frobSq_eq_re_trace_conjTranspose_mul_self P, hP_herm.eq, hPA, hAP_re, hA_re, hA_frob,
      hP_frob]
    ring
  exact ⟨P, hP_herm, hP_idem, hP_rank, sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp hdiff0)⟩

/-- For any Hermitian idempotent `P` and real scalar `c`, `frobSq (c • P) = P.rank * c ^ 2`. -/
private theorem frobSq_smul_projector [Fintype ι] [RCLike 𝕜]
    {P : Matrix ι ι 𝕜} (hPh : P.IsHermitian) (hPi : P * P = P) (c : ℝ) :
    frobSq ((c : 𝕜) • P) = (P.rank : ℝ) * c ^ 2 := by
  classical
  have hf1 : frobSq ((c : 𝕜) • P) = c ^ 2 * frobSq P := by
    simp only [frobSq, Matrix.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
      mul_pow, sq_abs, ← Finset.mul_sum]
  rw [hf1, frobSq_eq_re_trace_conjTranspose_mul_self, hPh.eq, hPi]
  have htr_eq : P.trace = (P.rank : 𝕜) := by
    rw [hPh.trace_eq_sum_eigenvalues, hPh.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have heig : ∀ i, hPh.eigenvalues i = 0 ∨ hPh.eigenvalues i = 1 := by
      intro i
      have hv := hPh.mulVec_eigenvectorBasis i
      have hv2 : (P * P) *ᵥ ⇑(hPh.eigenvectorBasis i) =
          (hPh.eigenvalues i * hPh.eigenvalues i) • ⇑(hPh.eigenvectorBasis i) := by
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
      rw [hPi, hv] at hv2
      have hne : (⇑(hPh.eigenvectorBasis i) : ι → 𝕜) ≠ 0 :=
        (WithLp.ofLp_eq_zero 2).ne.mpr (hPh.eigenvectorBasis.orthonormal.ne_zero i)
      have hsub : (hPh.eigenvalues i - hPh.eigenvalues i * hPh.eigenvalues i) •
          (⇑(hPh.eigenvectorBasis i) : ι → 𝕜) = 0 := by
        rw [sub_smul, hv2, sub_self]
      have hcoef : hPh.eigenvalues i - hPh.eigenvalues i * hPh.eigenvalues i = 0 := by
        rcases smul_eq_zero.mp hsub with h0 | h0
        · exact h0
        · exact (hne h0).elim
      have hfac : hPh.eigenvalues i * (1 - hPh.eigenvalues i) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    rw [← Finset.sum_filter_ne_zero]
    have h1 : ∑ x ∈ Finset.univ.filter (fun i => (hPh.eigenvalues i : 𝕜) ≠ 0),
        (hPh.eigenvalues x : 𝕜) =
        ∑ _x ∈ Finset.univ.filter (fun i => hPh.eigenvalues i ≠ 0), (1 : 𝕜) := by
      refine Finset.sum_congr ?_ fun x hx => ?_
      · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          RCLike.ofReal_eq_zero]
      · have hne : hPh.eigenvalues x ≠ 0 := (Finset.mem_filter.mp hx).2
        rcases heig x with h0 | h1
        · exact (hne h0).elim
        · simp only [h1, RCLike.ofReal_one]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [htr_eq, RCLike.natCast_re, mul_comm]

/-- **Exact projector-saturation characterization of the Frobenius lower bound**:
for `0 < dX`, `0 < dY`, `X.rank ≤ RA`, `Y.rank ≤ RB`, and `X + partialTransposeRight Y = 1` over
`ℝ` or `ℂ`, equality `(dX * dY) ^ 2 = (RA + RB) * (frobSq X + frobSq Y)` holds iff `X` and `Y`
are `((dX * dY) / (RA + RB))` times Hermitian orthogonal projectors of ranks `RA` and `RB`. -/
theorem sq_mul_eq_add_mul_frobSq_add_iff [RCLike 𝕜] {dX dY RA RB : ℕ}
    (hdX : 0 < dX) (hdY : 0 < dY)
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hX : X.rank ≤ RA) (hY : Y.rank ≤ RB) (hEq : X + partialTransposeRight Y = 1) :
    ((dX * dY : ℕ) : ℝ) ^ 2 = ((RA + RB : ℕ) : ℝ) * (frobSq X + frobSq Y) ↔
      ∃ PX PY : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜,
        PX.IsHermitian ∧ PX * PX = PX ∧ PX.rank = RA ∧
        PY.IsHermitian ∧ PY * PY = PY ∧ PY.rank = RB ∧
        X = ((((dX * dY : ℕ) : ℝ) / ((RA + RB : ℕ) : ℝ) : ℝ) : 𝕜) • PX ∧
        Y = ((((dX * dY : ℕ) : ℝ) / ((RA + RB : ℕ) : ℝ) : ℝ) : 𝕜) • PY := by
  have hd_pos : (0 : ℝ) < ((dX * dY : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hdX hdY)
  have htr := trace_add_trace_of_partialTranspose_eq_one hEq
  have hR_pos : 0 < RA + RB := by
    by_contra h0
    have h0' : RA + RB = 0 := Nat.eq_zero_of_not_pos h0
    have hsq := sq_mul_le_add_mul_frobSq_add hX hY hEq
    rw [h0', Nat.cast_zero, zero_mul] at hsq
    nlinarith
  have hR_posR : (0 : ℝ) < ((RA + RB : ℕ) : ℝ) := Nat.cast_pos.mpr hR_pos
  set c : ℝ := ((dX * dY : ℕ) : ℝ) / ((RA + RB : ℕ) : ℝ)
  have hc_pos : 0 < c := div_pos hd_pos hR_posR
  constructor
  · intro heq
    have hXsq : ‖X.trace‖ ^ 2 ≤ (RA : ℝ) * frobSq X := norm_trace_sq_le_of_rank_le hX
    have hYsq : ‖Y.trace‖ ^ 2 ≤ (RB : ℝ) * frobSq Y := norm_trace_sq_le_of_rank_le hY
    have hre_sum : RCLike.re X.trace + RCLike.re Y.trace = ((dX * dY : ℕ) : ℝ) := by
      have := congrArg RCLike.re htr
      simpa only [map_add, RCLike.natCast_re] using this
    have hreX : RCLike.re X.trace ≤ ‖X.trace‖ := RCLike.re_le_norm _
    have hreY : RCLike.re Y.trace ≤ ‖Y.trace‖ := RCLike.re_le_norm _
    have hnorm_sum : ((dX * dY : ℕ) : ℝ) ≤ ‖X.trace‖ + ‖Y.trace‖ := by linarith
    have hcs := sq_add_le_add_mul_add (norm_nonneg _) (norm_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (frobSq_nonneg _) (frobSq_nonneg _) hXsq hYsq
    have hnorm_eq : ‖X.trace‖ + ‖Y.trace‖ = ((dX * dY : ℕ) : ℝ) := by
      have hsq_le : ((dX * dY : ℕ) : ℝ) ^ 2 ≤ (‖X.trace‖ + ‖Y.trace‖) ^ 2 :=
        pow_le_pow_left₀ hd_pos.le hnorm_sum 2
      have hsq_ge : (‖X.trace‖ + ‖Y.trace‖) ^ 2 ≤ ((dX * dY : ℕ) : ℝ) ^ 2 := by
        rw [heq, Nat.cast_add]; exact hcs
      exact eq_of_sq_eq_sq_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hd_pos.le
        (le_antisymm hsq_ge hsq_le)
    have hreX_eq : RCLike.re X.trace = ‖X.trace‖ := by linarith
    have hreY_eq : RCLike.re Y.trace = ‖Y.trace‖ := by linarith
    have hcs_eq : (‖X.trace‖ + ‖Y.trace‖) ^ 2 = ((RA : ℝ) + (RB : ℝ)) * (frobSq X + frobSq Y) := by
      rw [hnorm_eq, heq, Nat.cast_add]
    have hcross_eq := sq_add_eq_add_mul_add_imp (norm_nonneg _) (norm_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (frobSq_nonneg _) (frobSq_nonneg _) hXsq hYsq hcs_eq
    have hfrob_sum : frobSq X + frobSq Y = ((RA : ℝ) + (RB : ℝ)) * c ^ 2 := by
      have hcR : ((RA + RB : ℕ) : ℝ) * c = ((dX * dY : ℕ) : ℝ) := mul_div_cancel₀ _ hR_posR.ne'
      have h1 : ((RA + RB : ℕ) : ℝ) * (frobSq X + frobSq Y) =
          ((RA + RB : ℕ) : ℝ) * (((RA + RB : ℕ) : ℝ) * c ^ 2) := by
        rw [← heq, ← hcR]; ring
      have h2 := mul_left_cancel₀ hR_posR.ne' h1
      simpa only [Nat.cast_add] using h2
    have hfrobX : frobSq X = (RA : ℝ) * c ^ 2 := by
      have h1 : ((RA : ℝ) + (RB : ℝ)) * frobSq X =
          ((RA : ℝ) + (RB : ℝ)) * ((RA : ℝ) * c ^ 2) := by
        calc ((RA : ℝ) + (RB : ℝ)) * frobSq X
            = (RA : ℝ) * frobSq X + (RB : ℝ) * frobSq X := by ring
          _ = (RA : ℝ) * frobSq X + (RA : ℝ) * frobSq Y := by rw [hcross_eq.1]
          _ = (RA : ℝ) * (frobSq X + frobSq Y) := by ring
          _ = (RA : ℝ) * (((RA : ℝ) + (RB : ℝ)) * c ^ 2) := by rw [hfrob_sum]
          _ = ((RA : ℝ) + (RB : ℝ)) * ((RA : ℝ) * c ^ 2) := by ring
      have hne : (RA : ℝ) + (RB : ℝ) ≠ 0 := by
        rw [← Nat.cast_add]; exact hR_posR.ne'
      exact mul_left_cancel₀ hne h1
    have hfrobY : frobSq Y = (RB : ℝ) * c ^ 2 := by linarith [hfrobX, hfrob_sum]
    have hnormX : ‖X.trace‖ = (RA : ℝ) * c :=
      eq_of_sq_eq_sq_of_nonneg (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hc_pos.le) (by rw [hcross_eq.2.1, hfrobX]; ring)
    have hnormY : ‖Y.trace‖ = (RB : ℝ) * c :=
      eq_of_sq_eq_sq_of_nonneg (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hc_pos.le) (by rw [hcross_eq.2.2, hfrobY]; ring)
    obtain ⟨PX, hPX⟩ :=
      eq_smul_projector_of_rank_trace_frobSq hc_pos hX (hreX_eq.trans hnormX) hfrobX
    obtain ⟨PY, hPY⟩ :=
      eq_smul_projector_of_rank_trace_frobSq hc_pos hY (hreY_eq.trans hnormY) hfrobY
    exact ⟨PX, PY, hPX.1, hPX.2.1, hPX.2.2.1, hPY.1, hPY.2.1, hPY.2.2.1, hPX.2.2.2, hPY.2.2.2⟩
  · rintro ⟨PX, PY, hPXh, hPXi, hPXr, hPYh, hPYi, hPYr, rfl, rfl⟩
    rw [frobSq_smul_projector hPXh hPXi c, frobSq_smul_projector hPYh hPYi c, hPXr, hPYr]
    have hcR : ((RA + RB : ℕ) : ℝ) * c = ((dX * dY : ℕ) : ℝ) := mul_div_cancel₀ _ hR_posR.ne'
    calc ((dX * dY : ℕ) : ℝ) ^ 2 = (((RA + RB : ℕ) : ℝ) * c) ^ 2 := by rw [hcR]
      _ = ((RA + RB : ℕ) : ℝ) * ((RA : ℝ) * c ^ 2 + (RB : ℝ) * c ^ 2) := by
          rw [Nat.cast_add]; ring

end SchattenBounds

/-! ### Section 5: Real, complex, and integer PSD crossing sandwich -/

section PsdSandwich

/-- A bilinear sum-of-squares composition identity of size `s` over `R`:
`(∑ i, X_i ^ 2) * (∑ j, Y_j ^ 2) = ∑ k < s, (∑ i, ∑ j, A k i j * X_i * Y_j) ^ 2`
in `MvPolynomial (Fin d ⊕ Fin d) R`. -/
@[expose] def IsBilinearSosDecomp (R : Type*) [CommRing R] (d s : ℕ) : Prop :=
  ∃ A : Fin s → Matrix (Fin d) (Fin d) R,
    (∑ i : Fin d, MvPolynomial.X (Sum.inl i) ^ 2) *
      (∑ j : Fin d, MvPolynomial.X (Sum.inr j) ^ 2) =
    ∑ k : Fin s,
      (∑ i : Fin d, ∑ j : Fin d,
        MvPolynomial.C (A k i j) * MvPolynomial.X (Sum.inl i) *
          MvPolynomial.X (Sum.inr j)) ^ 2

/-- Every dimension `d` admits the trivial bilinear sum-of-squares decomposition of size `d * d`. -/
theorem isBilinearSosDecomp_mul_self (R : Type*) [CommRing R] (d : ℕ) :
    IsBilinearSosDecomp R d (d * d) := by
  let e : Fin (d * d) ≃ Fin d × Fin d := finProdFinEquiv.symm
  refine ⟨fun k => Matrix.single (e k).1 (e k).2 1, ?_⟩
  have hterm : ∀ k : Fin (d * d),
      (∑ i : Fin d, ∑ j : Fin d,
        MvPolynomial.C (Matrix.single (e k).1 (e k).2 (1 : R) i j) *
          MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)) =
      MvPolynomial.X (Sum.inl (e k).1) * MvPolynomial.X (Sum.inr (e k).2) := by
    intro k
    have hinner : ∀ i : Fin d,
        (∑ j : Fin d,
          MvPolynomial.C (Matrix.single (e k).1 (e k).2 (1 : R) i j) *
            (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin d ⊕ Fin d) R) *
            MvPolynomial.X (Sum.inr j)) =
        if i = (e k).1 then
          MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (e k).2)
        else 0 := by
      intro i
      by_cases hi : i = (e k).1
      · subst hi
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (e k).2]
        · simp only [Matrix.single_apply, and_self, ↓reduceIte, map_one, one_mul]
        · intro j _ hj
          simp only [Matrix.single_apply, hj.symm, and_false, ↓reduceIte, map_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [Matrix.single_apply, Ne.symm hi, false_and, ↓reduceIte, map_zero, zero_mul]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hterm]
  rw [Equiv.sum_comp e (fun p : Fin d × Fin d =>
    ((MvPolynomial.X (Sum.inl p.1) : MvPolynomial (Fin d ⊕ Fin d) R) *
      MvPolynomial.X (Sum.inr p.2)) ^ 2), Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Minimum bilinear sum-of-squares composition size `σ_R(d)`. -/
@[expose] noncomputable def minBilinearSosRank (R : Type*) [CommRing R] (d : ℕ) : ℕ := by
  classical
  exact @Nat.find (fun s => IsBilinearSosDecomp R d s) _ ⟨d * d, isBilinearSosDecomp_mul_self R d⟩

theorem minBilinearSosRank_spec (R : Type*) [CommRing R] (d : ℕ) :
    IsBilinearSosDecomp R d (minBilinearSosRank R d) := by
  classical
  exact @Nat.find_spec (fun s => IsBilinearSosDecomp R d s) _
    ⟨d * d, isBilinearSosDecomp_mul_self R d⟩

theorem minBilinearSosRank_le {R : Type*} [CommRing R] {d s : ℕ}
    (h : IsBilinearSosDecomp R d s) : minBilinearSosRank R d ≤ s := by
  classical
  exact @Nat.find_min' (fun s => IsBilinearSosDecomp R d s) _
    ⟨d * d, isBilinearSosDecomp_mul_self R d⟩ s h

/-- Existence of a positive-semidefinite partial-transpose crossing decomposition
`X + partialTransposeRight Y = 1` with `X, Y` PSD and `X.rank ≤ RA`, `Y.rank ≤ RB`. -/
@[expose] def IsPsdCrossingDecomp (𝕜 : Type*) [RCLike 𝕜] (dX dY RA RB : ℕ) : Prop :=
  ∃ X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜,
    X.PosSemidef ∧ Y.PosSemidef ∧ X.rank ≤ RA ∧ Y.rank ≤ RB ∧
      X + partialTransposeRight Y = 1

/-- Trivial PSD crossing decomposition `X = 1`, `Y = 0` of rank at most `d * d`. -/
theorem isPsdCrossingDecomp_mul_self (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    IsPsdCrossingDecomp 𝕜 d d (d * d) (d * d) := by
  refine ⟨1, 0, Matrix.PosSemidef.one, Matrix.PosSemidef.zero, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin] using
      Matrix.rank_le_card_width (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) 𝕜)
  · simp only [Matrix.rank_zero, Nat.zero_le]
  · simp only [partialTransposeRight_zero, add_zero]

/-- Minimum symmetric PSD crossing rank `R_𝕜^{PSD}(d, d)`. -/
@[expose] noncomputable def minPsdCrossingRank (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : ℕ := by
  classical
  exact @Nat.find (fun R => IsPsdCrossingDecomp 𝕜 d d R R) _
    ⟨d * d, isPsdCrossingDecomp_mul_self 𝕜 d⟩

theorem minPsdCrossingRank_spec (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    IsPsdCrossingDecomp 𝕜 d d (minPsdCrossingRank 𝕜 d) (minPsdCrossingRank 𝕜 d) := by
  classical
  exact @Nat.find_spec (fun R => IsPsdCrossingDecomp 𝕜 d d R R) _
    ⟨d * d, isPsdCrossingDecomp_mul_self 𝕜 d⟩

theorem minPsdCrossingRank_le {𝕜 : Type*} [RCLike 𝕜] {d R : ℕ}
    (h : IsPsdCrossingDecomp 𝕜 d d R R) : minPsdCrossingRank 𝕜 d ≤ R := by
  classical
  exact @Nat.find_min' (fun R => IsPsdCrossingDecomp 𝕜 d d R R) _
    ⟨d * d, isPsdCrossingDecomp_mul_self 𝕜 d⟩ R h

/-- Unscaled integer outer-square crossing decomposition:
`∑_{α < RA} u_α u_αᵀ + (∑_{β < RB} p_β p_βᵀ)^{T₂} = 1` with `u_α, p_β : (Fin d × Fin d) → ℤ`.
This unscaled `ℤ`-Gram predicate is strictly narrower than arbitrary integer-entry or
rational-scaled integer PSD splits (such as `witnessQuat`). -/
@[expose] def IsIntPsdCrossingDecomp (d RA RB : ℕ) : Prop :=
  ∃ (u : Fin RA → (Fin d × Fin d) → ℤ) (p : Fin RB → (Fin d × Fin d) → ℤ),
    (∑ α : Fin RA, Matrix.vecMulVec (u α) (u α)) +
      partialTransposeRight (∑ β : Fin RB, Matrix.vecMulVec (p β) (p β)) = 1

/-- Any PSD matrix `A` over `ℝ` or `ℂ` of rank at most `R` decomposes as a sum of `R` rank-one
PSD outer products `vecMulVec (u α) (star (u α))`. -/
private theorem exists_psd_sum_vecMulVec_of_rank_le {ι 𝕜 : Type*} [Finite ι]
    [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) {R : ℕ} (hR : A.rank ≤ R) :
    ∃ u : Fin R → ι → 𝕜, A = ∑ α : Fin R, Matrix.vecMulVec (u α) (star (u α)) := by
  classical
  cases nonempty_fintype ι
  let hH := hA.isHermitian
  let S := {i : ι // hH.eigenvalues i ≠ 0}
  have hcard : Fintype.card S = A.rank := hH.rank_eq_card_non_zero_eigs.symm
  let e : Fin A.rank ≃ S := (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])).symm
  let u : Fin R → ι → 𝕜 := fun α p =>
    if hα : (α : ℕ) < A.rank then
      ((Real.sqrt (hH.eigenvalues (e ⟨α.val, hα⟩).val) : ℝ) : 𝕜) *
        hH.eigenvectorUnitary p (e ⟨α.val, hα⟩).val
    else 0
  refine ⟨u, ?_⟩
  ext p q
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have hrhs : ∀ α : Fin R, u α p * star (u α q) =
      if hα : (α : ℕ) < A.rank then
        hH.eigenvectorUnitary p (e ⟨α.val, hα⟩).val *
          ((hH.eigenvalues (e ⟨α.val, hα⟩).val : ℝ) : 𝕜) *
          star (hH.eigenvectorUnitary q (e ⟨α.val, hα⟩).val)
      else 0 := by
    intro α
    by_cases hα : (α : ℕ) < A.rank
    · simp only [u, hα, ↓reduceDIte, RCLike.star_def, map_mul, RCLike.conj_ofReal]
      have hsq : ((Real.sqrt (hH.eigenvalues (e ⟨α.val, hα⟩).val) : ℝ) : 𝕜) *
          ((Real.sqrt (hH.eigenvalues (e ⟨α.val, hα⟩).val) : ℝ) : 𝕜) =
          ((hH.eigenvalues (e ⟨α.val, hα⟩).val : ℝ) : 𝕜) := by
        rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg _)]
      calc ((Real.sqrt (hH.eigenvalues (e ⟨α.val, hα⟩).val) : ℝ) : 𝕜) *
              hH.eigenvectorUnitary p (e ⟨α.val, hα⟩).val *
              (((Real.sqrt (hH.eigenvalues (e ⟨α.val, hα⟩).val) : ℝ) : 𝕜) *
                starRingEnd 𝕜 (hH.eigenvectorUnitary q (e ⟨α.val, hα⟩).val))
          = hH.eigenvectorUnitary p (e ⟨α.val, hα⟩).val *
              (((Real.sqrt (hH.eigenvalues (e ⟨α.val, hα⟩).val) : ℝ) : 𝕜) *
                ((Real.sqrt (hH.eigenvalues (e ⟨α.val, hα⟩).val) : ℝ) : 𝕜)) *
              starRingEnd 𝕜 (hH.eigenvectorUnitary q (e ⟨α.val, hα⟩).val) := by ring
        _ = hH.eigenvectorUnitary p (e ⟨α.val, hα⟩).val *
              ((hH.eigenvalues (e ⟨α.val, hα⟩).val : ℝ) : 𝕜) *
              star (hH.eigenvectorUnitary q (e ⟨α.val, hα⟩).val) := by
              rw [hsq, RCLike.star_def]
    · simp only [u, hα, ↓reduceDIte, star_zero, mul_zero]
  simp only [hrhs]
  rw [sum_fin_pad_zero hR (fun k : Fin A.rank =>
    hH.eigenvectorUnitary p (e k).val * ((hH.eigenvalues (e k).val : ℝ) : 𝕜) *
      star (hH.eigenvectorUnitary q (e k).val)),
    Equiv.sum_comp e fun x : S =>
      hH.eigenvectorUnitary p x.val * ((hH.eigenvalues x.val : ℝ) : 𝕜) *
        star (hH.eigenvectorUnitary q x.val)]
  have hsub : ∑ x : S,
      hH.eigenvectorUnitary p x.val * ((hH.eigenvalues x.val : ℝ) : 𝕜) *
        star (hH.eigenvectorUnitary q x.val) =
      ∑ i ∈ Finset.univ.filter (fun i : ι => hH.eigenvalues i ≠ 0),
        hH.eigenvectorUnitary p i * ((hH.eigenvalues i : ℝ) : 𝕜) *
          star (hH.eigenvectorUnitary q i) :=
    (Finset.sum_subtype (Finset.univ.filter fun i : ι => hH.eigenvalues i ≠ 0)
      (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun i => hH.eigenvectorUnitary p i * ((hH.eigenvalues i : ℝ) : 𝕜) *
        star (hH.eigenvectorUnitary q i))).symm
  rw [hsub]
  have hLHS : ∑ i : ι,
        ((hH.eigenvectorUnitary : Matrix ι ι 𝕜) *
            Matrix.diagonal (RCLike.ofReal (K := 𝕜) ∘ hH.eigenvalues)) p i *
          star (hH.eigenvectorUnitary q i) =
      ∑ i ∈ Finset.univ.filter (fun i : ι => hH.eigenvalues i ≠ 0),
        hH.eigenvectorUnitary p i * ((hH.eigenvalues i : ℝ) : 𝕜) *
          star (hH.eigenvectorUnitary q i) := by
    have h1 : ∑ i : ι,
        ((hH.eigenvectorUnitary : Matrix ι ι 𝕜) *
            Matrix.diagonal (RCLike.ofReal (K := 𝕜) ∘ hH.eigenvalues)) p i *
          star (hH.eigenvectorUnitary q i) =
        ∑ i : ι, hH.eigenvectorUnitary p i * ((hH.eigenvalues i : ℝ) : 𝕜) *
          star (hH.eigenvectorUnitary q i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal]
      rfl
    rw [h1]
    symm
    refine Finset.sum_subset
      (Finset.filter_subset (fun i : ι => hH.eigenvalues i ≠ 0) Finset.univ) fun i _ hi => ?_
    have h0 : hH.eigenvalues i = 0 := by
      by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp only [h0, RCLike.ofReal_zero, mul_zero, zero_mul]
  exact hLHS

/-- Core polynomial-sum identity: if
`∑ α, u α (i,j) * u α (i',j') + ∑ β, p β (i,j') * p β (i',j) = δ_{i,i'} δ_{j,j'}`
over a commutative ring `R`, then `IsBilinearSosDecomp R d (RA + RB)` holds. -/
private theorem isBilinearSosDecomp_of_sum_outer_eq_one {R : Type*} [CommRing R]
    {d RA RB : ℕ} (u : Fin RA → (Fin d × Fin d) → R) (p : Fin RB → (Fin d × Fin d) → R)
    (hEq : (∑ α : Fin RA, Matrix.vecMulVec (u α) (u α)) +
      partialTransposeRight (∑ β : Fin RB, Matrix.vecMulVec (p β) (p β)) = 1) :
    IsBilinearSosDecomp R d (RA + RB) := by
  let A : Fin (RA + RB) → Matrix (Fin d) (Fin d) R :=
    Fin.addCases (fun α => Matrix.of fun i j => u α (i, j))
      (fun β => Matrix.of fun i j => p β (i, j))
  refine ⟨A, ?_⟩
  let f : (Fin d × Fin d → R) → MvPolynomial (Fin d ⊕ Fin d) R :=
    fun w => ∑ i : Fin d, ∑ j : Fin d,
      MvPolynomial.C (w (i, j)) * MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)
  let mon : Fin d → Fin d → Fin d → Fin d → MvPolynomial (Fin d ⊕ Fin d) R :=
    fun i i' j j' =>
      MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inl i') *
        MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inr j')
  have hsq_expand : ∀ w : Fin d × Fin d → R,
      f w ^ 2 = ∑ i : Fin d, ∑ i' : Fin d, ∑ j : Fin d, ∑ j' : Fin d,
        MvPolynomial.C (w (i, j) * w (i', j')) * mon i i' j j' := by
    intro w
    rw [sq]
    simp only [f, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun j' _ => by simp only [mon, map_mul]; ring
  have hsq_expand_pt : ∀ w : Fin d × Fin d → R,
      f w ^ 2 = ∑ i : Fin d, ∑ i' : Fin d, ∑ j : Fin d, ∑ j' : Fin d,
        MvPolynomial.C (w (i, j') * w (i', j)) * mon i i' j j' := by
    intro w
    rw [hsq_expand w]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by
      simp only [mon]; ring
  have hrhs : ∑ k : Fin (RA + RB),
      (∑ i : Fin d, ∑ j : Fin d,
        MvPolynomial.C (A k i j) * MvPolynomial.X (Sum.inl i) *
          MvPolynomial.X (Sum.inr j)) ^ 2 =
      (∑ α : Fin RA, f (u α) ^ 2) + ∑ β : Fin RB, f (p β) ^ 2 := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun α _ => ?_
      simp only [A, Fin.addCases_left, Matrix.of_apply, f]
    · refine Finset.sum_congr rfl fun β _ => ?_
      simp only [A, Fin.addCases_right, Matrix.of_apply, f]
  rw [hrhs]
  have hswap4 : ∀ {n : ℕ} (g : Fin n → Fin d → Fin d → Fin d → Fin d → R),
      (∑ a : Fin n, ∑ i : Fin d, ∑ i' : Fin d, ∑ j : Fin d, ∑ j' : Fin d,
        MvPolynomial.C (g a i i' j j') * mon i i' j j') =
      ∑ i : Fin d, ∑ i' : Fin d, ∑ j : Fin d, ∑ j' : Fin d,
        MvPolynomial.C (∑ a : Fin n, g a i i' j j') * mon i i' j j' := by
    intro n g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [map_sum, Finset.sum_mul]
  have hA_sum : ∑ α : Fin RA, f (u α) ^ 2 =
      ∑ i : Fin d, ∑ i' : Fin d, ∑ j : Fin d, ∑ j' : Fin d,
        MvPolynomial.C (∑ α : Fin RA, u α (i, j) * u α (i', j')) * mon i i' j j' := by
    simp only [hsq_expand]
    exact hswap4 fun α i i' j j' => u α (i, j) * u α (i', j')
  have hB_sum : ∑ β : Fin RB, f (p β) ^ 2 =
      ∑ i : Fin d, ∑ i' : Fin d, ∑ j : Fin d, ∑ j' : Fin d,
        MvPolynomial.C (∑ β : Fin RB, p β (i, j') * p β (i', j)) * mon i i' j j' := by
    simp only [hsq_expand_pt]
    exact hswap4 fun β i i' j j' => p β (i, j') * p β (i', j)
  rw [hA_sum, hB_sum, ← Finset.sum_add_distrib]
  have hcomb : ∀ i i' j j' : Fin d,
      (∑ α : Fin RA, u α (i, j) * u α (i', j')) +
        (∑ β : Fin RB, p β (i, j') * p β (i', j)) =
      if i = i' ∧ j = j' then 1 else 0 := by
    intro i i' j j'
    have h := congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) R => M (i, j) (i', j')) hEq
    simpa only [Matrix.add_apply, partialTransposeRight_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, Prod.mk.injEq] using h
  have hmerge : ∀ i : Fin d,
      (∑ i' : Fin d, ∑ j : Fin d, ∑ j' : Fin d,
        MvPolynomial.C (∑ α : Fin RA, u α (i, j) * u α (i', j')) * mon i i' j j') +
      (∑ i' : Fin d, ∑ j : Fin d, ∑ j' : Fin d,
        MvPolynomial.C (∑ β : Fin RB, p β (i, j') * p β (i', j)) * mon i i' j j') =
      MvPolynomial.X (Sum.inl i) ^ 2 * ∑ j : Fin d, MvPolynomial.X (Sum.inr j) ^ 2 := by
    intro i
    simp only [← Finset.sum_add_distrib, ← add_mul, ← map_add, hcomb]
    have hinner : ∀ i' : Fin d,
        (∑ j : Fin d, ∑ j' : Fin d,
          MvPolynomial.C (if i = i' ∧ j = j' then (1 : R) else 0) * mon i i' j j') =
        if i = i' then
          MvPolynomial.X (Sum.inl i) ^ 2 * ∑ j : Fin d, MvPolynomial.X (Sum.inr j) ^ 2
        else 0 := by
      intro i'
      by_cases hi : i = i'
      · subst hi
        rw [Finset.mul_sum]
        simp only [true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, map_one, one_mul, mon]; ring
        · intro j' _ hj'
          simp only [hj'.symm, ↓reduceIte, map_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hi, false_and, ↓reduceIte, map_zero, zero_mul, Finset.sum_const_zero]
    simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [hmerge, Finset.sum_mul]

/-- **Real PSD-to-SoS bound**: any real PSD crossing decomposition of ranks `(RA, RB)` yields a
real bilinear sum-of-squares decomposition of size `RA + RB`. -/
theorem isBilinearSosDecomp_of_isPsdCrossingDecomp_real {d RA RB : ℕ}
    (h : IsPsdCrossingDecomp ℝ d d RA RB) : IsBilinearSosDecomp ℝ d (RA + RB) := by
  obtain ⟨X, Y, hXpsd, hYpsd, hXrk, hYrk, hEq⟩ := h
  obtain ⟨u, rfl⟩ := exists_psd_sum_vecMulVec_of_rank_le hXpsd hXrk
  obtain ⟨p, rfl⟩ := exists_psd_sum_vecMulVec_of_rank_le hYpsd hYrk
  simp only [star_trivial] at hEq
  exact isBilinearSosDecomp_of_sum_outer_eq_one u p hEq

/-- **Complex PSD-to-real-SoS bound**: any complex PSD crossing decomposition of ranks `(RA, RB)`
yields a real bilinear sum-of-squares decomposition of size `2 * (RA + RB)`. -/
theorem isBilinearSosDecomp_of_isPsdCrossingDecomp_complex {d RA RB : ℕ}
    (h : IsPsdCrossingDecomp ℂ d d RA RB) : IsBilinearSosDecomp ℝ d (2 * (RA + RB)) := by
  obtain ⟨X, Y, hXpsd, hYpsd, hXrk, hYrk, hEq⟩ := h
  obtain ⟨u, rfl⟩ := exists_psd_sum_vecMulVec_of_rank_le hXpsd hXrk
  obtain ⟨p, rfl⟩ := exists_psd_sum_vecMulVec_of_rank_le hYpsd hYrk
  let uR : Fin (RA + RA) → (Fin d × Fin d) → ℝ :=
    Fin.addCases (fun α x => (u α x).re) (fun α x => (u α x).im)
  let pR : Fin (RB + RB) → (Fin d × Fin d) → ℝ :=
    Fin.addCases (fun β x => (p β x).re) (fun β x => (p β x).im)
  have hEqR : (∑ α : Fin (RA + RA), Matrix.vecMulVec (uR α) (uR α)) +
      partialTransposeRight (∑ β : Fin (RB + RB), Matrix.vecMulVec (pR β) (pR β)) = 1 := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    have hre := congrArg Complex.re
      (congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ => M (i, j) (i', j')) hEq)
    simp only [Matrix.add_apply, partialTransposeRight_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, mul_neg, sub_neg_eq_add, Complex.add_re, Complex.re_sum,
      Matrix.one_apply, Prod.mk.injEq] at hre ⊢
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [uR, pR, Fin.addCases_left, Fin.addCases_right]
    have h1 : (∑ α : Fin RA, (u α (i, j)).re * (u α (i', j')).re) +
        (∑ α : Fin RA, (u α (i, j)).im * (u α (i', j')).im) =
        ∑ α : Fin RA, ((u α (i, j)).re * (u α (i', j')).re +
          (u α (i, j)).im * (u α (i', j')).im) := (Finset.sum_add_distrib).symm
    have h2 : (∑ β : Fin RB, (p β (i, j')).re * (p β (i', j)).re) +
        (∑ β : Fin RB, (p β (i, j')).im * (p β (i', j)).im) =
        ∑ β : Fin RB, ((p β (i, j')).re * (p β (i', j)).re +
          (p β (i, j')).im * (p β (i', j)).im) := (Finset.sum_add_distrib).symm
    rw [h1, h2, hre]
    split_ifs <;> simp
  have hsos := isBilinearSosDecomp_of_sum_outer_eq_one uR pR hEqR
  have hcard : (RA + RA) + (RB + RB) = 2 * (RA + RB) := by omega
  rwa [hcard] at hsos

/-- Polarization of a real bilinear sum-of-squares identity by evaluating at standard basis
vectors and their pairwise sums. -/
private theorem bilinearSos_polarization_entry {d s : ℕ}
    {A : Fin s → Matrix (Fin d) (Fin d) ℝ}
    (h : (∑ i : Fin d, MvPolynomial.X (Sum.inl i) ^ 2) *
        (∑ j : Fin d, MvPolynomial.X (Sum.inr j) ^ 2) =
      ∑ k : Fin s,
        (∑ i : Fin d, ∑ j : Fin d,
          MvPolynomial.C (A k i j) * MvPolynomial.X (Sum.inl i) *
            MvPolynomial.X (Sum.inr j)) ^ 2)
    (i i' j j' : Fin d) :
    (1 / 2 : ℝ) * ((∑ k : Fin s, A k i j * A k i' j') +
        (∑ k : Fin s, A k i j' * A k i' j)) =
      if i = i' ∧ j = j' then 1 else 0 := by
  have heval : ∀ x y : Fin d → ℝ,
      (∑ a : Fin d, x a ^ 2) * (∑ b : Fin d, y b ^ 2) =
        ∑ k : Fin s, (∑ a : Fin d, ∑ b : Fin d, A k a b * x a * y b) ^ 2 := by
    intro x y
    have := congrArg (MvPolynomial.eval (Sum.elim x y)) h
    simpa only [map_mul, map_sum, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Sum.elim_inl, Sum.elim_inr] using this
  let e : Fin d → Fin d → ℝ := fun a => Pi.single a (1 : ℝ)
  have he_same : ∀ a : Fin d, e a a = 1 := fun a => Pi.single_eq_same (M := fun _ => ℝ) a 1
  have he_ne : ∀ {a c : Fin d}, c ≠ a → e a c = 0 :=
    fun h => Pi.single_eq_of_ne (M := fun _ => ℝ) h 1
  have he_sq : ∀ a : Fin d, ∑ c : Fin d, e a c ^ 2 = 1 := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [he_same, one_pow]
    · intro c _ hc; simp only [he_ne hc, zero_pow (by decide : 2 ≠ 0)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdiag : ∀ a b : Fin d, ∑ k : Fin s, A k a b * A k a b = 1 := by
    intro a b
    have h1 := heval (e a) (e b)
    have hform : ∀ k : Fin s,
        ∑ c : Fin d, ∑ g : Fin d, A k c g * e a c * e b g = A k a b := by
      intro k
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp only [he_same, mul_one]
        · intro g _ hg; simp only [he_ne hg, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro c _ hc
        exact Finset.sum_eq_zero fun g _ => by simp only [he_ne hc, mul_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [he_sq a, he_sq b, mul_one] at h1
    simp only [hform, sq] at h1
    exact h1.symm
  have hsum_pair : ∀ (a b : Fin d) (hab : a ≠ b) (v : Fin d → ℝ),
      ∑ c : Fin d, v c * (e a c + e b c) = v a + v b := by
    intro a b hab v
    rw [Finset.sum_eq_add a b hab]
    · simp only [he_same, he_ne hab, he_ne hab.symm, add_zero, zero_add, mul_one]
    · rintro c _ ⟨hca, hcb⟩
      simp only [he_ne hca, he_ne hcb, add_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hnorm_pair : ∀ (a b : Fin d) (hab : a ≠ b),
      ∑ c : Fin d, (e a c + e b c) ^ 2 = 2 := by
    intro a b hab
    rw [Finset.sum_eq_add a b hab]
    · simp only [he_same, he_ne hab, he_ne hab.symm, add_zero, zero_add, one_pow]
      norm_num
    · rintro c _ ⟨hca, hcb⟩
      simp only [he_ne hca, he_ne hcb, add_zero, zero_pow (by decide : 2 ≠ 0)]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum_sq_add : ∀ u v : Fin s → ℝ,
      ∑ k : Fin s, (u k + v k) ^ 2 =
        (∑ k : Fin s, u k * u k) + 2 * (∑ k : Fin s, u k * v k) + (∑ k : Fin s, v k * v k) := by
    intro u v
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcol : ∀ (a b b' : Fin d), b ≠ b' → ∑ k : Fin s, A k a b * A k a b' = 0 := by
    intro a b b' hbb'
    have h1 := heval (e a) (e b + e b')
    have hform : ∀ k : Fin s,
        (∑ c : Fin d, ∑ g : Fin d, A k c g * e a c * (e b g + e b' g)) =
          A k a b + A k a b' := by
      intro k
      rw [Finset.sum_eq_single a]
      · simp only [he_same, mul_one]
        exact hsum_pair b b' hbb' (fun g => A k a g)
      · intro c _ hc
        exact Finset.sum_eq_zero fun g _ => by simp only [he_ne hc, mul_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [Pi.add_apply, he_sq, hnorm_pair b b' hbb', one_mul, hform] at h1
    rw [hsum_sq_add (fun k => A k a b) (fun k => A k a b'), hdiag a b, hdiag a b'] at h1
    linarith
  have hrow : ∀ (a a' b : Fin d), a ≠ a' → ∑ k : Fin s, A k a b * A k a' b = 0 := by
    intro a a' b haa'
    have h1 := heval (e a + e a') (e b)
    have hform : ∀ k : Fin s,
        (∑ c : Fin d, ∑ g : Fin d, A k c g * (e a c + e a' c) * e b g) =
          A k a b + A k a' b := by
      intro k
      have hinner : ∀ c : Fin d,
          (∑ g : Fin d, A k c g * (e a c + e a' c) * e b g) =
          A k c b * (e a c + e a' c) := by
        intro c
        rw [Finset.sum_eq_single b]
        · simp only [he_same, mul_one]
        · intro g _ hg; simp only [he_ne hg, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp only [hinner]
      exact hsum_pair a a' haa' (fun c => A k c b)
    simp only [Pi.add_apply, hnorm_pair a a' haa', he_sq, mul_one, hform] at h1
    rw [hsum_sq_add (fun k => A k a b) (fun k => A k a' b), hdiag a b, hdiag a' b] at h1
    linarith
  by_cases hi : i = i' <;> by_cases hj : j = j'
  · subst hi; subst hj
    simp only [and_self, ↓reduceIte, hdiag]
    norm_num
  · subst hi
    simp only [hj, and_false, ↓reduceIte, hcol i j j' hj, hcol i j' j (Ne.symm hj)]
    norm_num
  · subst hj
    simp only [hi, false_and, ↓reduceIte, hrow i i' j hi]
    norm_num
  · simp only [hi, false_and, ↓reduceIte]
    have h1 := heval (e i + e i') (e j + e j')
    have hform : ∀ k : Fin s,
        (∑ c : Fin d, ∑ g : Fin d, A k c g * (e i c + e i' c) * (e j g + e j' g)) =
          A k i j + A k i j' + A k i' j + A k i' j' := by
      intro k
      have hinner : ∀ c : Fin d,
          (∑ g : Fin d, A k c g * (e i c + e i' c) * (e j g + e j' g)) =
          (A k c j + A k c j') * (e i c + e i' c) := by
        intro c
        have := hsum_pair j j' hj (fun g => A k c g * (e i c + e i' c))
        rw [this]; ring
      simp only [hinner]
      rw [hsum_pair i i' hi (fun c => A k c j + A k c j')]
      ring
    simp only [Pi.add_apply, hnorm_pair i i' hi, hnorm_pair j j' hj, hform] at h1
    have hexp : ∑ k : Fin s, (A k i j + A k i j' + A k i' j + A k i' j') ^ 2 =
        (∑ k : Fin s, A k i j * A k i j) + (∑ k : Fin s, A k i j' * A k i j') +
        (∑ k : Fin s, A k i' j * A k i' j) + (∑ k : Fin s, A k i' j' * A k i' j') +
        2 * (∑ k : Fin s, A k i j * A k i j') + 2 * (∑ k : Fin s, A k i' j * A k i' j') +
        2 * (∑ k : Fin s, A k i j * A k i' j) + 2 * (∑ k : Fin s, A k i j' * A k i' j') +
        2 * ((∑ k : Fin s, A k i j * A k i' j') + (∑ k : Fin s, A k i j' * A k i' j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, hdiag i j, hdiag i j', hdiag i' j, hdiag i' j',
      hcol i j j' hj, hcol i' j j' hj, hrow i i' j hi, hrow i i' j' hi] at h1
    linarith

/-- **SoS-to-PSD bound (over both `ℝ` and `ℂ`)**: any real bilinear sum-of-squares decomposition
of size `s` yields a symmetric PSD crossing decomposition of ranks `(s, s)` over `[RCLike 𝕜]`. -/
theorem isPsdCrossingDecomp_of_isBilinearSosDecomp_real (𝕜 : Type*) [RCLike 𝕜] {d s : ℕ}
    (h : IsBilinearSosDecomp ℝ d s) : IsPsdCrossingDecomp 𝕜 d d s s := by
  obtain ⟨A, hA⟩ := h
  let C : Matrix (Fin d × Fin d) (Fin s) 𝕜 :=
    Matrix.of fun p k => ((Real.sqrt (1 / 2) * A k p.1 p.2 : ℝ) : 𝕜)
  let X : Matrix (Fin d × Fin d) (Fin d × Fin d) 𝕜 := C * Cᴴ
  have hXpsd : X.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose C
  have hXrk : X.rank ≤ s :=
    (Matrix.rank_mul_le_left C Cᴴ).trans (by
      simpa only [Fintype.card_fin] using Matrix.rank_le_card_width C)
  have hXentry : ∀ p q : Fin d × Fin d,
      X p q = (((1 / 2 : ℝ) * ∑ k : Fin s, A k p.1 p.2 * A k q.1 q.2 : ℝ) : 𝕜) := by
    intro p q
    simp only [X, Matrix.mul_apply, Matrix.conjTranspose_apply, C, Matrix.of_apply,
      RCLike.star_def, map_mul, RCLike.conj_ofReal, RCLike.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsq : ((Real.sqrt (1 / 2) : ℝ) : 𝕜) * ((Real.sqrt (1 / 2) : ℝ) : 𝕜) =
        ((1 / 2 : ℝ) : 𝕜) := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    calc ((Real.sqrt (1 / 2) : ℝ) : 𝕜) * (A k p.1 p.2 : 𝕜) *
            (((Real.sqrt (1 / 2) : ℝ) : 𝕜) * (A k q.1 q.2 : 𝕜))
        = (((Real.sqrt (1 / 2) : ℝ) : 𝕜) * ((Real.sqrt (1 / 2) : ℝ) : 𝕜)) *
            ((A k p.1 p.2 : 𝕜) * (A k q.1 q.2 : 𝕜)) := by ring
      _ = ((1 / 2 : ℝ) : 𝕜) * ((A k p.1 p.2 : 𝕜) * (A k q.1 q.2 : 𝕜)) := by rw [hsq]
  refine ⟨X, X, hXpsd, hXpsd, hXrk, hXrk, ?_⟩
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.add_apply, partialTransposeRight_apply, hXentry, Matrix.one_apply,
    Prod.mk.injEq, ← RCLike.ofReal_add, ← mul_add]
  rw [bilinearSos_polarization_entry hA i i' j j']
  split_ifs <;> simp

/-- **Real PSD sandwich (lower bound)**: `σ_ℝ(d) ≤ 2 * R_ℝ^{PSD}(d, d)`. -/
theorem minBilinearSosRank_le_two_mul_minPsdCrossingRank_real (d : ℕ) :
    minBilinearSosRank ℝ d ≤ 2 * minPsdCrossingRank ℝ d := by
  have h := isBilinearSosDecomp_of_isPsdCrossingDecomp_real (minPsdCrossingRank_spec ℝ d)
  rw [← two_mul] at h
  exact minBilinearSosRank_le h

/-- **Real PSD sandwich (upper bound)**: `R_ℝ^{PSD}(d, d) ≤ σ_ℝ(d)`. -/
theorem minPsdCrossingRank_real_le_minBilinearSosRank (d : ℕ) :
    minPsdCrossingRank ℝ d ≤ minBilinearSosRank ℝ d :=
  minPsdCrossingRank_le (isPsdCrossingDecomp_of_isBilinearSosDecomp_real ℝ
    (minBilinearSosRank_spec ℝ d))

/-- **Complex PSD sandwich (lower bound)**: `σ_ℝ(d) ≤ 4 * R_ℂ^{PSD}(d, d)`. -/
theorem minBilinearSosRank_le_four_mul_minPsdCrossingRank_complex (d : ℕ) :
    minBilinearSosRank ℝ d ≤ 4 * minPsdCrossingRank ℂ d := by
  have h := isBilinearSosDecomp_of_isPsdCrossingDecomp_complex (minPsdCrossingRank_spec ℂ d)
  have h4 : 2 * (minPsdCrossingRank ℂ d + minPsdCrossingRank ℂ d) =
      4 * minPsdCrossingRank ℂ d := by omega
  rw [h4] at h
  exact minBilinearSosRank_le h

/-- **Complex PSD sandwich (upper bound)**: `R_ℂ^{PSD}(d, d) ≤ σ_ℝ(d)`. -/
theorem minPsdCrossingRank_complex_le_minBilinearSosRank (d : ℕ) :
    minPsdCrossingRank ℂ d ≤ minBilinearSosRank ℝ d :=
  minPsdCrossingRank_le (isPsdCrossingDecomp_of_isBilinearSosDecomp_real ℂ
    (minBilinearSosRank_spec ℝ d))

/-- **Unscaled integer PSD-to-SoS bound**: any unscaled integer outer-square crossing
decomposition `∑ u_α u_αᵀ + (∑ p_β p_βᵀ)^{T₂} = 1` of ranks `(RA, RB)` yields an integer
bilinear sum-of-squares decomposition of size `RA + RB`. -/
theorem isBilinearSosDecomp_of_isIntPsdCrossingDecomp {d RA RB : ℕ}
    (h : IsIntPsdCrossingDecomp d RA RB) : IsBilinearSosDecomp ℤ d (RA + RB) := by
  obtain ⟨u, p, hEq⟩ := h
  exact isBilinearSosDecomp_of_sum_outer_eq_one u p hEq

/-- Any unscaled integer outer-square crossing decomposition of ranks `(RA, RB)` satisfies
`minBilinearSosRank ℤ d ≤ RA + RB`. -/
theorem minBilinearSosRank_int_le_of_isIntPsdCrossingDecomp {d RA RB : ℕ}
    (h : IsIntPsdCrossingDecomp d RA RB) : minBilinearSosRank ℤ d ≤ RA + RB :=
  minBilinearSosRank_le (isBilinearSosDecomp_of_isIntPsdCrossingDecomp h)

end PsdSandwich

/-! ### Section 6: Concrete saturation and tightness witnesses -/

section Witnesses

/-! #### Witness 1: `(2, 2; 1, 1)` exact Frobenius, Schatten-`∞`, and PSD-sandwich saturation -/

/-- First vector `vec(I₂)` for the `(2, 2; 1, 1)` witness over `ℤ`. -/
@[expose] def twoTwoVecXInt : Fin 1 → (Fin 2 × Fin 2) → ℤ :=
  fun _ p => if p.1 = p.2 then 1 else 0

/-- Second vector `vec(S₀₁)` for the `(2, 2; 1, 1)` witness over `ℤ`. -/
@[expose] def twoTwoVecYInt : Fin 1 → (Fin 2 × Fin 2) → ℤ :=
  fun _ p => if p.1 = 0 ∧ p.2 = 1 then 1 else if p.1 = 1 ∧ p.2 = 0 then -1 else 0

/-- Explicit `(2, 2; 1, 1)` first-cut matrix `X = vec(I₂) vec(I₂)ᴴ`. -/
@[expose] def witnessTwoTwoX (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  ((1 : ℝ) : 𝕜) • ∑ a : Fin 1,
    Matrix.vecMulVec (fun p => (twoTwoVecXInt a p : 𝕜)) (star (fun p => (twoTwoVecXInt a p : 𝕜)))

/-- Explicit `(2, 2; 1, 1)` second-cut matrix `Y = vec(S₀₁) vec(S₀₁)ᴴ`. -/
@[expose] def witnessTwoTwoY (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  ((1 : ℝ) : 𝕜) • ∑ b : Fin 1,
    Matrix.vecMulVec (fun p => (twoTwoVecYInt b p : 𝕜)) (star (fun p => (twoTwoVecYInt b p : 𝕜)))

/-- Helper lifting an integer outer-product identity to any `[RCLike 𝕜]`. -/
private theorem int_outer_partialTranspose_cast {dX dY RA RB : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (u : Fin RA → (Fin dX × Fin dY) → ℤ) (p : Fin RB → (Fin dX × Fin dY) → ℤ) (s : ℝ) (c : ℤ)
    (hInt : ∀ i i' : Fin dX, ∀ j j' : Fin dY,
      (∑ a : Fin RA, u a (i, j) * u a (i', j')) + (∑ b : Fin RB, p b (i, j') * p b (i', j)) =
        if i = i' ∧ j = j' then c else 0) (hs : (s : 𝕜) * (c : 𝕜) = 1) :
    ((s : 𝕜) • ∑ a : Fin RA,
        Matrix.vecMulVec (fun q => (u a q : 𝕜)) (star (fun q => (u a q : 𝕜)))) +
      partialTransposeRight ((s : 𝕜) • ∑ b : Fin RB,
        Matrix.vecMulVec (fun q => (p b q : 𝕜)) (star (fun q => (p b q : 𝕜)))) = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.add_apply, partialTransposeRight_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, map_intCast,
    Matrix.one_apply, Prod.mk.injEq, ← mul_add]
  have hcast := congrArg (Int.cast (R := 𝕜)) (hInt i i' j j')
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := 𝕜)),
    Int.cast_zero] at hcast
  rw [hcast]
  split_ifs
  · exact hs
  · exact mul_zero _

/-- Helper lifting an integer orthogonality check to any `[RCLike 𝕜]`. -/
private theorem int_vec_orth_cast {ι : Type*} [Fintype ι] {r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (v : Fin r → ι → ℤ) (c : ℤ)
    (hInt : ∀ a b : Fin r, ∑ x : ι, v a x * v b x = if a = b then c else 0) :
    ∀ a b : Fin r,
      ∑ x : ι, star (v a x : 𝕜) * (v b x : 𝕜) = if a = b then ((c : ℝ) : 𝕜) else 0 := by
  intro a b
  have hcast := congrArg (Int.cast (R := 𝕜)) (hInt a b)
  simpa only [RCLike.star_def, map_intCast, Int.cast_sum, Int.cast_mul,
    apply_ite (Int.cast (R := 𝕜)), RCLike.ofReal_intCast, Int.cast_zero] using hcast

private theorem twoTwo_int_eq : ∀ i i' j j' : Fin 2,
    (∑ a : Fin 1, twoTwoVecXInt a (i, j) * twoTwoVecXInt a (i', j')) +
      (∑ b : Fin 1, twoTwoVecYInt b (i, j') * twoTwoVecYInt b (i', j)) =
      if i = i' ∧ j = j' then 1 else 0 := by
  decide

private theorem twoTwoX_int_orth : ∀ a b : Fin 1,
    ∑ x : Fin 2 × Fin 2, twoTwoVecXInt a x * twoTwoVecXInt b x = if a = b then 2 else 0 := by
  decide

private theorem twoTwoY_int_orth : ∀ a b : Fin 1,
    ∑ x : Fin 2 × Fin 2, twoTwoVecYInt a x * twoTwoVecYInt b x = if a = b then 2 else 0 := by
  decide

theorem witnessTwoTwo_add_partialTranspose_eq_one (𝕜 : Type*) [RCLike 𝕜] :
    witnessTwoTwoX 𝕜 + partialTransposeRight (witnessTwoTwoY 𝕜) = 1 :=
  int_outer_partialTranspose_cast twoTwoVecXInt twoTwoVecYInt 1 1 twoTwo_int_eq (by simp)

/-- Complete spectral, rank, Frobenius, and operator-norm saturation at `(2, 2; 1, 1)`. -/
theorem witnessTwoTwo_saturation (𝕜 : Type*) [RCLike 𝕜] :
    (witnessTwoTwoX 𝕜).PosSemidef ∧ (witnessTwoTwoY 𝕜).PosSemidef ∧
      (witnessTwoTwoX 𝕜).rank = 1 ∧ (witnessTwoTwoY 𝕜).rank = 1 ∧
      frobSq (witnessTwoTwoX 𝕜) = 4 ∧ frobSq (witnessTwoTwoY 𝕜) = 4 ∧
      opNorm (witnessTwoTwoX 𝕜) = 2 ∧ opNorm (witnessTwoTwoY 𝕜) = 2 ∧
      ((2 * 2 : ℕ) : ℝ) ^ 2 = ((1 + 1 : ℕ) : ℝ) *
        (frobSq (witnessTwoTwoX 𝕜) + frobSq (witnessTwoTwoY 𝕜)) ∧
      ((2 * 2 : ℕ) : ℝ) = (max 1 1 : ℝ) *
        (opNorm (witnessTwoTwoX 𝕜) + opNorm (witnessTwoTwoY 𝕜)) := by
  have hX := scaledOrthogonalOuterSum_props (𝕜 := 𝕜) zero_lt_one (by norm_num : (0 : ℝ) < 2)
    (fun a p => (twoTwoVecXInt a p : 𝕜))
    (by
      simpa only [Int.cast_ofNat] using
        int_vec_orth_cast (𝕜 := 𝕜) twoTwoVecXInt 2 twoTwoX_int_orth)
  have hY := scaledOrthogonalOuterSum_props (𝕜 := 𝕜) zero_lt_one (by norm_num : (0 : ℝ) < 2)
    (fun b p => (twoTwoVecYInt b p : 𝕜))
    (by
      simpa only [Int.cast_ofNat] using
        int_vec_orth_cast (𝕜 := 𝕜) twoTwoVecYInt 2 twoTwoY_int_orth)
  have hfX : frobSq (witnessTwoTwoX 𝕜) = 4 := hX.2.2.2.2.1.trans (by norm_num)
  have hfY : frobSq (witnessTwoTwoY 𝕜) = 4 := hY.2.2.2.2.1.trans (by norm_num)
  have hoX : opNorm (witnessTwoTwoX 𝕜) = 2 := (hX.2.2.2.2.2.2 Nat.one_pos).trans (by norm_num)
  have hoY : opNorm (witnessTwoTwoY 𝕜) = 2 := (hY.2.2.2.2.2.2 Nat.one_pos).trans (by norm_num)
  refine ⟨hX.1, hY.1, hX.2.2.2.2.2.1, hY.2.2.2.2.2.1, hfX, hfY, hoX, hoY, ?_, ?_⟩
  · rw [hfX, hfY]; norm_num
  · rw [hoX, hoY]; norm_num

/-- Non-vacuity witness for `IsIntPsdCrossingDecomp 2 1 1`. -/
theorem isIntPsdCrossingDecomp_two_one_one : IsIntPsdCrossingDecomp 2 1 1 := by
  refine ⟨twoTwoVecXInt, twoTwoVecYInt, ?_⟩
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.add_apply, partialTransposeRight_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Matrix.one_apply, Prod.mk.injEq]
  exact twoTwo_int_eq i i' j j'

/-- Exact evaluation `minPsdCrossingRank 𝕜 2 = 1` over `ℝ` and `ℂ`. -/
theorem minPsdCrossingRank_two (𝕜 : Type*) [RCLike 𝕜] : minPsdCrossingRank 𝕜 2 = 1 := by
  have hle : minPsdCrossingRank 𝕜 2 ≤ 1 := by
    have hs := witnessTwoTwo_saturation 𝕜
    exact minPsdCrossingRank_le ⟨witnessTwoTwoX 𝕜, witnessTwoTwoY 𝕜, hs.1, hs.2.1,
      hs.2.2.1.le, hs.2.2.2.1.le, witnessTwoTwo_add_partialTranspose_eq_one 𝕜⟩
  have hge : 1 ≤ minPsdCrossingRank 𝕜 2 := by
    by_contra h0
    have hz : minPsdCrossingRank 𝕜 2 = 0 := by omega
    have hspec := minPsdCrossingRank_spec 𝕜 2
    rw [hz] at hspec
    obtain ⟨X, Y, _, _, hX, hY, hEq⟩ := hspec
    have hsq := sq_mul_le_add_mul_frobSq_add hX hY hEq
    norm_num at hsq
  exact le_antisymm hle hge

/-- Exact evaluation `minBilinearSosRank ℝ 2 = 2`, proving tightness of
`minBilinearSosRank ℝ d ≤ 2 * minPsdCrossingRank ℝ d`. -/
theorem minBilinearSosRank_real_two : minBilinearSosRank ℝ 2 = 2 := by
  have hle : minBilinearSosRank ℝ 2 ≤ 2 := by
    have h := minBilinearSosRank_le_two_mul_minPsdCrossingRank_real 2
    rw [minPsdCrossingRank_two ℝ] at h
    exact h
  have hge : 2 ≤ minBilinearSosRank ℝ 2 := by
    by_contra hlt
    have hs : minBilinearSosRank ℝ 2 ≤ 1 := by omega
    have hspec := minBilinearSosRank_spec ℝ 2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h0 | h1
    · rw [h0] at hspec
      obtain ⟨A, hA⟩ := hspec
      have hpol := bilinearSos_polarization_entry hA 0 0 0 0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_zero, and_self,
        ↓reduceIte] at hpol
      norm_num at hpol
    · rw [h1] at hspec
      obtain ⟨A, hA⟩ := hspec
      have h00 := bilinearSos_polarization_entry hA 0 0 0 0
      have h01 := bilinearSos_polarization_entry hA 0 0 1 1
      have hcross := bilinearSos_polarization_entry hA 0 0 0 1
      simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, and_self,
        ↓reduceIte, zero_ne_one, and_false] at h00 h01 hcross
      set a := A 0 0 0
      set b := A 0 0 1
      have ha2 : a ^ 2 = 1 := by nlinarith
      have hb2 : b ^ 2 = 1 := by nlinarith
      have hab : a * b = 0 := by nlinarith
      nlinarith [sq_nonneg (a * b)]
  exact le_antisymm hle hge

/-! #### Witness 2: Quaternion `(4, 4; 4, 4)` exact Frobenius and Schatten-`∞` saturation -/

/-- The four `4 × 4` integer left-multiplication matrices of the quaternion basis `1, i, j, k`. -/
@[expose] def quatVecInt : Fin 4 → (Fin 4 × Fin 4) → ℤ
  | 0, (r, c) => if r = c then 1 else 0
  | 1, (0, 1) => -1 | 1, (1, 0) => 1 | 1, (2, 3) => -1 | 1, (3, 2) => 1 | 1, _ => 0
  | 2, (0, 2) => -1 | 2, (1, 3) => 1 | 2, (2, 0) => 1  | 2, (3, 1) => -1 | 2, _ => 0
  | 3, (0, 3) => -1 | 3, (1, 2) => -1 | 3, (2, 1) => 1 | 3, (3, 0) => 1 | 3, _ => 0

/-- Explicit quaternion `(4, 4; 4, 4)` PSD matrix `(1/2) • ∑_a vec(H_a) vec(H_a)ᴴ`. -/
@[expose] noncomputable def witnessQuat (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) 𝕜 :=
  ((1 / 2 : ℝ) : 𝕜) • ∑ a : Fin 4,
    Matrix.vecMulVec (fun p => (quatVecInt a p : 𝕜)) (star (fun p => (quatVecInt a p : 𝕜)))

private theorem quat_int_eq : ∀ i i' j j' : Fin 4,
    (∑ a : Fin 4, quatVecInt a (i, j) * quatVecInt a (i', j')) +
      (∑ a : Fin 4, quatVecInt a (i, j') * quatVecInt a (i', j)) =
      if i = i' ∧ j = j' then 2 else 0 := by
  decide

private theorem quat_int_orth : ∀ a b : Fin 4,
    ∑ x : Fin 4 × Fin 4, quatVecInt a x * quatVecInt b x = if a = b then 4 else 0 := by
  decide

theorem witnessQuat_add_partialTranspose_eq_one (𝕜 : Type*) [RCLike 𝕜] :
    witnessQuat 𝕜 + partialTransposeRight (witnessQuat 𝕜) = 1 :=
  int_outer_partialTranspose_cast quatVecInt quatVecInt (1 / 2) 2 quat_int_eq (by
    simp only [one_div, map_inv₀, RCLike.ofReal_ofNat, Int.cast_ofNat]
    exact inv_mul_cancel₀ two_ne_zero)

/-- Complete spectral, rank, Frobenius (`frobSq X + frobSq Y = 32`), and Schatten-`∞` saturation
at quaternion `(4, 4; 4, 4)`. -/
theorem witnessQuat_saturation (𝕜 : Type*) [RCLike 𝕜] :
    (witnessQuat 𝕜).PosSemidef ∧ (witnessQuat 𝕜).rank = 4 ∧
      frobSq (witnessQuat 𝕜) = 16 ∧ opNorm (witnessQuat 𝕜) = 2 ∧
      ((4 * 4 : ℕ) : ℝ) ^ 2 = ((4 + 4 : ℕ) : ℝ) *
        (frobSq (witnessQuat 𝕜) + frobSq (witnessQuat 𝕜)) ∧
      ((4 * 4 : ℕ) : ℝ) = (max 4 4 : ℝ) *
        (opNorm (witnessQuat 𝕜) + opNorm (witnessQuat 𝕜)) := by
  have hQ := scaledOrthogonalOuterSum_props (𝕜 := 𝕜) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 4) (fun a p => (quatVecInt a p : 𝕜))
    (by simpa only [Int.cast_ofNat] using int_vec_orth_cast (𝕜 := 𝕜) quatVecInt 4 quat_int_orth)
  have hf : frobSq (witnessQuat 𝕜) = 16 := hQ.2.2.2.2.1.trans (by norm_num)
  have ho : opNorm (witnessQuat 𝕜) = 2 := (hQ.2.2.2.2.2.2 (by omega)).trans (by norm_num)
  refine ⟨hQ.1, hQ.2.2.2.2.2.1, hf, ho, ?_, ?_⟩
  · rw [hf]; norm_num
  · rw [ho]; norm_num

/-! #### Witness 3: Koszul `(4, 6; 4, 4)` exact Frobenius (`Frob² = 72`) and Schatten-`∞` -/

/-- The six ordered pairs `a < b` in `Fin 4`, indexing `Λ²(K⁴)`. -/
@[expose] def koszulPair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- Interior-contraction integer vectors `ι_x ω` for Koszul `(4, 6; 4, 4)`. -/
@[expose] def koszulContractionVecInt : Fin 4 → (Fin 4 × Fin 6) → ℤ :=
  fun α p =>
    let ab := koszulPair p.2
    if ab.1 = p.1 ∧ ab.2 = α then 1 else if ab.1 = α ∧ ab.2 = p.1 then -1 else 0

/-- Exterior-wedge integer vectors `x ∧ ω` for Koszul `(4, 6; 4, 4)`. -/
@[expose] def koszulWedgeVecInt : Fin 4 → (Fin 4 × Fin 6) → ℤ :=
  fun β p =>
    let ab := koszulPair p.2
    if p.1 ≠ ab.1 ∧ p.1 ≠ ab.2 ∧ β ≠ p.1 ∧ β ≠ ab.1 ∧ β ≠ ab.2 then
      if ab.1 < p.1 ∧ p.1 < ab.2 then -1 else 1
    else 0

/-- Explicit Koszul `(4, 6; 4, 4)` contraction matrix `X`. -/
@[expose] def witnessKoszul46X (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 4 × Fin 6) (Fin 4 × Fin 6) 𝕜 :=
  ((1 : ℝ) : 𝕜) • ∑ a : Fin 4,
    Matrix.vecMulVec (fun p => (koszulContractionVecInt a p : 𝕜))
      (star (fun p => (koszulContractionVecInt a p : 𝕜)))

/-- Explicit Koszul `(4, 6; 4, 4)` wedge matrix `Y`. -/
@[expose] def witnessKoszul46Y (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 4 × Fin 6) (Fin 4 × Fin 6) 𝕜 :=
  ((1 : ℝ) : 𝕜) • ∑ b : Fin 4,
    Matrix.vecMulVec (fun p => (koszulWedgeVecInt b p : 𝕜))
      (star (fun p => (koszulWedgeVecInt b p : 𝕜)))

private theorem koszul46_int_eq : ∀ i i' : Fin 4, ∀ j j' : Fin 6,
    (∑ a : Fin 4, koszulContractionVecInt a (i, j) * koszulContractionVecInt a (i', j')) +
      (∑ b : Fin 4, koszulWedgeVecInt b (i, j') * koszulWedgeVecInt b (i', j)) =
      if i = i' ∧ j = j' then 1 else 0 := by
  decide

private theorem koszul46X_int_orth : ∀ a b : Fin 4,
    ∑ x : Fin 4 × Fin 6, koszulContractionVecInt a x * koszulContractionVecInt b x =
      if a = b then 3 else 0 := by
  decide

private theorem koszul46Y_int_orth : ∀ a b : Fin 4,
    ∑ x : Fin 4 × Fin 6, koszulWedgeVecInt a x * koszulWedgeVecInt b x =
      if a = b then 3 else 0 := by
  decide

theorem witnessKoszul46_add_partialTranspose_eq_one (𝕜 : Type*) [RCLike 𝕜] :
    witnessKoszul46X 𝕜 + partialTransposeRight (witnessKoszul46Y 𝕜) = 1 :=
  int_outer_partialTranspose_cast koszulContractionVecInt koszulWedgeVecInt 1 1 koszul46_int_eq
    (by simp)

/-- Complete spectral, rank, Frobenius (`frobSq X + frobSq Y = 72`), and Schatten-`∞`
saturation at Koszul `(4, 6; 4, 4)`. -/
theorem witnessKoszul46_saturation (𝕜 : Type*) [RCLike 𝕜] :
    (witnessKoszul46X 𝕜).PosSemidef ∧ (witnessKoszul46Y 𝕜).PosSemidef ∧
      (witnessKoszul46X 𝕜).rank = 4 ∧ (witnessKoszul46Y 𝕜).rank = 4 ∧
      frobSq (witnessKoszul46X 𝕜) = 36 ∧ frobSq (witnessKoszul46Y 𝕜) = 36 ∧
      frobSq (witnessKoszul46X 𝕜) + frobSq (witnessKoszul46Y 𝕜) = 72 ∧
      opNorm (witnessKoszul46X 𝕜) = 3 ∧ opNorm (witnessKoszul46Y 𝕜) = 3 ∧
      ((4 * 6 : ℕ) : ℝ) ^ 2 = ((4 + 4 : ℕ) : ℝ) *
        (frobSq (witnessKoszul46X 𝕜) + frobSq (witnessKoszul46Y 𝕜)) ∧
      ((4 * 6 : ℕ) : ℝ) = (max 4 4 : ℝ) *
        (opNorm (witnessKoszul46X 𝕜) + opNorm (witnessKoszul46Y 𝕜)) := by
  have hX := scaledOrthogonalOuterSum_props (𝕜 := 𝕜) zero_lt_one (by norm_num : (0 : ℝ) < 3)
    (fun a p => (koszulContractionVecInt a p : 𝕜))
    (by simpa only [Int.cast_ofNat] using
      int_vec_orth_cast (𝕜 := 𝕜) koszulContractionVecInt 3 koszul46X_int_orth)
  have hY := scaledOrthogonalOuterSum_props (𝕜 := 𝕜) zero_lt_one (by norm_num : (0 : ℝ) < 3)
    (fun b p => (koszulWedgeVecInt b p : 𝕜))
    (by simpa only [Int.cast_ofNat] using
      int_vec_orth_cast (𝕜 := 𝕜) koszulWedgeVecInt 3 koszul46Y_int_orth)
  have hfX : frobSq (witnessKoszul46X 𝕜) = 36 := hX.2.2.2.2.1.trans (by norm_num)
  have hfY : frobSq (witnessKoszul46Y 𝕜) = 36 := hY.2.2.2.2.1.trans (by norm_num)
  have hoX : opNorm (witnessKoszul46X 𝕜) = 3 := (hX.2.2.2.2.2.2 (by omega)).trans (by norm_num)
  have hoY : opNorm (witnessKoszul46Y 𝕜) = 3 := (hY.2.2.2.2.2.2 (by omega)).trans (by norm_num)
  refine ⟨hX.1, hY.1, hX.2.2.2.2.2.1, hY.2.2.2.2.2.1, hfX, hfY, by linarith, hoX, hoY, ?_, ?_⟩
  · rw [hfX, hfY]; norm_num
  · rw [hoX, hoY]; norm_num

end Witnesses

end Cslib.Matrix.PartialTransposeCrossing
