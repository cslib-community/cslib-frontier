/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.OperatorScaling
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GGOW2016 Operator Scaling: Exact Algorithm G Decision and the `c`-to-`1` Reduction

This module builds on `OperatorScaling.lean` and formalizes two decision-level parts
of the Garg–Gurvits–Oliveira–Wigderson deterministic `ncRANK` algorithm
[GargGurvitsOliveiraWigderson2020]:

1. **Exact Algorithm G decides rank non-decrease.** The alternating-normalization iterates
   `exactIter A j` certify rank non-decrease as soon as `dsDist (exactIter A j) < 1 / n`
   (for an arbitrary real Kraus tuple, including the case where some normalization is singular and
   the iterates collapse to the zero tuple). Conversely, for an integer Kraus tuple with entries
   bounded by `M`, given a small-norm blow-up witness (the hypothesis of the conditional capacity
   lower bound in `OperatorScaling.lean`), some
   `j ≤ ggowIterBound n m M = 2 + 216 * n ^ 2 * Nat.clog 2 (M * m * n)` has
   `dsDist (exactIter A j) < 1 / (12 * n)`. The constant `216 = 3 · 72` uses the threshold
   `1 / (12 n)` that leaves room for the rational truncation of Algorithm G'.
2. **The quantum `c`-to-`1` reduction.** The explicit integer Kraus tuple `barKraus A k` on
   `Fin (n + k)` (the padded `A i` together with the `{0, 1}` matrix units `E_{i, n + j}` and
   `E_{n + j, i}`) realizes the operator
   `[[X₁₁, X₁₂], [X₂₁, X₂₂]] ↦ [[T(X₁₁) + tr(X₂₂) I, 0], [0, tr(X₁₁) I]]`, and
   `IsRankDecreasing (barKraus A k) 1 ↔ IsRankDecreasing A (k + 1)` for `k + 1 ≤ n`. Hence any exact
   Boolean oracle for `1`-rank-decrease computes the largest rank decrease `maxRankDecrease A` by
   scanning `c = n, …, 1`.

## Main definitions

* `padTop`, `padBot`: top/bottom coordinate block embeddings into `Fin (n + k)`.
* `barKraus`: the explicit Kraus tuple of the operator `\overline{T}` of the reduction.
* `ggowIterBound`: the iteration count `2 + 216 * n ^ 2 * Nat.clog 2 (M * m * n)`.
* `maxRankDecrease`: the largest `c ≤ n` with `IsRankDecreasing A c`.
* `maxRankDecreaseVia`: the oracle scan computing `maxRankDecrease` from a `1`-rank-decrease
  oracle on `barKraus` instances.

## Main results

* `not_isRankDecreasing_of_exactIter_dsDist_lt`: unconditional soundness of exact Algorithm G
  ([Gurvits2004]; [GargGurvitsOliveiraWigderson2020, Sec. 2.2, Theorem 2.12, pp. 22–23, and
  Theorem 2.14, p. 24]).
* `cpOp_barKraus` and `isRankDecreasing_barKraus_one_iff`: the block formula and the quantum
  `c`-to-`1` reduction lemma
  ([GargGurvitsOliveiraWigderson2020, subsection "The Quantum Reduction"]).
* `isRankDecreasing_iff_le_maxRankDecrease` and `maxRankDecreaseVia_eq`: characterization of
  `maxRankDecrease` and correctness of the oracle scan.

## Conditional steps (not the cited unconditional theorems)

* `exists_exactIter_dsDist_lt_of_blowup` and `exists_exactIter_dsDist_lt_iff_of_blowup`:
  conditional completeness and decision-equivalence steps for exact Algorithm G (not the
  unconditional [GargGurvitsOliveiraWigderson2020, Sec. 2.2, Theorem 2.14, p. 24]), parameterized
  over an explicit small-norm blow-up witness (or a hypothesis producing one), matching the
  conditional capacity lower bound in `OperatorScaling.lean`. Unconditional blow-up witness
  construction and capacity lower bounds (Theorems 2.18 and 2.20) remain open on
  [#11594](https://github.com/cslib-community/cslib-frontier/issues/11594).

## Design note

The paper obtains Kraus operators for `\overline{T}` from eigenvectors of its Choi matrix. Here they
are written down directly as integer matrices. The blow-up witness enters only as a hypothesis,
without depending on a specific noncommutative rank interface, matching `OperatorScaling.lean`.

## References

* [A. Garg, L. Gurvits, R. Oliveira, and A. Wigderson, *Operator scaling: theory and
  applications*][GargGurvitsOliveiraWigderson2020], Foundations of Computational Mathematics 20(2),
  2020, pp. 223–290 (preliminary version FOCS 2016; arXiv:1511.03730v4).
* [L. Gurvits, *Classical complexity and quantum entanglement*][Gurvits2004], Journal of Computer
  and System Sciences 69(3), 2004, pp. 448–484.
-/

public section

namespace Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling

open Finset Matrix
open scoped Kronecker MatrixOrder

/-! ### Block embeddings and the Kraus tuple `barKraus` -/

/-- Top coordinate block embedding `Fin n ↪ Fin (n + k)`, as an `n × (n + k)` matrix. -/
@[expose] def padTop (R : Type*) [Zero R] [One R] (n k : ℕ) : Matrix (Fin n) (Fin (n + k)) R :=
  Matrix.of fun i j => if Fin.castAdd k i = j then 1 else 0

/-- Bottom coordinate block embedding `Fin k ↪ Fin (n + k)`, as a `k × (n + k)` matrix. -/
@[expose] def padBot (R : Type*) [Zero R] [One R] (n k : ℕ) : Matrix (Fin k) (Fin (n + k)) R :=
  Matrix.of fun i j => if Fin.natAdd n i = j then 1 else 0

/-- Kraus tuple of the GGOW operator `\overline{T}` on `Fin (n + k)`: the padded matrices
`A l ⊕ 0`, followed by the matrix units `E_{i, n + j}` and `E_{n + j, i}` (`i < n`, `j < k`). -/
@[expose] def barKraus {R : Type*} [CommRing R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (k : ℕ) :
    Fin (m + (n * k + k * n)) → Matrix (Fin (n + k)) (Fin (n + k)) R :=
  Fin.append (fun l => (padTop R n k)ᵀ * A l * padTop R n k)
    (Fin.append
      (fun p => (padTop R n k)ᵀ *
        single (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 (1 : R) * padBot R n k)
      (fun p => (padBot R n k)ᵀ *
        single (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 (1 : R) * padTop R n k))

section Pad

variable {R : Type*} [CommRing R] {n k : ℕ}

private theorem castAdd_eq_natAdd_iff (i : Fin n) (j : Fin k) :
    Fin.castAdd k i = Fin.natAdd n j ↔ False := by
  refine ⟨fun h => ?_, False.elim⟩
  have h' := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  omega

private theorem natAdd_eq_castAdd_iff (i : Fin n) (j : Fin k) :
    Fin.natAdd n j = Fin.castAdd k i ↔ False := by
  rw [eq_comm, castAdd_eq_natAdd_iff]

@[simp] theorem padTop_apply (i : Fin n) (j : Fin (n + k)) :
    padTop R n k i j = if Fin.castAdd k i = j then 1 else 0 := rfl

@[simp] theorem padBot_apply (i : Fin k) (j : Fin (n + k)) :
    padBot R n k i j = if Fin.natAdd n i = j then 1 else 0 := rfl

private theorem padTop_mul_transpose : padTop R n k * (padTop R n k)ᵀ = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, h]

private theorem padBot_mul_transpose : padBot R n k * (padBot R n k)ᵀ = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, h]

private theorem padTop_mul_padBot_transpose : padTop R n k * (padBot R n k)ᵀ = 0 := by
  ext i j
  simp [Matrix.mul_apply, castAdd_eq_natAdd_iff]

private theorem padBot_mul_padTop_transpose : padBot R n k * (padTop R n k)ᵀ = 0 := by
  rw [← transpose_transpose (padBot R n k * _), transpose_mul, transpose_transpose,
    padTop_mul_padBot_transpose, transpose_zero]

private theorem padTop_transpose_mul_add :
    (padTop R n k)ᵀ * padTop R n k + (padBot R n k)ᵀ * padBot R n k = 1 := by
  ext a b
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b =>
      by_cases h : a = b
      · subst h
        simp [Matrix.mul_apply, natAdd_eq_castAdd_iff]
      · simp [Matrix.mul_apply, natAdd_eq_castAdd_iff, h, Ne.symm h]
    | right b =>
      simp [Matrix.mul_apply, castAdd_eq_natAdd_iff, natAdd_eq_castAdd_iff]
  | right a =>
    induction b using Fin.addCases with
    | left b =>
      simp [Matrix.mul_apply, castAdd_eq_natAdd_iff, natAdd_eq_castAdd_iff]
    | right b =>
      by_cases h : a = b
      · subst h
        simp [Matrix.mul_apply, castAdd_eq_natAdd_iff]
      · simp [Matrix.mul_apply, castAdd_eq_natAdd_iff, h, Ne.symm h]

end Pad

/-! ### The block formula for `cpOp (barKraus A k)` -/

section BlockFormula

variable {R : Type*} [CommRing R]

private theorem sum_conj_cpOp {N : Type*} [Fintype N] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (G : Matrix N (Fin n) R) (H : Matrix (Fin n) N R)
    (Y : Matrix N N R) :
    ∑ l : Fin m, (G * A l * H) * Y * (G * A l * H)ᵀ = G * cpOp A (H * Y * Hᵀ) * Gᵀ := by
  unfold cpOp
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun l _ => ?_
  simp only [transpose_mul, Matrix.mul_assoc]

private theorem sum_single_conj {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (X : Matrix q q R) :
    ∑ x : p × q, single x.1 x.2 (1 : R) * X * (single x.1 x.2 (1 : R))ᵀ =
      X.trace • (1 : Matrix p p R) := by
  have hs : ∀ (a : p) (c : R), single a a c = c • single a a (1 : R) := fun a c => by
    rw [smul_single, smul_eq_mul, mul_one]
  calc ∑ x : p × q, single x.1 x.2 (1 : R) * X * (single x.1 x.2 (1 : R))ᵀ
      = ∑ x : p × q, X x.2 x.2 • single x.1 x.1 (1 : R) := by
        refine sum_congr rfl fun x _ => ?_
        rw [transpose_single, single_mul_mul_single, one_mul, mul_one, hs]
    _ = ∑ a : p, ∑ b : q, X b b • single a a (1 : R) := Fintype.sum_prod_type _
    _ = ∑ a : p, X.trace • single a a (1 : R) := by
        refine sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_smul]
        rfl
    _ = X.trace • (1 : Matrix p p R) := by rw [← Finset.smul_sum, sum_single_one]

private theorem sum_conj_single {N : Type*} [Fintype N] {p q : ℕ}
    (G : Matrix N (Fin p) R) (H : Matrix (Fin q) N R) (Y : Matrix N N R) :
    ∑ t : Fin (p * q),
        (G * single (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 (1 : R) * H) * Y *
          (G * single (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 (1 : R) * H)ᵀ =
      (H * Y * Hᵀ).trace • (G * Gᵀ) := by
  have hterm : ∀ x : Fin p × Fin q,
      (G * single x.1 x.2 (1 : R) * H) * Y * (G * single x.1 x.2 (1 : R) * H)ᵀ =
        G * (single x.1 x.2 (1 : R) * (H * Y * Hᵀ) * (single x.1 x.2 (1 : R))ᵀ) * Gᵀ :=
    fun x => by simp only [transpose_mul, Matrix.mul_assoc]
  rw [finProdFinEquiv.symm.sum_comp
    (fun x => (G * single x.1 x.2 (1 : R) * H) * Y * (G * single x.1 x.2 (1 : R) * H)ᵀ)]
  simp only [hterm]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_single_conj, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul]

/-- **Block formula** for the operator of `barKraus A k`: writing `E = padTop`, `F = padBot`,
`cpOp (barKraus A k) Y = Eᵀ T(E Y Eᵀ) E + tr(F Y Fᵀ) • Eᵀ E + tr(E Y Eᵀ) • Fᵀ F`. -/
theorem cpOp_barKraus {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) R) (k : ℕ)
    (Y : Matrix (Fin (n + k)) (Fin (n + k)) R) :
    cpOp (barKraus A k) Y =
      (padTop R n k)ᵀ * cpOp A (padTop R n k * Y * (padTop R n k)ᵀ) * padTop R n k +
        (padBot R n k * Y * (padBot R n k)ᵀ).trace • ((padTop R n k)ᵀ * padTop R n k) +
        (padTop R n k * Y * (padTop R n k)ᵀ).trace • ((padBot R n k)ᵀ * padBot R n k) := by
  have h1 := sum_conj_cpOp A (padTop R n k)ᵀ (padTop R n k) Y
  have h2 := sum_conj_single (padTop R n k)ᵀ (padBot R n k) Y
  have h3 := sum_conj_single (padBot R n k)ᵀ (padTop R n k) Y
  rw [transpose_transpose] at h1 h2 h3
  conv_lhs => unfold cpOp
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [barKraus, Fin.append_left, Fin.append_right]
  rw [h1, h2, h3, add_assoc]

end BlockFormula

/-! ### Rank bookkeeping for block-diagonal operators -/

section Rank

variable {n k : ℕ}

private theorem rank_padTop_conj (X : Matrix (Fin n) (Fin n) ℝ) :
    ((padTop ℝ n k)ᵀ * X * padTop ℝ n k).rank = X.rank := by
  refine le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ?_
  have hX : X = padTop ℝ n k * ((padTop ℝ n k)ᵀ * X * padTop ℝ n k) * (padTop ℝ n k)ᵀ := by
    simp only [← Matrix.mul_assoc, padTop_mul_transpose, Matrix.one_mul]
    rw [Matrix.mul_assoc X, padTop_mul_transpose, Matrix.mul_one]
  conv_lhs => rw [hX]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- For `τ ≠ 0`, `rank (Eᵀ P E + τ • Fᵀ F) = rank P + k`. -/
private theorem rank_padTop_conj_add_smul (P : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    ((padTop ℝ n k)ᵀ * P * padTop ℝ n k + τ • ((padBot ℝ n k)ᵀ * padBot ℝ n k)).rank =
      P.rank + k := by
  set E := padTop ℝ n k with hE
  set F := padBot ℝ n k with hF
  set M := Eᵀ * P * E + τ • (Fᵀ * F) with hM
  have hEEt : E * Eᵀ = 1 := padTop_mul_transpose
  have hFFt : F * Fᵀ = 1 := padBot_mul_transpose
  have hEFt : E * Fᵀ = 0 := padTop_mul_padBot_transpose
  have hFEt : F * Eᵀ = 0 := padBot_mul_padTop_transpose
  have hsum : Eᵀ * E + Fᵀ * F = 1 := padTop_transpose_mul_add
  have hEM : E * M = P * E := by
    simp only [hM, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hEEt, hEFt,
      Matrix.one_mul, Matrix.zero_mul, smul_zero, add_zero]
  have hFM : F * M = τ • F := by
    simp only [hM, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hFEt, hFFt,
      Matrix.one_mul, Matrix.zero_mul, zero_add]
  have hMEt : M * Eᵀ = Eᵀ * P := by
    simp only [hM, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hEEt, hFEt,
      Matrix.mul_one, Matrix.mul_zero, smul_zero, add_zero]
  have hker : LinearMap.ker M.mulVecLin = (LinearMap.ker P.mulVecLin).map Eᵀ.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_map, mulVecLin_apply]
    constructor
    · intro hv
      have hFv : F *ᵥ v = 0 := by
        have h1 : (F * M) *ᵥ v = 0 := by rw [← mulVec_mulVec, hv, mulVec_zero]
        rw [hFM, smul_mulVec] at h1
        exact (smul_eq_zero.mp h1).resolve_left hτ
      refine ⟨E *ᵥ v, ?_, ?_⟩
      · rw [mulVec_mulVec, ← hEM, ← mulVec_mulVec, hv, mulVec_zero]
      · calc Eᵀ *ᵥ (E *ᵥ v) = Eᵀ *ᵥ (E *ᵥ v) + Fᵀ *ᵥ (F *ᵥ v) := by
              rw [hFv, mulVec_zero, add_zero]
          _ = (Eᵀ * E + Fᵀ * F) *ᵥ v := by rw [add_mulVec, mulVec_mulVec, mulVec_mulVec]
          _ = v := by rw [hsum, one_mulVec]
    · rintro ⟨w, hw, rfl⟩
      rw [mulVec_mulVec, hMEt, ← mulVec_mulVec, hw, mulVec_zero]
  have hinj : Function.Injective Eᵀ.mulVecLin := fun u w h => by
    have h' := congrArg (E *ᵥ ·) h
    simpa only [mulVecLin_apply, mulVec_mulVec, hEEt, one_mulVec] using h'
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  have h3 : Module.finrank ℝ ((LinearMap.ker P.mulVecLin).map Eᵀ.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker P.mulVecLin) :=
    (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  rw [hker, h3] at h1
  simp only [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at h1 h2
  omega

/-- A PSD matrix whose compression `B Y Bᵀ` has zero trace satisfies `Y Bᵀ = 0`. -/
private theorem mul_transpose_eq_zero_of_trace_eq_zero {N q : Type*} [Fintype N] [Fintype q]
    {Y : Matrix N N ℝ} (hY : Y.PosSemidef) (B : Matrix q N ℝ) (h : (B * Y * Bᵀ).trace = 0) :
    Y * Bᵀ = 0 := by
  have hdiag : ∀ j : q, (B * Y * Bᵀ) j j = (fun a => B j a) ⬝ᵥ (Y *ᵥ fun a => B j a) :=
    fun j => by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec]
  have hnn : ∀ j : q, 0 ≤ (B * Y * Bᵀ) j j := fun j => by
    rw [hdiag]
    simpa only [star_trivial] using hY.dotProduct_mulVec_nonneg (fun a => B j a)
  have h' : ∑ j : q, (B * Y * Bᵀ) j j = 0 := h
  have hz : ∀ j : q, (B * Y * Bᵀ) j j = 0 := fun j =>
    (sum_eq_zero_iff_of_nonneg fun j _ => hnn j).mp h' j (mem_univ j)
  ext a j
  have hYb : Y *ᵥ (fun c => B j c) = 0 :=
    hY.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial, ← hdiag] using hz j)
  have hpt := congrFun hYb a
  simpa only [mulVec, dotProduct, Matrix.mul_apply, transpose_apply, Pi.zero_apply,
    Matrix.zero_apply] using hpt

private theorem transpose_eq_of_posSemidef {N : Type*} {Y : Matrix N N ℝ}
    (hY : Y.PosSemidef) : Yᵀ = Y := by
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hY.isHermitian

/-- For symmetric PSD `Y`, `Y Bᵀ = 0` implies `B Y = 0`. -/
private theorem mul_eq_zero_of_mul_transpose_eq_zero {N q : Type*} [Fintype N]
    {Y : Matrix N N ℝ} (hY : Y.PosSemidef) {B : Matrix q N ℝ} (h : Y * Bᵀ = 0) : B * Y = 0 := by
  have h' := congrArg transpose h
  rwa [transpose_mul, transpose_transpose, transpose_eq_of_posSemidef hY, transpose_zero] at h'

/-- Four-block decomposition `Y = Σ_{G, H ∈ {E, F}} Gᵀ (G Y Hᵀ) H`. -/
private theorem block_split (Y : Matrix (Fin (n + k)) (Fin (n + k)) ℝ) :
    Y = (padTop ℝ n k)ᵀ * (padTop ℝ n k * Y * (padTop ℝ n k)ᵀ) * padTop ℝ n k +
      (padTop ℝ n k)ᵀ * (padTop ℝ n k * Y * (padBot ℝ n k)ᵀ) * padBot ℝ n k +
      ((padBot ℝ n k)ᵀ * (padBot ℝ n k * Y * (padTop ℝ n k)ᵀ) * padTop ℝ n k +
        (padBot ℝ n k)ᵀ * (padBot ℝ n k * Y * (padBot ℝ n k)ᵀ) * padBot ℝ n k) := by
  calc Y = ((padTop ℝ n k)ᵀ * padTop ℝ n k + (padBot ℝ n k)ᵀ * padBot ℝ n k) * Y *
        ((padTop ℝ n k)ᵀ * padTop ℝ n k + (padBot ℝ n k)ᵀ * padBot ℝ n k) := by
        rw [padTop_transpose_mul_add, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        abel

/-- If `tr(F Y Fᵀ) = 0` for PSD `Y`, then `Y` lives in the top block. -/
private theorem eq_padTop_conj_of_trace_eq_zero {Y : Matrix (Fin (n + k)) (Fin (n + k)) ℝ}
    (hY : Y.PosSemidef) (h : (padBot ℝ n k * Y * (padBot ℝ n k)ᵀ).trace = 0) :
    Y = (padTop ℝ n k)ᵀ * (padTop ℝ n k * Y * (padTop ℝ n k)ᵀ) * padTop ℝ n k := by
  have hYF : Y * (padBot ℝ n k)ᵀ = 0 := mul_transpose_eq_zero_of_trace_eq_zero hY _ h
  have hFY : padBot ℝ n k * Y = 0 := mul_eq_zero_of_mul_transpose_eq_zero hY hYF
  have h1 : padTop ℝ n k * Y * (padBot ℝ n k)ᵀ = 0 := by
    rw [Matrix.mul_assoc, hYF, Matrix.mul_zero]
  have h2 : padBot ℝ n k * Y * (padTop ℝ n k)ᵀ = 0 := by rw [hFY, Matrix.zero_mul]
  have h3 : padBot ℝ n k * Y * (padBot ℝ n k)ᵀ = 0 := by rw [hFY, Matrix.zero_mul]
  conv_lhs => rw [block_split Y]
  rw [h1, h2, h3, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero, add_zero]

/-- If `tr(E Y Eᵀ) = 0` for PSD `Y`, then `Y` lives in the bottom block. -/
private theorem eq_padBot_conj_of_trace_eq_zero {Y : Matrix (Fin (n + k)) (Fin (n + k)) ℝ}
    (hY : Y.PosSemidef) (h : (padTop ℝ n k * Y * (padTop ℝ n k)ᵀ).trace = 0) :
    Y = (padBot ℝ n k)ᵀ * (padBot ℝ n k * Y * (padBot ℝ n k)ᵀ) * padBot ℝ n k := by
  have hYE : Y * (padTop ℝ n k)ᵀ = 0 := mul_transpose_eq_zero_of_trace_eq_zero hY _ h
  have hEY : padTop ℝ n k * Y = 0 := mul_eq_zero_of_mul_transpose_eq_zero hY hYE
  have h1 : padTop ℝ n k * Y * (padTop ℝ n k)ᵀ = 0 := by rw [hEY, Matrix.zero_mul]
  have h2 : padTop ℝ n k * Y * (padBot ℝ n k)ᵀ = 0 := by rw [hEY, Matrix.zero_mul]
  have h3 : padBot ℝ n k * Y * (padTop ℝ n k)ᵀ = 0 := by
    rw [Matrix.mul_assoc, hYE, Matrix.mul_zero]
  conv_lhs => rw [block_split Y]
  rw [h1, h2, h3, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, zero_add, zero_add]

private theorem cpOp_zero_right {R : Type*} [CommRing R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) : cpOp A 0 = 0 := by
  simp only [cpOp, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero]

end Rank

/-! ### The reduction lemma -/

/-- **GGOW quantum `c`-to-`1` reduction**
([GargGurvitsOliveiraWigderson2020, subsection "The Quantum Reduction"]): for `k + 1 ≤ n`,
`barKraus A k` is rank-decreasing if and only if `A` is `(k + 1)`-rank-decreasing. -/
theorem isRankDecreasing_barKraus_one_iff {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {k : ℕ} (hk : k + 1 ≤ n) :
    IsRankDecreasing (barKraus A k) 1 ↔ IsRankDecreasing A (k + 1) := by
  set E := padTop ℝ n k with hE
  set F := padBot ℝ n k with hF
  have hEEt : E * Eᵀ = 1 := padTop_mul_transpose
  have hFEt : F * Eᵀ = 0 := padBot_mul_padTop_transpose
  have hPSD : ∀ {p : ℕ} (G : Matrix (Fin p) (Fin (n + k)) ℝ)
      {Y : Matrix (Fin (n + k)) (Fin (n + k)) ℝ}, Y.PosSemidef → (G * Y * Gᵀ).PosSemidef :=
    fun G _ hY => by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hY.mul_mul_conjTranspose_same G
  constructor
  · rintro ⟨Y, hY, hr⟩
    rw [cpOp_barKraus] at hr
    have hX11 : (E * Y * Eᵀ).PosSemidef := hPSD E hY
    have hX22 : (F * Y * Fᵀ).PosSemidef := hPSD F hY
    have hYle : Y.rank ≤ n + k := by simpa only [Fintype.card_fin] using rank_le_card_height Y
    by_cases h2 : (F * Y * Fᵀ).trace = 0
    · have hYeq := eq_padTop_conj_of_trace_eq_zero hY h2
      have hYr : Y.rank = (E * Y * Eᵀ).rank := by
        conv_lhs => rw [hYeq]
        exact rank_padTop_conj _
      by_cases h1 : (E * Y * Eᵀ).trace = 0
      · exfalso
        have hYE : Y * Eᵀ = 0 := mul_transpose_eq_zero_of_trace_eq_zero hY E h1
        have hX0 : E * Y * Eᵀ = 0 := by rw [Matrix.mul_assoc, hYE, Matrix.mul_zero]
        rw [hYr, hX0, rank_zero] at hr
        omega
      · refine ⟨E * Y * Eᵀ, hX11, ?_⟩
        rw [h2, zero_smul, add_zero, rank_padTop_conj_add_smul _ h1, hYr] at hr
        omega
    · by_cases h1 : (E * Y * Eᵀ).trace = 0
      · exfalso
        have hYeq := eq_padBot_conj_of_trace_eq_zero hY h1
        have hYE : Y * Eᵀ = 0 := mul_transpose_eq_zero_of_trace_eq_zero hY E h1
        have hX0 : E * Y * Eᵀ = 0 := by rw [Matrix.mul_assoc, hYE, Matrix.mul_zero]
        have hYr : Y.rank ≤ k := by
          conv_lhs => rw [hYeq]
          exact (rank_mul_le_right _ _).trans
            (by simpa only [Fintype.card_fin] using rank_le_card_height F)
        have hτ : 0 < (F * Y * Fᵀ).trace := lt_of_le_of_ne hX22.trace_nonneg (Ne.symm h2)
        have hM : (F * Y * Fᵀ).trace • (Eᵀ * E) =
            Eᵀ * ((F * Y * Fᵀ).trace • (1 : Matrix (Fin n) (Fin n) ℝ)) * E := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        have hrank :
            (Eᵀ * ((F * Y * Fᵀ).trace • (1 : Matrix (Fin n) (Fin n) ℝ)) * E).rank = n := by
          rw [rank_padTop_conj, rank_of_isUnit _ (PosDef.one.smul hτ).isUnit, Fintype.card_fin]
        rw [hX0, cpOp_zero_right, Matrix.mul_zero, Matrix.zero_mul, zero_add, trace_zero,
          zero_smul, add_zero, hM, hrank] at hr
        omega
      · exfalso
        have hτ : 0 < (F * Y * Fᵀ).trace := lt_of_le_of_ne hX22.trace_nonneg (Ne.symm h2)
        have hPD : (cpOp A (E * Y * Eᵀ) +
            (F * Y * Fᵀ).trace • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
          PosDef.posSemidef_add (cpOp_posSemidef A hX11) (PosDef.one.smul hτ)
        have hM : Eᵀ * cpOp A (E * Y * Eᵀ) * E + (F * Y * Fᵀ).trace • (Eᵀ * E) +
            (E * Y * Eᵀ).trace • (Fᵀ * F) =
            Eᵀ * (cpOp A (E * Y * Eᵀ) +
              (F * Y * Fᵀ).trace • (1 : Matrix (Fin n) (Fin n) ℝ)) * E +
              (E * Y * Eᵀ).trace • (Fᵀ * F) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        rw [hM, rank_padTop_conj_add_smul _ h1, rank_of_isUnit _ hPD.isUnit,
          Fintype.card_fin] at hr
        omega
  · rintro ⟨X, hX, hr⟩
    have hXtr : X.trace ≠ 0 := by
      intro h0
      have hX1 : X * (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ = 0 :=
        mul_transpose_eq_zero_of_trace_eq_zero hX 1 (by rwa [Matrix.one_mul, transpose_one,
          Matrix.mul_one])
      rw [transpose_one, Matrix.mul_one] at hX1
      rw [hX1, rank_zero] at hr
      omega
    refine ⟨Eᵀ * X * E, ?_, ?_⟩
    · simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
        hX.mul_mul_conjTranspose_same Eᵀ
    · have hEE : E * (Eᵀ * X * E) * Eᵀ = X := by
        simp only [← Matrix.mul_assoc, hEEt, Matrix.one_mul]
        rw [Matrix.mul_assoc X, hEEt, Matrix.mul_one]
      have hFE : F * (Eᵀ * X * E) * Fᵀ = 0 := by
        simp only [← Matrix.mul_assoc, hFEt, Matrix.zero_mul]
      rw [cpOp_barKraus, hEE, hFE, trace_zero, zero_smul, add_zero,
        rank_padTop_conj_add_smul _ hXtr, rank_padTop_conj]
      omega

/-- `barKraus` commutes with coefficientwise ring homomorphisms. -/
private theorem barKraus_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (fun l => (barKraus A k l).map f) = barKraus (fun l => (A l).map f) k := by
  have hE : (padTop R n k).map f = padTop S n k := by
    ext i j
    simp only [padTop, map_apply, of_apply]
    split_ifs <;> simp only [map_one, map_zero]
  have hF : (padBot R n k).map f = padBot S n k := by
    ext i j
    simp only [padBot, map_apply, of_apply]
    split_ifs <;> simp only [map_one, map_zero]
  funext l
  induction l using Fin.addCases with
  | left l => simp only [barKraus, Fin.append_left, Matrix.map_mul, transpose_map, hE]
  | right l =>
    induction l using Fin.addCases with
    | left p =>
      simp only [barKraus, Fin.append_right, Fin.append_left, Matrix.map_mul, transpose_map, hE,
        hF, map_single, map_one]
    | right p =>
      simp only [barKraus, Fin.append_right, Matrix.map_mul, transpose_map, hE, hF, map_single,
        map_one]

/-! ### Exact Algorithm G: soundness -/

section Soundness

variable {m n : ℕ}

private theorem det_sqrt_eq_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (h : M.det = 0) : (CFC.sqrt M).det = 0 := by
  have hnn : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ M := hM.nonneg
  have hsq : CFC.sqrt M * CFC.sqrt M = M := by simpa only [sq] using CFC.sq_sqrt M
  have h2 : (CFC.sqrt M).det * (CFC.sqrt M).det = 0 := by rw [← det_mul, hsq, h]
  exact mul_self_eq_zero.mp h2

private theorem inv_sqrt_eq_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (h : M.det = 0) : (CFC.sqrt M)⁻¹ = 0 :=
  nonsing_inv_apply_not_isUnit _ (by rw [det_sqrt_eq_zero hM h]; exact not_isUnit_zero)

private theorem isUnit_det_inv_sqrt {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (h : M.det ≠ 0) : IsUnit ((CFC.sqrt M)⁻¹).det := by
  refine isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr fun h0 => h ?_)
  have hnn : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ M := hM.nonneg
  have hsq : CFC.sqrt M * CFC.sqrt M = M := by simpa only [sq] using CFC.sq_sqrt M
  rw [← hsq, det_mul, h0, zero_mul]

private theorem isRankDecreasing_conj {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {B C : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) (hC : IsUnit C.det) {c : ℕ}
    (h : IsRankDecreasing A c) : IsRankDecreasing (fun i => B * A i * C) c := by
  obtain ⟨X, hX, hr⟩ := h
  have hCi : IsUnit C⁻¹.det := isUnit_nonsing_inv_det _ hC
  refine ⟨C⁻¹ * X * (C⁻¹)ᵀ, ?_, ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using hX.mul_mul_conjTranspose_same C⁻¹
  · have hCX : C * (C⁻¹ * X * (C⁻¹)ᵀ) * Cᵀ = X := by
      calc C * (C⁻¹ * X * (C⁻¹)ᵀ) * Cᵀ = (C * C⁻¹) * X * ((C⁻¹)ᵀ * Cᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = X := by
            rw [mul_nonsing_inv _ hC, ← transpose_mul, mul_nonsing_inv _ hC, transpose_one,
              Matrix.one_mul, Matrix.mul_one]
    rw [cpOp_scale, hCX, rank_mul_eq_left_of_isUnit_det Bᵀ _ (by rw [det_transpose]; exact hB),
      rank_mul_eq_right_of_isUnit_det B _ hB,
      rank_mul_eq_left_of_isUnit_det (C⁻¹)ᵀ _ (by rw [det_transpose]; exact hCi),
      rank_mul_eq_right_of_isUnit_det C⁻¹ _ hCi]
    exact hr

private theorem rightNorm_zero : rightNorm (0 : Fin m → Matrix (Fin n) (Fin n) ℝ) = 0 := by
  funext i
  simp only [rightNorm, Pi.zero_apply, Matrix.zero_mul]

private theorem leftNorm_zero : leftNorm (0 : Fin m → Matrix (Fin n) (Fin n) ℝ) = 0 := by
  funext i
  simp only [leftNorm, Pi.zero_apply, Matrix.mul_zero]

private theorem scaleNorm_step {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {op : (Fin m → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {norm : (Fin m → Matrix (Fin n) (Fin n) ℝ) → (Fin m → Matrix (Fin n) (Fin n) ℝ)}
    (hB : B = 0 ∨ IsRankDecreasing B 1)
    (hzero : norm 0 = 0)
    (hpsd : ∀ C, (op C).PosSemidef)
    (hdet0 : ∀ C, (CFC.sqrt (op C))⁻¹ = 0 → norm C = 0)
    (hnorm1 : ∀ C, (op C).PosDef → op (norm C) = 1)
    (hconj : ∀ C, IsUnit ((CFC.sqrt (op C))⁻¹.det) → IsRankDecreasing C 1 →
      IsRankDecreasing (norm C) 1) :
    norm B = 0 ∨ (IsRankDecreasing (norm B) 1 ∧ op (norm B) = 1) := by
  rcases hB with rfl | hB
  · exact Or.inl hzero
  by_cases hdet : (op B).det = 0
  · exact Or.inl (hdet0 B (inv_sqrt_eq_zero (hpsd B) hdet))
  · have hPD : (op B).PosDef :=
      (hpsd B).posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    exact Or.inr ⟨hconj B (isUnit_det_inv_sqrt (hpsd B) hdet) hB, hnorm1 B hPD⟩

private theorem isRankDecreasing_mul_right {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsUnit C.det) (hA : IsRankDecreasing A 1) :
    IsRankDecreasing (fun i => A i * C) 1 := by
  have h := isRankDecreasing_conj (B := 1) (C := C) (by rw [det_one]; exact isUnit_one) hC hA
  rwa [show (fun i => 1 * A i * C) = fun i => A i * C by funext i; rw [Matrix.one_mul]] at h

private theorem isRankDecreasing_mul_left {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) (hA : IsRankDecreasing A 1) :
    IsRankDecreasing (fun i => B * A i) 1 := by
  have h := isRankDecreasing_conj (B := B) (C := 1) hB (by rw [det_one]; exact isUnit_one) hA
  rwa [show (fun i => B * A i * 1) = fun i => B * A i by funext i; rw [Matrix.mul_one]] at h

private theorem rightNorm_step {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hB : B = 0 ∨ IsRankDecreasing B 1) :
    rightNorm B = 0 ∨ (IsRankDecreasing (rightNorm B) 1 ∧ cpDual (rightNorm B) 1 = 1) :=
  scaleNorm_step (op := fun C => cpDual C 1) (norm := rightNorm) hB rightNorm_zero
    (fun C => cpDual_posSemidef C PosSemidef.one)
    (fun C h0 => funext fun i => by simp only [rightNorm, h0, Matrix.mul_zero, Pi.zero_apply])
    (fun _ => cpDual_rightNorm_one) (fun _ => isRankDecreasing_mul_right)

private theorem leftNorm_step {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hB : B = 0 ∨ IsRankDecreasing B 1) :
    leftNorm B = 0 ∨ (IsRankDecreasing (leftNorm B) 1 ∧ cpOp (leftNorm B) 1 = 1) :=
  scaleNorm_step (op := fun C => cpOp C 1) (norm := leftNorm) hB leftNorm_zero
    (fun C => cpOp_posSemidef C PosSemidef.one)
    (fun C h0 => funext fun i => by simp only [leftNorm, h0, Matrix.zero_mul, Pi.zero_apply])
    (fun _ => cpOp_leftNorm_one) (fun _ => isRankDecreasing_mul_left)

/-- Along a rank-decreasing input, every Algorithm G iterate is either the zero tuple or a
normalized rank-decreasing tuple. -/
private theorem exactIter_zero_or_normalized {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (h : IsRankDecreasing A 1) (j : ℕ) :
    exactIter A j = 0 ∨ (IsRankDecreasing (exactIter A j) 1 ∧
      (cpOp (exactIter A j) 1 = 1 ∨ cpDual (exactIter A j) 1 = 1)) := by
  induction j with
  | zero =>
    rcases rightNorm_step (Or.inr h) with h0 | ⟨hr, hn⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hr, Or.inr hn⟩
  | succ j ih =>
    have hB : exactIter A j = 0 ∨ IsRankDecreasing (exactIter A j) 1 := ih.imp_right And.left
    simp only [exactIter]
    split_ifs
    · rcases leftNorm_step hB with h0 | ⟨hr, hn⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hr, Or.inl hn⟩
    · rcases rightNorm_step hB with h0 | ⟨hr, hn⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hr, Or.inr hn⟩

private theorem dsDist_zero : dsDist (0 : Fin m → Matrix (Fin n) (Fin n) ℝ) = 2 * n := by
  have h0 : cpOp (0 : Fin m → Matrix (Fin n) (Fin n) ℝ) 1 = 0 := by
    simp only [cpOp, Pi.zero_apply, Matrix.zero_mul, Finset.sum_const_zero]
  have h0' : cpDual (0 : Fin m → Matrix (Fin n) (Fin n) ℝ) 1 = 0 := by
    simp only [cpDual, Pi.zero_apply, transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
      Finset.sum_const_zero]
  simp only [dsDist, h0, h0', zero_sub, neg_one_sq, trace_one, Fintype.card_fin]
  ring

/-- **Soundness of Algorithm G** ([Gurvits2004]; [GargGurvitsOliveiraWigderson2020, Sec. 2.2,
Theorem 2.12, pp. 22–23, and Theorem 2.14, p. 24]): if some iterate satisfies `dsDist < 1 / n`,
then the input is rank non-decreasing. No integrality or normalization hypothesis is needed. -/
theorem not_isRankDecreasing_of_exactIter_dsDist_lt (hn : 1 ≤ n)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (j : ℕ)
    (hds : dsDist (exactIter A j) < 1 / (n : ℝ)) : ¬ IsRankDecreasing A 1 := by
  intro h
  rcases exactIter_zero_or_normalized h j with h0 | ⟨hr, hnorm⟩
  · rw [h0, dsDist_zero] at hds
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hle : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hn'
    linarith
  · exact not_isRankDecreasing_of_dsDist_lt hn hnorm hds hr

end Soundness

/-! ### Exact Algorithm G: completeness with the corrected iteration count -/

/-- Iteration count `2 + 216 * n ^ 2 * Nat.clog 2 (M * m * n)` of Algorithm G at threshold
`1 / (12 n)` (leaving room for the rational truncation of Algorithm G'). -/
@[expose] def ggowIterBound (n m M : ℕ) : ℕ := 2 + 216 * n ^ 2 * Nat.clog 2 (M * m * n)

private theorem exp_neg_ggowIterBound_lt {n m M : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hM : 1 ≤ M) :
    Real.exp (-(ggowIterBound n m M : ℝ) * (1 / (12 * (n : ℝ))) / 6) <
      ((M * m * n : ℝ) ^ (3 * n))⁻¹ := by
  set c := Nat.clog 2 (M * m * n) with hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL1 : (1 : ℝ) ≤ (M * m * n : ℝ) := by
    have h1 : 1 ≤ M * m * n := Nat.mul_pos (Nat.mul_pos hM hm) hn
    exact_mod_cast h1
  have hLpos : (0 : ℝ) < (M * m * n : ℝ) := by linarith
  have hLc : (M * m * n : ℝ) ≤ 2 ^ c := by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (M * m * n)
    exact_mod_cast h1
  have hlog : Real.log (M * m * n : ℝ) ≤ c := by
    calc Real.log (M * m * n : ℝ) ≤ Real.log (2 ^ c) := Real.log_le_log hLpos hLc
      _ = c * Real.log 2 := by rw [Real.log_pow]
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left
          ((Real.log_le_iff_le_exp (by norm_num)).mpr
            (by linarith [Real.add_one_le_exp (1 : ℝ)])) (Nat.cast_nonneg c)
      _ = c := mul_one _
  have hrhs : ((M * m * n : ℝ) ^ (3 * n))⁻¹ = Real.exp (-(3 * n * Real.log (M * m * n))) := by
    rw [Real.exp_neg]
    congr 1
    rw [show 3 * (n : ℝ) * Real.log (M * m * n) = ((3 * n : ℕ) : ℝ) * Real.log (M * m * n) by
      push_cast; ring, ← Real.log_pow, Real.exp_log (pow_pos hLpos _)]
  rw [hrhs, Real.exp_lt_exp]
  have ht : (ggowIterBound n m M : ℝ) = 2 + 216 * (n : ℝ) ^ 2 * c := by
    simp only [ggowIterBound, hc]
    push_cast
    ring
  have key : (ggowIterBound n m M : ℝ) * (1 / (12 * (n : ℝ))) / 6 = 1 / (36 * n) + 3 * n * c := by
    rw [ht]
    field_simp
    ring
  have hpos : 0 < 1 / (36 * (n : ℝ)) := by positivity
  have h3 : 3 * (n : ℝ) * Real.log (M * m * n) ≤ 3 * n * c :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hneg : -(ggowIterBound n m M : ℝ) * (1 / (12 * (n : ℝ))) / 6 =
      -((ggowIterBound n m M : ℝ) * (1 / (12 * (n : ℝ))) / 6) := by ring
  rw [hneg, key]
  linarith

/-- Conditional completeness step for exact Algorithm G (not the unconditional
[GargGurvitsOliveiraWigderson2020, Sec. 2.2, Theorem 2.14, p. 24]; after [Gurvits2004] and
[GargGurvitsOliveiraWigderson2020, Sec. 2.2, Theorem 2.14, p. 24; Sec. 2.3, Theorem 2.20, p. 28];
unconditional capacity lower bounds and blow-up witness construction remain open on
[#11594](https://github.com/cslib-community/cslib-frontier/issues/11594)): for an integer rank
non-decreasing Kraus tuple with entries bounded by `M` and an explicit caller-supplied small-norm
blow-up witness `D`, some iterate `j ≤ ggowIterBound n m M` has
`dsDist (exactIter A j) < 1 / (12 n)`. -/
theorem exists_exactIter_dsDist_lt_of_blowup {m n d M : ℕ} (hn : 1 ≤ n)
    (hd : 1 ≤ d) (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i r c, |A i r c| ≤ (M : ℤ)) (D : Fin m → Matrix (Fin d) (Fin d) ℕ)
    (hdet_ne : (∑ i : Fin m, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ A i).det ≠ 0)
    (hnorm : ∑ i : Fin m, ∑ k : Fin d, ∑ l : Fin d, (D i k l) ^ 2 ≤ n ^ 2 * d)
    (hnd : ¬ IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1) :
    ∃ j ≤ ggowIterBound n m M,
      dsDist (exactIter (fun i => (A i).map (Int.cast : ℤ → ℝ)) j) < 1 / (12 * (n : ℝ)) := by
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    refine hnd ⟨1, Matrix.PosSemidef.one, ?_⟩
    have h0 : cpOp (fun i : Fin 0 => (A i).map (Int.cast : ℤ → ℝ)) 1 = 0 := by simp [cpOp]
    rw [h0, Matrix.rank_zero, Matrix.rank_one, Fintype.card_fin]
    omega
  have hM : 1 ≤ M := by
    by_contra hM0
    have hM' : M = 0 := by omega
    subst hM'
    refine hnd ⟨1, Matrix.PosSemidef.one, ?_⟩
    have hA0 : ∀ i, (A i).map (Int.cast : ℤ → ℝ) = 0 := fun i => by
      ext r c
      have hrc : |A i r c| ≤ 0 := by simpa using hA i r c
      simp [abs_nonpos_iff.mp hrc]
    have h0 : cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 = 0 := by simp [cpOp, hA0]
    rw [h0, Matrix.rank_zero, Matrix.rank_one, Fintype.card_fin]
    omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine exists_exactIter_dsDist_lt hn hnd ?_ ?_
  · rw [div_le_one (by positivity)]
    cast_linarith
  · exact (exp_neg_ggowIterBound_lt hn hm hM).trans_le
      (inv_pow_le_capacity_rightNorm_of_blowup hn hd A hA D hdet_ne hnorm)

/-- Conditional decision-equivalence step for exact Algorithm G (not the unconditional
[GargGurvitsOliveiraWigderson2020, Sec. 2.2, Theorem 2.14, p. 24]; unconditional capacity lower
bounds and blow-up witness construction remain open on
[#11594](https://github.com/cslib-community/cslib-frontier/issues/11594)): given a caller-supplied
hypothesis producing a small-norm blow-up witness for rank non-decreasing inputs, an integer Kraus
tuple is rank non-decreasing if and only if one of the first `ggowIterBound n m M + 1` iterates has
`dsDist < 1 / (12 n)`. -/
theorem exists_exactIter_dsDist_lt_iff_of_blowup {m n M : ℕ} (hn : 1 ≤ n)
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hwit : ¬ IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 →
      ∃ d, 1 ≤ d ∧ ∃ D : Fin m → Matrix (Fin d) (Fin d) ℕ,
        (∑ i : Fin m, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ A i).det ≠ 0 ∧
          ∑ i : Fin m, ∑ k : Fin d, ∑ l : Fin d, (D i k l) ^ 2 ≤ n ^ 2 * d) :
    (∃ j ≤ ggowIterBound n m M,
        dsDist (exactIter (fun i => (A i).map (Int.cast : ℤ → ℝ)) j) < 1 / (12 * (n : ℝ))) ↔
      ¬ IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨j, -, hj⟩
    refine not_isRankDecreasing_of_exactIter_dsDist_lt hn _ j (hj.trans_le ?_)
    exact one_div_le_one_div_of_le hn0 (by linarith)
  · intro hnd
    obtain ⟨d, hd, D, hdet, hnorm⟩ := hwit hnd
    exact exists_exactIter_dsDist_lt_of_blowup hn hd A hA D hdet hnorm hnd

/-! ### Maximal rank decrease and the oracle scan -/

/-- `IsRankDecreasing A 0` always holds (take `X = 0`). -/
theorem isRankDecreasing_zero {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    IsRankDecreasing A 0 :=
  ⟨0, PosSemidef.zero, by rw [cpOp_zero_right, rank_zero]⟩

/-- Rank decrease is monotone in the amount `c`. -/
theorem IsRankDecreasing.mono {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {c c' : ℕ}
    (h : IsRankDecreasing A c') (hc : c ≤ c') : IsRankDecreasing A c :=
  let ⟨X, hX, hr⟩ := h
  ⟨X, hX, by omega⟩

open scoped Classical in
/-- The largest `c ≤ n` with `IsRankDecreasing A c`. -/
@[expose] noncomputable def maxRankDecrease {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    ℕ :=
  Nat.findGreatest (IsRankDecreasing A) n

theorem maxRankDecrease_le {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    maxRankDecrease A ≤ n := by
  classical
  exact Nat.findGreatest_le n

/-- For `c ≤ n`, `A` is `c`-rank-decreasing exactly when `c ≤ maxRankDecrease A`. -/
theorem isRankDecreasing_iff_le_maxRankDecrease {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) {c : ℕ} (hc : c ≤ n) :
    IsRankDecreasing A c ↔ c ≤ maxRankDecrease A := by
  classical
  constructor
  · intro h
    exact Nat.le_findGreatest hc h
  · intro hle
    have hspec : IsRankDecreasing A (maxRankDecrease A) :=
      Nat.findGreatest_spec (Nat.zero_le n) (isRankDecreasing_zero A)
    exact hspec.mono hle

/-- Oracle scan: the largest `c ≤ n` such that `c = 0` or the oracle rejects
`barKraus A (c - 1)` (at most `n` oracle calls). -/
@[expose] def maxRankDecreaseVia
    (oracle : (N K : ℕ) → (Fin K → Matrix (Fin N) (Fin N) ℤ) → Bool) {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  Nat.findGreatest (fun c => c = 0 ∨ oracle _ _ (barKraus A (c - 1)) = false) n

private theorem findGreatest_congr' {P Q : ℕ → Prop} {_ : DecidablePred P}
    {_ : DecidablePred Q} {n : ℕ} (h : ∀ c ≤ n, P c ↔ Q c) :
    Nat.findGreatest P n = Nat.findGreatest Q n := by
  induction n with
  | zero => simp only [Nat.findGreatest_zero]
  | succ n ih =>
    rw [Nat.findGreatest_succ, Nat.findGreatest_succ, ih fun c hc => h c (by omega)]
    by_cases hp : P (n + 1)
    · rw [ite_eq_left hp, ite_eq_left ((h _ le_rfl).mp hp)]
    · rw [ite_eq_right hp, ite_eq_right fun hq => hp ((h _ le_rfl).mpr hq)]

/-- **Correctness of the oracle scan**: with any exact Boolean oracle for `1`-rank-decrease, the
scan over `barKraus` instances computes `maxRankDecrease`. -/
theorem maxRankDecreaseVia_eq
    (oracle : (N K : ℕ) → (Fin K → Matrix (Fin N) (Fin N) ℤ) → Bool)
    (hor : ∀ N K (B : Fin K → Matrix (Fin N) (Fin N) ℤ),
      oracle N K B = true ↔ ¬ IsRankDecreasing (fun i => (B i).map (Int.cast : ℤ → ℝ)) 1)
    {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ) :
    maxRankDecreaseVia oracle A = maxRankDecrease (fun i => (A i).map (Int.cast : ℤ → ℝ)) := by
  classical
  have hP : ∀ c ≤ n, (c = 0 ∨ oracle _ _ (barKraus A (c - 1)) = false) ↔
      IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) c := by
    intro c hc
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · simp only [true_or, true_iff]
      exact isRankDecreasing_zero _
    · have hmap : (fun i => (barKraus A (c - 1) i).map (Int.cast : ℤ → ℝ)) =
          barKraus (fun i => (A i).map (Int.cast : ℤ → ℝ)) (c - 1) := by
        simpa only [Int.coe_castRingHom] using barKraus_map (Int.castRingHom ℝ) A (c - 1)
      have hiff := isRankDecreasing_barKraus_one_iff
        (fun i => (A i).map (Int.cast : ℤ → ℝ)) (k := c - 1) (by omega)
      rw [Nat.sub_add_cancel hpos, ← hmap] at hiff
      rw [← hiff]
      constructor
      · rintro (h0 | hf)
        · omega
        · by_contra hne
          have ht := (hor _ _ _).mpr hne
          rw [ht] at hf
          exact Bool.noConfusion hf
      · intro h
        right
        cases hb : oracle _ _ (barKraus A (c - 1))
        · rfl
        · exact absurd h ((hor _ _ _).mp hb)
  unfold maxRankDecreaseVia maxRankDecrease
  exact findGreatest_congr' hP

end Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling
