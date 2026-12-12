/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.Grothendieck
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Communication.Rank
import CslibFrontier.Computability.Communication.DirectProductDiscrepancy
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral, `γ₂`-Rank, and Universal Discrepancy Lower Bounds

This module establishes the real spectral and factorization-norm lower bounds on discrepancy
for low-rank Boolean matrices:

1. **Real singular value decomposition** (`RealSVD`, `realSVD`): extracts positive singular values,
   unit left/right singular vectors, bilinear evaluation, Frobenius identity, and the nuclear-norm
   Cauchy–Schwarz bound from the spectral theorem on `M * Mᵀ`.
2. **Spectral and `γ₂`/margin rank bounds** (`card_mul_card_le_rank_mul_l2_opNorm_sq`,
   `gamma2Norm_le_sqrt_rank`, `marginComplexity_le_sqrt_rank`): proves
   `|X| * |Y| ≤ rank (signMatrix ℝ f) * ‖signMatrix ℝ f‖²` and `γ₂(A) ≤ √(rank A)` for real
   matrices with entries in `[-1, 1]` (after [LinialShraibman2009]).
3. **Universal discrepancy lower bounds and 2-bit weak-advantage protocol**
   (`one_le_four_mul_krivineConstant_mul_sqrt_rank_mul_discrepancy`,
   `one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy`,
   `exists_heavy_biased_rectangle_of_discrepancy`, `exists_heavy_biased_rectangle_of_rank`,
   `PublicCoin.ecomplexityFun_weak_advantage_le_two_of_rank`): combines `mc(f) ≤ √(rank M_±)` with
   Grothendieck's inequality and Yao's minimax principle to extract a `c`-heavy biased rectangle
   and a 2-bit public-coin protocol with advantage `(16 * √(r + 1))⁻¹`.

## Implementation notes

* `RealSVD` packages the positive singular values and singular vectors of a real matrix `M` as a
  named-field structure, constructed once via `realSVD` and shared by `gamma2Norm_le_sqrt_rank`,
  `card_mul_card_le_rank_mul_l2_opNorm_sq`, and the Gaussian rounding submodule.
* `gamma2Norm_le_sqrt_rank` separates the nuclear-norm duality inequality
  (`RealSVD.abs_sum_mul_le_sum_singularValue`), the AM–GM Frobenius bound on diagonal rescalings
  (`sum_sq_diag_rescale_le`), and the PSD block-contraction lemma
  (`abs_sum_mul_le_of_fromBlocks_posSemidef`).

## Main definitions

* `Cslib.Communication.RealSVD`, `Cslib.Communication.realSVD`: real singular value decomposition
  of a finite matrix via `M * Mᵀ`.

## Main results

* `Cslib.Communication.card_mul_card_le_rank_mul_l2_opNorm_sq`
* `Cslib.Communication.gamma2Norm_le_sqrt_rank`
* `Cslib.Communication.marginComplexity_le_sqrt_rank`
* `Cslib.Communication.one_le_four_mul_krivineConstant_mul_sqrt_rank_mul_discrepancy`
* `Cslib.Communication.one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy`
* `Cslib.Communication.exists_heavy_biased_rectangle_of_discrepancy`
* `Cslib.Communication.exists_heavy_biased_rectangle_of_rank`
* `Cslib.Communication.PublicCoin.ecomplexityFun_weak_advantage_le_two_of_rank`

## References

* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
-/

public section

namespace Cslib.Communication

open Finset BitString Probability
open scoped BigOperators Matrix RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Real singular value decomposition -/

section RealSVD

/-- A real singular value decomposition of `M : Matrix X Y ℝ` indexed by the `Finset X` of
strictly positive singular values, together with its Frobenius and Cauchy–Schwarz bounds. -/
structure RealSVD {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) where
  /-- Index set of strictly positive singular values. -/
  indices : Finset X
  /-- Singular values `σ k`. -/
  singularValue : X → ℝ
  /-- Left singular vectors `u k : X → ℝ`. -/
  leftVec : X → X → ℝ
  /-- Right singular vectors `v k : Y → ℝ`. -/
  rightVec : X → Y → ℝ
  /-- Number of positive singular values equals `M.rank`. -/
  card_indices : #indices = M.rank
  /-- Every retained singular value is strictly positive. -/
  singularValue_pos : ∀ k ∈ indices, 0 < singularValue k
  /-- Left singular vectors have unit Euclidean norm. -/
  leftVec_norm_sq : ∀ k ∈ indices, ∑ x, leftVec k x ^ 2 = 1
  /-- Right singular vectors have unit Euclidean norm. -/
  rightVec_norm_sq : ∀ k ∈ indices, ∑ y, rightVec k y ^ 2 = 1
  /-- Entrywise reconstruction `M x y = ∑ k ∈ indices, σ k * u k x * v k y`. -/
  reconstruct : ∀ x y, M x y = ∑ k ∈ indices, singularValue k * leftVec k x * rightVec k y
  /-- Bilinear evaluation `u_kᵀ M v_k = σ_k`. -/
  bilinear_eq : ∀ k ∈ indices, ∑ x, ∑ y, leftVec k x * M x y * rightVec k y = singularValue k
  /-- Frobenius identity `∑ k ∈ indices, σ_k² = ∑_{x, y} M_{x,y}²`. -/
  sum_sq_eq_frob : ∑ k ∈ indices, singularValue k ^ 2 = ∑ x, ∑ y, M x y ^ 2
  /-- Cauchy–Schwarz nuclear-norm bound `(∑ k ∈ indices, σ_k)² ≤ rank M * ‖M‖_F²`. -/
  sq_sum_le_rank_mul_frob :
    (∑ k ∈ indices, singularValue k) ^ 2 ≤ (M.rank : ℝ) * ∑ x, ∑ y, M x y ^ 2

/-- Nuclear-norm duality: if `C` has bilinear form at most `1` on every singular pair of `svd`,
then `|∑_{x, y} M x y * C x y| ≤ ∑ k ∈ svd.indices, svd.singularValue k`. -/
private theorem RealSVD.abs_sum_mul_le_sum_singularValue {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} (svd : RealSVD M) (C : Matrix X Y ℝ)
    (hC : ∀ k ∈ svd.indices, |∑ x : X, ∑ y : Y, svd.leftVec k x * C x y * svd.rightVec k y| ≤ 1) :
    |∑ x : X, ∑ y : Y, M x y * C x y| ≤ ∑ k ∈ svd.indices, svd.singularValue k := by
  have hrew : ∑ x : X, ∑ y : Y, M x y * C x y =
      ∑ k ∈ svd.indices, svd.singularValue k *
        ∑ x : X, ∑ y : Y, svd.leftVec k x * C x y * svd.rightVec k y := by
    calc
      ∑ x : X, ∑ y : Y, M x y * C x y
          = ∑ x : X, ∑ y : Y, ∑ k ∈ svd.indices,
              (svd.singularValue k * svd.leftVec k x * svd.rightVec k y) * C x y := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [svd.reconstruct x y, Finset.sum_mul]
      _ = ∑ x : X, ∑ k ∈ svd.indices, ∑ y : Y,
            svd.singularValue k * (svd.leftVec k x * C x y * svd.rightVec k y) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ k ∈ svd.indices, ∑ x : X, ∑ y : Y,
            svd.singularValue k * (svd.leftVec k x * C x y * svd.rightVec k y) :=
            Finset.sum_comm
      _ = ∑ k ∈ svd.indices, svd.singularValue k *
            ∑ x : X, ∑ y : Y, svd.leftVec k x * C x y * svd.rightVec k y := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Finset.mul_sum]
  rw [hrew]
  calc
    |∑ k ∈ svd.indices, svd.singularValue k *
          ∑ x : X, ∑ y : Y, svd.leftVec k x * C x y * svd.rightVec k y|
        ≤ ∑ k ∈ svd.indices, |svd.singularValue k *
            ∑ x : X, ∑ y : Y, svd.leftVec k x * C x y * svd.rightVec k y| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ svd.indices, svd.singularValue k := Finset.sum_le_sum fun k hk => by
          have hpos := svd.singularValue_pos k hk
          rw [abs_mul, abs_of_pos hpos]
          exact (mul_le_mul_of_nonneg_left (hC k hk) hpos.le).trans_eq (mul_one _)

/-- Existence of a real SVD via the spectral theorem on `M * Mᵀ`. -/
private theorem nonempty_realSVD {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) : Nonempty (RealSVD M) := by
  classical
  have hG_psd : (M * Mᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose M
  let hG := hG_psd.isHermitian
  let ev := hG.eigenvalues
  have hev_nonneg : ∀ k, 0 ≤ ev k := hG_psd.eigenvalues_nonneg
  let P : Finset X := Finset.univ.filter fun k => 0 < ev k
  let u : X → X → ℝ := fun k x => (hG.eigenvectorBasis k : EuclideanSpace ℝ X) x
  let σ : X → ℝ := fun k => √(ev k)
  let v : X → Y → ℝ := fun k => (σ k)⁻¹ • (Mᵀ *ᵥ u k)
  -- Phase 1: Orthonormality of `u k` and eigenvalue norms `‖Mᵀ u k‖² = ev k`.
  have hu_norm : ∀ k, ∑ x, u k x ^ 2 = 1 := fun k => by
    have h1 := hG.eigenvectorBasis.orthonormal.1 k
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq] at h1
    simpa [u, Real.norm_eq_abs, sq_abs] using h1
  have hMTu_sq : ∀ k, ∑ y, (Mᵀ *ᵥ u k) y ^ 2 = ev k := fun k => by
    have hsq : ∑ y, (Mᵀ *ᵥ u k) y ^ 2 = (Mᵀ *ᵥ u k) ⬝ᵥ (Mᵀ *ᵥ u k) := by
      simp [dotProduct, sq]
    have heig : (M * Mᵀ) *ᵥ u k = ev k • u k := by
      simpa [u, ev] using hG.mulVec_eigenvectorBasis k
    have hdot : u k ⬝ᵥ u k = 1 := by
      simpa [dotProduct, sq] using hu_norm k
    calc
      ∑ y, (Mᵀ *ᵥ u k) y ^ 2 = (Mᵀ *ᵥ u k) ⬝ᵥ (Mᵀ *ᵥ u k) := hsq
      _ = ((M * Mᵀ) *ᵥ u k) ⬝ᵥ u k := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = (ev k • u k) ⬝ᵥ u k := by rw [heig]
      _ = ev k := by rw [smul_dotProduct, smul_eq_mul, hdot, mul_one]
  have hv_norm : ∀ k ∈ P, ∑ y, v k y ^ 2 = 1 := fun k hk => by
    have hpos : 0 < ev k := (Finset.mem_filter.mp hk).2
    have hsum : ∑ y, v k y ^ 2 = (σ k ^ 2)⁻¹ * ∑ y, (Mᵀ *ᵥ u k) y ^ 2 := by
      simp only [v, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, ← Finset.mul_sum]
    rw [hsum, hMTu_sq k, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hMTu_zero : ∀ k ∉ P, ∀ y, (Mᵀ *ᵥ u k) y = 0 := fun k hk y => by
    have h0 : ev k = 0 := by
      have hle : ev k ≤ 0 := by simpa [P] using hk
      linarith [hev_nonneg k]
    have hsq0 : (Mᵀ *ᵥ u k) y ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp ((hMTu_sq k).trans h0) y
        (Finset.mem_univ y)
    exact sq_eq_zero_iff.mp hsq0
  -- Phase 2: Reconstruction, bilinear evaluation, rank cardinality, and Frobenius trace.
  have hbilin : ∀ k ∈ P, ∑ x, ∑ y, u k x * M x y * v k y = σ k := fun k hk => by
    have hpos : 0 < ev k := (Finset.mem_filter.mp hk).2
    have hσpos : 0 < σ k := Real.sqrt_pos.mpr hpos
    calc
      ∑ x, ∑ y, u k x * M x y * v k y
          = ∑ y, ∑ x, u k x * M x y * v k y := Finset.sum_comm
      _ = ∑ y, (Mᵀ *ᵥ u k) y * ((σ k)⁻¹ * (Mᵀ *ᵥ u k) y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, v, Pi.smul_apply,
              smul_eq_mul]
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => by ring
      _ = (σ k)⁻¹ * ∑ y, (Mᵀ *ᵥ u k) y ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
      _ = (σ k)⁻¹ * (σ k) ^ 2 := by rw [hMTu_sq k, Real.sq_sqrt hpos.le]
      _ = σ k := by field_simp [hσpos.ne']
  have hrecon : ∀ x y, M x y = ∑ k ∈ P, σ k * u k x * v k y := fun x y => by
    let cy : EuclideanSpace ℝ X := WithLp.toLp 2 (M.col y)
    have hexp := congrArg (fun w : EuclideanSpace ℝ X => w x)
      (hG.eigenvectorBasis.sum_repr' cy).symm
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hexp
    have hinner : ∀ k, ⟪hG.eigenvectorBasis k, cy⟫ = (Mᵀ *ᵥ u k) y := fun k => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, cy, Matrix.col_apply, Matrix.mulVec,
        Matrix.transpose_apply, u]
    have hMxy : M x y = ∑ k, (Mᵀ *ᵥ u k) y * u k x := by simpa [cy, hinner, u] using hexp
    rw [hMxy, ← Finset.sum_subset (Finset.subset_univ P)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hσne : σ k ≠ 0 := (Real.sqrt_pos.mpr (Finset.mem_filter.mp hk).2).ne'
      simp only [v, Pi.smul_apply, smul_eq_mul]
      field_simp
    · intro k _ hk
      simp [hMTu_zero k hk y]
  have hP_card : #P = M.rank := by
    have hP_eq : P = Finset.univ.filter fun k => ev k ≠ 0 := by
      ext k
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (hev_nonneg k) h.symm⟩
    rw [hP_eq, ← Fintype.card_subtype, ← hG.rank_eq_card_non_zero_eigs]
    have htr : M * Mᵀ = (Mᵀ)ᵀ * Mᵀ := by simp
    rw [htr, Matrix.rank_transpose_mul_self, Matrix.rank_transpose]
  have htrace : ∑ k ∈ P, σ k ^ 2 = ∑ x, ∑ y, M x y ^ 2 := by
    have hsumP : ∑ k ∈ P, σ k ^ 2 = ∑ k, ev k := by
      rw [← Finset.sum_subset (Finset.subset_univ P)]
      · exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hev_nonneg k)
      · intro k _ hk
        have hle : ev k ≤ 0 := by simpa [P] using hk
        linarith [hev_nonneg k]
    have htr : (M * Mᵀ).trace = ∑ k, ev k := by simpa [ev] using hG.trace_eq_sum_eigenvalues
    rw [hsumP, ← htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hcs : (∑ k ∈ P, σ k) ^ 2 ≤ (M.rank : ℝ) * ∑ x, ∑ y, M x y ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := P) (f := σ)
    rwa [hP_card, htrace] at h
  exact ⟨⟨P, σ, u, v, hP_card, fun k hk => Real.sqrt_pos.mpr (Finset.mem_filter.mp hk).2,
    fun k _ => hu_norm k, hv_norm, hrecon, hbilin, htrace, hcs⟩⟩

/-- Canonical real singular value decomposition of a finite matrix `M : Matrix X Y ℝ`. -/
noncomputable def realSVD {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) : RealSVD M :=
  Classical.choice (nonempty_realSVD M)

end RealSVD

/-! ### Spectral, `γ₂`-rank, and universal discrepancy lower bounds -/

section SpectralDiscrepancy

variable {X Y : Type*}

/-- **Spectral lower bound on the sign matrix**: the Frobenius energy `|X| * |Y|` of a `±1`
sign matrix is at most its rank times the square of its Euclidean operator norm. -/
theorem card_mul_card_le_rank_mul_l2_opNorm_sq
    [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y → Bool) :
    ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤
      ((signMatrix ℝ f).rank : ℝ) * ‖signMatrix ℝ f‖ ^ 2 := by
  let svd := realSVD (signMatrix ℝ f)
  have hσ_le : ∀ k ∈ svd.indices, svd.singularValue k ≤ ‖signMatrix ℝ f‖ := by
    intro k hk
    have h1 := Matrix.abs_sum_mul_le_l2_opNorm (signMatrix ℝ f) (svd.leftVec k) (svd.rightVec k)
    rw [svd.bilinear_eq k hk, abs_of_pos (svd.singularValue_pos k hk),
      svd.leftVec_norm_sq k hk, svd.rightVec_norm_sq k hk,
      Real.sqrt_one, mul_one, mul_one] at h1
    exact h1
  have hcard : ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) =
      ∑ x : X, ∑ y : Y, (signMatrix ℝ f x y) ^ 2 := by
    have hsq : ∀ x y, (signMatrix ℝ f x y) ^ 2 = 1 := fun x y => by
      simp only [signMatrix_apply]
      cases f x y <;> norm_num
    simp only [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_mul]
  calc
    ((Fintype.card X * Fintype.card Y : ℕ) : ℝ)
        = ∑ k ∈ svd.indices, svd.singularValue k ^ 2 := hcard.trans svd.sum_sq_eq_frob.symm
    _ ≤ ∑ _k ∈ svd.indices, ‖signMatrix ℝ f‖ ^ 2 :=
        Finset.sum_le_sum fun k hk =>
          pow_le_pow_left₀ (svd.singularValue_pos k hk).le (hσ_le k hk) 2
    _ = ((signMatrix ℝ f).rank : ℝ) * ‖signMatrix ℝ f‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, svd.card_indices]

/-- Evaluating a positive diagonal quadratic form on a scaled vector cancels the diagonal weight. -/
private theorem sum_diag_inv_sqrt_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (w : ι → ℝ) (c : ℝ) :
    ∑ i : ι, (c * (√(d i))⁻¹ * w i) *
        ∑ j : ι, Matrix.diagonal d i j * (c * (√(d j))⁻¹ * w j) =
      c ^ 2 * ∑ i : ι, w i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : ∑ j : ι, Matrix.diagonal d i j * (c * (√(d j))⁻¹ * w j) =
      d i * (c * (√(d i))⁻¹ * w i) := by
    simp [Matrix.diagonal_apply]
  rw [hinner]
  calc
    (c * (√(d i))⁻¹ * w i) * (d i * (c * (√(d i))⁻¹ * w i))
        = ((√(d i))⁻¹ ^ 2 * d i) * (c ^ 2 * w i ^ 2) := by ring
    _ = c ^ 2 * w i ^ 2 := by
        rw [inv_pow, Real.sq_sqrt (hd i).le, inv_mul_cancel₀ (hd i).ne', one_mul]

/-- A symmetric block PSD matrix `fromBlocks (diagonal p') (-W) (-Wᵀ) (diagonal q')` with strictly
positive diagonals `p', q'` induces a bilinear contraction `C x y = (√p'_x)⁻¹ W_{xy} (√q'_y)⁻¹`. -/
private theorem abs_sum_mul_le_of_fromBlocks_posSemidef
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {W : Matrix X Y ℝ} {p' : X → ℝ} {q' : Y → ℝ}
    (hp' : ∀ x, 0 < p' x) (hq' : ∀ y, 0 < q' y)
    (hpsd : (Matrix.fromBlocks (Matrix.diagonal p') (-W) (-Wᵀ) (Matrix.diagonal q')).PosSemidef)
    (u : X → ℝ) (v : Y → ℝ) :
    |∑ x : X, ∑ y : Y, u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y| ≤
      (∑ x : X, u x ^ 2 + ∑ y : Y, v y ^ 2) / 2 := by
  have heval : ∀ s : ℝ,
      0 ≤ ∑ x : X, u x ^ 2 + s ^ 2 * ∑ y : Y, v y ^ 2 -
        2 * s * ∑ x : X, ∑ y : Y, u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y := by
    intro s
    let z : X ⊕ Y → ℝ :=
      Sum.elim (fun x => 1 * (√(p' x))⁻¹ * u x) (fun y => s * (√(q' y))⁻¹ * v y)
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 z
    have hquad : star z ⬝ᵥ
        (Matrix.fromBlocks (Matrix.diagonal p') (-W) (-Wᵀ) (Matrix.diagonal q') *ᵥ z) =
        ∑ x : X, u x ^ 2 + s ^ 2 * ∑ y : Y, v y ^ 2 -
          2 * s * ∑ x : X, ∑ y : Y, u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, z,
        Sum.elim_inl, Sum.elim_inr]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      simp only [Matrix.neg_apply, Matrix.transpose_apply, mul_add, Finset.sum_add_distrib]
      have hdiagX := sum_diag_inv_sqrt_sq hp' u 1
      have hdiagY := sum_diag_inv_sqrt_sq hq' v s
      have hcross1 : ∑ x : X, (1 * (√(p' x))⁻¹ * u x) *
          ∑ y : Y, (-W x y) * (s * (√(q' y))⁻¹ * v y) =
          -(s * ∑ x : X, ∑ y : Y, u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      have hcross2 : ∑ y : Y, (s * (√(q' y))⁻¹ * v y) *
          ∑ x : X, (-W x y) * (1 * (√(p' x))⁻¹ * u x) =
          -(s * ∑ x : X, ∑ y : Y, u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y) := by
        calc
          ∑ y : Y, (s * (√(q' y))⁻¹ * v y) * ∑ x : X, (-W x y) * (1 * (√(p' x))⁻¹ * u x)
              = ∑ y : Y, ∑ x : X,
                  -(s * (u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y)) := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun x _ => by ring
          _ = ∑ x : X, ∑ y : Y,
                -(s * (u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y)) := Finset.sum_comm
          _ = -(s * ∑ x : X, ∑ y : Y, u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y) := by
                simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hdiagX, hdiagY, hcross1, hcross2]
      ring
    linarith [hq, hquad]
  have h1 := heval 1
  have h2 := heval (-1)
  rw [abs_le]
  constructor <;> linarith

/-- AM–GM Frobenius bound on diagonal rescaling of a matrix with entries in `[-1, 1]`. -/
private theorem sum_sq_diag_rescale_le [Fintype X] [Fintype Y]
    {A : Matrix X Y ℝ} (hA : ∀ x y, |A x y| ≤ 1)
    {p' : X → ℝ} {q' : Y → ℝ} (hp' : ∀ x, 0 < p' x) (hq' : ∀ y, 0 < q' y)
    {M : ℝ} (hsum : (∑ x : X, p' x) + (∑ y : Y, q' y) ≤ 2 * M) :
    ∑ x : X, ∑ y : Y, (√(p' x) * A x y * √(q' y)) ^ 2 ≤ M ^ 2 := by
  have h1 : ∑ x : X, ∑ y : Y, (√(p' x) * A x y * √(q' y)) ^ 2 ≤
      (∑ x : X, p' x) * (∑ y : Y, q' y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have hA2 : A x y ^ 2 ≤ 1 := by
      have h := (sq_le_sq₀ (abs_nonneg (A x y)) zero_le_one).mpr (hA x y)
      simpa only [sq_abs, one_pow] using h
    have hsq : (√(p' x) * A x y * √(q' y)) ^ 2 = p' x * q' y * A x y ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (hp' x).le, Real.sq_sqrt (hq' y).le]
      ring
    rw [hsq]
    exact (mul_le_mul_of_nonneg_left hA2 (mul_pos (hp' x) (hq' y)).le).trans_eq (mul_one _)
  have hamgm : (∑ x : X, p' x) * (∑ y : Y, q' y) ≤
      ((∑ x : X, p' x + ∑ y : Y, q' y) / 2) ^ 2 := by
    nlinarith [sq_nonneg (∑ x : X, p' x - ∑ y : Y, q' y)]
  have hnn : 0 ≤ (∑ x : X, p' x + ∑ y : Y, q' y) / 2 := by
    have hp'nn : 0 ≤ ∑ x : X, p' x := Finset.sum_nonneg fun x _ => (hp' x).le
    have hq'nn : 0 ≤ ∑ y : Y, q' y := Finset.sum_nonneg fun y _ => (hq' y).le
    linarith
  exact h1.trans (hamgm.trans (pow_le_pow_left₀ hnn (by linarith) 2))

/-- **Rank upper bound on the factorization norm `γ₂`** (after [LinialShraibman2009]): every
finite real matrix `A` with entries in `[-1, 1]` satisfies `γ₂(A) ≤ √(rank A)`. -/
theorem gamma2Norm_le_sqrt_rank [Finite X] [Finite Y]
    (A : Matrix X Y ℝ) (hA : ∀ x y, |A x y| ≤ 1) :
    gamma2Norm A ≤ √(A.rank : ℝ) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  set r := A.rank
  by_cases hr0 : r = 0
  · have hA0 : A = 0 := Matrix.rank_eq_zero_iff.mp hr0
    rw [hA0, gamma2Norm_zero]
    exact Real.sqrt_nonneg _
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
  have hsqrt_pos : 0 < √(r : ℝ) := Real.sqrt_pos.mpr hr_pos
  by_contra hlt
  push Not at hlt
  -- Phase 1: Extract a dual witness `W` with `γ₂*(W) ≤ 1` and `|⟨A, W⟩| > t > √r`,
  -- and an SDP PSD certificate `(p, q)` with strictly positive perturbation `(p', q')`.
  set t : ℝ := (√(r : ℝ) + gamma2Norm A) / 2 with ht
  have ht_gt : √(r : ℝ) < t := by linarith
  have ht_lt : t < gamma2Norm A := by linarith
  obtain ⟨W, hW_le, hW_sum⟩ := exists_gamma2Dual_le_one_lt_abs_sum A ht_lt
  set s : ℝ := (1 + t / √(r : ℝ)) / 2 with hs
  have hs_gt1 : 1 < s := by
    have hdiv : 1 < t / √(r : ℝ) := (one_lt_div hsqrt_pos).mpr ht_gt
    linarith
  have hs_mul : s * √(r : ℝ) < t := by
    have hmul : (t / √(r : ℝ)) * √(r : ℝ) = t := div_mul_cancel₀ t hsqrt_pos.ne'
    nlinarith
  obtain ⟨p, q, hp0, hq0, hpq_sum, hG_psd⟩ :=
    exists_posSemidef_of_gamma2Dual_le W (hW_le.trans hs_gt1.le)
  set N : ℕ := Fintype.card X + Fintype.card Y + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set ε : ℝ := (t - s * √(r : ℝ)) / ((N : ℝ) * √(r : ℝ))
  have hε_pos : 0 < ε := div_pos (by linarith) (mul_pos hN_pos hsqrt_pos)
  let p' : X → ℝ := fun x => p x + ε
  let q' : Y → ℝ := fun y => q y + ε
  have hp'_pos : ∀ x, 0 < p' x := fun x => by linarith [hp0 x]
  have hq'_pos : ∀ y, 0 < q' y := fun y => by linarith [hq0 y]
  have hG'_psd :
      (Matrix.fromBlocks (Matrix.diagonal p') (-W) (-Wᵀ) (Matrix.diagonal q')).PosSemidef := by
    have heq : Matrix.fromBlocks (Matrix.diagonal p') (-W) (-Wᵀ) (Matrix.diagonal q') =
        Matrix.fromBlocks (Matrix.diagonal p) (-W) (-Wᵀ) (Matrix.diagonal q) +
        Matrix.diagonal (fun _ : X ⊕ Y => ε) := by
      ext i j
      cases i <;> cases j <;> simp [Matrix.diagonal_apply, p', q'] <;> split_ifs <;> ring
    rw [heq]
    exact hG_psd.add (Matrix.PosSemidef.diagonal fun _ => hε_pos.le)
  -- Phase 2: Rescale `(A, W)` into `(B, C)` so `⟨A, W⟩ = ⟨B, C⟩`, then apply SVD duality.
  let B : Matrix X Y ℝ := Matrix.of fun x y => √(p' x) * A x y * √(q' y)
  let C : Matrix X Y ℝ := Matrix.of fun x y => (√(p' x))⁻¹ * W x y * (√(q' y))⁻¹
  have hB_rank : B.rank ≤ r := by
    have hB_mul :
        B = Matrix.diagonal (fun x => √(p' x)) * A * Matrix.diagonal (fun y => √(q' y)) := by
      ext x y
      simp only [B, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hB_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hsum_eq : ∑ x : X, ∑ y : Y, A x y * W x y = ∑ x : X, ∑ y : Y, B x y * C x y := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hx : √(p' x) ≠ 0 := (Real.sqrt_pos.mpr (hp'_pos x)).ne'
    have hy : √(q' y) ≠ 0 := (Real.sqrt_pos.mpr (hq'_pos y)).ne'
    simp only [B, C, Matrix.of_apply]
    field_simp
  let svd := realSVD B
  have hC_unit : ∀ k ∈ svd.indices,
      |∑ x : X, ∑ y : Y, svd.leftVec k x * C x y * svd.rightVec k y| ≤ 1 := by
    intro k hk
    have hb := abs_sum_mul_le_of_fromBlocks_posSemidef hp'_pos hq'_pos hG'_psd
      (svd.leftVec k) (svd.rightVec k)
    rw [svd.leftVec_norm_sq k hk, svd.rightVec_norm_sq k hk] at hb
    have hone : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
    simpa only [C, Matrix.of_apply, hone] using hb
  -- Phase 3: Bound `‖B‖_F` by AM–GM on `∑ p' + ∑ q'` and contradict `t < |⟨A, W⟩|`.
  set M : ℝ := s + ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) * ε / 2
  have hM_nonneg : 0 ≤ M := by
    have hs_nn : 0 ≤ s := by linarith
    positivity
  have hsum' : (∑ x : X, p' x) + (∑ y : Y, q' y) ≤ 2 * M := by
    have hp's : ∑ x : X, p' x = (∑ x : X, p x) + (Fintype.card X : ℝ) * ε := by
      simp [p', Finset.sum_add_distrib]
    have hq's : ∑ y : Y, q' y = (∑ y : Y, q y) + (Fintype.card Y : ℝ) * ε := by
      simp [q', Finset.sum_add_distrib]
    dsimp only [M]
    cast_linarith
  have hB_frob : ∑ x : X, ∑ y : Y, B x y ^ 2 ≤ M ^ 2 :=
    sum_sq_diag_rescale_le hA hp'_pos hq'_pos hsum'
  have hbound : |∑ x : X, ∑ y : Y, A x y * W x y| ≤ √(r : ℝ) * M := by
    rw [hsum_eq]
    calc
      |∑ x : X, ∑ y : Y, B x y * C x y|
          ≤ ∑ k ∈ svd.indices, svd.singularValue k := svd.abs_sum_mul_le_sum_singularValue C hC_unit
      _ ≤ √((B.rank : ℝ) * ∑ x, ∑ y, B x y ^ 2) :=
          Real.le_sqrt_of_sq_le svd.sq_sum_le_rank_mul_frob
      _ ≤ √((r : ℝ) * M ^ 2) := by
          refine Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hB_rank) hB_frob
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hr_pos.le)
      _ = √(r : ℝ) * M := by rw [Real.sqrt_mul hr_pos.le, Real.sqrt_sq hM_nonneg]
  have hlt_t : √(r : ℝ) * M < t := by
    have hcard_lt : ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) / 2 < (N : ℝ) := by
      have hN : ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) + 1 = (N : ℝ) := by simp [N]
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X + Fintype.card Y)]
    have hmul_lt : √(r : ℝ) * (((Fintype.card X + Fintype.card Y : ℕ) : ℝ) * ε / 2) <
        √(r : ℝ) * ((N : ℝ) * ε) := by
      have h1 : ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) * ε / 2 < (N : ℝ) * ε := by
        calc
          ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) * ε / 2
              = (((Fintype.card X + Fintype.card Y : ℕ) : ℝ) / 2) * ε := by ring
          _ < (N : ℝ) * ε := mul_lt_mul_of_pos_right hcard_lt hε_pos
      exact mul_lt_mul_of_pos_left h1 hsqrt_pos
    have hNε : √(r : ℝ) * ((N : ℝ) * ε) = t - s * √(r : ℝ) := by
      simp only [ε]
      field_simp [hN_pos.ne', hsqrt_pos.ne']
    dsimp only [M]
    linarith
  linarith

/-- **Rank upper bound on margin complexity**: every finite Boolean function `f` satisfies
`mc(f) ≤ √(rank (signMatrix ℝ f))`. -/
theorem marginComplexity_le_sqrt_rank [Finite X] [Finite Y] (f : X → Y → Bool) :
    marginComplexity f ≤ √((signMatrix ℝ f).rank : ℝ) :=
  marginComplexity_le_gamma2Norm_signMatrix.trans
    (gamma2Norm_le_sqrt_rank (signMatrix ℝ f) fun x y => by
      simp only [signMatrix_apply]
      cases f x y <;> norm_num)

/-- Elementary numeric bound: Krivine's constant satisfies `Matrix.krivineConstant < 2`. -/
private theorem krivineConstant_lt_two : Matrix.krivineConstant < 2 := by
  rw [Matrix.krivineConstant_eq]
  have hsqrt2 : (1.4 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h1s : (2.4 : ℝ) < 1 + √2 := by linarith
  have hexp4 : Real.exp 4 < (1 + √2) ^ 5 := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have hpow1 : Real.exp 1 ^ 4 < (2.72 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have hpow2 : (2.4 : ℝ) ^ 5 < (1 + √2) ^ 5 :=
      pow_lt_pow_left₀ h1s (by norm_num) (by norm_num)
    have hnum : (2.72 : ℝ) ^ 4 < (2.4 : ℝ) ^ 5 := by norm_num
    linarith
  have hlog_gt : (4 / 5 : ℝ) < Real.log (1 + √2) := by
    have h1 : (4 : ℝ) < 5 * Real.log (1 + √2) := by
      have hlog := Real.log_lt_log (Real.exp_pos 4) hexp4
      rw [Real.log_exp, Real.log_pow] at hlog
      simpa using hlog
    linarith
  have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- **Universal discrepancy lower bound for low-rank Boolean matrices**: for every finite Boolean
function `f` and every probability distribution `ν` on `X × Y`,
`1 ≤ 4 * K_Kriv * √(rank (signMatrix ℝ f)) * disc_ν(f)`. -/
theorem one_le_four_mul_krivineConstant_mul_sqrt_rank_mul_discrepancy
    [Finite X] [Finite Y] (f : X → Y → Bool) (ν : PMF (X × Y)) :
    1 ≤ 4 * Matrix.krivineConstant * √((signMatrix ℝ f).rank : ℝ) * discrepancy ν f := by
  have h := one_le_four_mul_krivineConstant_mul_marginComplexity_mul_discrepancy ν f
  have hmc := marginComplexity_le_sqrt_rank f
  have hK : 0 ≤ 4 * Matrix.krivineConstant := by linarith [Matrix.krivineConstant_pos]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmc hK) discrepancy_nonneg)

/-- **Explicit rational-constant universal discrepancy lower bound**: for every finite Boolean
function `f` and every distribution `ν` on `X × Y`,
`1 ≤ 8 * √(rank (communicationMatrix ℝ f) + 1) * disc_ν(f)`. -/
theorem one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy
    [Finite X] [Finite Y] (f : X → Y → Bool) (ν : PMF (X × Y)) :
    1 ≤ 8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ) * discrepancy ν f := by
  have h := one_le_four_mul_krivineConstant_mul_sqrt_rank_mul_discrepancy f ν
  have hK : 4 * Matrix.krivineConstant ≤ 8 := by linarith [krivineConstant_lt_two]
  have hr : ((signMatrix ℝ f).rank : ℝ) ≤ (((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ) := by
    exact_mod_cast rank_signMatrix_le (R := ℝ) f
  have hstep : 4 * Matrix.krivineConstant * √((signMatrix ℝ f).rank : ℝ) ≤
      8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ) :=
    mul_le_mul hK (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _) (by norm_num)
  exact h.trans (mul_le_mul_of_nonneg_right hstep discrepancy_nonneg)

/-- Choosing the majority sign bit `decide (x < 0)` turns `x` into `|x|`. -/
private theorem signVal_decide_lt_zero_mul (x : ℝ) :
    signVal (decide (x < 0)) * x = |x| := by
  by_cases h : x < 0
  · simp [h, signVal, abs_of_neg h]
  · simp [h, signVal, abs_of_nonneg (not_lt.mp h)]

/-- **`c`-heavy biased rectangle from uniform discrepancy**: if the uniform discrepancy of `f`
is at least `c`, there is a rectangle `A × B` and color `b` with area at least `c * |X| * |Y|`
and signed `b`-advantage at least `c * |X| * |Y|`. -/
theorem exists_heavy_biased_rectangle_of_discrepancy
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) {c : ℝ}
    (hdisc : c ≤ discrepancy (PMF.uniformOfFintype (X × Y)) f) :
    ∃ (A : Finset X) (B : Finset Y) (b : Bool),
      c * ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤ ((#A * #B : ℕ) : ℝ) ∧
      c * ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 = b) : ℕ) : ℝ) -
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 ≠ b) : ℕ) : ℝ) := by
  obtain ⟨A, B, hAB⟩ := exists_abs_sum_eq_discrepancy (PMF.uniformOfFintype (X × Y)) f
  let N : ℝ := ((Fintype.card X * Fintype.card Y : ℕ) : ℝ)
  have hNpos : 0 < N := by
    dsimp only [N]
    exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hmass : ∀ x y, ((PMF.uniformOfFintype (X × Y)) (x, y)).toReal = N⁻¹ := fun x y => by
    simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, N]
  have hS_eq : |∑ x ∈ A, ∑ y ∈ B, signVal (f x y)| =
      discrepancy (PMF.uniformOfFintype (X × Y)) f * N := by
    rw [← hAB]
    simp only [hmass, ← Finset.mul_sum, abs_mul, abs_inv, abs_of_pos hNpos]
    field_simp
  set Ssum : ℝ := ∑ x ∈ A, ∑ y ∈ B, signVal (f x y)
  have hS_ge : c * N ≤ |Ssum| := by
    rw [hS_eq]
    exact mul_le_mul_of_nonneg_right hdisc hNpos.le
  have harea : |Ssum| ≤ ((#A * #B : ℕ) : ℝ) := by
    calc
      |Ssum| ≤ ∑ x ∈ A, |∑ y ∈ B, signVal (f x y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ A, ∑ y ∈ B, |signVal (f x y)| :=
          Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ = ((#A * #B : ℕ) : ℝ) := by
          simp only [abs_signVal, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_mul]
  let b : Bool := decide (Ssum < 0)
  have hdiff : ((#((A ×ˢ B).filter fun q => f q.1 q.2 = b) : ℕ) : ℝ) -
      ((#((A ×ˢ B).filter fun q => f q.1 q.2 ≠ b) : ℕ) : ℝ) = |Ssum| := by
    have hprod : Ssum = ∑ q ∈ A ×ˢ B, signVal (f q.1 q.2) :=
      (Finset.sum_product A B (fun q : X × Y => signVal (f q.1 q.2))).symm
    have hsplit : ∑ q ∈ A ×ˢ B, signVal b * signVal (f q.1 q.2) =
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 = b) : ℕ) : ℝ) -
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 ≠ b) : ℕ) : ℝ) := by
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      cases f q.1 q.2 <;> cases b <;> norm_num [signVal]
    rw [← hsplit, ← Finset.mul_sum, ← hprod]
    exact signVal_decide_lt_zero_mul Ssum
  refine ⟨A, B, b, hS_ge.trans harea, ?_⟩
  rw [hdiff]
  exact hS_ge

/-- **Unconditional `c`-heavy biased rectangle from real rank**: every finite nonempty Boolean
matrix of real rank `r` contains a rectangle `A × B` and color `b` of area and signed advantage
at least `|X| * |Y| / (8 * √(r + 1))`. -/
theorem exists_heavy_biased_rectangle_of_rank
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (f : X → Y → Bool) :
    ∃ (A : Finset X) (B : Finset Y) (b : Bool),
      (8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹ *
          ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤ ((#A * #B : ℕ) : ℝ) ∧
      (8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹ *
          ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 = b) : ℕ) : ℝ) -
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 ≠ b) : ℕ) : ℝ) := by
  have hden : 0 < 8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ) := by positivity
  have hdisc : (8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹ ≤
      discrepancy (PMF.uniformOfFintype (X × Y)) f :=
    (inv_le_iff_one_le_mul₀' hden).mpr
      (one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy f (PMF.uniformOfFintype (X × Y)))
  exact exists_heavy_biased_rectangle_of_discrepancy f hdisc

/-- **2-bit weak-advantage public-coin protocol from real rank**: combining the universal
discrepancy lower bound with Yao's minimax principle yields a 2-bit public-coin protocol computing
any finite Boolean function `f` with error at most `1 / 2 - (16 * √(rank M_f + 1))⁻¹`. -/
theorem PublicCoin.ecomplexityFun_weak_advantage_le_two_of_rank
    [Finite X] [Finite Y] (f : X → Y → Bool) :
    PublicCoin.ecomplexityFun
      (1 / 2 - (16 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹) f ≤ 2 := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  refine PublicCoin.ecomplexity_le_of_forall_distributionalComplexity_le fun ν _ => ?_
  -- Build a 2-bit deterministic protocol predicting the majority color inside and outside a
  -- discrepancy-attaining rectangle `A × B`.
  obtain ⟨A, B, hAB⟩ := exists_abs_sum_eq_discrepancy ν f
  set S_in : ℝ := ∑ x ∈ A, ∑ y ∈ B, (ν (x, y)).toReal * signVal (f x y)
  set S_out : ℝ := ∑ x : X, ∑ y : Y,
    if x ∈ A ∧ y ∈ B then 0 else (ν (x, y)).toReal * signVal (f x y)
  let b_in : Bool := decide (S_in < 0)
  let b_out : Bool := decide (S_out < 0)
  let p : Protocol X Y Bool :=
    Protocol.alice (fun x => decide (x ∈ A))
      (Protocol.output b_out)
      (Protocol.bob (fun y => decide (y ∈ B))
        (Protocol.output b_out)
        (Protocol.output b_in))
  have hdep : p.depth ≤ 2 := by simp [p]
  have hrun : ∀ x y, p.run x y = if x ∈ A ∧ y ∈ B then b_in else b_out := fun x y => by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [p, hx, hy]
  -- Decompose correlation into inside-rectangle and outside-rectangle contributions.
  have hcorr : discrepancy ν f ≤
      ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (f x y) * signVal (p.run x y) := by
    have hin : signVal b_in * S_in = ∑ x : X, ∑ y : Y,
        if x ∈ A ∧ y ∈ B then (ν (x, y)).toReal * signVal (f x y) * signVal b_in else 0 := by
      have hstep1 : ∑ x : X, ∑ y : Y,
          (if x ∈ A ∧ y ∈ B then (ν (x, y)).toReal * signVal (f x y) * signVal b_in else 0) =
          ∑ x : X, if x ∈ A then
            ∑ y : Y, if y ∈ B then (ν (x, y)).toReal * signVal (f x y) * signVal b_in else 0
          else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ A <;> simp [hx]
      rw [hstep1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    have hout : signVal b_out * S_out = ∑ x : X, ∑ y : Y,
        if x ∈ A ∧ y ∈ B then 0 else (ν (x, y)).toReal * signVal (f x y) * signVal b_out := by
      simp only [S_out, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    have hsplit : ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (f x y) * signVal (p.run x y) =
        signVal b_in * S_in + signVal b_out * S_out := by
      rw [hin, hout, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hrun x y]
      split_ifs <;> ring
    rw [hsplit, signVal_decide_lt_zero_mul S_in, signVal_decide_lt_zero_mul S_out, hAB]
    linarith [abs_nonneg S_out]
  -- Translate correlation into distributional error via the universal discrepancy lower bound.
  have hdisc_lb : (8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹ ≤ discrepancy ν f := by
    have hden : 0 < 8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ) := by positivity
    exact (inv_le_iff_one_le_mul₀' hden).mpr
      (one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy f ν)
  have herr : p.distributionalError ν (fun x y b => f x y = b) ≤
      1 / 2 - (16 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹ := by
    have heq := p.sum_mul_signVal_eq ν f
    have hhalf : (16 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹ =
        (8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹ / 2 := by
      have hpos : √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    linarith
  exact (Protocol.distributionalComplexity_le_depth herr).trans (by exact_mod_cast hdep)

end SpectralDiscrepancy

end Cslib.Communication
