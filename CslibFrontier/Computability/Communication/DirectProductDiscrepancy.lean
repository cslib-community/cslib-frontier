/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.Grothendieck
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Computability.Communication.FactorizationNorm
import CslibFrontier.Computability.Communication.InnerProductRank
import CslibFrontier.Computability.Communication.QuadFormSignRank
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Lee–Shraibman–Špalek `γ₂` Tensor Multiplicativity and Strong Direct Product for Discrepancy

Formalizes the tensor-product multiplicativity of the factorization norm `γ₂` and its dual `γ₂*`,
the multiplicative direct product theorem for communication discrepancy, and the unconditional
Strong Direct Product Theorem for public-coin randomized communication complexity
([Lee, Shraibman, and Špalek][LeeShraibmanSpalek2008]), directly over the canonical
`Cslib.Communication.HasFactorNorm`, `Cslib.Communication.gamma2Norm`,
`Cslib.Communication.discrepancy`, and `Cslib.Communication.PublicCoin` interfaces.

1. **Kronecker product submultiplicativity (`HasFactorNorm.kronecker`, `gamma2Norm_kronecker_le`,
   `l2_opNorm_kronecker_le`):**
   Vector tensor products give `HasFactorNorm (B₁ * B₂) (A ⊗ₖ B)` and
   `gamma2Norm (A ⊗ₖ B) ≤ gamma2Norm A * gamma2Norm B`; elementary row/column factoring gives
   `‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖` in the `L2Operator` norm.
2. **Dual factorization norm `γ₂*` (`gamma2Dual`) and Grothendieck–cut-norm equivalence:**
   - `gamma2Dual W := sSup {|⟨W, F⟩| | HasFactorNorm 1 F}` satisfies
     `W.cutNorm ≤ gamma2Dual W ≤ 4 * Matrix.krivineConstant * W.cutNorm` (via
     `Matrix.abs_sum_inner_le_four_mul_krivineConstant_cutNorm`), and for distribution-weighted
     sign matrices `discrepancy ν f ≤ gamma2Dual (weightedSign ν f) ≤ 4 * K_G * discrepancy ν f`.
   - Exact Gram-matrix characterization: `HasFactorNorm 1 F` holds if and only if `F` is the
     off-diagonal block of a real symmetric positive semidefinite matrix `G` on `X ⊕ Y` with
     diagonal entries at most `1` (proved via `Matrix.IsHermitian.spectral_theorem`).
3. **Strong conic duality and exact tensor multiplicativity
   ([Lee, Shraibman, and Špalek][LeeShraibmanSpalek2008]):**
   - Applying `geometric_hahn_banach_closed_point` to the closed convex Minkowski difference of
     the diagonal trace simplex and the positive semidefinite cone proves the SDP dual formula for
     `γ₂*`: for every `t > gamma2Dual W`, there exist nonnegative `p, q` with
     `(∑ p + ∑ q) / 2 ≤ t` and `fromBlocks (diagonal p) (-W) (-Wᵀ) (diagonal q) ≽ 0`.
   - Rescaling by `(p + ε)^{-1/2}, (q + ε)^{-1/2}` produces a real contraction `C` (`‖C‖ ≤ 1`),
     whose Kronecker product with a second contraction stays a contraction (`‖C₁ ⊗ₖ C₂‖ ≤ 1`),
     proving `gamma2Dual (W₁ ⊗ₖ W₂) = gamma2Dual W₁ * gamma2Dual W₂`.
   - Applying `geometric_hahn_banach_closed_point` to the compact convex unit ball of `γ₂` yields
     bipolar duality and **exact tensor multiplicativity**:
     - `gamma2Norm_kronecker`: `gamma2Norm (A ⊗ₖ B) = gamma2Norm A * gamma2Norm B`,
     - `gamma2Norm_tensorProdMat` and `gamma2Norm_tensorPow`: `γ₂(A^{⊗k}) = γ₂(A)^k`,
     - `gamma2Dual_tensorProdMat` and `gamma2Dual_tensorPow`: `γ₂*(W^{⊗k}) = γ₂*(W)^k`.
4. **Multiplicative Direct Product Theorem for Discrepancy
   ([Lee, Shraibman, and Špalek][LeeShraibmanSpalek2008]):**
   For the `k`-fold product distribution `pmfPow ν k` and any subset parity `xorSubsetPow f S`
   (in particular `xorPow f k`):
   - `discrepancy_xorSubsetPow_le_gamma2Dual_pow`:
     `discrepancy (pmfPow ν k) (xorSubsetPow f S) ≤ (gamma2Dual (weightedSign ν f)) ^ #S`.
   - `discrepancy_xorPow_le_mul_discrepancy_pow`:
     `discrepancy (pmfPow ν k) (xorPow f k) ≤ (4 * Matrix.krivineConstant * discrepancy ν f) ^ k`.
5. **Discrepancy-Method Strong Direct Product Theorem for Public-Coin Randomized Communication
   ([Lee, Shraibman, and Špalek][LeeShraibmanSpalek2008]):**
   Expanding the exact correctness indicator `1_{a = b}` of the `k`-tuple function `tuplePow f k`
   in the Boolean Fourier basis of subset parities `xorSubset S`, bounding low-weight subsets
   `#S ≤ k / 4` via the binomial tail `(81 / 128) ^ (k / 4)` and high-weight subsets `#S > k / 4`
   via `Protocol.abs_sum_mul_signVal_le` on `p.map (xorSubset S)`, proves for every depth-`≤ c`
   public-coin protocol computing `tuplePow f k` with success probability `s` on every input
   (a discrepancy-method SDPT, non-trivial when `4 * K_G * discrepancy ν f < 1`, not a general
   randomized communication SDPT):
   - `PublicCoin.Solves.successProb_tuplePow_le_gamma2Dual`:
     `s ≤ (81 / 128) ^ (k / 4) + 2 ^ c * (gamma2Dual (weightedSign ν f)) ^ (k / 4 + 1)`.
   - `PublicCoin.Solves.successProb_tuplePow_le_discrepancy`:
     `s ≤ (81 / 128) ^ (k / 4) + 2 ^ c * (4 * K_G * discrepancy ν f) ^ (k / 4 + 1)`.
   - Explicit tight instantiations for **Inner Product `IP_n^k`** (`R_{1 - 2^{-Ω(k)}}(IP_n^k) =
     Ω(k · n)` with closed-form `n * (k / 4 + 1) ≤ 2 * c + 2 * (k / 4)`), **Hadamard functions
     `H^k`**, and **`GF(2)` quadratic forms `(quadForm Q)^k`** (`Ω(k · cutRank)`).

The conference proceedings text of [LeeShraibmanSpalek2008] was not directly consulted for
theorem-level locators; the statements below are presented as self-contained formalizations in
this library's exact models.

## Main definitions

* `Cslib.Communication.gamma2Dual`: the dual factorization norm `γ₂*(W)`.
* `Cslib.Communication.weightedSign`: the distribution-weighted sign matrix of a Boolean function.
* `Cslib.Communication.tensorProdMat`, `Cslib.Communication.tensorPow`: `k`-fold tensor products
  of matrices.
* `Cslib.Communication.pmfProd`, `Cslib.Communication.pmfPow`: independent product distributions.
* `Cslib.Communication.xorSubset`, `Cslib.Communication.xorSubsetPow`,
  `Cslib.Communication.xorPow`, `Cslib.Communication.tuplePow`: subset parities, `k`-fold XOR,
  and `k`-fold tuple direct product of a two-party Boolean function.

## Main results

* `Cslib.Communication.HasFactorNorm.kronecker`, `Cslib.Communication.gamma2Norm_kronecker_le`,
  `Cslib.Communication.l2_opNorm_kronecker_le`: Kronecker product submultiplicativity.
* `Cslib.Communication.gamma2Dual_kronecker`, `Cslib.Communication.gamma2Norm_kronecker`,
  `Cslib.Communication.gamma2Norm_tensorPow`, `Cslib.Communication.gamma2Dual_tensorPow`: exact
  tensor-product multiplicativity of `γ₂` and `γ₂*` [LeeShraibmanSpalek2008].
* `Cslib.Communication.discrepancy_xorPow_le_gamma2Dual_pow`,
  `Cslib.Communication.discrepancy_xorPow_le_mul_discrepancy_pow`: multiplicative direct product
  theorem for discrepancy [LeeShraibmanSpalek2008].
* `Cslib.Communication.PublicCoin.Solves.successProb_tuplePow_le_gamma2Dual`,
  `Cslib.Communication.PublicCoin.Solves.successProb_tuplePow_le_discrepancy`,
  `Cslib.Communication.PublicCoin.ecomplexityFun_tuplePow_lower_bound`: discrepancy-method Strong
  Direct Product Theorem for public-coin randomized communication complexity.
* `Cslib.Communication.PublicCoin.Solves.successProb_tuplePow_dotProduct_le`,
  `Cslib.Communication.PublicCoin.ecomplexityFun_tuplePow_dotProduct_lower_bound`,
  `Cslib.Communication.PublicCoin.Solves.successProb_tuplePow_of_isHadamard_le`,
  `Cslib.Communication.PublicCoin.Solves.successProb_tuplePow_quadForm_le`: explicit `Ω(k · n)`,
  Hadamard, and quadratic-form strong direct product lower bounds.

## References

* [T. Lee, A. Shraibman, and R. Špalek, *A Direct Product Theorem for
  Discrepancy*][LeeShraibmanSpalek2008]
* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
* [J.-L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les
  sphères*][Krivine1979]
* [N. Alon and A. Naor, *Approximating the Cut-Norm via Grothendieck's
  Inequality*][AlonNaor2006]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Communication

open Finset Matrix BitString Probability
open scoped BigOperators RealInnerProductSpace Matrix.Norms.L2Operator Kronecker Pointwise
  ComplexOrder

/-! ### Section 1: Kronecker Submultiplicativity for `HasFactorNorm`, `gamma2Norm`, and `‖·‖` -/

/-- `HasFactorNorm` is submultiplicative under the Kronecker product `A ⊗ₖ B`. -/
theorem HasFactorNorm.kronecker {X₁ Y₁ X₂ Y₂ : Type*} {B₁ B₂ : ℝ}
    {A : Matrix X₁ Y₁ ℝ} {B : Matrix X₂ Y₂ ℝ}
    (hA : HasFactorNorm B₁ A) (hB : HasFactorNorm B₂ B) :
    HasFactorNorm (B₁ * B₂) (A ⊗ₖ B) := by
  rcases hA with ⟨hB₁, d₁, u₁, v₁, hu₁, hv₁, hA_eq⟩
  rcases hB with ⟨hB₂, d₂, u₂, v₂, hu₂, hv₂, hB_eq⟩
  let e : Fin d₁ × Fin d₂ ≃ Fin (d₁ * d₂) := finProdFinEquiv
  let u : X₁ × X₂ → EuclideanSpace ℝ (Fin (d₁ * d₂)) := fun x =>
    WithLp.toLp 2 fun k => (u₁ x.1).ofLp (e.symm k).1 * (u₂ x.2).ofLp (e.symm k).2
  let v : Y₁ × Y₂ → EuclideanSpace ℝ (Fin (d₁ * d₂)) := fun y =>
    WithLp.toLp 2 fun k => (v₁ y.1).ofLp (e.symm k).1 * (v₂ y.2).ofLp (e.symm k).2
  refine ⟨mul_nonneg hB₁ hB₂, d₁ * d₂, u, v, ?_, ?_, ?_⟩
  · intro x
    have hsq : ‖u x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hrew : ∑ k : Fin (d₁ * d₂), (u x).ofLp k ^ 2 =
          (∑ i : Fin d₁, (u₁ x.1).ofLp i ^ 2) * (∑ j : Fin d₂, (u₂ x.2).ofLp j ^ 2) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp only [u, Equiv.symm_apply_apply]
        ring
      rw [hrew, ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, one_pow]
      have h1 : ‖u₁ x.1‖ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hu₁ x.1) 2
      have h2 : ‖u₂ x.2‖ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hu₂ x.2) 2
      nlinarith [sq_nonneg ‖u₁ x.1‖, sq_nonneg ‖u₂ x.2‖]
    nlinarith [norm_nonneg (u x)]
  · intro y
    have hsq : ‖v y‖ ^ 2 ≤ (B₁ * B₂) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hrew : ∑ k : Fin (d₁ * d₂), (v y).ofLp k ^ 2 =
          (∑ i : Fin d₁, (v₁ y.1).ofLp i ^ 2) * (∑ j : Fin d₂, (v₂ y.2).ofLp j ^ 2) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp only [v, Equiv.symm_apply_apply]
        ring
      rw [hrew, ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hv₁ y.1) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hv₂ y.2) 2) (sq_nonneg _) (sq_nonneg _)
    nlinarith [norm_nonneg (v y), mul_nonneg hB₁ hB₂]
  · intro x y
    rw [Matrix.kroneckerMap_apply, hA_eq x.1 y.1, hB_eq x.2 y.2,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, dotProduct,
      ← Equiv.sum_comp e, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [u, v, Equiv.symm_apply_apply, star_trivial]
    ring

/-- Submultiplicativity of `gamma2Norm` under the Kronecker product:
`gamma2Norm (A ⊗ₖ B) ≤ gamma2Norm A * gamma2Norm B`. -/
theorem gamma2Norm_kronecker_le {X₁ Y₁ X₂ Y₂ : Type*} {A : Matrix X₁ Y₁ ℝ} {B : Matrix X₂ Y₂ ℝ}
    (hA : ∃ B₁ : ℝ, HasFactorNorm B₁ A) (hB : ∃ B₂ : ℝ, HasFactorNorm B₂ B) :
    gamma2Norm (A ⊗ₖ B) ≤ gamma2Norm A * gamma2Norm B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M := gamma2Norm A + gamma2Norm B + 1
  have hM_pos : 0 < M := by linarith [gamma2Norm_nonneg A, gamma2Norm_nonneg B]
  set δ := min 1 (ε / M)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hM_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le : δ ≤ ε / M := min_le_right _ _
  have hneA : ({B₁ : ℝ | HasFactorNorm B₁ A}).Nonempty := hA
  have hneB : ({B₂ : ℝ | HasFactorNorm B₂ B}).Nonempty := hB
  rcases exists_lt_of_csInf_lt hneA (by linarith : gamma2Norm A < gamma2Norm A + δ) with
    ⟨B₁, hB₁, hB₁_lt⟩
  rcases exists_lt_of_csInf_lt hneB (by linarith : gamma2Norm B < gamma2Norm B + δ) with
    ⟨B₂, hB₂, hB₂_lt⟩
  have hδM : δ * M ≤ ε := (le_div_iff₀ hM_pos).mp hδ_le
  have hmul : B₁ * B₂ ≤ (gamma2Norm A + δ) * (gamma2Norm B + δ) :=
    mul_le_mul hB₁_lt.le hB₂_lt.le hB₂.nonneg (by linarith [gamma2Norm_nonneg A])
  calc gamma2Norm (A ⊗ₖ B)
      ≤ B₁ * B₂ := gamma2Norm_le (hB₁.kronecker hB₂)
    _ ≤ (gamma2Norm A + δ) * (gamma2Norm B + δ) := hmul
    _ = gamma2Norm A * gamma2Norm B + δ * (gamma2Norm A + gamma2Norm B + δ) := by ring
    _ ≤ gamma2Norm A * gamma2Norm B + δ * M := by nlinarith
    _ ≤ gamma2Norm A * gamma2Norm B + ε := by linarith

/-- Submultiplicativity of the `L2Operator` norm under the Kronecker product:
`‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem l2_opNorm_kronecker_le {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂] [DecidableEq Y₁] [DecidableEq Y₂]
    (A : Matrix X₁ Y₁ ℝ) (B : Matrix X₂ Y₂ ℝ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg B))
    fun v => ?_
  let w : Y₁ → X₂ → ℝ := fun y₁ x₂ => ∑ y₂ : Y₂, B x₂ y₂ * v.ofLp (y₁, y₂)
  have hstepB : ∑ y₁ : Y₁, ∑ x₂ : X₂, w y₁ x₂ ^ 2 ≤ ‖B‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun y₁ _ => ?_
    let vy : EuclideanSpace ℝ Y₂ := WithLp.toLp 2 fun y₂ => v.ofLp (y₁, y₂)
    have hop := ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap B) vy
    rw [← Matrix.l2_opNorm_def] at hop
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq
    have hcoord : ∀ x₂ : X₂,
        (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap B) vy).ofLp x₂ =
          w y₁ x₂ := fun x₂ => by
      change (B *ᵥ vy.ofLp) x₂ = ∑ y₂ : Y₂, B x₂ y₂ * v.ofLp (y₁, y₂)
      rfl
    simpa only [hcoord, vy] using hsq
  have hstepA :
      ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap (A ⊗ₖ B)) v‖ ^ 2 ≤
        ‖A‖ ^ 2 * ∑ x₂ : X₂, ∑ y₁ : Y₁, w y₁ x₂ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, sum_comm, mul_sum]
    refine sum_le_sum fun x₂ _ => ?_
    let wx : EuclideanSpace ℝ Y₁ := WithLp.toLp 2 fun y₁ => w y₁ x₂
    have hop := ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap A) wx
    rw [← Matrix.l2_opNorm_def] at hop
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq
    have hcoord : ∀ x₁ : X₁,
        (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans
          LinearMap.toContinuousLinearMap (A ⊗ₖ B)) v).ofLp (x₁, x₂) =
        (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap A) wx).ofLp x₁ :=
      fun x₁ => by
        change ((A ⊗ₖ B) *ᵥ v.ofLp) (x₁, x₂) = (A *ᵥ wx.ofLp) x₁
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          wx, w, mul_sum]
        refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => by ring
    simpa only [hcoord, wx] using hsq
  have hcomb :
      ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap (A ⊗ₖ B)) v‖ ^ 2 ≤
        (‖A‖ * ‖B‖ * ‖v‖) ^ 2 := by
    calc _ ≤ ‖A‖ ^ 2 * ∑ x₂ : X₂, ∑ y₁ : Y₁, w y₁ x₂ ^ 2 := hstepA
      _ = ‖A‖ ^ 2 * ∑ y₁ : Y₁, ∑ x₂ : X₂, w y₁ x₂ ^ 2 := by rw [sum_comm]
      _ ≤ ‖A‖ ^ 2 * (‖B‖ ^ 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hstepB (sq_nonneg _)
      _ = (‖A‖ * ‖B‖ * ‖v‖) ^ 2 := by ring
  nlinarith [norm_nonneg (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans
    LinearMap.toContinuousLinearMap (A ⊗ₖ B)) v),
    mul_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg B)) (norm_nonneg v)]

/-! ### Section 2: Dual Factorization Norm `γ₂*` and Grothendieck–Cut-Norm Equivalence -/

/-- The **dual factorization norm `γ₂*(W)`** of a real matrix `W : Matrix X Y ℝ`
[LeeShraibmanSpalek2008]: the supremum of `|∑ x, ∑ y, W x y * F x y|` over all matrices `F`
admitting a unit factorization `HasFactorNorm 1 F`. -/
@[expose] noncomputable def gamma2Dual {X Y : Type*} [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) : ℝ :=
  sSup {r : ℝ | ∃ F : Matrix X Y ℝ, HasFactorNorm 1 F ∧ r = |∑ x : X, ∑ y : Y, W x y * F x y|}

private theorem gamma2Dual_set_nonempty {X Y : Type*} [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) :
    {r : ℝ | ∃ F : Matrix X Y ℝ, HasFactorNorm 1 F ∧
      r = |∑ x : X, ∑ y : Y, W x y * F x y|}.Nonempty :=
  ⟨0, 0, HasFactorNorm.zero.mono zero_le_one, by simp⟩

private theorem gamma2Dual_set_bddAbove {X Y : Type*} [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) :
    BddAbove {r : ℝ | ∃ F : Matrix X Y ℝ, HasFactorNorm 1 F ∧
      r = |∑ x : X, ∑ y : Y, W x y * F x y|} := by
  refine ⟨∑ x : X, ∑ y : Y, |W x y|, ?_⟩
  rintro r ⟨F, hF, rfl⟩
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF.abs_apply_le x y)

theorem gamma2Dual_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (W : Matrix X Y ℝ) :
    0 ≤ gamma2Dual W :=
  le_csSup (gamma2Dual_set_bddAbove W) ⟨0, HasFactorNorm.zero.mono zero_le_one, by simp⟩

theorem abs_sum_mul_le_gamma2Dual {X Y : Type*} [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) {F : Matrix X Y ℝ} (hF : HasFactorNorm 1 F) :
    |∑ x : X, ∑ y : Y, W x y * F x y| ≤ gamma2Dual W :=
  le_csSup (gamma2Dual_set_bddAbove W) ⟨F, hF, rfl⟩

theorem gamma2Dual_le {X Y : Type*} [Fintype X] [Fintype Y] {W : Matrix X Y ℝ} {C : ℝ}
    (hC : ∀ F : Matrix X Y ℝ, HasFactorNorm 1 F → |∑ x : X, ∑ y : Y, W x y * F x y| ≤ C) :
    gamma2Dual W ≤ C :=
  csSup_le (gamma2Dual_set_nonempty W) fun _ ⟨F, hF, hr⟩ => hr ▸ hC F hF

theorem abs_sum_mul_le_mul_gamma2Dual {X Y : Type*} [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) {B : ℝ} {F : Matrix X Y ℝ} (hF : HasFactorNorm B F) :
    |∑ x : X, ∑ y : Y, W x y * F x y| ≤ B * gamma2Dual W := by
  rcases hF.nonneg.eq_or_lt with hB0 | hBpos
  · have hF0 : F = 0 := by
      ext x y
      have h := hF.abs_apply_le x y
      rw [← hB0] at h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    rw [hF0, ← hB0, zero_mul]
    simp
  · have h1 : HasFactorNorm 1 (B⁻¹ • F) := by
      have h := hF.smul B⁻¹
      rwa [abs_inv, abs_of_pos hBpos, inv_mul_cancel₀ hBpos.ne'] at h
    have hle := abs_sum_mul_le_gamma2Dual W h1
    have hrew : ∑ x : X, ∑ y : Y, W x y * (B⁻¹ • F) x y =
        B⁻¹ * ∑ x : X, ∑ y : Y, W x y * F x y := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
    rw [hrew, abs_mul, abs_inv, abs_of_pos hBpos, inv_mul_eq_div, div_le_iff₀ hBpos] at hle
    linarith

/-- Bilinear duality inequality `|⟨W, F⟩| ≤ γ₂(F) · γ₂*(W)`. -/
theorem abs_sum_mul_le_gamma2Norm_mul_gamma2Dual {X Y : Type*} [Fintype X] [Fintype Y]
    (W F : Matrix X Y ℝ) :
    |∑ x : X, ∑ y : Y, W x y * F x y| ≤ gamma2Norm F * gamma2Dual W := by
  rcases (gamma2Dual_nonneg W).eq_or_lt with h0 | hpos
  · obtain ⟨B, hB⟩ := exists_hasFactorNorm F
    have h := abs_sum_mul_le_mul_gamma2Dual W hB
    rw [← h0, mul_zero] at h ⊢
    exact h
  · have hle : |∑ x : X, ∑ y : Y, W x y * F x y| / gamma2Dual W ≤ gamma2Norm F := by
      refine le_gamma2Norm (exists_hasFactorNorm F) fun B hB => ?_
      rw [div_le_iff₀ hpos]
      exact abs_sum_mul_le_mul_gamma2Dual W hB
    exact (div_le_iff₀ hpos).mp hle

theorem gamma2Dual_smul {X Y : Type*} [Fintype X] [Fintype Y] (c : ℝ) (W : Matrix X Y ℝ) :
    gamma2Dual (c • W) = |c| * gamma2Dual W := by
  apply le_antisymm
  · refine gamma2Dual_le fun F hF => ?_
    have hrew : ∑ x : X, ∑ y : Y, (c • W) x y * F x y =
        c * ∑ x : X, ∑ y : Y, W x y * F x y := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
    rw [hrew, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sum_mul_le_gamma2Dual W hF) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, gamma2Dual_nonneg]
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hc_pos]
      refine gamma2Dual_le fun F hF => ?_
      rw [le_div_iff₀' hc_pos]
      have hle := abs_sum_mul_le_gamma2Dual (c • W) hF
      have hrew : ∑ x : X, ∑ y : Y, (c • W) x y * F x y =
          c * ∑ x : X, ∑ y : Y, W x y * F x y := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
      rwa [hrew, abs_mul] at hle

/-- Bijective reindexing preserves `gamma2Dual`. -/
theorem gamma2Dual_submatrix_equiv {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (W : Matrix X Y ℝ) (eX : X' ≃ X) (eY : Y' ≃ Y) :
    gamma2Dual (W.submatrix eX eY) = gamma2Dual W := by
  apply le_antisymm
  · refine gamma2Dual_le fun F hF => ?_
    have hrew : ∑ x' : X', ∑ y' : Y', W.submatrix eX eY x' y' * F x' y' =
        ∑ x : X, ∑ y : Y, W x y * (F.submatrix eX.symm eY.symm) x y := by
      rw [← Equiv.sum_comp eX]
      refine sum_congr rfl fun x' _ => ?_
      rw [← Equiv.sum_comp eY]
      refine sum_congr rfl fun y' _ => by simp
    rw [hrew]
    exact abs_sum_mul_le_gamma2Dual W (hF.submatrix eX.symm eY.symm)
  · refine gamma2Dual_le fun F hF => ?_
    have hrew : ∑ x : X, ∑ y : Y, W x y * F x y =
        ∑ x' : X', ∑ y' : Y', W.submatrix eX eY x' y' * (F.submatrix eX eY) x' y' := by
      rw [← Equiv.sum_comp eX]
      refine sum_congr rfl fun x' _ => ?_
      rw [← Equiv.sum_comp eY]
      refine sum_congr rfl fun y' _ => by simp
    rw [hrew]
    exact abs_sum_mul_le_gamma2Dual (W.submatrix eX eY) (hF.submatrix eX eY)

/-- Bijective reindexing preserves `gamma2Norm`. -/
theorem gamma2Norm_submatrix_equiv {X Y X' Y' : Type*} [Finite X] [Finite Y] [Finite X'] [Finite Y']
    (A : Matrix X Y ℝ) (eX : X' ≃ X) (eY : Y' ≃ Y) :
    gamma2Norm (A.submatrix eX eY) = gamma2Norm A := by
  apply le_antisymm
  · exact gamma2Norm_submatrix_le (exists_hasFactorNorm A) eX eY
  · have hback : (A.submatrix eX eY).submatrix eX.symm eY.symm = A := by
      ext x y; simp
    simpa only [hback] using gamma2Norm_submatrix_le
      (exists_hasFactorNorm (A.submatrix eX eY)) eX.symm eY.symm

/-- `gamma2Dual` is supermultiplicative under the Kronecker product:
`gamma2Dual W₁ * gamma2Dual W₂ ≤ gamma2Dual (W₁ ⊗ₖ W₂)`. -/
private theorem gamma2Dual_mul_le_gamma2Dual_kronecker {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (W₁ : Matrix X₁ Y₁ ℝ) (W₂ : Matrix X₂ Y₂ ℝ) :
    gamma2Dual W₁ * gamma2Dual W₂ ≤ gamma2Dual (W₁ ⊗ₖ W₂) := by
  rcases (gamma2Dual_nonneg W₁).eq_or_lt with h1 | h1_pos
  · rw [← h1, zero_mul]; exact gamma2Dual_nonneg _
  rcases (gamma2Dual_nonneg W₂).eq_or_lt with h2 | h2_pos
  · rw [← h2, mul_zero]; exact gamma2Dual_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M := gamma2Dual W₁ + gamma2Dual W₂ + 1
  have hM_pos : 0 < M := by linarith
  set δ := min (min (gamma2Dual W₁ / 2) (gamma2Dual W₂ / 2)) (ε / M)
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (div_pos hε hM_pos)
  obtain ⟨r₁, ⟨F₁, hF₁, rfl⟩, hr₁⟩ := exists_lt_of_lt_csSup
    (gamma2Dual_set_nonempty W₁) (by linarith : gamma2Dual W₁ - δ < gamma2Dual W₁)
  obtain ⟨r₂, ⟨F₂, hF₂, rfl⟩, hr₂⟩ := exists_lt_of_lt_csSup
    (gamma2Dual_set_nonempty W₂) (by linarith : gamma2Dual W₂ - δ < gamma2Dual W₂)
  have hkr : HasFactorNorm 1 (F₁ ⊗ₖ F₂) := by simpa using hF₁.kronecker hF₂
  have hsum : ∑ x : X₁ × X₂, ∑ y : Y₁ × Y₂, (W₁ ⊗ₖ W₂) x y * (F₁ ⊗ₖ F₂) x y =
      (∑ x₁ : X₁, ∑ y₁ : Y₁, W₁ x₁ y₁ * F₁ x₁ y₁) *
        (∑ x₂ : X₂, ∑ y₂ : Y₂, W₂ x₂ y₂ * F₂ x₂ y₂) := by
    rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun x₁ _ => ?_
    rw [mul_sum]
    have hinner (x₂ : X₂) :
        ∑ y : Y₁ × Y₂, (W₁ ⊗ₖ W₂) (x₁, x₂) y * (F₁ ⊗ₖ F₂) (x₁, x₂) y =
          (∑ y₁ : Y₁, W₁ x₁ y₁ * F₁ x₁ y₁) * (∑ y₂ : Y₂, W₂ x₂ y₂ * F₂ x₂ y₂) := by
      rw [Fintype.sum_prod_type, sum_mul]
      refine sum_congr rfl fun y₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y₂ _ => by simp only [Matrix.kroneckerMap_apply]; ring
    exact sum_congr rfl fun x₂ _ => hinner x₂
  have hle := abs_sum_mul_le_gamma2Dual (W₁ ⊗ₖ W₂) hkr
  rw [hsum, abs_mul] at hle
  have h1_nn : 0 ≤ gamma2Dual W₁ - δ := by
    have : δ ≤ gamma2Dual W₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have h2_nn : 0 ≤ gamma2Dual W₂ - δ := by
    have : δ ≤ gamma2Dual W₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδM : δ * M ≤ ε := (le_div_iff₀ hM_pos).mp (min_le_right _ _)
  have hprod : (gamma2Dual W₁ - δ) * (gamma2Dual W₂ - δ) ≤
      |∑ x₁ : X₁, ∑ y₁ : Y₁, W₁ x₁ y₁ * F₁ x₁ y₁| *
        |∑ x₂ : X₂, ∑ y₂ : Y₂, W₂ x₂ y₂ * F₂ x₂ y₂| :=
    mul_le_mul hr₁.le hr₂.le h2_nn (abs_nonneg _)
  have hδ_le_M : δ * (gamma2Dual W₁ + gamma2Dual W₂) ≤ δ * M := by nlinarith
  nlinarith [sq_nonneg δ]

/-- Matrix cut norm is at most `gamma2Dual`. -/
theorem cutNorm_le_gamma2Dual {X Y : Type*} [Fintype X] [Fintype Y] (W : Matrix X Y ℝ) :
    W.cutNorm ≤ gamma2Dual W := by
  classical
  rw [Matrix.cutNorm_le_iff]
  intro S T
  let F : Matrix X Y ℝ := Matrix.of fun x y => (if x ∈ S then (1 : ℝ) else 0) *
    (if y ∈ T then (1 : ℝ) else 0)
  have hF : HasFactorNorm 1 F :=
    HasFactorNorm.rankOne_unit
      (fun x => if x ∈ S then (1 : ℝ) else 0) (fun y => if y ∈ T then (1 : ℝ) else 0)
      (fun x => by split_ifs <;> norm_num) (fun y => by split_ifs <;> norm_num)
  have hrew : ∑ x ∈ S, ∑ y ∈ T, W x y = ∑ x : X, ∑ y : Y, W x y * F x y := by
    symm
    calc ∑ x : X, ∑ y : Y, W x y * F x y
        = ∑ x : X, if x ∈ S then ∑ y ∈ T, W x y else 0 := by
            refine sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ S
            · simp only [hx, ↓reduceIte, F, Matrix.of_apply, mul_ite, mul_one, mul_zero,
                sum_ite_mem, univ_inter]
            · simp only [hx, ↓reduceIte, F, Matrix.of_apply, zero_mul, mul_zero, sum_const_zero]
      _ = ∑ x ∈ S, ∑ y ∈ T, W x y := by simp [sum_ite_mem]
  rw [hrew]
  exact abs_sum_mul_le_gamma2Dual W hF

/-- Grothendieck's inequality bounds `gamma2Dual W` by `4 * krivineConstant * W.cutNorm`. -/
theorem gamma2Dual_le_four_mul_krivineConstant_mul_cutNorm {X Y : Type*} [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) :
    gamma2Dual W ≤ 4 * Matrix.krivineConstant * W.cutNorm := by
  refine gamma2Dual_le fun F hF => ?_
  rcases hF with ⟨_, d, u, v, hu, hv, hF_eq⟩
  have hrew : ∑ x : X, ∑ y : Y, W x y * F x y =
      ∑ x : X, ∑ y : Y, W x y * ⟪u x, v y⟫ :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hF_eq x y]
  rw [hrew]
  exact Matrix.abs_sum_inner_le_four_mul_krivineConstant_cutNorm W u v hu hv

/-- `gamma2Dual` is bounded by the `ℓ₁` sum of matrix entries. -/
theorem gamma2Dual_le_sum_abs {X Y : Type*} [Fintype X] [Fintype Y] (W : Matrix X Y ℝ) :
    gamma2Dual W ≤ ∑ x : X, ∑ y : Y, |W x y| :=
  gamma2Dual_le fun F hF =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hF.abs_apply_le x y)))

/-- The distribution-weighted sign matrix `W x y = (ν (x, y)).toReal * signMatrix ℝ f x y`. -/
@[expose] noncomputable def weightedSign {X Y : Type*} (ν : PMF (X × Y)) (f : X → Y → Bool) :
    Matrix X Y ℝ :=
  Matrix.of fun x y => (ν (x, y)).toReal * signMatrix ℝ f x y

theorem discrepancy_le_gamma2Dual_weightedSign {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) :
    discrepancy ν f ≤ gamma2Dual (weightedSign ν f) := by
  rw [← cutNorm_weighted_signMatrix_eq_discrepancy ν f]
  exact cutNorm_le_gamma2Dual (weightedSign ν f)

theorem gamma2Dual_weightedSign_le_four_mul_krivineConstant_mul_discrepancy
    {X Y : Type*} [Fintype X] [Fintype Y] (ν : PMF (X × Y)) (f : X → Y → Bool) :
    gamma2Dual (weightedSign ν f) ≤ 4 * Matrix.krivineConstant * discrepancy ν f := by
  rw [← cutNorm_weighted_signMatrix_eq_discrepancy ν f]
  exact gamma2Dual_le_four_mul_krivineConstant_mul_cutNorm (weightedSign ν f)

theorem gamma2Dual_weightedSign_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) :
    gamma2Dual (weightedSign ν f) ≤ 1 := by
  refine (gamma2Dual_le_sum_abs (weightedSign ν f)).trans ?_
  have h1 : ∑ x : X, ∑ y : Y, |weightedSign ν f x y| = ∑ x : X, ∑ y : Y, (ν (x, y)).toReal := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [weightedSign, Matrix.of_apply, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      signMatrix_apply_eq_signVal, abs_signVal, mul_one]
  rw [h1, ← Fintype.sum_prod_type', Probability.PMF.sum_toReal ν]

theorem gamma2Dual_probMatrix_le_one {X Y : Type*} [Fintype X] [Fintype Y] (ν : PMF (X × Y)) :
    gamma2Dual (Matrix.of fun x y => (ν (x, y)).toReal) ≤ 1 := by
  refine (gamma2Dual_le_sum_abs _).trans ?_
  have h1 : ∑ x : X, ∑ y : Y, |(Matrix.of fun x y => (ν (x, y)).toReal) x y| =
      ∑ x : X, ∑ y : Y, (ν (x, y)).toReal := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp [abs_of_nonneg ENNReal.toReal_nonneg]
  rw [h1, ← Fintype.sum_prod_type', Probability.PMF.sum_toReal ν]

/-- Weighted spectral upper bound for `gamma2Dual`:
`gamma2Dual (diag(a) · C · diag(b)) ≤ √(∑ a^2) * √(∑ b^2) * ‖C‖`. -/
theorem gamma2Dual_weighted_le_l2_opNorm {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (a : X → ℝ) (b : Y → ℝ) (C : Matrix X Y ℝ) :
    gamma2Dual (Matrix.of fun x y => a x * b y * C x y) ≤
      Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖C‖ := by
  refine gamma2Dual_le fun F hF => ?_
  have hrew :
      ∑ x : X, ∑ y : Y, (Matrix.of fun x y => a x * b y * C x y) x y * F x y =
        ∑ x : X, ∑ y : Y, F x y * (a x * b y * C x y) :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [Matrix.of_apply]; ring
  rw [hrew]
  simpa only [one_mul] using hF.abs_sum_mul_le_weighted_l2_opNorm (M := C) a b

/-! ### Section 3: Conic/SDP Duality and Exact Tensor Multiplicativity of `γ₂` and `γ₂*` -/

/-- Real Gram-matrix characterization of `HasFactorNorm 1 F`: `F` admits a unit factorization iff
`F` is the `(inl, inr)` block of a real symmetric PSD matrix `G` on `X ⊕ Y` with diagonal `≤ 1`. -/
private theorem hasFactorNorm_one_iff_exists_posSemidef {X Y : Type*} [Finite X] [Finite Y]
    (F : Matrix X Y ℝ) :
    HasFactorNorm 1 F ↔
      ∃ G : Matrix (X ⊕ Y) (X ⊕ Y) ℝ, G.PosSemidef ∧ (∀ i, G i i ≤ 1) ∧
        ∀ x y, G (Sum.inl x) (Sum.inr y) = F x y := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  constructor
  · rintro ⟨_, d, u, v, hu, hv, hF_eq⟩
    let w : X ⊕ Y → EuclideanSpace ℝ (Fin d) := Sum.elim u v
    let G : Matrix (X ⊕ Y) (X ⊕ Y) ℝ := Matrix.of fun i j => ⟪w i, w j⟫
    refine ⟨G, ?_, ?_, fun x y => (hF_eq x y).symm⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun z => ?_⟩
      · ext i j
        simp only [G, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, real_inner_comm]
      · have hrew : star z ⬝ᵥ (G *ᵥ z) =
            ∑ k : Fin d, (∑ i : X ⊕ Y, z i * (w i).ofLp k) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, star_trivial,
            EuclideanSpace.inner_eq_star_dotProduct]
          have hpt (i : X ⊕ Y) :
              z i * ∑ j : X ⊕ Y, (∑ k : Fin d, (w j).ofLp k * (w i).ofLp k) * z j =
                ∑ k : Fin d, (z i * (w i).ofLp k) * ∑ j : X ⊕ Y, z j * (w j).ofLp k := by
            rw [mul_sum]
            have h1 (j : X ⊕ Y) :
                z i * ((∑ k : Fin d, (w j).ofLp k * (w i).ofLp k) * z j) =
                  ∑ k : Fin d, (z i * (w i).ofLp k) * (z j * (w j).ofLp k) := by
              rw [sum_mul, mul_sum]
              refine sum_congr rfl fun k _ => by ring
            simp_rw [h1]
            rw [sum_comm]
            exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm
          simp_rw [hpt]
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [sq, sum_mul]
        rw [hrew]
        exact sum_nonneg fun _ _ => sq_nonneg _
    · intro i
      simp only [G, Matrix.of_apply, real_inner_self_eq_norm_sq]
      cases i with
      | inl x => simpa [w] using pow_le_pow_left₀ (norm_nonneg _) (hu x) 2
      | inr y => simpa [w] using pow_le_pow_left₀ (norm_nonneg _) (hv y) 2
  · rintro ⟨G, hG, hdiag, hblock⟩
    let N := X ⊕ Y
    let U : Matrix N N ℝ := (hG.1.eigenvectorUnitary : Matrix N N ℝ)
    let lam : N → ℝ := hG.1.eigenvalues
    have hlam : ∀ k : N, 0 ≤ lam k := fun k => hG.eigenvalues_nonneg k
    have hG_entry (i j : N) : G i j = ∑ k : N, lam k * U i k * U j k := by
      have hspec := hG.1.spectral_theorem
      have hij := congrFun (congrFun hspec i) j
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, star_trivial, mul_ite, mul_zero, sum_ite_eq', mem_univ,
        ↓reduceIte] at hij
      rw [hij]
      refine sum_congr rfl fun k _ => by dsimp only [U, lam]; ring
    let e : N ≃ Fin (Fintype.card N) := Fintype.equivFin N
    let w : N → EuclideanSpace ℝ (Fin (Fintype.card N)) := fun i =>
      WithLp.toLp 2 fun idx => Real.sqrt (lam (e.symm idx)) * U i (e.symm idx)
    have hinner (i j : N) : ⟪w i, w j⟫ = G i j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Equiv.sum_comp e, hG_entry i j]
      refine sum_congr rfl fun k _ => ?_
      simp only [w, Equiv.symm_apply_apply, star_trivial]
      calc Real.sqrt (lam k) * U j k * (Real.sqrt (lam k) * U i k)
          = (Real.sqrt (lam k) * Real.sqrt (lam k)) * U i k * U j k := by ring
        _ = lam k * U i k * U j k := by rw [Real.mul_self_sqrt (hlam k)]
    refine ⟨zero_le_one, Fintype.card N, fun x => w (Sum.inl x), fun y => w (Sum.inr y),
      ?_, ?_, fun x y => by rw [hinner, hblock]⟩
    · intro x
      have hsq : ‖w (Sum.inl x)‖ ^ 2 ≤ 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner]; exact hdiag (Sum.inl x)
      nlinarith [norm_nonneg (w (Sum.inl x))]
    · intro y
      have hsq : ‖w (Sum.inr y)‖ ^ 2 ≤ 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner]; exact hdiag (Sum.inr y)
      nlinarith [norm_nonneg (w (Sum.inr y))]

/-- Equivalence between `EuclideanSpace ℝ (ι × κ)` and `Matrix ι κ ℝ`. -/
private def toMat {ι κ : Type*} (v : EuclideanSpace ℝ (ι × κ)) : Matrix ι κ ℝ :=
  Matrix.of fun i j => v.ofLp (i, j)

private def fromMat {ι κ : Type*} (M : Matrix ι κ ℝ) : EuclideanSpace ℝ (ι × κ) :=
  WithLp.toLp 2 fun p => M p.1 p.2

private theorem toMat_fromMat {ι κ : Type*} (M : Matrix ι κ ℝ) :
    toMat (fromMat M) = M := by
  ext i j; rfl

private theorem fromMat_toMat {ι κ : Type*} (v : EuclideanSpace ℝ (ι × κ)) :
    fromMat (toMat v) = v := by
  ext p; rfl

private theorem inner_fromMat {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) :
    ⟪fromMat A, fromMat B⟫ = ∑ i : ι, ∑ j : κ, A i j * B i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp only [fromMat, star_trivial]; ring

private theorem isClosed_posSemidef_set {N : Type*} [Finite N] :
    IsClosed {v : EuclideanSpace ℝ (N × N) | (toMat v).PosSemidef} := by
  have := Fintype.ofFinite N
  have heq :
      {v : EuclideanSpace ℝ (N × N) | (toMat v).PosSemidef} =
        (⋂ i : N, ⋂ j : N, {v : EuclideanSpace ℝ (N × N) | v.ofLp (i, j) = v.ofLp (j, i)}) ∩
        (⋂ z : N → ℝ, {v : EuclideanSpace ℝ (N × N) |
          0 ≤ ∑ i : N, ∑ j : N, z i * v.ofLp (i, j) * z j}) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨hsym, hq⟩
      refine ⟨fun i j => ?_, fun z => ?_⟩
      · have h := congrFun (congrFun hsym j) i
        simpa [toMat, Matrix.conjTranspose_apply] using h
      · have hz := hq z
        simp only [dotProduct, Matrix.mulVec, toMat, Matrix.of_apply, star_trivial, mul_sum] at hz
        refine hz.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
    · rintro ⟨hsym, hq⟩
      refine ⟨?_, fun z => ?_⟩
      · ext i j
        simpa [toMat, Matrix.conjTranspose_apply] using hsym j i
      · have hz := hq z
        simp only [dotProduct, Matrix.mulVec, toMat, Matrix.of_apply, star_trivial, mul_sum]
        exact hz.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
  rw [heq]
  have hcoord (p : N × N) : Continuous (fun v : EuclideanSpace ℝ (N × N) => v.ofLp p) :=
    (EuclideanSpace.proj p).continuous
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (hcoord (i, j)) (hcoord (j, i))
  · refine isClosed_iInter fun z => isClosed_le continuous_const ?_
    fun_prop

/-- **Strong SDP duality for `gamma2Dual`** ([LeeShraibmanSpalek2008]):
for every `W : Matrix X Y ℝ` and every `t > gamma2Dual W`, there exist nonnegative row/column
weights `p : X → ℝ`, `q : Y → ℝ` with `(∑ p + ∑ q) / 2 ≤ t` such that
`fromBlocks (diagonal p) (-W) (-Wᵀ) (diagonal q)` is positive semidefinite. -/
theorem exists_posSemidef_of_gamma2Dual_lt {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (W : Matrix X Y ℝ) {t : ℝ} (ht : gamma2Dual W < t) :
    ∃ (p : X → ℝ) (q : Y → ℝ), (∀ x, 0 ≤ p x) ∧ (∀ y, 0 ≤ q y) ∧
      (∑ x : X, p x) + (∑ y : Y, q y) ≤ 2 * t ∧
      (Matrix.fromBlocks (Matrix.diagonal p) (-W) (-Wᵀ) (Matrix.diagonal q)).PosSemidef := by
  classical
  have ht_pos : 0 < t := lt_of_le_of_lt (gamma2Dual_nonneg W) ht
  let N := X ⊕ Y
  let E := EuclideanSpace ℝ (N × N)
  let BW : Matrix N N ℝ := Matrix.fromBlocks 0 W Wᵀ 0
  let PSD : Set E := {v : E | (toMat v).PosSemidef}
  let DSimp : Set E := {v : E | ∃ d : N → ℝ, (∀ i, 0 ≤ d i) ∧ (∑ i : N, d i ≤ 2 * t) ∧
    v = fromMat (Matrix.diagonal d)}
  let C : Set E := DSimp + (-PSD)
  -- Check that `fromMat BW ∈ C`, by contradiction via `geometric_hahn_banach_closed_point`.
  have hmem : fromMat BW ∈ C := by
    by_contra hnot
    have hPSD_conv : Convex ℝ PSD := by
      intro x hx y hy a b ha hb _
      change (toMat (a • x + b • y)).PosSemidef
      have hrew : toMat (a • x + b • y) = a • toMat x + b • toMat y := by ext i j; rfl
      rw [hrew]
      exact (hx.smul ha).add (hy.smul hb)
    have hDSimp_conv : Convex ℝ DSimp := by
      rintro _ ⟨d₁, hd₁0, hd₁s, rfl⟩ _ ⟨d₂, hd₂0, hd₂s, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * d₁ i + b * d₂ i,
        fun i => add_nonneg (mul_nonneg ha (hd₁0 i)) (mul_nonneg hb (hd₂0 i)), ?_, ?_⟩
      · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        nlinarith
      · ext ⟨i, j⟩
        change a * Matrix.diagonal d₁ i j + b * Matrix.diagonal d₂ i j =
          Matrix.diagonal (fun k => a * d₁ k + b * d₂ k) i j
        simp only [Matrix.diagonal_apply]
        split_ifs <;> ring
    have hC_conv : Convex ℝ C := hDSimp_conv.add hPSD_conv.neg
    have hDSimp_compact : IsCompact DSimp := by
      let S : Set (N → ℝ) := {d : N → ℝ | (∀ i, 0 ≤ d i) ∧ ∑ i : N, d i ≤ 2 * t}
      have hS_closed : IsClosed S := by
        have h1 : IsClosed {d : N → ℝ | ∀ i, 0 ≤ d i} := by
          simpa [Set.ofPred_forall] using
            isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
        have h2 : IsClosed {d : N → ℝ | ∑ i : N, d i ≤ 2 * t} :=
          isClosed_le (by fun_prop) continuous_const
        exact h1.inter h2
      have hS_bdd : Bornology.IsBounded S := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : N → ℝ)]
        refine ⟨2 * t, fun d hd => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
        intro i
        rw [Real.norm_eq_abs, abs_of_nonneg (hd.1 i)]
        exact (single_le_sum (fun j _ => hd.1 j) (mem_univ i)).trans hd.2
      have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
      let φ : (N → ℝ) → E := fun d => fromMat (Matrix.diagonal d)
      have hφ_cont : Continuous φ := by
        refine (PiLp.continuous_toLp 2 (fun _ : N × N => ℝ)).comp ?_
        refine continuous_pi fun ⟨i, j⟩ => ?_
        by_cases hij : i = j
        · subst hij; simpa [Matrix.diagonal_apply] using continuous_apply i
        · simpa [Matrix.diagonal_apply, hij] using continuous_const
      have himg : DSimp = φ '' S := by
        ext v
        simp only [DSimp, S, φ, Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨d, h1, h2, rfl⟩; exact ⟨d, ⟨h1, h2⟩, rfl⟩
        · rintro ⟨d, ⟨h1, h2⟩, rfl⟩; exact ⟨d, h1, h2, rfl⟩
      rw [himg]
      exact hS_comp.image hφ_cont
    have hC_closed : IsClosed C :=
      (isClosed_posSemidef_set.neg).add_left_of_isCompact hDSimp_compact
    obtain ⟨L, s, hLC, hs_lt⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed hnot
    let H₀ : Matrix N N ℝ := toMat ((InnerProductSpace.toDual ℝ E).symm L)
    let H : Matrix N N ℝ := (1 / 2 : ℝ) • (H₀ + H₀ᵀ)
    have hH_sym : H.IsSymm := by
      ext i j; simp only [H, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]; ring
    have hL_sym : ∀ S : Matrix N N ℝ, S.IsSymm →
        L (fromMat S) = ∑ i : N, ∑ j : N, H i j * S i j := by
      intro S hS
      have h1 : L (fromMat S) = ∑ i : N, ∑ j : N, H₀ i j * S i j := by
        rw [← InnerProductSpace.toDual_symm_apply,
          ← fromMat_toMat ((InnerProductSpace.toDual ℝ E).symm L), inner_fromMat]
      have h2 : ∑ i : N, ∑ j : N, H₀ j i * S i j = ∑ i : N, ∑ j : N, H₀ i j * S i j := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        have hij := congrFun (congrFun hS j) i
        simp only [Matrix.transpose_apply] at hij
        rw [hij]
      have h3 : ∑ i : N, ∑ j : N, H i j * S i j =
          (1 / 2 : ℝ) * (∑ i : N, ∑ j : N, H₀ i j * S i j + ∑ i : N, ∑ j : N, H₀ j i * S i j) := by
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun j _ => by
          simp only [H, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
          ring
      linarith
    have hs_pos : 0 < s := by
      have h0D : (0 : E) ∈ DSimp :=
        ⟨0, fun _ => le_rfl, by simp [ht_pos.le], by ext ⟨i, j⟩; simp [fromMat]⟩
      have h0P : (0 : E) ∈ PSD := by
        change (toMat (0 : E)).PosSemidef
        have h0 : toMat (0 : E) = 0 := by ext i j; rfl
        rw [h0]; exact Matrix.PosSemidef.zero
      have h0C : (0 : E) ∈ C := by
        refine ⟨0, h0D, 0, ?_, by simp⟩
        simpa using h0P
      have h0L := hLC 0 h0C
      rwa [map_zero] at h0L
    have hH_psd : H.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hH_sym, fun z => ?_⟩
      by_contra hneg
      push Not at hneg
      let Mz : Matrix N N ℝ := Matrix.of fun i j => z i * z j
      have hMz_sym : Mz.IsSymm := by
        ext i j; simp only [Mz, Matrix.transpose_apply, Matrix.of_apply]; ring
      have hMz_psd : Mz.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hMz_sym, fun u => ?_⟩
        have hrew : star u ⬝ᵥ (Mz *ᵥ u) = (∑ i : N, u i * z i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Mz, Matrix.of_apply, star_trivial, sq, sum_mul]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun j _ => by ring
        rw [hrew]; exact sq_nonneg _
      have hval : ∑ i : N, ∑ j : N, H i j * Mz i j = star z ⬝ᵥ (H *ᵥ z) := by
        simp only [dotProduct, Matrix.mulVec, Mz, Matrix.of_apply, star_trivial, mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      have hq_neg : ∑ i : N, ∑ j : N, H i j * Mz i j < 0 := hval ▸ hneg
      let r : ℝ := s / (-(∑ i : N, ∑ j : N, H i j * Mz i j))
      have hr_nn : 0 ≤ r := (div_pos hs_pos (by linarith)).le
      have hmemP : fromMat (r • Mz) ∈ PSD := by
        change (toMat (fromMat (r • Mz))).PosSemidef
        rw [toMat_fromMat]; exact hMz_psd.smul hr_nn
      have h0D : (0 : E) ∈ DSimp :=
        ⟨0, fun _ => le_rfl, by simp [ht_pos.le], by ext ⟨i, j⟩; simp [fromMat]⟩
      have hmemC : -fromMat (r • Mz) ∈ C := by
        refine ⟨0, h0D, -fromMat (r • Mz), by simpa using hmemP, by simp⟩
      have hlt := hLC _ hmemC
      rw [map_neg, hL_sym (r • Mz) (by ext i j; simp [hMz_sym.apply])] at hlt
      have hsm : ∑ i : N, ∑ j : N, H i j * (r • Mz) i j =
          r * ∑ i : N, ∑ j : N, H i j * Mz i j := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
      rw [hsm] at hlt
      have hcalc : -(r * ∑ i : N, ∑ j : N, H i j * Mz i j) = s := by
        dsimp only [r]
        have hne : ∑ i : N, ∑ j : N, H i j * Mz i j ≠ 0 := hq_neg.ne
        rw [div_neg, neg_mul, neg_neg, div_mul_cancel₀ _ hne]
      linarith
    have hH_diag (i : N) : 2 * t * H i i < s := by
      let d : N → ℝ := fun j => if j = i then 2 * t else 0
      have hdD : fromMat (Matrix.diagonal d) ∈ DSimp := by
        refine ⟨d, fun j => by dsimp only [d]; split_ifs <;> linarith, ?_, rfl⟩
        simp [d]
      have h0P : (0 : E) ∈ PSD := by
        change (toMat (0 : E)).PosSemidef
        have h0 : toMat (0 : E) = 0 := by ext a b; rfl
        rw [h0]; exact Matrix.PosSemidef.zero
      have hmemC : fromMat (Matrix.diagonal d) ∈ C :=
        ⟨fromMat (Matrix.diagonal d), hdD, 0, by simpa using h0P, by simp⟩
      have hlt := hLC _ hmemC
      rw [hL_sym (Matrix.diagonal d) (Matrix.isSymm_diagonal d)] at hlt
      have hval : ∑ a : N, ∑ b : N, H a b * Matrix.diagonal d a b = 2 * t * H i i := by
        simp only [Matrix.diagonal_apply, d]
        simp [mul_comm]
      linarith
    -- Rescale `G := (2 * t / s) • H`, which gives a unit factorization beating `gamma2Dual W`.
    let G : Matrix N N ℝ := (2 * t / s) • H
    have hscale_pos : 0 < 2 * t / s := div_pos (by linarith) hs_pos
    have hG_psd : G.PosSemidef := hH_psd.smul hscale_pos.le
    have hG_diag : ∀ i : N, G i i ≤ 1 := fun i => by
      simp only [G, Matrix.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_le_one hs_pos]
      exact (hH_diag i).le
    let F : Matrix X Y ℝ := Matrix.of fun x y => G (Sum.inl x) (Sum.inr y)
    have hF : HasFactorNorm 1 F :=
      (hasFactorNorm_one_iff_exists_posSemidef F).mpr ⟨G, hG_psd, hG_diag, fun _ _ => rfl⟩
    have hBW_sym : BW.IsSymm := by
      ext (x | y) (x' | y') <;> simp [BW]
    have hL_BW := hL_sym BW hBW_sym
    have hinner_BW : ∑ i : N, ∑ j : N, H i j * BW i j =
        2 * ∑ x : X, ∑ y : Y, W x y * H (Sum.inl x) (Sum.inr y) := by
      rw [Fintype.sum_sum_type]
      have h1 : ∑ x : X, ∑ j : N, H (Sum.inl x) j * BW (Sum.inl x) j =
          ∑ x : X, ∑ y : Y, W x y * H (Sum.inl x) (Sum.inr y) := by
        refine sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_sum_type]
        simp only [BW, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
          mul_zero, sum_const_zero, zero_add]
        exact sum_congr rfl fun y _ => mul_comm _ _
      have h2 : ∑ y : Y, ∑ j : N, H (Sum.inr y) j * BW (Sum.inr y) j =
          ∑ x : X, ∑ y : Y, W x y * H (Sum.inl x) (Sum.inr y) := by
        have hswap : ∑ y : Y, ∑ j : N, H (Sum.inr y) j * BW (Sum.inr y) j =
            ∑ y : Y, ∑ x : X, W x y * H (Sum.inl x) (Sum.inr y) := by
          refine sum_congr rfl fun y _ => ?_
          rw [Fintype.sum_sum_type]
          simp only [BW, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
            mul_zero, sum_const_zero, add_zero, Matrix.transpose_apply]
          refine sum_congr rfl fun x _ => ?_
          have hsym := congrFun (congrFun hH_sym (Sum.inl x)) (Sum.inr y)
          simp only [Matrix.transpose_apply] at hsym
          rw [hsym, mul_comm]
        rw [hswap, sum_comm]
      linarith
    have hWF : ∑ x : X, ∑ y : Y, W x y * F x y =
        (t / s) * ∑ i : N, ∑ j : N, H i j * BW i j := by
      rw [hinner_BW]
      have hpull : ∑ x : X, ∑ y : Y, W x y * F x y =
          (2 * t / s) * ∑ x : X, ∑ y : Y, W x y * H (Sum.inl x) (Sum.inr y) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => by
          simp only [F, G, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hpull]; ring
    have hgt : t < ∑ x : X, ∑ y : Y, W x y * F x y := by
      rw [hWF, ← hL_BW]
      have hmul := mul_lt_mul_of_pos_left hs_lt (div_pos ht_pos hs_pos)
      rwa [div_mul_cancel₀ _ hs_pos.ne'] at hmul
    have hle := (le_abs_self _).trans (abs_sum_mul_le_gamma2Dual W hF)
    linarith
  -- Extract `d = Sum.elim p q` from `fromMat BW ∈ DSimp + (-PSD)`.
  rcases hmem with ⟨vD, ⟨d, hd0, hds, rfl⟩, vM, hvM, hsum_eq⟩
  refine ⟨fun x => d (Sum.inl x), fun y => d (Sum.inr y),
    fun x => hd0 (Sum.inl x), fun y => hd0 (Sum.inr y),
    by rw [← Fintype.sum_sum_type]; exact hds, ?_⟩
  have hM_psd : (toMat (-vM)).PosSemidef := by
    simpa [PSD] using hvM
  have hM_eq : Matrix.fromBlocks (Matrix.diagonal (fun x => d (Sum.inl x))) (-W) (-Wᵀ)
      (Matrix.diagonal (fun y => d (Sum.inr y))) = toMat (-vM) := by
    have hdiff : -vM = fromMat (Matrix.diagonal d - BW) := by
      have h1 : vM = fromMat BW - fromMat (Matrix.diagonal d) := eq_sub_of_add_eq' hsum_eq
      rw [h1, neg_sub]
      ext ⟨i, j⟩
      rfl
    rw [hdiff, toMat_fromMat]
    ext (x | y) (x' | y')
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, BW, Matrix.zero_apply, sub_zero,
        Matrix.diagonal_apply]
      by_cases h : x = x'
      · simp [h]
      · have hne : (Sum.inl x : X ⊕ Y) ≠ Sum.inl x' := fun heq => h (Sum.inl.inj heq)
        simp [h, hne]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.sub_apply, BW, Matrix.diagonal_apply,
        reduceCtorEq, ↓reduceIte, zero_sub, Matrix.neg_apply]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.sub_apply, BW, Matrix.diagonal_apply,
        reduceCtorEq, ↓reduceIte, zero_sub, Matrix.neg_apply]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, BW, Matrix.zero_apply, sub_zero,
        Matrix.diagonal_apply]
      by_cases h : y = y'
      · simp [h]
      · have hne : (Sum.inr y : X ⊕ Y) ≠ Sum.inr y' := fun heq => h (Sum.inr.inj heq)
        simp [h, hne]
  rw [hM_eq]
  exact hM_psd

/-- Helper: any PSD block witness `fromBlocks (diagonal p) (-W) (-Wᵀ) (diagonal q) ≽ 0` yields for
every `ε > 0` a rescaled real contraction `C` (`‖C‖ ≤ 1`) with `W = diag(√(p+ε)) C diag(√(q+ε))`. -/
private theorem posSemidef_to_contraction {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (W : Matrix X Y ℝ) (p : X → ℝ) (q : Y → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ y, 0 ≤ q y)
    (hpsd : (Matrix.fromBlocks (Matrix.diagonal p) (-W) (-Wᵀ) (Matrix.diagonal q)).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    let a : X → ℝ := fun x => Real.sqrt (p x + ε)
    let b : Y → ℝ := fun y => Real.sqrt (q y + ε)
    let C : Matrix X Y ℝ := Matrix.of fun x y => W x y / (a x * b y)
    (∀ x y, W x y = a x * b y * C x y) ∧ ‖C‖ ≤ 1 := by
  intro a b C
  have ha_pos (x : X) : 0 < a x := Real.sqrt_pos.mpr (by linarith [hp0 x])
  have hb_pos (y : Y) : 0 < b y := Real.sqrt_pos.mpr (by linarith [hq0 y])
  refine ⟨fun x y => ?_, ?_⟩
  · simp only [C, Matrix.of_apply]
    field_simp [(ha_pos x).ne', (hb_pos y).ne']
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
    rw [one_mul]
    let η : X → ℝ := fun x => (C *ᵥ ξ.ofLp) x
    let z : X ⊕ Y → ℝ := Sum.elim (fun x => η x / a x) (fun y => ξ.ofLp y / b y)
    have hq_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 z
    have hquad :
        star z ⬝ᵥ ((Matrix.fromBlocks (Matrix.diagonal p) (-W) (-Wᵀ)
          (Matrix.diagonal q)) *ᵥ z) =
        (∑ x : X, p x * (η x / a x) ^ 2) + (∑ y : Y, q y * (ξ.ofLp y / b y) ^ 2) -
          2 * ∑ x : X, η x ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, star_trivial,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, Matrix.neg_apply,
        Matrix.transpose_apply, z, Sum.elim_inl, Sum.elim_inr]
      have hdiagX :
          ∑ x : X, (η x / a x) * (∑ x' : X, (if x = x' then p x else 0) * (η x' / a x')) =
            ∑ x : X, p x * (η x / a x) ^ 2 := by
        refine sum_congr rfl fun x _ => ?_
        simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]; ring
      have hdiagY :
          ∑ y : Y, (ξ.ofLp y / b y) * (∑ y' : Y, (if y = y' then q y else 0) * (ξ.ofLp y' / b y')) =
            ∑ y : Y, q y * (ξ.ofLp y / b y) ^ 2 := by
        refine sum_congr rfl fun y _ => ?_
        simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]; ring
      have hcross1 :
          ∑ x : X, (η x / a x) * (∑ y : Y, -W x y * (ξ.ofLp y / b y)) =
            -∑ x : X, η x ^ 2 := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun x _ => ?_
        have hη : η x = ∑ y : Y, (W x y / (a x * b y)) * ξ.ofLp y := rfl
        calc (η x / a x) * (∑ y : Y, -W x y * (ξ.ofLp y / b y))
            = -(η x * ∑ y : Y, (W x y / (a x * b y)) * ξ.ofLp y) := by
                rw [mul_sum, mul_sum, ← sum_neg_distrib]
                refine sum_congr rfl fun y _ => by field_simp [(ha_pos x).ne', (hb_pos y).ne']
          _ = -η x ^ 2 := by rw [← hη, sq]
      have hcross2 :
          ∑ y : Y, (ξ.ofLp y / b y) * (∑ x : X, -W x y * (η x / a x)) =
            -∑ x : X, η x ^ 2 := by
        have hswap :
            ∑ y : Y, (ξ.ofLp y / b y) * (∑ x : X, -W x y * (η x / a x)) =
              ∑ x : X, (η x / a x) * (∑ y : Y, -W x y * (ξ.ofLp y / b y)) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
        rw [hswap, hcross1]
      have hsplit1 :
          ∑ x : X, (η x / a x) *
            ((∑ x' : X, (if x = x' then p x else 0) * (η x' / a x')) +
              ∑ y : Y, -W x y * (ξ.ofLp y / b y)) =
          (∑ x : X, p x * (η x / a x) ^ 2) + (-∑ x : X, η x ^ 2) := by
        simp_rw [mul_add, sum_add_distrib, hdiagX, hcross1]
      have hsplit2 :
          ∑ y : Y, (ξ.ofLp y / b y) *
            ((∑ x : X, -W x y * (η x / a x)) +
              ∑ y' : Y, (if y = y' then q y else 0) * (ξ.ofLp y' / b y')) =
          (-∑ x : X, η x ^ 2) + (∑ y : Y, q y * (ξ.ofLp y / b y) ^ 2) := by
        simp_rw [mul_add, sum_add_distrib, hdiagY, hcross2]
      linarith
    rw [hquad] at hq_nn
    have hX_le : ∑ x : X, p x * (η x / a x) ^ 2 ≤ ∑ x : X, η x ^ 2 := by
      refine sum_le_sum fun x _ => ?_
      have ha2 : a x ^ 2 = p x + ε := Real.sq_sqrt (by linarith [hp0 x])
      rw [div_pow, ha2]
      have hle : p x ≤ p x + ε := by linarith
      have hden : 0 < p x + ε := by linarith [hp0 x]
      calc p x * (η x ^ 2 / (p x + ε))
          ≤ (p x + ε) * (η x ^ 2 / (p x + ε)) :=
            mul_le_mul_of_nonneg_right hle (div_nonneg (sq_nonneg _) hden.le)
        _ = η x ^ 2 := mul_div_cancel₀ _ hden.ne'
    have hY_le : ∑ y : Y, q y * (ξ.ofLp y / b y) ^ 2 ≤ ∑ y : Y, ξ.ofLp y ^ 2 := by
      refine sum_le_sum fun y _ => ?_
      have hb2 : b y ^ 2 = q y + ε := Real.sq_sqrt (by linarith [hq0 y])
      rw [div_pow, hb2]
      have hle : q y ≤ q y + ε := by linarith
      have hden : 0 < q y + ε := by linarith [hq0 y]
      calc q y * (ξ.ofLp y ^ 2 / (q y + ε))
          ≤ (q y + ε) * (ξ.ofLp y ^ 2 / (q y + ε)) :=
            mul_le_mul_of_nonneg_right hle (div_nonneg (sq_nonneg _) hden.le)
        _ = ξ.ofLp y ^ 2 := mul_div_cancel₀ _ hden.ne'
    have hsq :
        ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap C) ξ‖ ^ 2 ≤
          ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have hcoord : ∀ x : X,
          (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap C) ξ).ofLp x =
            η x := fun _ => rfl
      simp_rw [hcoord]
      linarith
    nlinarith [norm_nonneg (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans
      LinearMap.toContinuousLinearMap C) ξ), norm_nonneg ξ]

/-- Exact tensor-product multiplicativity of `gamma2Dual` ([LeeShraibmanSpalek2008]):
`gamma2Dual (W₁ ⊗ₖ W₂) = gamma2Dual W₁ * gamma2Dual W₂`. -/
theorem gamma2Dual_kronecker {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (W₁ : Matrix X₁ Y₁ ℝ) (W₂ : Matrix X₂ Y₂ ℝ) :
    gamma2Dual (W₁ ⊗ₖ W₂) = gamma2Dual W₁ * gamma2Dual W₂ := by
  classical
  refine le_antisymm ?_ (gamma2Dual_mul_le_gamma2Dual_kronecker W₁ W₂)
  -- Prove `gamma2Dual (W₁ ⊗ₖ W₂) ≤ t₁ * t₂` for every `t₁ > gamma2Dual W₁`, `t₂ > gamma2Dual W₂`.
  have hstrict : ∀ t₁ t₂ : ℝ, gamma2Dual W₁ < t₁ → gamma2Dual W₂ < t₂ →
      gamma2Dual (W₁ ⊗ₖ W₂) ≤ t₁ * t₂ := by
    intro t₁ t₂ ht₁ ht₂
    obtain ⟨p₁, q₁, hp₁, hq₁, hs₁, hpsd₁⟩ := exists_posSemidef_of_gamma2Dual_lt W₁ ht₁
    obtain ⟨p₂, q₂, hp₂, hq₂, hs₂, hpsd₂⟩ := exists_posSemidef_of_gamma2Dual_lt W₂ ht₂
    have ht₁_pos : 0 < t₁ := lt_of_le_of_lt (gamma2Dual_nonneg W₁) ht₁
    have ht₂_pos : 0 < t₂ := lt_of_le_of_lt (gamma2Dual_nonneg W₂) ht₂
    have heps : ∀ ε : ℝ, 0 < ε →
        gamma2Dual (W₁ ⊗ₖ W₂) ≤
          (t₁ + (Fintype.card X₁ + Fintype.card Y₁ : ℝ) * ε / 2) *
          (t₂ + (Fintype.card X₂ + Fintype.card Y₂ : ℝ) * ε / 2) := by
      intro ε hε
      obtain ⟨hW₁_eq, hC₁_le⟩ := posSemidef_to_contraction W₁ p₁ q₁ hp₁ hq₁ hpsd₁ hε
      obtain ⟨hW₂_eq, hC₂_le⟩ := posSemidef_to_contraction W₂ p₂ q₂ hp₂ hq₂ hpsd₂ hε
      let a₁ : X₁ → ℝ := fun x => Real.sqrt (p₁ x + ε)
      let b₁ : Y₁ → ℝ := fun y => Real.sqrt (q₁ y + ε)
      let C₁ : Matrix X₁ Y₁ ℝ := Matrix.of fun x y => W₁ x y / (a₁ x * b₁ y)
      let a₂ : X₂ → ℝ := fun x => Real.sqrt (p₂ x + ε)
      let b₂ : Y₂ → ℝ := fun y => Real.sqrt (q₂ y + ε)
      let C₂ : Matrix X₂ Y₂ ℝ := Matrix.of fun x y => W₂ x y / (a₂ x * b₂ y)
      have hkron_eq : W₁ ⊗ₖ W₂ =
          Matrix.of fun (x : X₁ × X₂) (y : Y₁ × Y₂) =>
            (a₁ x.1 * a₂ x.2) * (b₁ y.1 * b₂ y.2) * (C₁ ⊗ₖ C₂) x y := by
        ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.of_apply]
        have h1 := hW₁_eq x₁ y₁
        have h2 := hW₂_eq x₂ y₂
        dsimp only [a₁, b₁, C₁, a₂, b₂, C₂] at h1 h2 ⊢
        rw [h1, h2]
        ring
      have hC_norm : ‖C₁ ⊗ₖ C₂‖ ≤ 1 := by
        calc ‖C₁ ⊗ₖ C₂‖ ≤ ‖C₁‖ * ‖C₂‖ := l2_opNorm_kronecker_le C₁ C₂
          _ ≤ 1 * 1 := mul_le_mul hC₁_le hC₂_le (norm_nonneg C₂) zero_le_one
          _ = 1 := one_mul 1
      have hspec := gamma2Dual_weighted_le_l2_opNorm
        (fun x : X₁ × X₂ => a₁ x.1 * a₂ x.2) (fun y : Y₁ × Y₂ => b₁ y.1 * b₂ y.2) (C₁ ⊗ₖ C₂)
      rw [← hkron_eq] at hspec
      have hA_sq : ∑ x : X₁ × X₂, (a₁ x.1 * a₂ x.2) ^ 2 =
          (∑ x₁ : X₁, (p₁ x₁ + ε)) * (∑ x₂ : X₂, (p₂ x₂ + ε)) := by
        rw [Fintype.sum_prod_type, sum_mul]
        refine sum_congr rfl fun x₁ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x₂ _ => ?_
        rw [mul_pow, Real.sq_sqrt (by linarith [hp₁ x₁]), Real.sq_sqrt (by linarith [hp₂ x₂])]
      have hB_sq : ∑ y : Y₁ × Y₂, (b₁ y.1 * b₂ y.2) ^ 2 =
          (∑ y₁ : Y₁, (q₁ y₁ + ε)) * (∑ y₂ : Y₂, (q₂ y₂ + ε)) := by
        rw [Fintype.sum_prod_type, sum_mul]
        refine sum_congr rfl fun y₁ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y₂ _ => ?_
        rw [mul_pow, Real.sq_sqrt (by linarith [hq₁ y₁]), Real.sq_sqrt (by linarith [hq₂ y₂])]
      have hP₁ : 0 ≤ ∑ x₁ : X₁, (p₁ x₁ + ε) := sum_nonneg fun x _ => by linarith [hp₁ x]
      have hP₂ : 0 ≤ ∑ x₂ : X₂, (p₂ x₂ + ε) := sum_nonneg fun x _ => by linarith [hp₂ x]
      have hQ₁ : 0 ≤ ∑ y₁ : Y₁, (q₁ y₁ + ε) := sum_nonneg fun y _ => by linarith [hq₁ y]
      have hQ₂ : 0 ≤ ∑ y₂ : Y₂, (q₂ y₂ + ε) := sum_nonneg fun y _ => by linarith [hq₂ y]
      have hamgm₁ : Real.sqrt (∑ x₁ : X₁, (p₁ x₁ + ε)) * Real.sqrt (∑ y₁ : Y₁, (q₁ y₁ + ε)) ≤
          t₁ + (Fintype.card X₁ + Fintype.card Y₁ : ℝ) * ε / 2 := by
        have h1 : Real.sqrt (∑ x₁ : X₁, (p₁ x₁ + ε)) * Real.sqrt (∑ y₁ : Y₁, (q₁ y₁ + ε)) ≤
            ((∑ x₁ : X₁, (p₁ x₁ + ε)) + (∑ y₁ : Y₁, (q₁ y₁ + ε))) / 2 := by
          nlinarith [sq_nonneg (Real.sqrt (∑ x₁ : X₁, (p₁ x₁ + ε)) -
            Real.sqrt (∑ y₁ : Y₁, (q₁ y₁ + ε))),
            Real.sq_sqrt hP₁, Real.sq_sqrt hQ₁]
        have hsum1 : (∑ x₁ : X₁, (p₁ x₁ + ε)) + (∑ y₁ : Y₁, (q₁ y₁ + ε)) =
            (∑ x₁ : X₁, p₁ x₁) + (∑ y₁ : Y₁, q₁ y₁) +
              (Fintype.card X₁ + Fintype.card Y₁ : ℝ) * ε := by
          simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; ring
        linarith
      have hamgm₂ : Real.sqrt (∑ x₂ : X₂, (p₂ x₂ + ε)) * Real.sqrt (∑ y₂ : Y₂, (q₂ y₂ + ε)) ≤
          t₂ + (Fintype.card X₂ + Fintype.card Y₂ : ℝ) * ε / 2 := by
        have h2 : Real.sqrt (∑ x₂ : X₂, (p₂ x₂ + ε)) * Real.sqrt (∑ y₂ : Y₂, (q₂ y₂ + ε)) ≤
            ((∑ x₂ : X₂, (p₂ x₂ + ε)) + (∑ y₂ : Y₂, (q₂ y₂ + ε))) / 2 := by
          nlinarith [sq_nonneg (Real.sqrt (∑ x₂ : X₂, (p₂ x₂ + ε)) -
            Real.sqrt (∑ y₂ : Y₂, (q₂ y₂ + ε))),
            Real.sq_sqrt hP₂, Real.sq_sqrt hQ₂]
        have hsum2 : (∑ x₂ : X₂, (p₂ x₂ + ε)) + (∑ y₂ : Y₂, (q₂ y₂ + ε)) =
            (∑ x₂ : X₂, p₂ x₂) + (∑ y₂ : Y₂, q₂ y₂) +
              (Fintype.card X₂ + Fintype.card Y₂ : ℝ) * ε := by
          simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; ring
        linarith
      calc gamma2Dual (W₁ ⊗ₖ W₂)
          ≤ Real.sqrt (∑ x : X₁ × X₂, (a₁ x.1 * a₂ x.2) ^ 2) *
              Real.sqrt (∑ y : Y₁ × Y₂, (b₁ y.1 * b₂ y.2) ^ 2) * ‖C₁ ⊗ₖ C₂‖ := hspec
        _ ≤ Real.sqrt (∑ x : X₁ × X₂, (a₁ x.1 * a₂ x.2) ^ 2) *
              Real.sqrt (∑ y : Y₁ × Y₂, (b₁ y.1 * b₂ y.2) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hC_norm (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = (Real.sqrt (∑ x₁ : X₁, (p₁ x₁ + ε)) * Real.sqrt (∑ y₁ : Y₁, (q₁ y₁ + ε))) *
              (Real.sqrt (∑ x₂ : X₂, (p₂ x₂ + ε)) * Real.sqrt (∑ y₂ : Y₂, (q₂ y₂ + ε))) := by
            rw [mul_one, hA_sq, hB_sq, Real.sqrt_mul hP₁, Real.sqrt_mul hQ₁]; ring
        _ ≤ (t₁ + (Fintype.card X₁ + Fintype.card Y₁ : ℝ) * ε / 2) *
              (t₂ + (Fintype.card X₂ + Fintype.card Y₂ : ℝ) * ε / 2) :=
            mul_le_mul hamgm₁ hamgm₂
              (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
    -- Send `ε → 0⁺`.
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set c₁ : ℝ := (Fintype.card X₁ + Fintype.card Y₁ : ℝ) / 2
    set c₂ : ℝ := (Fintype.card X₂ + Fintype.card Y₂ : ℝ) / 2
    have hc₁ : 0 ≤ c₁ := by positivity
    have hc₂ : 0 ≤ c₂ := by positivity
    set K : ℝ := t₁ * c₂ + t₂ * c₁ + c₁ * c₂ + 1
    have hK : 0 < K := by positivity
    set ε := min 1 (δ / K)
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ hK)
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hεK : ε * K ≤ δ := (le_div_iff₀ hK).mp (min_le_right _ _)
    have h1 := heps ε hε_pos
    have hrew : (t₁ + (Fintype.card X₁ + Fintype.card Y₁ : ℝ) * ε / 2) *
        (t₂ + (Fintype.card X₂ + Fintype.card Y₂ : ℝ) * ε / 2) =
        t₁ * t₂ + ε * (t₁ * c₂ + t₂ * c₁) + ε ^ 2 * (c₁ * c₂) := by
      dsimp only [c₁, c₂]; ring
    rw [hrew] at h1
    have hsq_le : ε ^ 2 * (c₁ * c₂) ≤ ε * (c₁ * c₂) := by
      have hε_sq : ε ^ 2 ≤ ε := by nlinarith
      exact mul_le_mul_of_nonneg_right hε_sq (mul_nonneg hc₁ hc₂)
    nlinarith
  -- Send `t₁ → (gamma2Dual W₁)⁺` and `t₂ → (gamma2Dual W₂)⁺`.
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set M := gamma2Dual W₁ + gamma2Dual W₂ + 1
  have hM_pos : 0 < M := by linarith [gamma2Dual_nonneg W₁, gamma2Dual_nonneg W₂]
  set η := min 1 (δ / M)
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hδ hM_pos)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hηM : η * M ≤ δ := (le_div_iff₀ hM_pos).mp (min_le_right _ _)
  have h1 := hstrict (gamma2Dual W₁ + η) (gamma2Dual W₂ + η) (by linarith) (by linarith)
  nlinarith

/-- **Bipolar duality for `gamma2Norm`**: for every `A : Matrix X Y ℝ` and `0 < t < gamma2Norm A`,
there exists a dual matrix `W` with `gamma2Dual W ≤ 1` and `t < |∑ x, ∑ y, A x y * W x y|`. -/
theorem exists_gamma2Dual_le_one_lt_abs_sum {X Y : Type*} [Fintype X] [Fintype Y]
    (A : Matrix X Y ℝ) {t : ℝ} (ht0 : 0 < t) (ht : t < gamma2Norm A) :
    ∃ W : Matrix X Y ℝ, gamma2Dual W ≤ 1 ∧ t < |∑ x : X, ∑ y : Y, A x y * W x y| := by
  classical
  let E := EuclideanSpace ℝ (X × Y)
  let K : Set E := {v : E | HasFactorNorm 1 (toMat v)}
  have hK_conv : Convex ℝ K := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    change HasFactorNorm 1 (toMat (a • v₁ + b • v₂))
    have hrew : toMat (a • v₁ + b • v₂) = a • toMat v₁ + b • toMat v₂ := by ext x y; rfl
    rw [hrew]
    have hadd := (hv₁.smul a).add (hv₂.smul b)
    rwa [abs_of_nonneg ha, abs_of_nonneg hb, mul_one, mul_one, hab] at hadd
  have hK_compact : IsCompact K := by
    let N := X ⊕ Y
    let GSet : Set (EuclideanSpace ℝ (N × N)) :=
      {v | (toMat v).PosSemidef ∧ ∀ i : N, v.ofLp (i, i) ≤ 1}
    have hG_closed : IsClosed GSet := by
      have hG_eq : GSet = {v : EuclideanSpace ℝ (N × N) | (toMat v).PosSemidef} ∩
          ⋂ i : N, {v : EuclideanSpace ℝ (N × N) | v.ofLp (i, i) ≤ (1 : ℝ)} := by
        ext v; simp [GSet]
      rw [hG_eq]
      exact isClosed_posSemidef_set.inter
        (isClosed_iInter fun i : N =>
          isClosed_le (EuclideanSpace.proj (i, i)).continuous continuous_const)
    have hG_bdd : Bornology.IsBounded GSet := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (N × N))]
      refine ⟨Real.sqrt (Fintype.card (N × N) : ℝ), fun v hv => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hentry (i j : N) : |v.ofLp (i, j)| ≤ 1 := by
        have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hv.1).2
        have hsym : v.ofLp (j, i) = v.ofLp (i, j) := by
          have h := congrFun (congrFun hv.1.1 i) j
          simpa [toMat, Matrix.conjTranspose_apply] using h
        have hplus := hpsd (fun k => (if k = i then (1 : ℝ) else 0) + if k = j then 1 else 0)
        have hminus := hpsd (fun k => (if k = i then (1 : ℝ) else 0) - if k = j then 1 else 0)
        have heval (s : ℝ) :
            star (fun k => (if k = i then (1 : ℝ) else 0) + s * if k = j then 1 else 0) ⬝ᵥ
              (toMat v *ᵥ fun k => (if k = i then (1 : ℝ) else 0) + s * if k = j then 1 else 0) =
            v.ofLp (i, i) + s ^ 2 * v.ofLp (j, j) + 2 * s * v.ofLp (i, j) := by
          simp only [dotProduct, Matrix.mulVec, toMat, Matrix.of_apply, star_trivial,
            add_mul, mul_add, sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul]
          have hmul_sum (c : ℝ) (a : N) :
              ∑ k : N, (if k = a then c else 0) * v.ofLp (k, i) = c * v.ofLp (a, i) := by
            simp [ite_mul]
          have hmul_sum' (c : ℝ) (a : N) :
              ∑ k : N, (if k = a then c else 0) * v.ofLp (k, j) = c * v.ofLp (a, j) := by
            simp [ite_mul]
          simp only [mul_assoc, sum_ite_eq', mem_univ, ↓reduceIte, one_mul, mul_one, hsym]
          ring
        have hp1 : 0 ≤ v.ofLp (i, i) + 1 ^ 2 * v.ofLp (j, j) + 2 * 1 * v.ofLp (i, j) := by
          have hplus' : 0 ≤
              star (fun k => (if k = i then (1 : ℝ) else 0) + 1 * if k = j then 1 else 0) ⬝ᵥ
                (toMat v *ᵥ
                  fun k => (if k = i then (1 : ℝ) else 0) + 1 * if k = j then 1 else 0) := by
            simpa only [one_mul] using hplus
          exact (heval 1).symm.trans_ge hplus'
        have hm1 : 0 ≤ v.ofLp (i, i) + (-1) ^ 2 * v.ofLp (j, j) + 2 * (-1) * v.ofLp (i, j) := by
          have hsub : (fun k : N => (if k = i then (1 : ℝ) else 0) - if k = j then 1 else 0) =
              fun k => (if k = i then (1 : ℝ) else 0) + (-1 : ℝ) * if k = j then 1 else 0 := by
            funext k; ring
          rw [hsub] at hminus
          exact (heval (-1)).symm.trans_ge hminus
        have hi := hv.2 i
        have hj := hv.2 j
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (Fintype.card (N × N) : ℝ)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg _)]
        calc ∑ p : N × N, v.ofLp p ^ 2
            ≤ ∑ _p : N × N, (1 : ℝ) := sum_le_sum fun ⟨i, j⟩ _ => by
                have h := pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
                simpa [sq_abs] using h
          _ = (Fintype.card (N × N) : ℝ) := by simp
      nlinarith [norm_nonneg v, Real.sqrt_nonneg (Fintype.card (N × N) : ℝ)]
    have hG_comp : IsCompact GSet := Metric.isCompact_of_isClosed_isBounded hG_closed hG_bdd
    let proj : EuclideanSpace ℝ (N × N) → E := fun v =>
      WithLp.toLp 2 fun p : X × Y => v.ofLp (Sum.inl p.1, Sum.inr p.2)
    have hproj_cont : Continuous proj :=
      (PiLp.continuous_toLp 2 (fun _ : X × Y => ℝ)).comp
        (continuous_pi fun p => (EuclideanSpace.proj (Sum.inl p.1, Sum.inr p.2)).continuous)
    have himg : K = proj '' GSet := by
      ext v
      simp only [K, GSet, proj, Set.mem_ofPred_eq, Set.mem_image,
        hasFactorNorm_one_iff_exists_posSemidef]
      constructor
      · rintro ⟨G, hG, hdiag, hblock⟩
        refine ⟨fromMat G, ⟨by rw [toMat_fromMat]; exact hG, hdiag⟩, ?_⟩
        ext ⟨x, y⟩
        exact hblock x y
      · rintro ⟨w, ⟨hw_psd, hw_diag⟩, rfl⟩
        exact ⟨toMat w, hw_psd, hw_diag, fun _ _ => rfl⟩
    rw [himg]
    exact hG_comp.image hproj_cont
  have hnot : fromMat (t⁻¹ • A) ∉ K := by
    intro hmem
    change HasFactorNorm 1 (toMat (fromMat (t⁻¹ • A))) at hmem
    rw [toMat_fromMat] at hmem
    have htA : HasFactorNorm t A := by
      have h := hmem.smul t
      rwa [smul_inv_smul₀ ht0.ne', abs_of_pos ht0, mul_one] at h
    exact not_le_of_gt ht (gamma2Norm_le htA)
  obtain ⟨L, s, hLK, hs_lt⟩ := geometric_hahn_banach_closed_point hK_conv hK_compact.isClosed hnot
  let W₀ : Matrix X Y ℝ := toMat ((InnerProductSpace.toDual ℝ E).symm L)
  have hL_eq (M : Matrix X Y ℝ) : L (fromMat M) = ∑ x : X, ∑ y : Y, W₀ x y * M x y := by
    rw [← InnerProductSpace.toDual_symm_apply,
      ← fromMat_toMat ((InnerProductSpace.toDual ℝ E).symm L), inner_fromMat]
  have hs_pos : 0 < s := by
    have h0K : (0 : E) ∈ K := by
      change HasFactorNorm 1 (toMat (0 : E))
      have h0 : toMat (0 : E) = 0 := by ext x y; rfl
      rw [h0]; exact HasFactorNorm.zero.mono zero_le_one
    have h0L := hLK 0 h0K
    rwa [map_zero] at h0L
  have hdual_le : gamma2Dual W₀ ≤ s := by
    refine gamma2Dual_le fun F hF => ?_
    have h1 : ∑ x : X, ∑ y : Y, W₀ x y * F x y < s := by
      rw [← hL_eq F]
      exact hLK (fromMat F) (by change HasFactorNorm 1 (toMat (fromMat F)); rwa [toMat_fromMat])
    have h2 : ∑ x : X, ∑ y : Y, W₀ x y * (-F) x y < s := by
      rw [← hL_eq (-F)]
      exact hLK (fromMat (-F))
        (by change HasFactorNorm 1 (toMat (fromMat (-F))); rw [toMat_fromMat]; exact hF.neg)
    have hneg : ∑ x : X, ∑ y : Y, W₀ x y * (-F) x y = -(∑ x : X, ∑ y : Y, W₀ x y * F x y) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun y _ => by simp
    rw [abs_le]
    exact ⟨by linarith, h1.le⟩
  refine ⟨s⁻¹ • W₀, ?_, ?_⟩
  · rw [gamma2Dual_smul, abs_inv, abs_of_pos hs_pos, inv_mul_eq_div, div_le_one hs_pos]
    exact hdual_le
  · have hA_eq : ∑ x : X, ∑ y : Y, A x y * (s⁻¹ • W₀) x y =
        (t / s) * L (fromMat (t⁻¹ • A)) := by
      rw [hL_eq (t⁻¹ • A), mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => by
        simp only [Matrix.smul_apply, smul_eq_mul]
        field_simp [ht0.ne', hs_pos.ne']
    have hgt : t < ∑ x : X, ∑ y : Y, A x y * (s⁻¹ • W₀) x y := by
      rw [hA_eq]
      have hmul := mul_lt_mul_of_pos_left hs_lt (div_pos ht0 hs_pos)
      rwa [div_mul_cancel₀ _ hs_pos.ne'] at hmul
    exact hgt.trans_le (le_abs_self _)

/-- **Exact tensor-product multiplicativity of `gamma2Norm`** ([LeeShraibmanSpalek2008]):
for all real matrices `A : Matrix X₁ Y₁ ℝ` and `B : Matrix X₂ Y₂ ℝ` on finite index sets,
`gamma2Norm (A ⊗ₖ B) = gamma2Norm A * gamma2Norm B`. -/
theorem gamma2Norm_kronecker {X₁ Y₁ X₂ Y₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    (A : Matrix X₁ Y₁ ℝ) (B : Matrix X₂ Y₂ ℝ) :
    gamma2Norm (A ⊗ₖ B) = gamma2Norm A * gamma2Norm B := by
  have := Fintype.ofFinite X₁
  have := Fintype.ofFinite Y₁
  have := Fintype.ofFinite X₂
  have := Fintype.ofFinite Y₂
  refine le_antisymm (gamma2Norm_kronecker_le (exists_hasFactorNorm A) (exists_hasFactorNorm B)) ?_
  rcases (gamma2Norm_nonneg A).eq_or_lt with hA0 | hA_pos
  · rw [← hA0, zero_mul]; exact gamma2Norm_nonneg _
  rcases (gamma2Norm_nonneg B).eq_or_lt with hB0 | hB_pos
  · rw [← hB0, mul_zero]; exact gamma2Norm_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M := gamma2Norm A + gamma2Norm B + 1
  have hM_pos : 0 < M := by linarith
  set δ := min (min (gamma2Norm A / 2) (gamma2Norm B / 2)) (ε / M)
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (div_pos hε hM_pos)
  have ht₁_pos : 0 < gamma2Norm A - δ := by
    have : δ ≤ gamma2Norm A / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have ht₂_pos : 0 < gamma2Norm B - δ := by
    have : δ ≤ gamma2Norm B / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨W₁, hW₁_le, hW₁_gt⟩ := exists_gamma2Dual_le_one_lt_abs_sum A ht₁_pos (by linarith)
  obtain ⟨W₂, hW₂_le, hW₂_gt⟩ := exists_gamma2Dual_le_one_lt_abs_sum B ht₂_pos (by linarith)
  have hW_dual : gamma2Dual (W₁ ⊗ₖ W₂) ≤ 1 := by
    rw [gamma2Dual_kronecker]
    exact (mul_le_mul hW₁_le hW₂_le (gamma2Dual_nonneg W₂) zero_le_one).trans_eq (one_mul 1)
  have hsum :
      ∑ x : X₁ × X₂, ∑ y : Y₁ × Y₂, (W₁ ⊗ₖ W₂) x y * (A ⊗ₖ B) x y =
        (∑ x₁ : X₁, ∑ y₁ : Y₁, A x₁ y₁ * W₁ x₁ y₁) *
          (∑ x₂ : X₂, ∑ y₂ : Y₂, B x₂ y₂ * W₂ x₂ y₂) := by
    rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun x₁ _ => ?_
    rw [mul_sum]
    have hinner (x₂ : X₂) :
        ∑ y : Y₁ × Y₂, (W₁ ⊗ₖ W₂) (x₁, x₂) y * (A ⊗ₖ B) (x₁, x₂) y =
          (∑ y₁ : Y₁, A x₁ y₁ * W₁ x₁ y₁) * (∑ y₂ : Y₂, B x₂ y₂ * W₂ x₂ y₂) := by
      rw [Fintype.sum_prod_type, sum_mul]
      refine sum_congr rfl fun y₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y₂ _ => by simp only [Matrix.kroneckerMap_apply]; ring
    exact sum_congr rfl fun x₂ _ => hinner x₂
  have hle := abs_sum_mul_le_gamma2Norm_mul_gamma2Dual (W₁ ⊗ₖ W₂) (A ⊗ₖ B)
  rw [hsum, abs_mul] at hle
  have hprod : (gamma2Norm A - δ) * (gamma2Norm B - δ) ≤ gamma2Norm (A ⊗ₖ B) := by
    calc (gamma2Norm A - δ) * (gamma2Norm B - δ)
        ≤ |∑ x₁ : X₁, ∑ y₁ : Y₁, A x₁ y₁ * W₁ x₁ y₁| *
            |∑ x₂ : X₂, ∑ y₂ : Y₂, B x₂ y₂ * W₂ x₂ y₂| :=
          mul_le_mul hW₁_gt.le hW₂_gt.le ht₂_pos.le (abs_nonneg _)
      _ ≤ gamma2Norm (A ⊗ₖ B) * gamma2Dual (W₁ ⊗ₖ W₂) := hle
      _ ≤ gamma2Norm (A ⊗ₖ B) * 1 :=
          mul_le_mul_of_nonneg_left hW_dual (gamma2Norm_nonneg _)
      _ = gamma2Norm (A ⊗ₖ B) := mul_one _
  have hδM : δ * M ≤ ε := (le_div_iff₀ hM_pos).mp (min_le_right _ _)
  have hδ_le_M : δ * (gamma2Norm A + gamma2Norm B) ≤ δ * M := by nlinarith
  nlinarith [sq_nonneg δ]

/-! ### Section 4: `k`-Fold Tensor Products and Direct Product Theorem for Discrepancy -/

/-- The `k`-fold tensor product matrix `(x, y) ↦ ∏ i : Fin k, M i (x i) (y i)`. -/
@[expose] def tensorProdMat {X Y : Type*} {k : ℕ} (M : Fin k → Matrix X Y ℝ) :
    Matrix (Fin k → X) (Fin k → Y) ℝ :=
  Matrix.of fun x y => ∏ i : Fin k, M i (x i) (y i)

/-- The `k`-fold tensor power `A^{⊗k}` of a real matrix `A`. -/
@[expose] def tensorPow {X Y : Type*} (A : Matrix X Y ℝ) (k : ℕ) :
    Matrix (Fin k → X) (Fin k → Y) ℝ :=
  tensorProdMat fun _ : Fin k => A

/-- Exact `k`-fold multiplicativity of `gamma2Dual` on `tensorProdMat`. -/
theorem gamma2Dual_tensorProdMat {X Y : Type*} [Fintype X] [Fintype Y] :
    ∀ {k : ℕ} (M : Fin k → Matrix X Y ℝ),
      gamma2Dual (tensorProdMat M) = ∏ i : Fin k, gamma2Dual (M i)
  | 0, M => by
    have h1 : tensorProdMat M = Matrix.of fun _ _ => (1 : ℝ) := by
      ext x y; simp [tensorProdMat]
    rw [h1, Fin.prod_univ_zero]
    apply le_antisymm
    · refine (gamma2Dual_le_sum_abs _).trans ?_
      simp
    · have hF : HasFactorNorm 1 (Matrix.of fun (_ : Fin 0 → X) (_ : Fin 0 → Y) => (1 : ℝ)) := by
        simpa using HasFactorNorm.const (X := Fin 0 → X) (Y := Fin 0 → Y) (1 : ℝ)
      simpa using abs_sum_mul_le_gamma2Dual
        (Matrix.of fun (_ : Fin 0 → X) (_ : Fin 0 → Y) => (1 : ℝ)) hF
  | k + 1, M => by
    let eX : X × (Fin k → X) ≃ (Fin (k + 1) → X) := Fin.consEquiv (fun _ => X)
    let eY : Y × (Fin k → Y) ≃ (Fin (k + 1) → Y) := Fin.consEquiv (fun _ => Y)
    have hsub : (tensorProdMat M).submatrix eX eY =
        (M 0) ⊗ₖ tensorProdMat (fun i : Fin k => M i.succ) := by
      ext ⟨x₀, x'⟩ ⟨y₀, y'⟩
      simp [tensorProdMat, Matrix.kroneckerMap_apply, eX, eY, Fin.prod_univ_succ]
    rw [← gamma2Dual_submatrix_equiv (tensorProdMat M) eX eY, hsub, gamma2Dual_kronecker,
      gamma2Dual_tensorProdMat (fun i : Fin k => M i.succ), Fin.prod_univ_succ]

/-- Exact `k`-fold multiplicativity of `gamma2Dual` on `tensorPow`. -/
theorem gamma2Dual_tensorPow {X Y : Type*} [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) (k : ℕ) :
    gamma2Dual (tensorPow W k) = gamma2Dual W ^ k := by
  simp [tensorPow, gamma2Dual_tensorProdMat]

/-- Exact `k`-fold multiplicativity of `gamma2Norm` on `tensorProdMat`. -/
theorem gamma2Norm_tensorProdMat {X Y : Type*} [Finite X] [Finite Y] :
    ∀ {k : ℕ} (M : Fin k → Matrix X Y ℝ),
      gamma2Norm (tensorProdMat M) = ∏ i : Fin k, gamma2Norm (M i)
  | 0, M => by
    have h1 : tensorProdMat M = Matrix.of fun _ _ => (1 : ℝ) := by
      ext x y; simp [tensorProdMat]
    rw [h1, Fin.prod_univ_zero]
    apply le_antisymm
    · refine gamma2Norm_le ?_
      simpa using HasFactorNorm.const (X := Fin 0 → X) (Y := Fin 0 → Y) (1 : ℝ)
    · have h := abs_apply_le_gamma2Norm
        (exists_hasFactorNorm (Matrix.of fun (_ : Fin 0 → X) (_ : Fin 0 → Y) => (1 : ℝ)))
        Fin.elim0 Fin.elim0
      simpa using h
  | k + 1, M => by
    let eX : X × (Fin k → X) ≃ (Fin (k + 1) → X) := Fin.consEquiv (fun _ => X)
    let eY : Y × (Fin k → Y) ≃ (Fin (k + 1) → Y) := Fin.consEquiv (fun _ => Y)
    have hsub : (tensorProdMat M).submatrix eX eY =
        (M 0) ⊗ₖ tensorProdMat (fun i : Fin k => M i.succ) := by
      ext ⟨x₀, x'⟩ ⟨y₀, y'⟩
      simp [tensorProdMat, Matrix.kroneckerMap_apply, eX, eY, Fin.prod_univ_succ]
    rw [← gamma2Norm_submatrix_equiv (tensorProdMat M) eX eY, hsub, gamma2Norm_kronecker,
      gamma2Norm_tensorProdMat (fun i : Fin k => M i.succ), Fin.prod_univ_succ]

/-- Exact `k`-fold multiplicativity of `gamma2Norm` on `tensorPow`:
`gamma2Norm (tensorPow A k) = gamma2Norm A ^ k`. -/
theorem gamma2Norm_tensorPow {X Y : Type*} [Finite X] [Finite Y]
    (A : Matrix X Y ℝ) (k : ℕ) :
    gamma2Norm (tensorPow A k) = gamma2Norm A ^ k := by
  simp [tensorPow, gamma2Norm_tensorProdMat]

/-- Independent product of two finite input distributions `ν₁` and `ν₂`. -/
@[expose] noncomputable def pmfProd {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (ν₁ : PMF (X₁ × Y₁)) (ν₂ : PMF (X₂ × Y₂)) : PMF ((X₁ × X₂) × (Y₁ × Y₂)) :=
  PMF.ofFintype (fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ => ν₁ (x₁, y₁) * ν₂ (x₂, y₂)) <| by
    let e : ((X₁ × X₂) × (Y₁ × Y₂)) ≃ (X₁ × Y₁) × (X₂ × Y₂) :=
      { toFun := fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ => ((x₁, y₁), (x₂, y₂))
        invFun := fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ => ((x₁, x₂), (y₁, y₂))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    refine (Fintype.sum_equiv e _ (fun ⟨p₁, p₂⟩ => ν₁ p₁ * ν₂ p₂)
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)).trans ?_
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum]
    have h2 : ∑ b : X₂ × Y₂, ν₂ b = 1 := by simpa [tsum_fintype] using ν₂.tsum_coe
    have h1 : ∑ a : X₁ × Y₁, ν₁ a = 1 := by simpa [tsum_fintype] using ν₁.tsum_coe
    simp [h2, h1]

/-- `k`-fold independent product distribution `ν^{⊗k}` on `(Fin k → X) × (Fin k → Y)`. -/
@[expose] noncomputable def pmfPow {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (k : ℕ) : PMF ((Fin k → X) × (Fin k → Y)) :=
  PMF.ofFintype (fun q => ∏ i : Fin k, ν (q.1 i, q.2 i)) <| by
    let e : ((Fin k → X) × (Fin k → Y)) ≃ (Fin k → X × Y) :=
      { toFun := fun q i => (q.1 i, q.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e (fun q => ∏ i : Fin k, ν (q.1 i, q.2 i))
      (fun f => ∏ i : Fin k, ν (f i)) (fun _ => rfl), ← Fintype.prod_sum, Finset.prod_eq_one]
    intro _ _
    simpa [tsum_fintype] using ν.tsum_coe

theorem pmfPow_apply_toReal {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (k : ℕ) (x : Fin k → X) (y : Fin k → Y) :
    (pmfPow ν k (x, y)).toReal = ∏ i : Fin k, (ν (x i, y i)).toReal := by
  simp [pmfPow, ENNReal.toReal_prod]

/-- Parity of the coordinates of a Boolean vector `v : Fin k → Bool` belonging to `S`,
expressed as the Boolean-ring sum `∑ i ∈ S, v i`. -/
@[expose] def xorSubset {k : ℕ} (S : Finset (Fin k)) (v : Fin k → Bool) : Bool :=
  ∑ i ∈ S, v i

/-- The `k`-fold tuple direct product `f^k(x, y) := fun i => f (x i) (y i)`. -/
@[expose] def tuplePow {X Y : Type*} (f : X → Y → Bool) (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) : Fin k → Bool :=
  fun i => f (x i) (y i)

/-- The subset-parity product `f^{⊕S}(x, y) := ⨁_{i ∈ S} f (x i) (y i)`. -/
@[expose] def xorSubsetPow {X Y : Type*} (f : X → Y → Bool) {k : ℕ} (S : Finset (Fin k))
    (x : Fin k → X) (y : Fin k → Y) : Bool :=
  xorSubset S (tuplePow f k x y)

/-- The `k`-fold XOR direct product `f^{⊕k}(x, y) := ⨁_{i : Fin k} f (x i) (y i)`. -/
@[expose] def xorPow {X Y : Type*} (f : X → Y → Bool) (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) : Bool :=
  xorSubsetPow f Finset.univ x y

theorem signVal_xorSubset {k : ℕ} (S : Finset (Fin k)) (v : Fin k → Bool) :
    signVal (xorSubset S v) = ∏ i ∈ S, signVal (v i) :=
  BitString.signVal_sum S v

theorem signVal_xorSubsetPow {X Y : Type*} (f : X → Y → Bool) {k : ℕ} (S : Finset (Fin k))
    (x : Fin k → X) (y : Fin k → Y) :
    signVal (xorSubsetPow f S x y) = ∏ i ∈ S, signVal (f (x i) (y i)) :=
  signVal_xorSubset S (tuplePow f k x y)

theorem signVal_xorPow {X Y : Type*} (f : X → Y → Bool) (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) :
    signVal (xorPow f k x y) = ∏ i : Fin k, signVal (f (x i) (y i)) :=
  signVal_xorSubsetPow f Finset.univ x y

/-- **Direct product bound on `gamma2Dual` for any subset parity `xorSubsetPow f S`**. -/
theorem gamma2Dual_weightedSign_xorSubsetPow_le {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) {k : ℕ} (S : Finset (Fin k)) :
    gamma2Dual (weightedSign (pmfPow ν k) (xorSubsetPow f S)) ≤
      gamma2Dual (weightedSign ν f) ^ #S := by
  let M : Fin k → Matrix X Y ℝ := fun i =>
    if i ∈ S then weightedSign ν f else Matrix.of fun x y => (ν (x, y)).toReal
  have hmat : weightedSign (pmfPow ν k) (xorSubsetPow f S) = tensorProdMat M := by
    ext x y
    simp only [weightedSign, tensorProdMat, Matrix.of_apply, pmfPow_apply_toReal,
      signMatrix_apply_eq_signVal, signVal_xorSubsetPow]
    have hprod_ite : ∏ i : Fin k, (if i ∈ S then signVal (f (x i) (y i)) else 1) =
        ∏ i ∈ S, signVal (f (x i) (y i)) := by
      simp
    rw [← hprod_ite, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [M, hi, ↓reduceIte, weightedSign, Matrix.of_apply, signMatrix_apply_eq_signVal]
    · simp only [M, hi, ↓reduceIte, Matrix.of_apply, mul_one]
  rw [hmat, gamma2Dual_tensorProdMat]
  calc ∏ i : Fin k, gamma2Dual (M i)
      ≤ ∏ i : Fin k, if i ∈ S then gamma2Dual (weightedSign ν f) else 1 := by
        refine prod_le_prod₀ (fun i _ => gamma2Dual_nonneg _) fun i _ => ?_
        by_cases hi : i ∈ S
        · simp [M, hi]
        · simpa [M, hi] using gamma2Dual_probMatrix_le_one ν
    _ = gamma2Dual (weightedSign ν f) ^ #S := by
        simp

/-- **Multiplicative Direct Product Theorem for Discrepancy (subset-parity `γ₂*` form)**
[LeeShraibmanSpalek2008]. -/
theorem discrepancy_xorSubsetPow_le_gamma2Dual_pow {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) {k : ℕ} (S : Finset (Fin k)) :
    discrepancy (pmfPow ν k) (xorSubsetPow f S) ≤ gamma2Dual (weightedSign ν f) ^ #S :=
  (discrepancy_le_gamma2Dual_weightedSign _ _).trans
    (gamma2Dual_weightedSign_xorSubsetPow_le ν f S)

/-- **Multiplicative Direct Product Theorem for Discrepancy (`k`-fold XOR `γ₂*` form)**:
`discrepancy (pmfPow ν k) (xorPow f k) ≤ (gamma2Dual (weightedSign ν f)) ^ k`. -/
theorem discrepancy_xorPow_le_gamma2Dual_pow {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) (k : ℕ) :
    discrepancy (pmfPow ν k) (xorPow f k) ≤ gamma2Dual (weightedSign ν f) ^ k := by
  have h := discrepancy_xorSubsetPow_le_gamma2Dual_pow ν f (Finset.univ : Finset (Fin k))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- **Multiplicative Direct Product Theorem for Discrepancy (subset-parity Grothendieck form)**
[LeeShraibmanSpalek2008]:
`discrepancy (pmfPow ν k) (xorSubsetPow f S) ≤ (4 * krivineConstant * discrepancy ν f) ^ #S`. -/
theorem discrepancy_xorSubsetPow_le_mul_discrepancy_pow {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) {k : ℕ} (S : Finset (Fin k)) :
    discrepancy (pmfPow ν k) (xorSubsetPow f S) ≤
      (4 * Matrix.krivineConstant * discrepancy ν f) ^ #S :=
  (discrepancy_xorSubsetPow_le_gamma2Dual_pow ν f S).trans
    (pow_le_pow_left₀ (gamma2Dual_nonneg _)
      (gamma2Dual_weightedSign_le_four_mul_krivineConstant_mul_discrepancy ν f) _)

/-- **Multiplicative Direct Product Theorem for Discrepancy (`k`-fold XOR Grothendieck form)**
[LeeShraibmanSpalek2008]:
`discrepancy (pmfPow ν k) (xorPow f k) ≤ (4 * krivineConstant * discrepancy ν f) ^ k`. -/
theorem discrepancy_xorPow_le_mul_discrepancy_pow {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) (k : ℕ) :
    discrepancy (pmfPow ν k) (xorPow f k) ≤
      (4 * Matrix.krivineConstant * discrepancy ν f) ^ k := by
  have h := discrepancy_xorSubsetPow_le_mul_discrepancy_pow ν f (Finset.univ : Finset (Fin k))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Binary direct product for discrepancy:
`discrepancy (pmfProd ν₁ ν₂) (f₁ ⊕ f₂) ≤ (4 * K_G)² * discrepancy ν₁ f₁ * discrepancy ν₂ f₂`. -/
theorem discrepancy_xor_pmfProd_le {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (ν₁ : PMF (X₁ × Y₁)) (ν₂ : PMF (X₂ × Y₂))
    (f₁ : X₁ → Y₁ → Bool) (f₂ : X₂ → Y₂ → Bool) :
    discrepancy (pmfProd ν₁ ν₂) (fun x y => xor (f₁ x.1 y.1) (f₂ x.2 y.2)) ≤
      (4 * Matrix.krivineConstant * discrepancy ν₁ f₁) *
        (4 * Matrix.krivineConstant * discrepancy ν₂ f₂) := by
  have hmat : weightedSign (pmfProd ν₁ ν₂) (fun x y => xor (f₁ x.1 y.1) (f₂ x.2 y.2)) =
      weightedSign ν₁ f₁ ⊗ₖ weightedSign ν₂ f₂ := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [weightedSign, pmfProd, Matrix.of_apply, Matrix.kroneckerMap_apply,
      PMF.ofFintype_apply, ENNReal.toReal_mul, signMatrix_apply_eq_signVal]
    have hxor : signVal (xor (f₁ x₁ y₁) (f₂ x₂ y₂)) = signVal (f₁ x₁ y₁) * signVal (f₂ x₂ y₂) := by
      cases f₁ x₁ y₁ <;> cases f₂ x₂ y₂ <;> norm_num [signVal]
    rw [hxor]; ring
  calc discrepancy (pmfProd ν₁ ν₂) (fun x y => xor (f₁ x.1 y.1) (f₂ x.2 y.2))
      ≤ gamma2Dual (weightedSign (pmfProd ν₁ ν₂) (fun x y => xor (f₁ x.1 y.1) (f₂ x.2 y.2))) :=
        discrepancy_le_gamma2Dual_weightedSign _ _
    _ = gamma2Dual (weightedSign ν₁ f₁) * gamma2Dual (weightedSign ν₂ f₂) := by
        rw [hmat, gamma2Dual_kronecker]
    _ ≤ (4 * Matrix.krivineConstant * discrepancy ν₁ f₁) *
          (4 * Matrix.krivineConstant * discrepancy ν₂ f₂) :=
        mul_le_mul (gamma2Dual_weightedSign_le_four_mul_krivineConstant_mul_discrepancy ν₁ f₁)
          (gamma2Dual_weightedSign_le_four_mul_krivineConstant_mul_discrepancy ν₂ f₂)
          (gamma2Dual_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) Matrix.krivineConstant_pos.le)
            (discrepancy_nonneg (ν := ν₁) (f := f₁)))

/-! ### Section 5: Discrepancy-Method Strong Direct Product Theorem for Public-Coin Communication -/

/-- Exact Boolean Fourier indicator of equality on `Fin k → Bool`:
`∑ S, signVal (xorSubset S a) * signVal (xorSubset S b) = if a = b then 2 ^ k else 0`. -/
private theorem sum_signVal_xorSubset_mul {k : ℕ} (a b : Fin k → Bool) :
    ∑ S : Finset (Fin k), signVal (xorSubset S a) * signVal (xorSubset S b) =
      if a = b then (2 : ℝ) ^ k else 0 := by
  have h1 :
      ∑ S : Finset (Fin k), signVal (xorSubset S a) * signVal (xorSubset S b) =
        ∏ i : Fin k, (1 + signVal (a i) * signVal (b i)) := by
    calc ∑ S : Finset (Fin k), signVal (xorSubset S a) * signVal (xorSubset S b)
        = ∑ S : Finset (Fin k), ∏ i ∈ S, (signVal (a i) * signVal (b i)) :=
            sum_congr rfl fun S _ => by
              rw [signVal_xorSubset, signVal_xorSubset, ← prod_mul_distrib]
      _ = ∏ i : Fin k, (1 + signVal (a i) * signVal (b i)) := by
            simpa [Finset.powerset_univ] using
              (Finset.prod_one_add (f := fun i : Fin k => signVal (a i) * signVal (b i))
                Finset.univ).symm
  rw [h1]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, signVal_mul_self]
    norm_num
  · simp only [hab, ↓reduceIte]
    have hex : ∃ i : Fin k, a i ≠ b i := by
      by_contra h
      push Not at h
      exact hab (funext h)
    obtain ⟨i, hi⟩ := hex
    refine prod_eq_zero (mem_univ i) ?_
    cases ha : a i <;> cases hb : b i <;> simp_all [signVal]

/-- Elementary rational binomial lower-tail bound:
`(#{S : Finset (Fin k) | #S ≤ k / 4} : ℝ) / 2 ^ k ≤ (81 / 128 : ℝ) ^ (k / 4)`. -/
private theorem card_powerset_le_div_four_le (k : ℕ) :
    (#(Finset.univ.filter fun S : Finset (Fin k) => #S ≤ k / 4) : ℝ) / (2 : ℝ) ^ k ≤
      (81 / 128 : ℝ) ^ (k / 4) := by
  have hsum_all : ∑ S : Finset (Fin k), ((1 / 2 : ℝ) ^ #S) = (3 / 2 : ℝ) ^ k := by
    have h := (Finset.prod_one_add (f := fun _ : Fin k => (1 / 2 : ℝ)) Finset.univ).symm
    have h1 : ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, ∏ _i ∈ S, (1 / 2 : ℝ) =
        ∑ S : Finset (Fin k), (1 / 2 : ℝ) ^ #S := by
      rw [Finset.powerset_univ]
      exact sum_congr rfl fun S _ => by simp
    rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h
    exact h
  have htail :
      (#(Finset.univ.filter fun S : Finset (Fin k) => #S ≤ k / 4) : ℝ) ≤
        (2 : ℝ) ^ (k / 4) * (3 / 2 : ℝ) ^ k := by
    rw [← hsum_all, mul_sum]
    have hsub : Finset.univ.filter (fun S : Finset (Fin k) => #S ≤ k / 4) ⊆ Finset.univ :=
      filter_subset _ _
    calc (#(Finset.univ.filter fun S : Finset (Fin k) => #S ≤ k / 4) : ℝ)
        = ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin k) => #S ≤ k / 4), (1 : ℝ) := by simp
      _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => #S ≤ k / 4),
            (2 : ℝ) ^ (k / 4) * (1 / 2 : ℝ) ^ #S := by
          refine sum_le_sum fun S hS => ?_
          have hle : #S ≤ k / 4 := (mem_filter.mp hS).2
          have hpow : (2 : ℝ) ^ #S ≤ (2 : ℝ) ^ (k / 4) :=
            pow_le_pow_right₀ (by norm_num) hle
          rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact hpow
      _ ≤ ∑ S : Finset (Fin k), (2 : ℝ) ^ (k / 4) * (1 / 2 : ℝ) ^ #S :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hdiv :
      (#(Finset.univ.filter fun S : Finset (Fin k) => #S ≤ k / 4) : ℝ) / (2 : ℝ) ^ k ≤
        (2 : ℝ) ^ (k / 4) * (3 / 4 : ℝ) ^ k := by
    calc _ ≤ ((2 : ℝ) ^ (k / 4) * (3 / 2 : ℝ) ^ k) / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_right htail (by positivity)
      _ = (2 : ℝ) ^ (k / 4) * ((3 / 2 : ℝ) ^ k / (2 : ℝ) ^ k) := mul_div_assoc _ _ _
      _ = (2 : ℝ) ^ (k / 4) * ((3 / 2 : ℝ) / 2) ^ k := by rw [← div_pow]
      _ = (2 : ℝ) ^ (k / 4) * (3 / 4 : ℝ) ^ k := by norm_num
  have h4 : 4 * (k / 4) ≤ k := Nat.mul_div_le k 4
  have hpow34 : (3 / 4 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ (4 * (k / 4)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h4
  calc _ ≤ (2 : ℝ) ^ (k / 4) * (3 / 4 : ℝ) ^ k := hdiv
    _ ≤ (2 : ℝ) ^ (k / 4) * (3 / 4 : ℝ) ^ (4 * (k / 4)) :=
        mul_le_mul_of_nonneg_left hpow34 (by positivity)
    _ = (2 * (3 / 4 : ℝ) ^ 4) ^ (k / 4) := by rw [pow_mul, ← mul_pow]
    _ = (81 / 128 : ℝ) ^ (k / 4) := by norm_num

/-- **Deterministic distributional Strong Direct Product Theorem (`γ₂*` form)**
[LeeShraibmanSpalek2008]: any deterministic protocol `p` computing `tuplePow f k`
under the product distribution `pmfPow ν k` has success probability at most
`(81 / 128) ^ (k / 4) + 2 ^ p.depth * (gamma2Dual (weightedSign ν f)) ^ (k / 4 + 1)`. -/
theorem Protocol.successProb_tuplePow_le_gamma2Dual {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) (k : ℕ)
    (p : Protocol (Fin k → X) (Fin k → Y) (Fin k → Bool)) :
    1 - p.distributionalError (pmfPow ν k) (fun x y out => tuplePow f k x y = out) ≤
      (81 / 128 : ℝ) ^ (k / 4) +
        (2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) := by
  classical
  -- Express success probability `1 - err` as the average of subset-parity correlations.
  have hsucc_eq :
      1 - p.distributionalError (pmfPow ν k) (fun x y out => tuplePow f k x y = out) =
        ∑ x : Fin k → X, ∑ y : Fin k → Y,
          if tuplePow f k x y = p.run x y then (pmfPow ν k (x, y)).toReal else 0 := by
    rw [Protocol.distributionalError, PMF.errorProb_eq_sum,
      ← Probability.PMF.sum_toReal (pmfPow ν k), ← sum_sub_distrib, ← Fintype.sum_prod_type']
    refine sum_congr rfl fun q _ => ?_
    by_cases h : tuplePow f k q.1 q.2 = p.run q.1 q.2 <;> simp [h]
  have hf_exp :
      1 - p.distributionalError (pmfPow ν k) (fun x y out => tuplePow f k x y = out) =
        (1 / (2 : ℝ) ^ k) * ∑ S : Finset (Fin k),
          ∑ x : Fin k → X, ∑ y : Fin k → Y,
            (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
              signVal ((p.map (xorSubset S)).run x y) := by
    rw [hsucc_eq]
    have hpt (x : Fin k → X) (y : Fin k → Y) :
        (if tuplePow f k x y = p.run x y then (pmfPow ν k (x, y)).toReal else 0) =
          (1 / (2 : ℝ) ^ k) * ∑ S : Finset (Fin k),
            (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
              signVal ((p.map (xorSubset S)).run x y) := by
      have hpull :
          ∑ S : Finset (Fin k),
              (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
                signVal ((p.map (xorSubset S)).run x y) =
            (pmfPow ν k (x, y)).toReal *
              ∑ S : Finset (Fin k), signVal (xorSubset S (tuplePow f k x y)) *
                signVal (xorSubset S (p.run x y)) := by
        rw [mul_sum]
        refine sum_congr rfl fun S _ => by
          simp only [xorSubsetPow, Protocol.run_map]; ring
      rw [hpull, sum_signVal_xorSubset_mul]
      by_cases h : tuplePow f k x y = p.run x y
      · simp [h, mul_comm]
      · simp [h]
    simp_rw [hpt, ← mul_sum]
    congr 1
    calc ∑ x : Fin k → X, ∑ y : Fin k → Y, ∑ S : Finset (Fin k),
            (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
              signVal ((p.map (xorSubset S)).run x y)
        = ∑ x : Fin k → X, ∑ S : Finset (Fin k), ∑ y : Fin k → Y,
            (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
              signVal ((p.map (xorSubset S)).run x y) :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ S : Finset (Fin k), ∑ x : Fin k → X, ∑ y : Fin k → Y,
            (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
              signVal ((p.map (xorSubset S)).run x y) :=
          sum_comm
  rw [hf_exp]
  -- Split subsets into `#S ≤ k / 4` (bounded trivially by `1`) and `#S > k / 4` (bounded by disc).
  let Low := Finset.univ.filter fun S : Finset (Fin k) => #S ≤ k / 4
  let High := Finset.univ.filter fun S : Finset (Fin k) => ¬ (#S ≤ k / 4)
  have hsplit :
      ∑ S : Finset (Fin k),
          (∑ x : Fin k → X, ∑ y : Fin k → Y,
            (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
              signVal ((p.map (xorSubset S)).run x y)) =
        (∑ S ∈ Low, ∑ x : Fin k → X, ∑ y : Fin k → Y,
            (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
              signVal ((p.map (xorSubset S)).run x y)) +
        (∑ S ∈ High, ∑ x : Fin k → X, ∑ y : Fin k → Y,
            (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
              signVal ((p.map (xorSubset S)).run x y)) :=
    (sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin k) => #S ≤ k / 4) _).symm
  rw [hsplit, mul_add]
  have hlow :
      (1 / (2 : ℝ) ^ k) * ∑ S ∈ Low, ∑ x : Fin k → X, ∑ y : Fin k → Y,
          (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
            signVal ((p.map (xorSubset S)).run x y) ≤
        (81 / 128 : ℝ) ^ (k / 4) := by
    have htriv (S : Finset (Fin k)) :
        ∑ x : Fin k → X, ∑ y : Fin k → Y,
          (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
            signVal ((p.map (xorSubset S)).run x y) ≤ 1 := by
      refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans ?_)
      have h1 : ∑ x : Fin k → X, |∑ y : Fin k → Y,
            (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
              signVal ((p.map (xorSubset S)).run x y)| ≤
          ∑ x : Fin k → X, ∑ y : Fin k → Y, (pmfPow ν k (x, y)).toReal := by
        refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        simp only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_signVal, mul_one, le_rfl]
      exact h1.trans_eq (by rw [← Fintype.sum_prod_type', Probability.PMF.sum_toReal (pmfPow ν k)])
    have hsum_le : ∑ S ∈ Low, ∑ x : Fin k → X, ∑ y : Fin k → Y,
          (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
            signVal ((p.map (xorSubset S)).run x y) ≤ (#Low : ℝ) := by
      calc _ ≤ ∑ _S ∈ Low, (1 : ℝ) := sum_le_sum fun S _ => htriv S
        _ = (#Low : ℝ) := by simp
    calc _ ≤ (1 / (2 : ℝ) ^ k) * (#Low : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (#Low : ℝ) / (2 : ℝ) ^ k := by ring
      _ ≤ (81 / 128 : ℝ) ^ (k / 4) := card_powerset_le_div_four_le k
  have hhigh :
      (1 / (2 : ℝ) ^ k) * ∑ S ∈ High, ∑ x : Fin k → X, ∑ y : Fin k → Y,
          (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
            signVal ((p.map (xorSubset S)).run x y) ≤
        (2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) := by
    have hterm (S : Finset (Fin k)) (hS : S ∈ High) :
        ∑ x : Fin k → X, ∑ y : Fin k → Y,
            (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
              signVal ((p.map (xorSubset S)).run x y) ≤
          (2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) := by
      have hge : k / 4 + 1 ≤ #S := by
        have := (mem_filter.mp hS).2
        omega
      have hdisc := (le_abs_self _).trans
        ((p.map (xorSubset S)).abs_sum_mul_signVal_le (pmfPow ν k) (xorSubsetPow f S))
      rw [Protocol.leafCount_map] at hdisc
      have hleaves : (p.leafCount : ℝ) ≤ (2 : ℝ) ^ p.depth := by
        exact_mod_cast p.leafCount_le_two_pow_depth
      have hpow : gamma2Dual (weightedSign ν f) ^ #S ≤
          gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) :=
        pow_le_pow_of_le_one (gamma2Dual_nonneg _) (gamma2Dual_weightedSign_le_one ν f) hge
      calc _ ≤ (p.leafCount : ℝ) * discrepancy (pmfPow ν k) (xorSubsetPow f S) := hdisc
        _ ≤ (2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ #S :=
            mul_le_mul hleaves (discrepancy_xorSubsetPow_le_gamma2Dual_pow ν f S)
              discrepancy_nonneg (by positivity)
        _ ≤ (2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    have hcard_high : (#High : ℝ) ≤ (2 : ℝ) ^ k := by
      have h1 : #High ≤ Fintype.card (Finset (Fin k)) := card_le_univ High
      rw [Fintype.card_finset, Fintype.card_fin] at h1
      exact_mod_cast h1
    calc (1 / (2 : ℝ) ^ k) * ∑ S ∈ High, _
        ≤ (1 / (2 : ℝ) ^ k) * ∑ _S ∈ High,
            ((2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
      _ = ((#High : ℝ) / (2 : ℝ) ^ k) *
            ((2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1)) := by
          simp only [sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * ((2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1)) := by
          refine mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard_high) ?_
          exact mul_nonneg (by positivity) (pow_nonneg (gamma2Dual_nonneg _) _)
      _ = (2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) := one_mul _
  linarith

/-- **Public-coin Strong Direct Product Theorem (`γ₂*` form)** [LeeShraibmanSpalek2008]:
any depth-`≤ c` public-coin protocol computing `tuplePow f k` with worst-case error at most `1 - s`
(i.e. success probability at least `s` on every input) satisfies
`s ≤ (81 / 128) ^ (k / 4) + 2 ^ c * (gamma2Dual (weightedSign ν f)) ^ (k / 4 + 1)`
for every distribution `ν : PMF (X × Y)`. -/
theorem PublicCoin.Solves.successProb_tuplePow_le_gamma2Dual {X Y : Type*} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {k c : ℕ} {s : ℝ}
    {μ : PublicCoin (Fin k → X) (Fin k → Y) (Fin k → Bool)}
    (hsol : μ.Solves (1 - s) (fun x y out => tuplePow f k x y = out) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) (ν : PMF (X × Y)) :
    s ≤ (81 / 128 : ℝ) ^ (k / 4) +
      (2 : ℝ) ^ c * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) := by
  obtain ⟨p, hp_supp, hp_err⟩ := hsol.exists_distributionalError_le (pmfPow ν k)
    fun _ _ => ⟨trivial, trivial⟩
  have hp_depth : p.depth ≤ c := Nat.cast_le.mp ((PublicCoin.depth_le_depth hp_supp).trans hdepth)
  have h1 := p.successProb_tuplePow_le_gamma2Dual ν f k
  have h2 : (2 : ℝ) ^ p.depth ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) hp_depth
  have h3 : (2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) ≤
      (2 : ℝ) ^ c * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) :=
    mul_le_mul_of_nonneg_right h2 (pow_nonneg (gamma2Dual_nonneg _) _)
  linarith

/-- **Public-coin Strong Direct Product Theorem (discrepancy form)** [LeeShraibmanSpalek2008]:
any depth-`≤ c` public-coin protocol computing `tuplePow f k` with error at most `1 - s` on every
input satisfies
`s ≤ (81 / 128) ^ (k / 4) + 2 ^ c * (4 * krivineConstant * discrepancy ν f) ^ (k / 4 + 1)`. -/
theorem PublicCoin.Solves.successProb_tuplePow_le_discrepancy {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {k c : ℕ} {s : ℝ}
    {μ : PublicCoin (Fin k → X) (Fin k → Y) (Fin k → Bool)}
    (hsol : μ.Solves (1 - s) (fun x y out => tuplePow f k x y = out) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) (ν : PMF (X × Y)) :
    s ≤ (81 / 128 : ℝ) ^ (k / 4) +
      (2 : ℝ) ^ c * (4 * Matrix.krivineConstant * discrepancy ν f) ^ (k / 4 + 1) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  exact (hsol.successProb_tuplePow_le_gamma2Dual hdepth ν).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (gamma2Dual_nonneg _)
        (gamma2Dual_weightedSign_le_four_mul_krivineConstant_mul_discrepancy ν f) _)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ c)))

/-- Communication-complexity form of the Strong Direct Product Theorem: if
`PublicCoin.ecomplexityFun (1 - s) (tuplePow f k) ≤ c`, then
`s ≤ (81 / 128) ^ (k / 4) + 2 ^ c * (4 * krivineConstant * discrepancy ν f) ^ (k / 4 + 1)`. -/
theorem PublicCoin.ecomplexityFun_tuplePow_lower_bound {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {k c : ℕ} {s : ℝ}
    (hc : PublicCoin.ecomplexityFun (1 - s) (tuplePow f k) ≤ c) (ν : PMF (X × Y)) :
    s ≤ (81 / 128 : ℝ) ^ (k / 4) +
      (2 : ℝ) ^ c * (4 * Matrix.krivineConstant * discrepancy ν f) ^ (k / 4 + 1) := by
  obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hc
  exact hsol.successProb_tuplePow_le_discrepancy hdepth ν

/-! ### Section 6: Explicit Strong Direct Product Lower Bounds (`IP_n^k`, Hadamard, `quadForm`) -/

/-- Exact uniform-distribution `γ₂*` bound for any Boolean function with a Hadamard sign matrix:
`gamma2Dual (weightedSign uniform f) ≤ 1 / √|X|`. -/
theorem gamma2Dual_weightedSign_uniform_of_isHadamard_le {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] {f : X → X → Bool} (hH : (signMatrix ℝ f).IsHadamard) :
    gamma2Dual (weightedSign (PMF.uniformOfFintype (X × X)) f) ≤
      1 / Real.sqrt (Fintype.card X : ℝ) := by
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmat : weightedSign (PMF.uniformOfFintype (X × X)) f =
      ((Fintype.card X : ℝ) * (Fintype.card X : ℝ))⁻¹ • signMatrix ℝ f := by
    ext x y
    simp only [weightedSign, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.toReal_inv, Nat.cast_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [hmat, gamma2Dual_smul, abs_inv, abs_of_pos (mul_pos hX_pos hX_pos)]
  have h1 : gamma2Dual (signMatrix ℝ f) ≤
      (Fintype.card X : ℝ) * Real.sqrt (Fintype.card X : ℝ) := by
    refine gamma2Dual_le fun F hF => ?_
    have hspec := hF.abs_sum_mul_le_l2_opNorm (M := signMatrix ℝ f)
    have hrew : ∑ x : X, ∑ y : X, signMatrix ℝ f x y * F x y =
        ∑ x : X, ∑ y : X, F x y * signMatrix ℝ f x y :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_comm _ _
    rw [hrew]
    calc |∑ x : X, ∑ y : X, F x y * signMatrix ℝ f x y|
        ≤ 1 * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card X : ℝ)) * ‖signMatrix ℝ f‖ := hspec
      _ = (Fintype.card X : ℝ) * ‖signMatrix ℝ f‖ := by
          rw [one_mul, Real.sqrt_mul_self hX_pos.le]
      _ ≤ (Fintype.card X : ℝ) * Real.sqrt (Fintype.card X : ℝ) :=
          mul_le_mul_of_nonneg_left (l2_opNorm_le_sqrt_card_of_isHadamard hH) hX_pos.le
  calc ((Fintype.card X : ℝ) * (Fintype.card X : ℝ))⁻¹ * gamma2Dual (signMatrix ℝ f)
      ≤ ((Fintype.card X : ℝ) * (Fintype.card X : ℝ))⁻¹ *
          ((Fintype.card X : ℝ) * Real.sqrt (Fintype.card X : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / Real.sqrt (Fintype.card X : ℝ) := by
        have hsq : Real.sqrt (Fintype.card X : ℝ) * Real.sqrt (Fintype.card X : ℝ) =
            (Fintype.card X : ℝ) := Real.mul_self_sqrt hX_pos.le
        have hsq_pos : 0 < Real.sqrt (Fintype.card X : ℝ) := Real.sqrt_pos.mpr hX_pos
        field_simp [hX_pos.ne', hsq_pos.ne']
        nlinarith

/-- Sharp constant-`1` uniform `γ₂*` bound for Inner Product mod 2 (`IP_n`):
`gamma2Dual (weightedSign uniform IP_n) ≤ 1 / √(2 ^ n)`. -/
theorem gamma2Dual_weightedSign_uniform_dotProduct_le (n : ℕ) :
    gamma2Dual (weightedSign (PMF.uniformOfFintype (BitString n × BitString n))
        (fun x y => x ⬝ᵥ y)) ≤
      1 / Real.sqrt ((2 : ℝ) ^ n) := by
  have h := gamma2Dual_weightedSign_uniform_of_isHadamard_le (X := BitString n)
    (isHadamard_signMatrix_dotProduct (ι := Fin n) ℝ)
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp
  rwa [hcard] at h

/-- **Strong Direct Product Theorem for Hadamard functions `H^k`**:
any depth-`≤ c` public-coin protocol computing `tuplePow f k` with success probability `s`
satisfies `s ≤ (81 / 128) ^ (k / 4) + 2 ^ c / (√|X|) ^ (k / 4 + 1)`. -/
theorem PublicCoin.Solves.successProb_tuplePow_of_isHadamard_le {X : Type*} [Fintype X]
    [DecidableEq X] [Nonempty X]
    {f : X → X → Bool} (hH : (signMatrix ℝ f).IsHadamard) {k c : ℕ} {s : ℝ}
    {μ : PublicCoin (Fin k → X) (Fin k → X) (Fin k → Bool)}
    (hsol : μ.Solves (1 - s) (fun x y out => tuplePow f k x y = out) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    s ≤ (81 / 128 : ℝ) ^ (k / 4) +
      (2 : ℝ) ^ c / (Real.sqrt (Fintype.card X : ℝ)) ^ (k / 4 + 1) := by
  have h1 := hsol.successProb_tuplePow_le_gamma2Dual hdepth (PMF.uniformOfFintype (X × X))
  have h2 := gamma2Dual_weightedSign_uniform_of_isHadamard_le hH
  have h3 : gamma2Dual (weightedSign (PMF.uniformOfFintype (X × X)) f) ^ (k / 4 + 1) ≤
      (1 / Real.sqrt (Fintype.card X : ℝ)) ^ (k / 4 + 1) :=
    pow_le_pow_left₀ (gamma2Dual_nonneg _) h2 _
  rw [_root_.one_div_pow] at h3
  have h4 : (2 : ℝ) ^ c * gamma2Dual (weightedSign (PMF.uniformOfFintype (X × X)) f) ^ (k / 4 + 1) ≤
      (2 : ℝ) ^ c / (Real.sqrt (Fintype.card X : ℝ)) ^ (k / 4 + 1) := by
    have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ c)
    simpa only [mul_one_div] using hmul
  linarith

/-- **Strong Direct Product Theorem for Inner Product `IP_n^k` (success-probability form)**:
any depth-`≤ c` public-coin protocol computing `k` independent copies of `IP_n` with success
probability `s` on every input satisfies
`s ≤ (81 / 128) ^ (k / 4) + 2 ^ c / (√(2 ^ n)) ^ (k / 4 + 1)`. -/
theorem PublicCoin.Solves.successProb_tuplePow_dotProduct_le {n k c : ℕ} {s : ℝ}
    {μ : PublicCoin (Fin k → BitString n) (Fin k → BitString n) (Fin k → Bool)}
    (hsol : μ.Solves (1 - s)
      (fun x y out => tuplePow (fun a b : BitString n => a ⬝ᵥ b) k x y = out) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    s ≤ (81 / 128 : ℝ) ^ (k / 4) +
      (2 : ℝ) ^ c / (Real.sqrt ((2 : ℝ) ^ n)) ^ (k / 4 + 1) := by
  have h := hsol.successProb_tuplePow_of_isHadamard_le (X := BitString n)
    (isHadamard_signMatrix_dotProduct (ι := Fin n) ℝ) hdepth
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by simp
  rwa [hcard] at h

/-- **Explicit `Ω(k · n)` Strong Direct Product communication lower bound for `IP_n^k`**:
computing `k` independent copies of `IP_n` with exponentially small success probability
`2 * (81 / 128) ^ (k / 4)` requires depth `c` satisfying `n * (k / 4 + 1) ≤ 2 * c + 2 * (k / 4)`.
For `k ≥ 8` the error threshold `1 - 2 * (81 / 128) ^ (k / 4)` lies strictly in `(0, 1)` so the
hypothesis is satisfiable, and for `n ≥ 3` the conclusion yields the non-trivial `Ω(k · n)` bound
`2 * c ≥ (n - 2) * (k / 4) + n`. -/
theorem PublicCoin.ecomplexityFun_tuplePow_dotProduct_lower_bound {n k c : ℕ}
    (hc : PublicCoin.ecomplexityFun (1 - 2 * (81 / 128 : ℝ) ^ (k / 4))
      (tuplePow (fun a b : BitString n => a ⬝ᵥ b) k) ≤ c) :
    n * (k / 4 + 1) ≤ 2 * c + 2 * (k / 4) := by
  obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hc
  have h := hsol.successProb_tuplePow_dotProduct_le hdepth
  have h1 : (81 / 128 : ℝ) ^ (k / 4) ≤
      (2 : ℝ) ^ c / (Real.sqrt ((2 : ℝ) ^ n)) ^ (k / 4 + 1) := by linarith
  have hhalf : (1 / 2 : ℝ) ^ (k / 4) ≤ (81 / 128 : ℝ) ^ (k / 4) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 := hhalf.trans h1
  have hden_pos : (0 : ℝ) < (Real.sqrt ((2 : ℝ) ^ n)) ^ (k / 4 + 1) := by positivity
  rw [le_div_iff₀ hden_pos] at h2
  have hsq := pow_le_pow_left₀ (by positivity) h2 2
  have hsq_half : ((1 / 2 : ℝ) ^ (k / 4)) ^ 2 = ((2 : ℝ) ^ (2 * (k / 4)))⁻¹ := by
    rw [one_div, inv_pow, ← inv_pow, ← pow_mul, mul_comm (k / 4) 2, inv_pow]
  have hsq_rt : (Real.sqrt ((2 : ℝ) ^ n) ^ (k / 4 + 1)) ^ 2 = (2 : ℝ) ^ (n * (k / 4 + 1)) := by
    rw [← pow_mul, mul_comm (k / 4 + 1) 2, pow_mul, Real.sq_sqrt (by positivity), ← pow_mul]
  have hsq_rhs : ((2 : ℝ) ^ c) ^ 2 = (2 : ℝ) ^ (2 * c) := by
    rw [← pow_mul, mul_comm c 2]
  rw [mul_pow, hsq_half, hsq_rt, hsq_rhs, inv_mul_le_iff₀ (by positivity), ← pow_add] at hsq
  have hnat : (2 : ℝ) ^ (n * (k / 4 + 1)) ≤ (2 : ℝ) ^ (2 * c + 2 * (k / 4)) := by
    simpa [add_comm] using hsq
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hnat

open scoped Classical in
/-- **Strong Direct Product Theorem for `GF(2)` quadratic forms `(BitString.quadForm Q)^k`**:
across any cut `(X, Xᶜ)`, any depth-`≤ c` public-coin protocol computing `k` independent copies
of `BitString.quadForm Q` with success probability `s` satisfies
`s ≤ (81 / 128) ^ (k / 4) + 2 ^ c / (√(2 ^ (Q + Qᵀ).cutRank X)) ^ (k / 4 + 1)`. -/
theorem PublicCoin.Solves.successProb_tuplePow_quadForm_le {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι) {k c : ℕ} {s : ℝ}
    {μ : PublicCoin (Fin k → (↥X → Bool)) (Fin k → (↥Xᶜ → Bool)) (Fin k → Bool)}
    (hsol : μ.Solves (1 - s)
      (fun x y out => tuplePow (fun (a : ↥X → Bool) (b : ↥Xᶜ → Bool) =>
        BitString.quadForm Q
          ((Equiv.piEquivPiSubtypeProd (fun i => i ∈ X) fun _ => Bool).symm (a, b))) k x y = out)
      Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    s ≤ (81 / 128 : ℝ) ^ (k / 4) +
      (2 : ℝ) ^ c / (Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X)) ^ (k / 4 + 1) := by
  let fQ : (↥X → Bool) → (↥Xᶜ → Bool) → Bool := fun a b =>
    BitString.quadForm Q
      ((Equiv.piEquivPiSubtypeProd (fun i => i ∈ X) fun _ => Bool).symm (a, b))
  let ν := PMF.uniformOfFintype ((↥X → Bool) × (↥Xᶜ → Bool))
  have hcard : (Fintype.card (↥X → Bool) : ℝ) * (Fintype.card (↥Xᶜ → Bool) : ℝ) =
      (2 : ℝ) ^ Fintype.card ι := by
    have hcongr :
        Fintype.card ((↥X → Bool) × (↥Xᶜ → Bool)) = Fintype.card (ι → Bool) :=
      Fintype.card_congr (Equiv.piEquivPiSubtypeProd (fun i => i ∈ X) fun _ => Bool).symm
    have heq : Fintype.card (↥X → Bool) * Fintype.card (↥Xᶜ → Bool) = 2 ^ Fintype.card ι := by
      rw [← Fintype.card_prod, hcongr, Fintype.card_fun, Fintype.card_bool]
    exact_mod_cast heq
  have hdual_le : gamma2Dual (weightedSign ν fQ) ≤
      1 / Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) := by
    have hmat : weightedSign ν fQ = ((2 : ℝ) ^ Fintype.card ι)⁻¹ • signMatrix ℝ fQ := by
      ext a b
      simp only [weightedSign, ν, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.toReal_inv, Nat.cast_mul,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, hcard]
    rw [hmat, gamma2Dual_smul, abs_inv, abs_of_pos (by positivity)]
    have h1 : gamma2Dual (signMatrix ℝ fQ) ≤
        (2 : ℝ) ^ Fintype.card ι / Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) := by
      refine gamma2Dual_le fun F hF => ?_
      have hspec := hF.abs_sum_mul_le_of_bilinear (M := signMatrix ℝ fQ)
        (Real.sqrt_nonneg _) (abs_sum_mul_signMatrix_quadForm_le Q X)
      have hrew : ∑ a : ↥X → Bool, ∑ b : ↥Xᶜ → Bool, signMatrix ℝ fQ a b * F a b =
          ∑ a : ↥X → Bool, ∑ b : ↥Xᶜ → Bool, F a b * signMatrix ℝ fQ a b :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_comm _ _
      rw [hrew]
      rw [hcard, one_mul, Real.sqrt_div (by positivity)] at hspec
      calc |∑ a, ∑ b, F a b * signMatrix ℝ fQ a b|
          ≤ Real.sqrt ((2 : ℝ) ^ Fintype.card ι) *
              (Real.sqrt ((2 : ℝ) ^ Fintype.card ι) / Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X)) :=
            hspec
        _ = (2 : ℝ) ^ Fintype.card ι / Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) := by
            rw [mul_div_assoc', Real.mul_self_sqrt (by positivity)]
    calc ((2 : ℝ) ^ Fintype.card ι)⁻¹ * gamma2Dual (signMatrix ℝ fQ)
        ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
            ((2 : ℝ) ^ Fintype.card ι / Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) := by
          field_simp [show (2 : ℝ) ^ Fintype.card ι ≠ 0 by positivity]
  have h1 := hsol.successProb_tuplePow_le_gamma2Dual hdepth ν
  have hpow : gamma2Dual (weightedSign ν fQ) ^ (k / 4 + 1) ≤
      (1 / Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X)) ^ (k / 4 + 1) :=
    pow_le_pow_left₀ (gamma2Dual_nonneg _) hdual_le _
  rw [_root_.one_div_pow] at hpow
  have h2 : (2 : ℝ) ^ c * gamma2Dual (weightedSign ν fQ) ^ (k / 4 + 1) ≤
      (2 : ℝ) ^ c / (Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X)) ^ (k / 4 + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ c)
    simpa only [mul_one_div] using hmul
  linarith

end Cslib.Communication
