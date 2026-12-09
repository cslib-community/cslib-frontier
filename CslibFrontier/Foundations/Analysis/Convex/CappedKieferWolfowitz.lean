/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Analysis.Convex.PolyhedralKKT
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IsotropicPosition
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Capped Kiefer–Wolfowitz Minimax Duality and `δ`-Smooth Leverage Bounds

Given a finite nonempty domain `X`, a spanning feature map `φ : X → Fin d → ℝ`, and a positive
per-point probability cap `u : X → ℝ` with `1 ≤ ∑ x, u x`, let
`cappedProbPolytope u = {μ : X → ℝ | (∀ x, 0 ≤ μ x ∧ μ x ≤ u x) ∧ ∑ x, μ x = 1}`.
For any `μ` whose weighted Gram matrix `M(μ) = ∑ x, μ x • φ(x) φ(x)ᵀ` is positive definite, the
leverage score (generalized Christoffel function) is `L_μ(x) = φ(x)ᵀ M(μ)⁻¹ φ(x)` and the
expected-leverage payoff against `ν` is `K(μ, ν) = ∑ x, ν x * L_μ(x) = tr(M(ν) M(μ)⁻¹)`.

Maximizing `det M(μ)` over the compact polytope `cappedProbPolytope u` yields an exact saddle point
`(μ*, μ*)` of `K` with exact minimax value `d`:
1. **Water-filling KKT characterization (`exists_cappedKW_saddlePoint`):** there exists `λ ≤ d`
   (with `0 ≤ λ` when `1 < ∑ x, u x`) such that unsaturated points obey `L_{μ*}(x) ≤ λ`, strictly
   interior points obey `L_{μ*}(x) = λ`, saturated points obey `L_{μ*}(x) ≥ λ`, and
   `λ + ∑ x, u x * max (L_{μ*}(x) - λ) 0 = d`.
2. **Exact minimax duality (`cappedKW_minimax_eq`):**
   `inf_{μ ∈ P⁺(u)} sup_{ν ∈ P(u)} K(μ, ν) = d = sup_{ν ∈ P(u)} inf_{μ ∈ P⁺(u)} K(μ, ν)`.
3. **Classical Kiefer–Wolfowitz (1960) (`classical_kieferWolfowitz`):** setting `u ≡ 1` recovers
   a probability measure `μ*` with `L_{μ*}(x) ≤ d` everywhere on `X`.
4. **`δ`-smoothness guarantees (`exists_deltaSmooth_cappedKW`):** for any positive reference
   probability measure `ν₀` and `0 < δ ≤ 1`, setting `u(x) = ν₀(x) / δ` (Impagliazzo
   `δ`-smoothness [Impagliazzo1995]) yields a `δ`-smooth `μ*` with:
   - `L_{μ*}(x) ≤ λ ≤ d` on a `(1 - δ)`-dense unsaturated set (`ν₀(S_sat) ≤ δ`),
   - CVaR subset-average bound `(∑_{x ∈ S} ν₀(x) L_{μ*}(x)) / ν₀(S) ≤ d` for every `S` with
     `ν₀(S) ≥ δ`,
   - Markov tail bound `ν₀({x | t ≤ L_{μ*}(x)}) ≤ δ * d / t` for every `t > d`,
   - global pointwise cap `L_{μ*}(x) ≤ δ * d / ν₀(x)` whenever `ν₀(x) ≤ δ`.
5. **Full-support `ε`-smoothing and sharp spike-tower floor:** convexly blending `μ*` with
   `ε • ν₀` preserves `δ`-smoothness while ensuring strict positivity with leverage inflated by at
   most `(1 - ε)⁻¹` (`leverageScore_convexComb_le`), and any indicator `1_E` in the feature span
   forces `δ / ν₀(E) ≤ L_μ(x)` on `E` for every `δ`-smooth `μ` (`indicator_leverageScore_ge`),
   showing the cap-induced floor on sub-`δ` spikes is sharp.

## Main definitions

* `Cslib.Convex.CappedKieferWolfowitz.cappedProbPolytope`
* `Cslib.Convex.CappedKieferWolfowitz.IsDeltaSmooth`
* `Cslib.Convex.CappedKieferWolfowitz.gramMatrix`
* `Cslib.Convex.CappedKieferWolfowitz.leverageScore`
* `Cslib.Convex.CappedKieferWolfowitz.kwPayoff`
* `Cslib.Convex.CappedKieferWolfowitz.CappedKWSaddlePoint`

## Main results

* `Cslib.Convex.CappedKieferWolfowitz.exists_cappedKW_saddlePoint`
* `Cslib.Convex.CappedKieferWolfowitz.cappedKW_minimax_eq`
* `Cslib.Convex.CappedKieferWolfowitz.classical_kieferWolfowitz`
* `Cslib.Convex.CappedKieferWolfowitz.exists_deltaSmooth_cappedKW`
* `Cslib.Convex.CappedKieferWolfowitz.leverageScore_convexComb_le`
* `Cslib.Convex.CappedKieferWolfowitz.indicator_leverageScore_ge`

## References

* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
* [R. Impagliazzo, *Hard-core distributions for somewhat hard problems*][Impagliazzo1995]
-/

public section

namespace Cslib.Convex.CappedKieferWolfowitz

open Finset Filter Matrix Set
open scoped BigOperators Topology

/-! ### Section 1: Polytope, Gram matrix, leverage score, and payoff -/

/-- The capped probability polytope `{μ : X → ℝ | (∀ x, 0 ≤ μ x ∧ μ x ≤ u x) ∧ ∑ x, μ x = 1}`. -/
@[expose] def cappedProbPolytope {X : Type*} [Fintype X] (u : X → ℝ) : Set (X → ℝ) :=
  {μ | (∀ x, 0 ≤ μ x ∧ μ x ≤ u x) ∧ ∑ x, μ x = 1}

/-- A probability distribution `μ` is `δ`-smooth relative to a reference distribution `ν₀` when
`0 ≤ μ x ≤ ν₀ x / δ` for every `x` and `∑ x, μ x = 1` ([Impagliazzo1995]). -/
@[expose] def IsDeltaSmooth {X : Type*} [Fintype X] (ν₀ : X → ℝ) (δ : ℝ) (μ : X → ℝ) : Prop :=
  μ ∈ cappedProbPolytope (fun x => ν₀ x / δ)

/-- Weighted `d × d` feature Gram matrix `∑ x, μ x • φ(x) φ(x)ᵀ`. -/
@[expose] def gramMatrix {X : Type*} [Fintype X] {d : ℕ}
    (φ : X → Fin d → ℝ) (μ : X → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ x : X, μ x • Matrix.vecMulVec (φ x) (φ x)

/-- Basis-invariant leverage score (generalized Christoffel function) `φ(x)ᵀ M(μ)⁻¹ φ(x)`. -/
@[expose] noncomputable def leverageScore {X : Type*} [Fintype X] {d : ℕ}
    (φ : X → Fin d → ℝ) (μ : X → ℝ) (x : X) : ℝ :=
  φ x ⬝ᵥ ((gramMatrix φ μ)⁻¹ *ᵥ φ x)

/-- Expected-leverage payoff `K(μ, ν) = ∑ x, ν x * L_μ(x)` of the capped Kiefer–Wolfowitz game. -/
@[expose] noncomputable def kwPayoff {X : Type*} [Fintype X] {d : ℕ}
    (φ : X → Fin d → ℝ) (μ ν : X → ℝ) : ℝ :=
  ∑ x : X, ν x * leverageScore φ μ x

/-- A certified capped Kiefer–Wolfowitz saddle point `(μ*, λ)` on `cappedProbPolytope u`, bundling
the positive-definite optimal measure, water-filling KKT conditions, CVaR duality identity, and
exact saddle-point inequalities with minimax value `d`. -/
structure CappedKWSaddlePoint {X : Type*} [Fintype X] {d : ℕ}
    (φ : X → Fin d → ℝ) (u : X → ℝ) where
  /-- The capped D-optimal probability measure `μ*`. -/
  mu : X → ℝ
  /-- Membership of `μ*` in `cappedProbPolytope u`. -/
  mem : mu ∈ cappedProbPolytope u
  /-- Positive definiteness of the weighted Gram matrix `gramMatrix φ mu`. -/
  posDef : (gramMatrix φ mu).PosDef
  /-- Water-filling KKT threshold `λ`. -/
  threshold : ℝ
  /-- `λ ≤ d`. -/
  threshold_le : threshold ≤ (d : ℝ)
  /-- Every unsaturated point satisfies `L_{μ*}(x) ≤ λ`. -/
  le_threshold_of_lt_cap : ∀ x, mu x < u x → leverageScore φ mu x ≤ threshold
  /-- Every strictly interior point satisfies `L_{μ*}(x) = λ`. -/
  eq_threshold_of_interior : ∀ x, 0 < mu x → mu x < u x → leverageScore φ mu x = threshold
  /-- Every saturated point satisfies `λ ≤ L_{μ*}(x)`. -/
  threshold_le_of_eq_cap : ∀ x, mu x = u x → threshold ≤ leverageScore φ mu x
  /-- Exact water-filling / CVaR duality identity `λ + ∑ x, u x * max (L_{μ*}(x) - λ) 0 = d`. -/
  waterFilling_eq : threshold + ∑ x : X, u x * max (leverageScore φ mu x - threshold) 0 = (d : ℝ)
  /-- Upper saddle-point inequality `K(μ*, ν) ≤ d` for all `ν ∈ cappedProbPolytope u`. -/
  payoff_le : ∀ ν ∈ cappedProbPolytope u, kwPayoff φ mu ν ≤ (d : ℝ)
  /-- Diagonal value `K(μ*, μ*) = d`. -/
  payoff_self : kwPayoff φ mu mu = (d : ℝ)
  /-- Lower saddle-point inequality `d ≤ K(μ, μ*)` for all PD `μ ∈ cappedProbPolytope u`. -/
  le_payoff : ∀ μ ∈ cappedProbPolytope u, (gramMatrix φ μ).PosDef → (d : ℝ) ≤ kwPayoff φ μ mu

/-! ### Section 2: Basic Gram matrix, leverage, and trace identities -/

/-- The Gram matrix of nonnegative weights is positive semidefinite. -/
theorem gramMatrix_posSemidef {X : Type*} [Fintype X] {d : ℕ}
    (φ : X → Fin d → ℝ) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    (gramMatrix φ μ).PosSemidef :=
  Matrix.posSemidef_sum univ fun x _ => by
    simpa only [star_trivial] using (Matrix.posSemidef_vecMulVec_self_star (φ x)).smul (hμ x)

/-- The Gram matrix of strictly positive weights on a spanning feature map is positive definite. -/
theorem gramMatrix_posDef_of_pos {X : Type*} [Fintype X] {d : ℕ}
    {φ : X → Fin d → ℝ} (hspan : ∀ w : Fin d → ℝ, (∀ x, φ x ⬝ᵥ w = 0) → w = 0)
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) :
    (gramMatrix φ μ).PosDef :=
  Matrix.posDef_sum_smul_vecMulVec univ μ (fun x _ => hμ x) φ (fun w hw => hspan w fun x =>
    hw x (mem_univ x))

/-- A positive semidefinite real matrix with positive determinant is positive definite. -/
private theorem posDef_of_posSemidef_of_det_pos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hdet : 0 < M.det) : M.PosDef := by
  rw [hM.isHermitian.posDef_iff_eigenvalues_pos]
  intro i
  have hnonneg : ∀ j, 0 ≤ hM.isHermitian.eigenvalues j := hM.eigenvalues_nonneg
  have hprod : 0 < ∏ j : Fin d, hM.isHermitian.eigenvalues j := by
    have hdet_eq : M.det = ∏ j : Fin d, hM.isHermitian.eigenvalues j := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hM.isHermitian.det_eq_prod_eigenvalues
    linarith
  refine lt_of_le_of_ne (hnonneg i) fun hzero => ?_
  have hprod0 : ∏ j : Fin d, hM.isHermitian.eigenvalues j = 0 :=
    Finset.prod_eq_zero (mem_univ i) hzero.symm
  linarith

/-- The quadratic form of `gramMatrix φ μ` equals `∑ x, μ x * (c ⬝ᵥ φ x) ^ 2`. -/
theorem dotProduct_gramMatrix_mulVec {X : Type*} [Fintype X] {d : ℕ}
    (φ : X → Fin d → ℝ) (μ : X → ℝ) (c : Fin d → ℝ) :
    c ⬝ᵥ (gramMatrix φ μ *ᵥ c) = ∑ x : X, μ x * (c ⬝ᵥ φ x) ^ 2 := by
  rw [gramMatrix, Matrix.dotProduct_sum_smul_vecMulVec_mulVec]
  refine sum_congr rfl fun x _ => ?_
  rw [dotProduct_comm (φ x) c]
  ring

/-- The leverage score relative to a positive definite Gram matrix is nonnegative. -/
theorem leverageScore_nonneg {X : Type*} [Fintype X] {d : ℕ}
    {φ : X → Fin d → ℝ} {μ : X → ℝ} (hG : (gramMatrix φ μ).PosDef) (x : X) :
    0 ≤ leverageScore φ μ x := by
  simpa only [leverageScore, star_trivial] using hG.inv.posSemidef.dotProduct_mulVec_nonneg (φ x)

/-- Cauchy–Schwarz for a positive definite matrix `G`:
`(c ⬝ᵥ v) ^ 2 ≤ (v ⬝ᵥ (G⁻¹ *ᵥ v)) * (c ⬝ᵥ (G *ᵥ c))`. -/
private theorem sq_dotProduct_le_inv_quadForm_mul_quadForm {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosDef) (c v : Fin d → ℝ) :
    (c ⬝ᵥ v) ^ 2 ≤ (v ⬝ᵥ (G⁻¹ *ᵥ v)) * (c ⬝ᵥ (G *ᵥ c)) := by
  set u := G⁻¹ *ᵥ v
  have hGu : G *ᵥ u = v := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det G).mp hG.isUnit), one_mulVec]
  have hsymm : ∀ a b : Fin d → ℝ, a ⬝ᵥ (G *ᵥ b) = b ⬝ᵥ (G *ᵥ a) := fun a b => by
    have hGt : Gᵀ = G := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
    rw [dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hGt]
  have hquad : ∀ t : ℝ, 0 ≤ c ⬝ᵥ (G *ᵥ c) - 2 * t * (c ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ u) := fun t => by
    have h0 : 0 ≤ (c - t • u) ⬝ᵥ (G *ᵥ (c - t • u)) := by
      simpa only [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg (c - t • u)
    have hexp : (c - t • u) ⬝ᵥ (G *ᵥ (c - t • u)) =
        c ⬝ᵥ (G *ᵥ c) - 2 * t * (c ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ u) := by
      rw [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hGu,
        hsymm u c, hGu, dotProduct_comm u v]
      simp only [smul_eq_mul]
      ring
    linarith
  have hL_nonneg : 0 ≤ v ⬝ᵥ u := by
    simpa only [u, star_trivial] using hG.inv.posSemidef.dotProduct_mulVec_nonneg v
  rcases hL_nonneg.eq_or_lt with hL0 | hLpos
  · have hcu0 : c ⬝ᵥ v = 0 := by
      by_contra hne
      have h1 := hquad ((c ⬝ᵥ (G *ᵥ c) + 1) / (2 * (c ⬝ᵥ v)))
      rw [← hL0, mul_zero, add_zero] at h1
      have h2 : 2 * ((c ⬝ᵥ (G *ᵥ c) + 1) / (2 * (c ⬝ᵥ v))) * (c ⬝ᵥ v) = c ⬝ᵥ (G *ᵥ c) + 1 := by
        field_simp [hne]
      linarith
    rw [hcu0, sq, zero_mul, ← hL0, zero_mul]
  · have h1 := hquad ((c ⬝ᵥ v) / (v ⬝ᵥ u))
    have h2 : 0 ≤ (v ⬝ᵥ u) * (c ⬝ᵥ (G *ᵥ c) - 2 * ((c ⬝ᵥ v) / (v ⬝ᵥ u)) * (c ⬝ᵥ v) +
        ((c ⬝ᵥ v) / (v ⬝ᵥ u)) ^ 2 * (v ⬝ᵥ u)) := mul_nonneg hLpos.le h1
    have h3 : (v ⬝ᵥ u) * (c ⬝ᵥ (G *ᵥ c) - 2 * ((c ⬝ᵥ v) / (v ⬝ᵥ u)) * (c ⬝ᵥ v) +
        ((c ⬝ᵥ v) / (v ⬝ᵥ u)) ^ 2 * (v ⬝ᵥ u)) =
        (v ⬝ᵥ u) * (c ⬝ᵥ (G *ᵥ c)) - (c ⬝ᵥ v) ^ 2 := by
      field_simp [hLpos.ne']
      ring
    linarith

/-- **Variational leverage inequality**: for every vector `c ∈ ℝ^d` and every point `x ∈ X`,
`(c ⬝ᵥ φ x) ^ 2 ≤ leverageScore φ μ x * (c ⬝ᵥ (gramMatrix φ μ *ᵥ c))`. -/
theorem sq_dotProduct_le_leverageScore_mul_quadForm {X : Type*} [Fintype X] {d : ℕ}
    {φ : X → Fin d → ℝ} {μ : X → ℝ} (hG : (gramMatrix φ μ).PosDef)
    (c : Fin d → ℝ) (x : X) :
    (c ⬝ᵥ φ x) ^ 2 ≤ leverageScore φ μ x * (c ⬝ᵥ (gramMatrix φ μ *ᵥ c)) :=
  sq_dotProduct_le_inv_quadForm_mul_quadForm hG c (φ x)

/-- **Trace representation of `kwPayoff`**: `K(μ, ν) = tr(M(ν) M(μ)⁻¹)`. -/
theorem kwPayoff_eq_trace {X : Type*} [Fintype X] {d : ℕ}
    (φ : X → Fin d → ℝ) (μ ν : X → ℝ) :
    kwPayoff φ μ ν = (gramMatrix φ ν * (gramMatrix φ μ)⁻¹).trace := by
  set B := (gramMatrix φ μ)⁻¹
  rw [gramMatrix, Matrix.sum_mul, Matrix.trace_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [leverageScore, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, dotProduct, mulVec, B]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- **Diagonal trace identity**: `∑ x, μ x * leverageScore φ μ x = d` whenever `M(μ) ≻ 0`. -/
theorem kwPayoff_self {X : Type*} [Fintype X] {d : ℕ}
    {φ : X → Fin d → ℝ} {μ : X → ℝ} (hG : (gramMatrix φ μ).PosDef) :
    kwPayoff φ μ μ = (d : ℝ) := by
  rw [kwPayoff_eq_trace, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hG.isUnit),
    Matrix.trace_one, Fintype.card_fin]

/-! ### Section 3: AM–GM determinant-trace inequality and Jacobi's formula -/

/-- Spectral square-root factorization of the inverse of a positive definite matrix:
there exists an invertible `C` with `C * Cᵀ = B⁻¹` and `C.det ^ 2 = B⁻¹.det`. -/
private theorem exists_posDef_inv_sqrt_factor {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) :
    ∃ C : Matrix (Fin d) (Fin d) ℝ, IsUnit C ∧ C * Cᵀ = B⁻¹ ∧ C.det ^ 2 = B⁻¹.det := by
  have hBi : B⁻¹.PosDef := hB.inv
  have hH : B⁻¹.IsHermitian := hBi.isHermitian
  set U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set ev : Fin d → ℝ := hH.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := hBi.eigenvalues_pos
  set Dsqrt : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => Real.sqrt (ev i))
  set C : Matrix (Fin d) (Fin d) ℝ := U * Dsqrt
  have hCCT : C * Cᵀ = B⁻¹ := by
    have hspec : B⁻¹ = U * Matrix.diagonal ev * Uᵀ := by
      simpa only [U, ev, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Unitary.conjStarAlgAut_apply,
        RCLike.ofReal_real_eq_id, Function.id_comp, Matrix.mul_assoc] using hH.spectral_theorem
    have hDD : Dsqrt * Dsqrtᵀ = Matrix.diagonal ev := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; exact Real.mul_self_sqrt (hev_pos i).le
    calc
      C * Cᵀ = U * (Dsqrt * Dsqrtᵀ) * Uᵀ := by
        simp only [C, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U * Matrix.diagonal ev * Uᵀ := by rw [hDD]
      _ = B⁻¹ := hspec.symm
  have hCdet_sq : C.det ^ 2 = B⁻¹.det := by
    calc
      C.det ^ 2 = C.det * Cᵀ.det := by rw [Matrix.det_transpose, sq]
      _ = (C * Cᵀ).det := (Matrix.det_mul C Cᵀ).symm
      _ = B⁻¹.det := by rw [hCCT]
  have hCdet_ne : C.det ≠ 0 := by
    intro h0
    have hBi_pos : 0 < B⁻¹.det := hBi.det_pos
    rw [h0, zero_pow two_ne_zero] at hCdet_sq
    linarith
  exact ⟨C, (isUnit_iff_isUnit_det C).2 hCdet_ne.isUnit, hCCT, hCdet_sq⟩

/-- AM–GM on eigenvalues: any positive definite `d × d` matrix `P` with `1 ≤ P.det` has
`d ≤ P.trace`. -/
private theorem card_le_trace_of_posDef_one_le_det {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) (hP_det : 1 ≤ P.det) : (d : ℝ) ≤ P.trace := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.cast_zero, Matrix.trace, Matrix.diag_apply, Finset.univ_eq_empty, sum_empty,
      le_refl]
  · set μ := hP.isHermitian.eigenvalues
    have hμ_pos : ∀ i, 0 < μ i := hP.eigenvalues_pos
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
    have hw_nonneg : ∀ i ∈ (univ : Finset (Fin d)), 0 ≤ (d : ℝ)⁻¹ := fun _ _ =>
      inv_nonneg.2 hd_pos.le
    have hw_sum : ∑ _i ∈ (univ : Finset (Fin d)), (d : ℝ)⁻¹ = 1 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd_pos.ne']
    have hamgm := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (d : ℝ)⁻¹) μ
      hw_nonneg hw_sum (fun i _ => (hμ_pos i).le)
    have hprod_ge : 1 ≤ ∏ i ∈ (univ : Finset (Fin d)), μ i ^ (d : ℝ)⁻¹ := by
      have hnonneg : 0 ≤ ∏ i ∈ (univ : Finset (Fin d)), μ i ^ (d : ℝ)⁻¹ :=
        Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hμ_pos i).le _
      have hpow : (∏ i ∈ (univ : Finset (Fin d)), μ i ^ (d : ℝ)⁻¹) ^ d = P.det := by
        rw [← Finset.prod_pow]
        have hterm : ∀ i : Fin d, (μ i ^ (d : ℝ)⁻¹) ^ d = μ i := fun i => by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hμ_pos i).le,
            inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
        simp only [hterm]
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using
          hP.isHermitian.det_eq_prod_eigenvalues.symm
      exact le_of_pow_le_pow_left₀ hd.ne' hnonneg (by rwa [one_pow, hpow])
    have hsum_eq : ∑ i ∈ (univ : Finset (Fin d)), (d : ℝ)⁻¹ * μ i = (d : ℝ)⁻¹ * P.trace := by
      rw [← Finset.mul_sum]
      congr 1
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using
        hP.isHermitian.trace_eq_sum_eigenvalues.symm
    have hle : 1 ≤ (d : ℝ)⁻¹ * P.trace := hprod_ge.trans (by rwa [← hsum_eq])
    have hmul := mul_le_mul_of_nonneg_left hle hd_pos.le
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at hmul
    exact hmul

/-- **AM–GM trace-determinant inequality**: if `A, B ≻ 0` satisfy `B.det ≤ A.det`, then
`d ≤ tr(A B⁻¹)`. -/
private theorem card_le_trace_mul_inv_of_det_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hdet : B.det ≤ A.det) :
    (d : ℝ) ≤ (A * B⁻¹).trace := by
  obtain ⟨C, hC_unit, hCCT, hCdet_sq⟩ := exists_posDef_inv_sqrt_factor hB
  set P : Matrix (Fin d) (Fin d) ℝ := Cᵀ * A * C
  have hP_posDef : P.PosDef := by
    simpa only [P, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      hC_unit.posDef_star_left_conjugate_iff.2 hA
  have hP_det : 1 ≤ P.det := by
    have hBi_det : B⁻¹.det = B.det⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have h1 : P.det = A.det / B.det := by
      calc
        P.det = Cᵀ.det * A.det * C.det := by rw [Matrix.det_mul, Matrix.det_mul]
        _ = C.det ^ 2 * A.det := by rw [Matrix.det_transpose]; ring
        _ = B⁻¹.det * A.det := by rw [hCdet_sq]
        _ = A.det / B.det := by rw [hBi_det, div_eq_mul_inv, mul_comm]
    rw [h1]
    exact (one_le_div hB.det_pos).2 hdet
  have hP_trace : P.trace = (A * B⁻¹).trace := by
    calc
      P.trace = (Cᵀ * (A * C)).trace := by simp only [P, Matrix.mul_assoc]
      _ = (A * C * Cᵀ).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (A * B⁻¹).trace := by rw [Matrix.mul_assoc, hCCT]
  rw [← hP_trace]
  exact card_le_trace_of_posDef_one_le_det hP_posDef hP_det

/-- Product rule for `HasDerivAt` over a finite set `s`. -/
private theorem hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t) (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using hasDerivAt_const x (1 : ℝ)
  | insert a s ha ih =>
    have hmul := (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))
    have hfun : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      ext t; exact Finset.prod_insert ha
    rw [hfun]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f' a), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : a ≠ i := fun heq => ha (heq ▸ hi)
    have hnotmem : a ∉ s.erase i := fun hmem => ha (mem_of_mem_erase hmem)
    rw [Finset.erase_insert_of_ne hia, Finset.prod_insert hnotmem]
    ring

/-- Derivative at `t = 0` of a single Leibniz permutation term in `det(I + t • A)`. -/
private theorem hasDerivAt_det_perm_term {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (σ : Equiv.Perm (Fin d)) :
    HasDerivAt
      (fun t : ℝ => (Equiv.Perm.sign σ : ℝ) *
        ∏ i : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i + t * A (σ i) i))
      (if σ = 1 then A.trace else 0) 0 := by
  have hprod := hasDerivAt_finset_prod (univ : Finset (Fin d))
    (fun i t => (1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i + t * A (σ i) i)
    (fun i => A (σ i) i) (0 : ℝ) fun i _ => by
      have hlin : HasDerivAt (fun t : ℝ => t * A (σ i) i) (1 * A (σ i) i) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (A (σ i) i)
      simpa only [one_mul] using hlin.const_add ((1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i)
  have hscaled := hprod.const_mul (Equiv.Perm.sign σ : ℝ)
  convert hscaled using 1
  by_cases hσ : σ = 1
  · subst hσ
    simp only [ite_true, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
      zero_mul, add_zero, Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∏ x ∈ univ.erase i,
        (1 : Matrix (Fin d) (Fin d) ℝ) ((1 : Equiv.Perm (Fin d)) x) x = 1 :=
      Finset.prod_eq_one fun x _ => by
        change (1 : Matrix (Fin d) (Fin d) ℝ) x x = 1; exact Matrix.one_apply_eq x
    change A i i =
      (∏ x ∈ univ.erase i, (1 : Matrix (Fin d) (Fin d) ℝ) ((1 : Equiv.Perm (Fin d)) x) x) * A i i
    rw [h1, one_mul]
  · simp only [hσ, ite_false]
    have hne : ∃ k : Fin d, σ k ≠ k := by
      by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    obtain ⟨k, hk⟩ := hne
    have hk2 : σ (σ k) ≠ σ k := fun heq => hk (σ.injective heq)
    have hsum0 : ∑ i : Fin d,
        (∏ j ∈ univ.erase i, ((1 : Matrix (Fin d) (Fin d) ℝ) (σ j) j + 0 * A (σ j) j)) *
          A (σ i) i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hzero_prod : ∏ j ∈ univ.erase i,
          ((1 : Matrix (Fin d) (Fin d) ℝ) (σ j) j + 0 * A (σ j) j) = 0 := by
        by_cases hik : i = k
        · refine Finset.prod_eq_zero (mem_erase.2 ⟨by rw [hik]; exact hk, Finset.mem_univ (σ k)⟩) ?_
          simp only [Matrix.one_apply_ne hk2, zero_mul, add_zero]
        · refine Finset.prod_eq_zero (mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ k⟩) ?_
          simp only [Matrix.one_apply_ne hk, zero_mul, add_zero]
      rw [hzero_prod, zero_mul]
    rw [hsum0, mul_zero]

/-- **Jacobi's formula at the identity**: `d/dt|_{t=0} det(I + t • A) = tr(A)`. -/
private theorem hasDerivAt_det_one_add_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) A.trace 0 := by
  have hfun : (fun t : ℝ => (1 + t • A).det) =
      fun t => ∑ σ : Equiv.Perm (Fin d),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ i : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i + t * A (σ i) i) := by
    ext t
    rw [Matrix.det_apply]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hfun]
  have hsum := HasDerivAt.sum
    fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm (Fin d)))) => hasDerivAt_det_perm_term A σ
  have hsum_eq : (∑ σ : Equiv.Perm (Fin d), fun t : ℝ => (Equiv.Perm.sign σ : ℝ) *
      ∏ i : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i + t * A (σ i) i)) =
      fun t => ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
        ∏ i : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i + t * A (σ i) i) := by
    ext t; exact Finset.sum_apply t _ _
  rw [hsum_eq] at hsum
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hsum

/-- Directional derivative of `det (gramMatrix φ (μ + t • h))` at `t = 0`:
`det(M(μ)) * ∑ x, h x * L_μ(x)`. -/
private theorem hasDerivAt_det_gramMatrix {X : Type*} [Fintype X] {d : ℕ}
    (φ : X → Fin d → ℝ) {μ : X → ℝ} (hG : (gramMatrix φ μ).PosDef) (h : X → ℝ) :
    HasDerivAt (fun t : ℝ => (gramMatrix φ (μ + t • h)).det)
      ((gramMatrix φ μ).det * ∑ x : X, h x * leverageScore φ μ x) 0 := by
  set G := gramMatrix φ μ
  set H := gramMatrix φ h
  have hlin : ∀ t : ℝ, gramMatrix φ (μ + t • h) = G * (1 + t • (G⁻¹ * H)) := fun t => by
    have hsplit : gramMatrix φ (μ + t • h) = G + t • H := by
      simp only [gramMatrix, G, H, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
        Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
    rw [hsplit, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det G).mp hG.isUnit), Matrix.one_mul]
  have hfun : (fun t : ℝ => (gramMatrix φ (μ + t • h)).det) =
      fun t => G.det * (1 + t • (G⁻¹ * H)).det := by
    ext t
    rw [hlin t, Matrix.det_mul]
  rw [hfun]
  have hder := (hasDerivAt_det_one_add_smul (G⁻¹ * H)).const_mul G.det
  have htr : (G⁻¹ * H).trace = ∑ x : X, h x * leverageScore φ μ x := by
    rw [Matrix.trace_mul_comm, ← kwPayoff_eq_trace φ μ h, kwPayoff]
  rwa [htr] at hder

/-! ### Section 4: Compactness, maximizer existence, and KKT water-filling -/

/-- The capped probability polytope `cappedProbPolytope u` is compact. -/
theorem isCompact_cappedProbPolytope {X : Type*} [Fintype X] (u : X → ℝ) :
    IsCompact (cappedProbPolytope u) := by
  have hbox : IsCompact (Set.pi Set.univ fun x : X => Set.Icc (0 : ℝ) (u x)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed {μ : X → ℝ | ∑ x : X, μ x = 1} :=
    isClosed_eq (continuous_finsetSum univ fun x _ => continuous_apply x) continuous_const
  have heq : cappedProbPolytope u =
      (Set.pi Set.univ fun x : X => Set.Icc (0 : ℝ) (u x)) ∩ {μ : X → ℝ | ∑ x : X, μ x = 1} := by
    ext μ
    simp only [cappedProbPolytope, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      true_implies, Set.mem_ofPred_eq]
  rw [heq]
  exact hbox.inter_right hclosed

/-- Continuity of `μ ↦ det (gramMatrix φ μ)`. -/
private theorem continuous_det_gramMatrix {X : Type*} [Fintype X] {d : ℕ}
    (φ : X → Fin d → ℝ) : Continuous (fun μ : X → ℝ => (gramMatrix φ μ).det) := by
  have hgram : Continuous (gramMatrix φ) :=
    continuous_finsetSum univ fun x _ => (continuous_apply x).smul continuous_const
  exact hgram.matrix_det

/-- Existence of a capped D-optimal maximizer `μ* ∈ cappedProbPolytope u` with positive definite
Gram matrix `gramMatrix φ μ*`. -/
private theorem exists_isMaxOn_det_gramMatrix {X : Type*} [Fintype X] {d : ℕ}
    {φ : X → Fin d → ℝ} (hspan : ∀ w : Fin d → ℝ, (∀ x, φ x ⬝ᵥ w = 0) → w = 0)
    {u : X → ℝ} (hu_pos : ∀ x, 0 < u x) (hu_sum : 1 ≤ ∑ x : X, u x) :
    ∃ μ ∈ cappedProbPolytope u, (gramMatrix φ μ).PosDef ∧
      IsMaxOn (fun ν => (gramMatrix φ ν).det) (cappedProbPolytope u) μ := by
  have hS_pos : 0 < ∑ x : X, u x := lt_of_lt_of_le zero_lt_one hu_sum
  let μ₀ : X → ℝ := fun x => u x / ∑ y : X, u y
  have hμ₀_pos : ∀ x, 0 < μ₀ x := fun x => div_pos (hu_pos x) hS_pos
  have hμ₀_mem : μ₀ ∈ cappedProbPolytope u := by
    refine ⟨fun x => ⟨(hμ₀_pos x).le, ?_⟩, ?_⟩
    · exact div_le_self (hu_pos x).le hu_sum
    · simp only [μ₀, ← Finset.sum_div, div_self hS_pos.ne']
  obtain ⟨μ, hμ_mem, hμ_max⟩ := (isCompact_cappedProbPolytope u).exists_isMaxOn ⟨μ₀, hμ₀_mem⟩
    (continuous_det_gramMatrix φ).continuousOn
  have hG₀ : (gramMatrix φ μ₀).PosDef := gramMatrix_posDef_of_pos hspan hμ₀_pos
  have hdet_pos : 0 < (gramMatrix φ μ).det := lt_of_lt_of_le hG₀.det_pos (hμ_max hμ₀_mem)
  have hG : (gramMatrix φ μ).PosDef :=
    posDef_of_posSemidef_of_det_pos (gramMatrix_posSemidef φ fun x => (hμ_mem.1 x).1) hdet_pos
  exact ⟨μ, hμ_mem, hG, hμ_max⟩

/-- Linear constraint map representing the capped probability polytope `cappedProbPolytope u`. -/
private def cappedPolytopeConstraintMap (X : Type*) [Fintype X] :
    (X → ℝ) →ₗ[ℝ] (X ⊕ X ⊕ Bool → ℝ) where
  toFun ν i := match i with
    | Sum.inl x => -ν x
    | Sum.inr (Sum.inl x) => ν x
    | Sum.inr (Sum.inr true) => ∑ x : X, ν x
    | Sum.inr (Sum.inr false) => -(∑ x : X, ν x)
  map_add' ν₁ ν₂ := by
    ext i
    rcases i with x | (x | b)
    · simp only [Pi.add_apply]; ring
    · simp only [Pi.add_apply]
    · cases b <;> simp only [Pi.add_apply, Finset.sum_add_distrib, neg_add]
  map_smul' c ν := by
    ext i
    rcases i with x | (x | b)
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    · cases b <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        ← Finset.mul_sum, mul_neg]

/-- Right-hand side vector for `cappedPolytopeConstraintMap`. -/
private def cappedPolytopeRhs {X : Type*} (u : X → ℝ) : X ⊕ X ⊕ Bool → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl x) => u x
  | Sum.inr (Sum.inr true) => 1
  | Sum.inr (Sum.inr false) => -1

private theorem cappedPolytopeConstraintMap_le_iff {X : Type*} [Fintype X]
    (u ν : X → ℝ) :
    cappedPolytopeConstraintMap X ν ≤ cappedPolytopeRhs u ↔ ν ∈ cappedProbPolytope u := by
  constructor
  · intro hle
    refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
    · have h1 := hle (Sum.inl x)
      simp only [cappedPolytopeConstraintMap, cappedPolytopeRhs, LinearMap.coe_mk,
        AddHom.coe_mk] at h1
      linarith
    · simpa only [cappedPolytopeConstraintMap, cappedPolytopeRhs, LinearMap.coe_mk,
        AddHom.coe_mk] using hle (Sum.inr (Sum.inl x))
    · have h3 := hle (Sum.inr (Sum.inr true))
      have h4 := hle (Sum.inr (Sum.inr false))
      simp only [cappedPolytopeConstraintMap, cappedPolytopeRhs, LinearMap.coe_mk,
        AddHom.coe_mk] at h3 h4
      linarith
  · intro hν i
    rcases i with x | (x | c)
    · simp only [cappedPolytopeConstraintMap, cappedPolytopeRhs, LinearMap.coe_mk, AddHom.coe_mk]
      linarith [(hν.1 x).1]
    · simpa only [cappedPolytopeConstraintMap, cappedPolytopeRhs, LinearMap.coe_mk,
        AddHom.coe_mk] using (hν.1 x).2
    · cases c <;> simp only [cappedPolytopeConstraintMap, cappedPolytopeRhs, LinearMap.coe_mk,
        AddHom.coe_mk, hν.2, le_refl]

/-- KKT extraction at a capped D-optimal maximizer `μ*`, via
`LinearMap.exists_kkt_of_forall_eventually_le`. -/
private theorem exists_kkt_multipliers_of_isMaxOn {X : Type*} [Fintype X] {d : ℕ}
    {φ : X → Fin d → ℝ} {u μ : X → ℝ}
    (hμ_mem : μ ∈ cappedProbPolytope u) (hG : (gramMatrix φ μ).PosDef)
    (hmax : IsMaxOn (fun ν => (gramMatrix φ ν).det) (cappedProbPolytope u) μ) :
    ∃ (lam : ℝ) (α β : X → ℝ),
      (∀ x, 0 ≤ α x) ∧ (∀ x, 0 ≤ β x) ∧
      (∀ x, α x * μ x = 0) ∧ (∀ x, β x * (μ x - u x) = 0) ∧
      (∀ x, leverageScore φ μ x = lam + β x - α x) := by
  classical
  have hopt : ∀ h : X → ℝ,
      (∀ᶠ t in 𝓝[≥] (0 : ℝ),
        cappedPolytopeConstraintMap X (μ + t • h) ≤ cappedPolytopeRhs u) →
      leverageScore φ μ ⬝ᵥ h ≤ 0 := by
    intro h hfeas
    have hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ),
        (gramMatrix φ (μ + t • h)).det ≤ (gramMatrix φ (μ + (0 : ℝ) • h)).det := by
      filter_upwards [hfeas] with t ht
      rw [zero_smul, add_zero]
      exact hmax ((cappedPolytopeConstraintMap_le_iff u _).1 ht)
    have hd := hasDerivWithinAt_nonpos_of_eventually_le
      (hasDerivAt_det_gramMatrix φ hG h).hasDerivWithinAt hev
    have hdot : ∑ x : X, h x * leverageScore φ μ x = leverageScore φ μ ⬝ᵥ h := by
      simp only [dotProduct]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [hdot] at hd
    exact nonpos_of_mul_nonpos_right hd hG.det_pos
  obtain ⟨γ, hγ0, hcomp, hgrad⟩ :=
    (cappedPolytopeConstraintMap X).exists_kkt_of_forall_eventually_le
      ((cappedPolytopeConstraintMap_le_iff u μ).2 hμ_mem) hopt
  refine ⟨γ (Sum.inr (Sum.inr true)) - γ (Sum.inr (Sum.inr false)),
    fun x => γ (Sum.inl x), fun x => γ (Sum.inr (Sum.inl x)),
    fun x => hγ0 _, fun x => hγ0 _, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have hc := hcomp (Sum.inl x)
    simp only [cappedPolytopeConstraintMap, cappedPolytopeRhs, LinearMap.coe_mk, AddHom.coe_mk,
      sub_zero, mul_neg, neg_eq_zero] at hc
    exact hc
  · simpa only [cappedPolytopeConstraintMap, cappedPolytopeRhs, LinearMap.coe_mk,
      AddHom.coe_mk] using hcomp (Sum.inr (Sum.inl x))
  · have hg := hgrad (Pi.single x 1)
    have hrhs : leverageScore φ μ ⬝ᵥ Pi.single x (1 : ℝ) = leverageScore φ μ x := by
      simp only [dotProduct_single, mul_one]
    have hlhs : γ ⬝ᵥ cappedPolytopeConstraintMap X (Pi.single x (1 : ℝ)) =
        (γ (Sum.inr (Sum.inr true)) - γ (Sum.inr (Sum.inr false))) +
          γ (Sum.inr (Sum.inl x)) - γ (Sum.inl x) := by
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_bool, cappedPolytopeConstraintMap,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, mul_neg, mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib]
      ring
    linarith

/-! ### Section 5: Main Capped Kiefer–Wolfowitz Minimax Duality Theorems -/

/-- Weak CVaR duality upper bound: for any `ν ∈ cappedProbPolytope u` and any threshold `lam`,
`K(μ, ν) ≤ lam + ∑ x, u x * max (L_μ(x) - lam) 0`. -/
private theorem kwPayoff_le_waterFilling_bound {X : Type*} [Fintype X] {d : ℕ}
    (φ : X → Fin d → ℝ) {u μ ν : X → ℝ} (hν : ν ∈ cappedProbPolytope u) (lam : ℝ) :
    kwPayoff φ μ ν ≤ lam + ∑ x : X, u x * max (leverageScore φ μ x - lam) 0 := by
  have h1 : kwPayoff φ μ ν = lam + ∑ x : X, ν x * (leverageScore φ μ x - lam) := by
    rw [kwPayoff]
    have h2 : ∑ x : X, ν x * (leverageScore φ μ x - lam) =
        (∑ x : X, ν x * leverageScore φ μ x) - lam * ∑ x : X, ν x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [hν.2, mul_one] at h2
    linarith
  have h2 : ∑ x : X, ν x * (leverageScore φ μ x - lam) ≤
      ∑ x : X, u x * max (leverageScore φ μ x - lam) 0 := by
    refine sum_le_sum fun x _ => ?_
    calc
      ν x * (leverageScore φ μ x - lam) ≤ ν x * max (leverageScore φ μ x - lam) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hν.1 x).1
      _ ≤ u x * max (leverageScore φ μ x - lam) 0 :=
        mul_le_mul_of_nonneg_right (hν.1 x).2 (le_max_right _ _)
  linarith

/-- **Capped Kiefer–Wolfowitz Saddle-Point & Water-Filling Duality Theorem**:
for any spanning feature map `φ : X → Fin d → ℝ` on a finite nonempty domain `X` and any positive
cap `u : X → ℝ` with `1 ≤ ∑ x, u x`, there exists a capped D-optimal measure
`μ* ∈ cappedProbPolytope u` and water-filling threshold `λ ≤ d` forming an exact saddle point of
`kwPayoff φ` with minimax value `d`. -/
theorem exists_cappedKW_saddlePoint {X : Type*} [Fintype X] {d : ℕ}
    {φ : X → Fin d → ℝ} (hspan : ∀ w : Fin d → ℝ, (∀ x, φ x ⬝ᵥ w = 0) → w = 0)
    {u : X → ℝ} (hu_pos : ∀ x, 0 < u x) (hu_sum : 1 ≤ ∑ x : X, u x) :
    Nonempty (CappedKWSaddlePoint φ u) := by
  obtain ⟨μ, hμ_mem, hG, hmax⟩ := exists_isMaxOn_det_gramMatrix hspan hu_pos hu_sum
  obtain ⟨lam, α, β, hα0, hβ0, hα_comp, hβ_comp, hL_eq⟩ :=
    exists_kkt_multipliers_of_isMaxOn hμ_mem hG hmax
  have hβ_zero_of_lt : ∀ x, μ x < u x → β x = 0 := fun x hlt =>
    (mul_eq_zero.1 (hβ_comp x)).resolve_right (sub_ne_zero.2 hlt.ne)
  have hα_zero_of_pos : ∀ x, 0 < μ x → α x = 0 := fun x hpos =>
    (mul_eq_zero.1 (hα_comp x)).resolve_right hpos.ne'
  have hle_lam : ∀ x, μ x < u x → leverageScore φ μ x ≤ lam := fun x hlt => by
    rw [hL_eq x, hβ_zero_of_lt x hlt, add_zero]; linarith [hα0 x]
  have heq_lam : ∀ x, 0 < μ x → μ x < u x → leverageScore φ μ x = lam := fun x hpos hlt => by
    rw [hL_eq x, hβ_zero_of_lt x hlt, hα_zero_of_pos x hpos, add_zero, sub_zero]
  have hlam_le : ∀ x, μ x = u x → lam ≤ leverageScore φ μ x := fun x heq => by
    rw [hL_eq x, hα_zero_of_pos x (heq ▸ hu_pos x), sub_zero]; linarith [hβ0 x]
  have hβ_max : ∀ x, β x = max (leverageScore φ μ x - lam) 0 := fun x => by
    rcases lt_or_eq_of_le (hμ_mem.1 x).2 with hlt | heq
    · rw [hβ_zero_of_lt x hlt, eq_comm, max_eq_right (sub_nonpos.2 (hle_lam x hlt))]
    · have hsub : leverageScore φ μ x - lam = β x := by
        rw [hL_eq x, hα_zero_of_pos x (heq ▸ hu_pos x)]; ring
      rw [hsub, eq_comm, max_eq_left (hβ0 x)]
  have hwf : lam + ∑ x : X, u x * max (leverageScore φ μ x - lam) 0 = (d : ℝ) := by
    have htr := kwPayoff_self hG
    rw [kwPayoff] at htr
    have hsum : ∑ x : X, μ x * leverageScore φ μ x =
        lam * (∑ x : X, μ x) + ∑ x : X, u x * β x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun x _ => by
        have h1 : α x * μ x = 0 := hα_comp x
        have h2 : β x * μ x = β x * u x := by linarith [hβ_comp x]
        rw [hL_eq x]; nlinarith
    rw [hμ_mem.2, mul_one] at hsum
    have hsum_max : ∑ x : X, u x * max (leverageScore φ μ x - lam) 0 = ∑ x : X, u x * β x :=
      sum_congr rfl fun x _ => by rw [hβ_max x]
    linarith
  have hlam_le_d : lam ≤ (d : ℝ) := by
    have hsum_nonneg : 0 ≤ ∑ x : X, u x * max (leverageScore φ μ x - lam) 0 :=
      sum_nonneg fun x _ => mul_nonneg (hu_pos x).le (le_max_right _ _)
    linarith
  refine ⟨⟨μ, hμ_mem, hG, lam, hlam_le_d, hle_lam, heq_lam, hlam_le, hwf,
    fun ν hν => (kwPayoff_le_waterFilling_bound φ hν lam).trans hwf.le,
    kwPayoff_self hG, fun ν hν hGν => by
      rw [kwPayoff_eq_trace]; exact card_le_trace_mul_inv_of_det_le hG hGν (hmax hν)⟩⟩

/-- When `1 < ∑ x, u x`, the water-filling threshold of any capped KW saddle point is nonnegative
(since at least one point is strictly unsaturated). -/
theorem CappedKWSaddlePoint.threshold_nonneg {X : Type*} [Fintype X] {d : ℕ}
    {φ : X → Fin d → ℝ} {u : X → ℝ} (S : CappedKWSaddlePoint φ u)
    (hu_strict : 1 < ∑ x : X, u x) :
    0 ≤ S.threshold := by
  have hex : ∃ x : X, S.mu x < u x := by
    by_contra hall
    push Not at hall
    have hsum : ∑ x : X, u x ≤ ∑ x : X, S.mu x := sum_le_sum fun x _ => hall x
    rw [S.mem.2] at hsum
    linarith
  obtain ⟨x, hx⟩ := hex
  exact (leverageScore_nonneg S.posDef x).trans (S.le_threshold_of_lt_cap x hx)

/-- **Strong Minimax Duality Equality for Capped Kiefer–Wolfowitz**:
`inf_{μ ∈ P⁺(u)} sup_{ν ∈ P(u)} K(μ, ν) = d = sup_{ν ∈ P(u)} inf_{μ ∈ P⁺(u)} K(μ, ν)`. -/
theorem cappedKW_minimax_eq {X : Type*} [Fintype X] {d : ℕ}
    {φ : X → Fin d → ℝ} (hspan : ∀ w : Fin d → ℝ, (∀ x, φ x ⬝ᵥ w = 0) → w = 0)
    {u : X → ℝ} (hu_pos : ∀ x, 0 < u x) (hu_sum : 1 ≤ ∑ x : X, u x) :
    sInf ((fun μ => sSup ((fun ν => kwPayoff φ μ ν) '' cappedProbPolytope u)) ''
        {μ | μ ∈ cappedProbPolytope u ∧ (gramMatrix φ μ).PosDef}) = (d : ℝ) ∧
    sSup ((fun ν => sInf ((fun μ => kwPayoff φ μ ν) ''
        {μ | μ ∈ cappedProbPolytope u ∧ (gramMatrix φ μ).PosDef})) ''
        cappedProbPolytope u) = (d : ℝ) := by
  obtain ⟨S⟩ := exists_cappedKW_saddlePoint hspan hu_pos hu_sum
  set P := cappedProbPolytope u
  set Ppos := {μ : X → ℝ | μ ∈ P ∧ (gramMatrix φ μ).PosDef}
  have hS_pos : S.mu ∈ Ppos := ⟨S.mem, S.posDef⟩
  have hsup_ge : ∀ μ ∈ Ppos, (d : ℝ) ≤ sSup ((fun ν => kwPayoff φ μ ν) '' P) := by
    rintro μ ⟨hμP, hμG⟩
    have hbdd : BddAbove ((fun ν => kwPayoff φ μ ν) '' P) := by
      refine ⟨∑ x : X, u x * leverageScore φ μ x, ?_⟩
      rintro _ ⟨ν, hνP, rfl⟩
      exact sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (hνP.1 x).2 (leverageScore_nonneg hμG x)
    calc
      (d : ℝ) = kwPayoff φ μ μ := (kwPayoff_self hμG).symm
      _ ≤ sSup ((fun ν => kwPayoff φ μ ν) '' P) := le_csSup hbdd ⟨μ, hμP, rfl⟩
  have hinf_le : ∀ ν ∈ P, sInf ((fun μ => kwPayoff φ μ ν) '' Ppos) ≤ (d : ℝ) := by
    intro ν hνP
    have hbdd : BddBelow ((fun μ => kwPayoff φ μ ν) '' Ppos) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨μ, ⟨_, hμG⟩, rfl⟩
      exact sum_nonneg fun x _ => mul_nonneg (hνP.1 x).1 (leverageScore_nonneg hμG x)
    exact (csInf_le hbdd ⟨S.mu, hS_pos, rfl⟩).trans (S.payoff_le ν hνP)
  constructor
  · apply le_antisymm
    · have hbdd_inf : BddBelow ((fun μ => sSup ((fun ν => kwPayoff φ μ ν) '' P)) '' Ppos) :=
        ⟨(d : ℝ), fun _ ⟨μ, hμ, hEq⟩ => hEq ▸ hsup_ge μ hμ⟩
      refine (csInf_le hbdd_inf ⟨S.mu, hS_pos, rfl⟩).trans ?_
      exact csSup_le ⟨kwPayoff φ S.mu S.mu, ⟨S.mu, S.mem, rfl⟩⟩ fun _ ⟨ν, hνP, hEq⟩ =>
        hEq ▸ S.payoff_le ν hνP
    · exact le_csInf ⟨_, ⟨S.mu, hS_pos, rfl⟩⟩ fun _ ⟨μ, hμ, hEq⟩ => hEq ▸ hsup_ge μ hμ
  · apply le_antisymm
    · exact csSup_le ⟨_, ⟨S.mu, S.mem, rfl⟩⟩ fun _ ⟨ν, hν, hEq⟩ => hEq ▸ hinf_le ν hν
    · refine le_trans ?_ (le_csSup ⟨(d : ℝ), fun _ ⟨ν, hν, hEq⟩ => hEq ▸ hinf_le ν hν⟩
        ⟨S.mu, S.mem, rfl⟩)
      exact le_csInf ⟨_, ⟨S.mu, hS_pos, rfl⟩⟩ fun _ ⟨μ, ⟨hμP, hμG⟩, hEq⟩ =>
        hEq ▸ S.le_payoff μ hμP hμG

/-- **Classical Kiefer–Wolfowitz Equivalence Theorem (1960)** as the uncapped `u ≡ 1` case:
for any spanning feature map `φ : X → Fin d → ℝ` on a finite nonempty domain `X`, there exists a
probability distribution `μ*` with `(gramMatrix φ μ*).PosDef` and `leverageScore φ μ* x ≤ d` for
every `x ∈ X`. -/
theorem classical_kieferWolfowitz {X : Type*} [Fintype X] [Nonempty X] {d : ℕ}
    {φ : X → Fin d → ℝ} (hspan : ∀ w : Fin d → ℝ, (∀ x, φ x ⬝ᵥ w = 0) → w = 0) :
    ∃ μ ∈ cappedProbPolytope (fun _ : X => (1 : ℝ)),
      (gramMatrix φ μ).PosDef ∧ ∀ x : X, leverageScore φ μ x ≤ (d : ℝ) := by
  classical
  have hu_sum : (1 : ℝ) ≤ ∑ _x : X, (1 : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos (α := X)
  obtain ⟨S⟩ := exists_cappedKW_saddlePoint hspan (fun _ => zero_lt_one) hu_sum
  refine ⟨S.mu, S.mem, S.posDef, fun x => ?_⟩
  let δx : X → ℝ := Pi.single x 1
  have hδx_mem : δx ∈ cappedProbPolytope (fun _ : X => (1 : ℝ)) := by
    refine ⟨fun y => ?_, ?_⟩
    · simp only [δx, Pi.single_apply]
      split_ifs <;> constructor <;> linarith
    · simp only [δx, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hpay := S.payoff_le δx hδx_mem
  simpa only [kwPayoff, δx, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hpay

/-! ### Section 6: `δ`-smoothness guarantees, full-support smoothing, and spike floor -/

private theorem deltaSmooth_saturated_mass_le {X : Type*} [Fintype X] {d : ℕ}
    {φ : X → Fin d → ℝ} {ν₀ : X → ℝ} {δ : ℝ} (hδ_pos : 0 < δ)
    (S : CappedKWSaddlePoint φ (fun x => ν₀ x / δ)) :
    letI := Classical.decEq ℝ
    ∑ x ∈ univ.filter (fun x => S.mu x = ν₀ x / δ), ν₀ x ≤ δ := by
  classical
  set Ssat := univ.filter (fun x => S.mu x = ν₀ x / δ)
  have hsat_eq : ∑ x ∈ Ssat, ν₀ x = δ * ∑ x ∈ Ssat, S.mu x := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have heq : S.mu x = ν₀ x / δ := (mem_filter.1 hx).2
    rw [heq, mul_div_cancel₀ _ hδ_pos.ne']
  have hle1 : ∑ x ∈ Ssat, S.mu x ≤ 1 := by
    rw [← S.mem.2]
    exact sum_le_univ_sum_of_nonneg fun x => (S.mem.1 x).1
  rw [hsat_eq]
  nlinarith

private theorem deltaSmooth_cvar_subset_le {X : Type*} [Fintype X] {d : ℕ}
    {φ : X → Fin d → ℝ} {ν₀ : X → ℝ} {δ : ℝ}
    (hν_pos : ∀ x, 0 < ν₀ x) (hδ_pos : 0 < δ)
    (S : CappedKWSaddlePoint φ (fun x => ν₀ x / δ))
    (T : Finset X) (hT : δ ≤ ∑ x ∈ T, ν₀ x) :
    (∑ x ∈ T, ν₀ x * leverageScore φ S.mu x) / (∑ x ∈ T, ν₀ x) ≤ (d : ℝ) := by
  classical
  have hT_pos : 0 < ∑ x ∈ T, ν₀ x := lt_of_lt_of_le hδ_pos hT
  let νT : X → ℝ := fun x => if x ∈ T then ν₀ x / (∑ y ∈ T, ν₀ y) else 0
  have hνT_mem : νT ∈ cappedProbPolytope (fun x => ν₀ x / δ) := by
    refine ⟨fun x => ?_, ?_⟩
    · simp only [νT]
      split_ifs
      · exact ⟨div_nonneg (hν_pos x).le hT_pos.le,
          div_le_div_of_nonneg_left (hν_pos x).le hδ_pos hT⟩
      · exact ⟨le_rfl, (div_pos (hν_pos x) hδ_pos).le⟩
    · simp only [νT, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.sum_div, div_self hT_pos.ne']
  have hpay := S.payoff_le νT hνT_mem
  have hrew : kwPayoff φ S.mu νT =
      (∑ x ∈ T, ν₀ x * leverageScore φ S.mu x) / (∑ x ∈ T, ν₀ x) := by
    simp only [kwPayoff, νT, ite_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, div_mul_eq_mul_div, ← Finset.sum_div]
  rwa [hrew] at hpay

private theorem deltaSmooth_tail_mass_le {X : Type*} [Fintype X] {d : ℕ}
    {φ : X → Fin d → ℝ} {ν₀ : X → ℝ} {δ : ℝ}
    (hν_pos : ∀ x, 0 < ν₀ x) (hν_sum : ∑ x : X, ν₀ x = 1)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (S : CappedKWSaddlePoint φ (fun x => ν₀ x / δ))
    {t : ℝ} (ht : (d : ℝ) < t) :
    letI := Classical.decPred fun x => t ≤ leverageScore φ S.mu x
    ∑ x ∈ univ.filter (fun x => t ≤ leverageScore φ S.mu x), ν₀ x ≤ δ * (d : ℝ) / t := by
  classical
  set St := univ.filter (fun x => t ≤ leverageScore φ S.mu x)
  have ht_pos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg d) ht
  have hsub_pos : 0 < t - S.threshold := by linarith [S.threshold_le]
  rcases eq_or_lt_of_le hδ_le with rfl | hδ_lt
  · have hμ_eq : ∀ x, S.mu x = ν₀ x := fun x => by
      by_contra hne
      have hlt : S.mu x < ν₀ x := lt_of_le_of_ne (by simpa only [div_one] using (S.mem.1 x).2) hne
      have hsum_lt : ∑ y : X, S.mu y < ∑ y : X, ν₀ y :=
        sum_lt_sum (fun y _ => by simpa only [div_one] using (S.mem.1 y).2)
          ⟨x, Finset.mem_univ x, hlt⟩
      rw [S.mem.2, hν_sum] at hsum_lt; linarith
    have h1 : t * ∑ x ∈ St, ν₀ x ≤ (d : ℝ) := by
      rw [← S.payoff_self, kwPayoff, Finset.mul_sum]
      refine (sum_le_sum fun x hx => ?_).trans (sum_le_univ_sum_of_nonneg fun x =>
        mul_nonneg (S.mem.1 x).1 (leverageScore_nonneg S.posDef x))
      rw [hμ_eq x, mul_comm]
      exact mul_le_mul_of_nonneg_left (mem_filter.1 hx).2 (hν_pos x).le
    rw [one_mul]; exact (le_div_iff₀ ht_pos).2 (by linarith)
  · have hu_strict : 1 < ∑ x : X, ν₀ x / δ := by
      rw [← Finset.sum_div, hν_sum]; exact (one_lt_div hδ_pos).2 hδ_lt
    have hlam_nonneg : 0 ≤ S.threshold := S.threshold_nonneg hu_strict
    have hwf_le : (t - S.threshold) * (∑ x ∈ St, ν₀ x) / δ ≤ (d : ℝ) - S.threshold := by
      have h1 : ∑ x ∈ St, (ν₀ x / δ) * (t - S.threshold) ≤
          ∑ x : X, (ν₀ x / δ) * max (leverageScore φ S.mu x - S.threshold) 0 := by
        refine (sum_le_sum fun x hx => ?_).trans (sum_le_univ_sum_of_nonneg fun x =>
          mul_nonneg (div_pos (hν_pos x) hδ_pos).le (le_max_right _ _))
        exact mul_le_mul_of_nonneg_left
          ((sub_le_sub_right (mem_filter.1 hx).2 _).trans (le_max_left _ _))
          (div_pos (hν_pos x) hδ_pos).le
      have h2 : ∑ x ∈ St, (ν₀ x / δ) * (t - S.threshold) =
          (t - S.threshold) * (∑ x ∈ St, ν₀ x) / δ := by
        rw [← Finset.sum_mul, ← Finset.sum_div]; ring
      linarith [S.waterFilling_eq]
    have h3 : (t - S.threshold) * (∑ x ∈ St, ν₀ x) ≤ δ * ((d : ℝ) - S.threshold) := by
      linarith [(div_le_iff₀ hδ_pos).1 hwf_le]
    have h4 : (d : ℝ) - S.threshold ≤ (d : ℝ) / t * (t - S.threshold) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht_pos]; nlinarith [S.threshold_le, hlam_nonneg]
    have h5 : (t - S.threshold) * (∑ x ∈ St, ν₀ x) ≤ (t - S.threshold) * (δ * (d : ℝ) / t) := by
      have h6 := mul_le_mul_of_nonneg_left h4 hδ_pos.le
      linarith [show δ * ((d : ℝ) / t * (t - S.threshold)) =
        (t - S.threshold) * (δ * (d : ℝ) / t) by ring]
    exact le_of_mul_le_mul_left h5 hsub_pos

private theorem deltaSmooth_pointwise_le {X : Type*} [Fintype X] {d : ℕ}
    {φ : X → Fin d → ℝ} {ν₀ : X → ℝ} {δ : ℝ}
    (hν_pos : ∀ x, 0 < ν₀ x) (hδ_pos : 0 < δ)
    (S : CappedKWSaddlePoint φ (fun x => ν₀ x / δ)) {x : X} (hνx : ν₀ x ≤ δ) :
    leverageScore φ S.mu x ≤ δ * (d : ℝ) / ν₀ x := by
  rcases eq_or_lt_of_le (S.mem.1 x).2 with hsat | hunsat
  · have hterm : S.mu x * leverageScore φ S.mu x ≤ (d : ℝ) := by
      rw [← S.payoff_self, kwPayoff]
      exact single_le_sum (fun y _ => mul_nonneg (S.mem.1 y).1 (leverageScore_nonneg S.posDef y))
        (Finset.mem_univ x)
    rw [hsat] at hterm
    exact (le_div_iff₀ (hν_pos x)).2 (by
      have hmul := mul_le_mul_of_nonneg_left hterm hδ_pos.le
      have hcancel : δ * (ν₀ x / δ * leverageScore φ S.mu x) = leverageScore φ S.mu x * ν₀ x := by
        field_simp [hδ_pos.ne']
      linarith)
  · have hle_d : leverageScore φ S.mu x ≤ (d : ℝ) :=
      (S.le_threshold_of_lt_cap x hunsat).trans S.threshold_le
    have h1 : (1 : ℝ) ≤ δ / ν₀ x := (one_le_div (hν_pos x)).2 hνx
    have h2 : (d : ℝ) ≤ δ * (d : ℝ) / ν₀ x := by
      have hm := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg d)
      rw [one_mul, div_mul_eq_mul_div] at hm
      exact hm
    exact hle_d.trans h2

/-- **`δ`-Smooth Capped Kiefer–Wolfowitz Leverage Bounds**:
given any positive reference probability distribution `ν₀` and smoothness parameter `0 < δ ≤ 1`,
the capped saddle point `S` for `u(x) = ν₀(x) / δ` gives a `δ`-smooth measure `μ*` obeying:
1. `(1 - δ)`-dense unsaturated set: `ν₀({x | μ* x = ν₀ x / δ}) ≤ δ`, and every unsaturated point
   satisfies `L_{μ*}(x) ≤ S.threshold ≤ d`.
2. CVaR subset-average bound: for every `T : Finset X` with `δ ≤ ∑ x ∈ T, ν₀ x`,
   `(∑ x ∈ T, ν₀ x * L_{μ*}(x)) / (∑ x ∈ T, ν₀ x) ≤ d`.
3. Markov tail bound: for every `t > d`,
   `∑ x ∈ univ.filter (fun x => t ≤ L_{μ*}(x)), ν₀ x ≤ δ * d / t`.
4. Pointwise bound: whenever `ν₀ x ≤ δ`, `L_{μ*}(x) ≤ δ * d / ν₀ x`. -/
theorem exists_deltaSmooth_cappedKW {X : Type*} [Fintype X] {d : ℕ}
    {φ : X → Fin d → ℝ} (hspan : ∀ w : Fin d → ℝ, (∀ x, φ x ⬝ᵥ w = 0) → w = 0)
    {ν₀ : X → ℝ} (hν_pos : ∀ x, 0 < ν₀ x) (hν_sum : ∑ x : X, ν₀ x = 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    ∃ S : CappedKWSaddlePoint φ (fun x => ν₀ x / δ),
      IsDeltaSmooth ν₀ δ S.mu ∧
      (∑ x ∈ univ.filter (fun x => S.mu x = ν₀ x / δ), ν₀ x ≤ δ) ∧
      (∀ x, S.mu x ≠ ν₀ x / δ → leverageScore φ S.mu x ≤ S.threshold) ∧
      (∀ T : Finset X, δ ≤ ∑ x ∈ T, ν₀ x →
        (∑ x ∈ T, ν₀ x * leverageScore φ S.mu x) / (∑ x ∈ T, ν₀ x) ≤ (d : ℝ)) ∧
      (∀ t : ℝ, (d : ℝ) < t →
        ∑ x ∈ univ.filter (fun x => t ≤ leverageScore φ S.mu x), ν₀ x ≤ δ * (d : ℝ) / t) ∧
      (∀ x : X, ν₀ x ≤ δ → leverageScore φ S.mu x ≤ δ * (d : ℝ) / ν₀ x) := by
  classical
  have hu_pos : ∀ x, 0 < ν₀ x / δ := fun x => div_pos (hν_pos x) hδ_pos
  have hu_sum : 1 ≤ ∑ x : X, ν₀ x / δ := by
    rw [← Finset.sum_div, hν_sum]; exact (one_le_div hδ_pos).2 hδ_le
  obtain ⟨S⟩ := exists_cappedKW_saddlePoint hspan hu_pos hu_sum
  exact ⟨S, S.mem, deltaSmooth_saturated_mass_le hδ_pos S,
    fun x hne => S.le_threshold_of_lt_cap x (lt_of_le_of_ne (S.mem.1 x).2 hne),
    deltaSmooth_cvar_subset_le hν_pos hδ_pos S,
    fun _ ht => deltaSmooth_tail_mass_le hν_pos hν_sum hδ_pos hδ_le S ht,
    fun _ hνx => deltaSmooth_pointwise_le hν_pos hδ_pos S hνx⟩

/-- **Loewner monotonicity of inverse quadratic forms**: if `B ≻ 0`, `A ≻ 0`, and `A - B ⪰ 0`,
then `vᵀ A⁻¹ v ≤ vᵀ B⁻¹ v`. -/
private theorem inv_quadForm_le_of_sub_posSemidef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : (A - B).PosSemidef) (v : Fin d → ℝ) :
    v ⬝ᵥ (A⁻¹ *ᵥ v) ≤ v ⬝ᵥ (B⁻¹ *ᵥ v) := by
  set u := A⁻¹ *ᵥ v
  have hAu : A *ᵥ u = v := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have huv_eq : u ⬝ᵥ v = v ⬝ᵥ u := dotProduct_comm u v
  have hB_le : u ⬝ᵥ (B *ᵥ u) ≤ u ⬝ᵥ v := by
    have h0 : 0 ≤ u ⬝ᵥ ((A - B) *ᵥ u) := by
      simpa only [star_trivial] using hAB.dotProduct_mulVec_nonneg u
    rw [sub_mulVec, dotProduct_sub, hAu] at h0
    linarith
  have hcs := sq_dotProduct_le_inv_quadForm_mul_quadForm hB u v
  have huv_nonneg : 0 ≤ u ⬝ᵥ v := by
    rw [huv_eq]
    simpa only [u, star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg v
  rcases huv_nonneg.eq_or_lt with h0 | hpos
  · rw [← huv_eq, ← h0]
    simpa only [star_trivial] using hB.inv.posSemidef.dotProduct_mulVec_nonneg v
  · have hB_nonneg : 0 ≤ v ⬝ᵥ (B⁻¹ *ᵥ v) := by
      simpa only [star_trivial] using hB.inv.posSemidef.dotProduct_mulVec_nonneg v
    have hsq : (u ⬝ᵥ v) * (u ⬝ᵥ v) ≤ (v ⬝ᵥ (B⁻¹ *ᵥ v)) * (u ⬝ᵥ v) := by
      calc
        (u ⬝ᵥ v) * (u ⬝ᵥ v) = (u ⬝ᵥ v) ^ 2 := (sq _).symm
        _ ≤ (v ⬝ᵥ (B⁻¹ *ᵥ v)) * (u ⬝ᵥ (B *ᵥ u)) := hcs
        _ ≤ (v ⬝ᵥ (B⁻¹ *ᵥ v)) * (u ⬝ᵥ v) := mul_le_mul_of_nonneg_left hB_le hB_nonneg
    rw [← huv_eq]
    exact le_of_mul_le_mul_right hsq hpos

/-- **Full-support `ε`-smoothing preserves `δ`-smoothness and bounds leverage inflation by
`(1 - ε)⁻¹`**: if `μ` is `δ`-smooth relative to `ν₀` with `M(μ) ≻ 0`, and `0 < ε < 1`, then
`μ_ε := (1 - ε) • μ + ε • ν₀` is strictly positive everywhere, remains `δ`-smooth relative to
`ν₀`, has `M(μ_ε) ≻ 0`, and obeys `L_{μ_ε}(x) ≤ (1 - ε)⁻¹ * L_μ(x)` for all `x`. -/
theorem leverageScore_convexComb_le {X : Type*} [Fintype X] {d : ℕ}
    {φ : X → Fin d → ℝ} {ν₀ μ : X → ℝ} {δ ε : ℝ}
    (hν_pos : ∀ x, 0 < ν₀ x) (hν_sum : ∑ x : X, ν₀ x = 1)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hμ_sm : IsDeltaSmooth ν₀ δ μ) (hG : (gramMatrix φ μ).PosDef)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    let με : X → ℝ := fun x => (1 - ε) * μ x + ε * ν₀ x
    (∀ x, 0 < με x) ∧ IsDeltaSmooth ν₀ δ με ∧ (gramMatrix φ με).PosDef ∧
      ∀ x : X, leverageScore φ με x ≤ (1 - ε)⁻¹ * leverageScore φ μ x := by
  intro με
  have h1ε : 0 < 1 - ε := sub_pos.2 hε_lt
  have hμε_pos : ∀ x, 0 < με x := fun x =>
    add_pos_of_nonneg_of_pos (mul_nonneg h1ε.le (hμ_sm.1 x).1) (mul_pos hε_pos (hν_pos x))
  have hμε_sm : IsDeltaSmooth ν₀ δ με := by
    refine ⟨fun x => ⟨(hμε_pos x).le, ?_⟩, ?_⟩
    · have hν_le : ν₀ x ≤ ν₀ x / δ := by
        exact (le_div_iff₀ hδ_pos).2 (mul_le_of_le_one_right (hν_pos x).le hδ_le)
      calc
        (1 - ε) * μ x + ε * ν₀ x ≤ (1 - ε) * (ν₀ x / δ) + ε * (ν₀ x / δ) :=
          add_le_add (mul_le_mul_of_nonneg_left (hμ_sm.1 x).2 h1ε.le)
            (mul_le_mul_of_nonneg_left hν_le hε_pos.le)
        _ = ν₀ x / δ := by ring
    · simp only [με, Finset.sum_add_distrib, ← Finset.mul_sum, hμ_sm.2, hν_sum]
      ring
  have hG_split : gramMatrix φ με = (1 - ε) • gramMatrix φ μ + ε • gramMatrix φ ν₀ := by
    simp only [gramMatrix, με, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
  have hG_sub : (gramMatrix φ με - (1 - ε) • gramMatrix φ μ).PosSemidef := by
    rw [hG_split, add_sub_cancel_left]
    exact (gramMatrix_posSemidef φ fun x => (hν_pos x).le).smul hε_pos.le
  have hG_scaled : ((1 - ε) • gramMatrix φ μ).PosDef := hG.smul h1ε
  have hGμε : (gramMatrix φ με).PosDef := by
    rw [hG_split]
    exact hG_scaled.add_posSemidef ((gramMatrix_posSemidef φ fun x => (hν_pos x).le).smul hε_pos.le)
  refine ⟨hμε_pos, hμε_sm, hGμε, fun x => ?_⟩
  have hle := inv_quadForm_le_of_sub_posSemidef hGμε hG_scaled hG_sub (φ x)
  have hinv_smul : ((1 - ε) • gramMatrix φ μ)⁻¹ = (1 - ε)⁻¹ • (gramMatrix φ μ)⁻¹ := by
    have hunit : IsUnit ((1 - ε) • gramMatrix φ μ) :=
      (isUnit_iff_isUnit_det _).2 hG_scaled.det_pos.ne'.isUnit
    have hmul : ((1 - ε) • gramMatrix φ μ) * ((1 - ε)⁻¹ • (gramMatrix φ μ)⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h1ε.ne', one_smul,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hG.isUnit)]
    calc
      ((1 - ε) • gramMatrix φ μ)⁻¹
          = ((1 - ε) • gramMatrix φ μ)⁻¹ *
              (((1 - ε) • gramMatrix φ μ) * ((1 - ε)⁻¹ • (gramMatrix φ μ)⁻¹)) := by
            rw [hmul, Matrix.mul_one]
      _ = (((1 - ε) • gramMatrix φ μ)⁻¹ * ((1 - ε) • gramMatrix φ μ)) *
            ((1 - ε)⁻¹ • (gramMatrix φ μ)⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = (1 - ε)⁻¹ • (gramMatrix φ μ)⁻¹ := by
            rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mul]
  rw [leverageScore, leverageScore]
  calc
    φ x ⬝ᵥ ((gramMatrix φ με)⁻¹ *ᵥ φ x)
        ≤ φ x ⬝ᵥ (((1 - ε) • gramMatrix φ μ)⁻¹ *ᵥ φ x) := hle
    _ = (1 - ε)⁻¹ * (φ x ⬝ᵥ ((gramMatrix φ μ)⁻¹ *ᵥ φ x)) := by
        rw [hinv_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Sharp Spike-Tower Lower Bound**: if the indicator `1_E` of a nonempty subset `E ⊆ X` lies in
the feature span `{x ↦ c ⬝ᵥ φ x}`, then for every `δ`-smooth probability distribution `μ` with
`M(μ) ≻ 0` and every `x ∈ E`, `δ / (∑ y ∈ E, ν₀ y) ≤ leverageScore φ μ x`. In particular, sub-`δ`
indicators inevitably saturate with leverage `≥ δ / ν₀(E)`. -/
theorem indicator_leverageScore_ge {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    {φ : X → Fin d → ℝ} {ν₀ μ : X → ℝ} {δ : ℝ} {E : Finset X}
    (hν_pos : ∀ x, 0 < ν₀ x) (hδ_pos : 0 < δ)
    (hμ_sm : IsDeltaSmooth ν₀ δ μ) (hG : (gramMatrix φ μ).PosDef)
    (hE_span : ∃ c : Fin d → ℝ, ∀ x : X, c ⬝ᵥ φ x = if x ∈ E then 1 else 0)
    {x : X} (hx : x ∈ E) :
    δ / (∑ y ∈ E, ν₀ y) ≤ leverageScore φ μ x := by
  obtain ⟨c, hc⟩ := hE_span
  have hcs := sq_dotProduct_le_leverageScore_mul_quadForm hG c x
  simp only [hc x, hx, ↓reduceIte, one_pow] at hcs
  rw [dotProduct_gramMatrix_mulVec] at hcs
  have hq : ∑ y : X, μ y * (c ⬝ᵥ φ y) ^ 2 = ∑ y ∈ E, μ y := by
    have h1 : ∀ y : X, μ y * (c ⬝ᵥ φ y) ^ 2 = if y ∈ E then μ y else 0 := fun y => by
      rw [hc y]
      split_ifs <;> ring
    simp only [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hq] at hcs
  have hE_mass_le : ∑ y ∈ E, μ y ≤ (∑ y ∈ E, ν₀ y) / δ := by
    rw [Finset.sum_div]
    exact sum_le_sum fun y _ => (hμ_sm.1 y).2
  have hνE_pos : 0 < ∑ y ∈ E, ν₀ y :=
    sum_pos (fun y _ => hν_pos y) ⟨x, hx⟩
  have hL_nonneg : 0 ≤ leverageScore φ μ x := leverageScore_nonneg hG x
  have hbound : 1 ≤ leverageScore φ μ x * ((∑ y ∈ E, ν₀ y) / δ) :=
    hcs.trans (mul_le_mul_of_nonneg_left hE_mass_le hL_nonneg)
  rw [div_le_iff₀ hνE_pos]
  have hmul := mul_le_mul_of_nonneg_left hbound hδ_pos.le
  have hrhs : δ * (leverageScore φ μ x * ((∑ y ∈ E, ν₀ y) / δ)) =
      leverageScore φ μ x * ∑ y ∈ E, ν₀ y := by
    field_simp [hδ_pos.ne']
  linarith

end Cslib.Convex.CappedKieferWolfowitz
