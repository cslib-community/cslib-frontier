/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.MvPolynomial.Hessian
public import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Brändén–Huh Lorentzian Homogeneous Polynomials and Gurvits Strong Log-Concavity

Real multivariate formalization of Lorentzian polynomials (Brändén and Huh, 2020; Anari, Liu,
Oveis Gharan, and Vinzant, 2024; Gurvits, 2009): Cauchy–Sylvester Lorentzian signature, discrete
M-convex supports, the three-way equivalence between `IsLorentzian`, `IsStronglyLogConcave`, and
`InStrictLorentzianClosure`, closure under `pderiv`, `dirDeriv`, canonical
`MvPolynomial.linearSubst`, `MvPolynomial.rename`, and products, and Newton's ultra-log-concavity.

## Main definitions

* `Cslib.Lorentzian.HasAtMostOnePosEig`: Cauchy–Sylvester Lorentzian signature on real symmetric
  matrices.
* `Cslib.Lorentzian.IsMConvexSupport`: Murota's discrete-polymatroid exchange axiom on supports.
* `Cslib.Lorentzian.IsAllPosCoeff`, `Cslib.Lorentzian.iterPDeriv`, `Cslib.Lorentzian.posOrthant`,
  `Cslib.Lorentzian.dirDeriv`, `Cslib.Lorentzian.bivHomog`.
* `Cslib.Lorentzian.IsStrictlyLorentzian`, `Cslib.Lorentzian.IsLorentzian`,
  `Cslib.Lorentzian.IsStronglyLogConcave`, `Cslib.Lorentzian.InStrictLorentzianClosure`.

## Main results

* `Cslib.Lorentzian.HasAtMostOnePosEig.transpose_mul`,
  `Cslib.Lorentzian.HasAtMostOnePosEig.sub_of_quad_nonneg`,
  `Cslib.Lorentzian.HasAtMostOnePosEig.strict_sub_of_quad_pos`,
  `Cslib.Lorentzian.hasAtMostOnePosEig_of_tendsto`.
* `Cslib.Lorentzian.coeff_iterPDeriv`, `Cslib.Lorentzian.iterPDeriv_zero`,
  `Cslib.Lorentzian.iterPDeriv_single`, `Cslib.Lorentzian.iterPDeriv_add_single`,
  `Cslib.Lorentzian.iterPDeriv_add`, `Cslib.Lorentzian.iterPDeriv_pderiv`,
  `Cslib.Lorentzian.iterPDeriv_zero_poly`, `Cslib.Lorentzian.isHomogeneous_iterPDeriv`,
  `Cslib.Lorentzian.IsLorentzian.iterPDeriv`.
* `Cslib.Lorentzian.isLorentzian_iff_isStronglyLogConcave`: Brändén–Huh Theorem 2.30.
* `Cslib.Lorentzian.isLorentzian_iff_inStrictLorentzianClosure`: Brändén–Huh Theorems 2.25 & 2.30.
* `Cslib.Lorentzian.IsLorentzian.concaveOn_log_and_hessian`: log-concavity and positive-orthant
  Lorentzian Hessian of every Lorentzian polynomial.
* `Cslib.Lorentzian.IsLorentzian.pderiv`, `Cslib.Lorentzian.IsLorentzian.dirDeriv`,
  `Cslib.Lorentzian.IsLorentzian.linearSubst`, `Cslib.Lorentzian.IsLorentzian.rename`,
  `Cslib.Lorentzian.IsLorentzian.mul`.
* `Cslib.Lorentzian.coeff_bivHomog`, `Cslib.Lorentzian.bivHomog_isHomogeneous`,
  `Cslib.Lorentzian.isLorentzian_bivHomog_iff`, and
  `Cslib.Lorentzian.newton_ultraLogConcave_of_splits`.

## Scope

This module develops the real multivariate Lorentzian theory and its core operator closures over
`ℝ`. Tangent-hyperplane strictness, polarization, and matroid applications (Mason III) are
developed in downstream modules.

## References

* P. Brändén and J. Huh, *Lorentzian polynomials*, Annals of Mathematics 192(3), pp. 821–891,
  2020.
* N. Anari, K. Liu, S. Oveis Gharan, and C. Vinzant, *Log-concave polynomials II: High-dimensional
  walks and an FPRAS for counting bases of a matroid*, Annals of Mathematics 199(1), pp. 259–299,
  2024.
* L. Gurvits, *On multivariate Newton-like inequalities*, in *Advances in Combinatorial
  Mathematics*, pp. 61–78, Springer, 2009 (arXiv:0812.3687).
-/

public section

namespace Cslib.Lorentzian

open Finset Matrix MvPolynomial
open scoped BigOperators

/-! ### Section 1: Cauchy–Sylvester Lorentzian Signature & Discrete M-Convexity -/

/-- A real symmetric matrix `H` has **at most one positive eigenvalue** (Cauchy–Sylvester form). -/
@[expose] def HasAtMostOnePosEig {σ : Type*} [Fintype σ] (H : Matrix σ σ ℝ) : Prop :=
  H.IsSymm ∧ ∀ u v : σ → ℝ,
    0 < dotProduct u (H.mulVec u) →
      dotProduct u (H.mulVec u) * dotProduct v (H.mulVec v) ≤ (dotProduct u (H.mulVec v)) ^ 2

private lemma dotProduct_mulVec_symm {σ : Type*} [Fintype σ] {H : Matrix σ σ ℝ}
    (hH : H.IsSymm) (u v : σ → ℝ) :
    dotProduct u (H.mulVec v) = dotProduct v (H.mulVec u) := by
  calc dotProduct u (H.mulVec v)
      = dotProduct (u ᵥ* H) v := dotProduct_mulVec u H v
    _ = dotProduct (Hᵀ *ᵥ u) v := by rw [← mulVec_transpose]
    _ = dotProduct (H *ᵥ u) v := by rw [hH.eq]
    _ = dotProduct v (H *ᵥ u) := dotProduct_comm _ _

private lemma quad_add_smul {σ : Type*} [Fintype σ] {H : Matrix σ σ ℝ}
    (hH : H.IsSymm) (u v : σ → ℝ) (t : ℝ) :
    dotProduct (v + t • u) (H.mulVec (v + t • u)) =
      t ^ 2 * dotProduct u (H.mulVec u) +
        2 * t * dotProduct u (H.mulVec v) + dotProduct v (H.mulVec v) := by
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_symm hH v u]
  ring

private lemma hasAtMostOnePosEig_of_orth_nonpos {σ : Type*} [Fintype σ] {H : Matrix σ σ ℝ}
    (hH : H.IsSymm) {w : σ → ℝ}
    (horth : ∀ y : σ → ℝ, dotProduct w (H.mulVec y) = 0 → dotProduct y (H.mulVec y) ≤ 0) :
    HasAtMostOnePosEig H := by
  refine ⟨hH, fun u v hu => ?_⟩
  set α := dotProduct u (H.mulVec u)
  set γ := dotProduct u (H.mulVec v)
  let z : σ → ℝ := α • v - γ • u
  have huz : dotProduct u (H.mulVec z) = 0 := by
    simp only [z, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  have hzz : dotProduct z (H.mulVec z) ≤ 0 := by
    by_cases hwz : dotProduct w (H.mulVec z) = 0
    · exact horth z hwz
    · set β := dotProduct w (H.mulVec z)
      set δ := dotProduct w (H.mulVec u)
      let y : σ → ℝ := β • u - δ • z
      have hwy : dotProduct w (H.mulVec y) = 0 := by
        simp only [y, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        ring
      have hyy : dotProduct y (H.mulVec y) ≤ 0 := horth y hwy
      have hyy_eq : dotProduct y (H.mulVec y) =
          β ^ 2 * dotProduct u (H.mulVec u) + δ ^ 2 * dotProduct z (H.mulVec z) := by
        simp only [y, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_symm hH z u, huz]
        ring
      rw [hyy_eq] at hyy
      have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hwz
      have hpos : 0 < β ^ 2 * dotProduct u (H.mulVec u) := mul_pos hβ2 hu
      have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
      nlinarith
  have hzz_eq : dotProduct z (H.mulVec z) =
      α * (α * dotProduct v (H.mulVec v) - γ ^ 2) := by
    simp only [z, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_symm hH v u]
    ring
  rw [hzz_eq] at hzz
  nlinarith

private lemma hasAtMostOnePosEig_smul {σ : Type*} [Fintype σ] {H : Matrix σ σ ℝ}
    (hH : HasAtMostOnePosEig H) {c : ℝ} (hc : 0 ≤ c) :
    HasAtMostOnePosEig (c • H) := by
  refine ⟨by rw [Matrix.IsSymm, transpose_smul, hH.1.eq], fun u v hu => ?_⟩
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at hu ⊢
  rcases eq_or_lt_of_le hc with rfl | hcp
  · simp only [zero_mul, lt_self_iff_false] at hu
  · have hu' : 0 < dotProduct u (H.mulVec u) := pos_of_mul_pos_right hu hc
    have hcs := hH.2 u v hu'
    nlinarith [sq_nonneg c]

private lemma hasAtMostOnePosEig_zero {σ : Type*} [Fintype σ] :
    HasAtMostOnePosEig (0 : Matrix σ σ ℝ) := by
  refine ⟨by ext i j; rfl, fun u _ hu => ?_⟩
  simp only [zero_mulVec, dotProduct_zero, lt_self_iff_false] at hu

/-- Congruence invariance `Aᵀ H A` of Lorentzian matrix signature. -/
theorem HasAtMostOnePosEig.transpose_mul {σ τ : Type*} [Fintype σ] [Fintype τ]
    {H : Matrix σ σ ℝ} (hH : HasAtMostOnePosEig H) (A : Matrix σ τ ℝ) :
    HasAtMostOnePosEig (A.transpose * H * A) := by
  have hsym : (Aᵀ * H * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hH.1.eq,
      Matrix.mul_assoc]
  have hquad : ∀ x y : τ → ℝ,
      dotProduct x ((Aᵀ * H * A).mulVec y) = dotProduct (A.mulVec x) (H.mulVec (A.mulVec y)) := by
    intro x y
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  refine ⟨hsym, fun u v hu => ?_⟩
  rw [hquad u u] at hu ⊢
  rw [hquad v v, hquad u v]
  exact hH.2 (A.mulVec u) (A.mulVec v) hu

private lemma sub_quad_aux {σ : Type*} [Fintype σ] {K E : Matrix σ σ ℝ}
    (hK : HasAtMostOnePosEig K) (hEsym : E.IsSymm)
    {u v : σ → ℝ} (hu : 0 < dotProduct u ((K - E).mulVec u))
    (hEu : 0 ≤ dotProduct u (E.mulVec u)) :
    let t₀ := -(dotProduct u (K.mulVec v)) / dotProduct u (K.mulVec u)
    dotProduct (v + t₀ • u) (K.mulVec (v + t₀ • u)) ≤ 0 ∧
      0 < dotProduct u (K.mulVec u) ∧ (K - E).IsSymm := by
  have hsym : (K - E).IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, hK.1.eq, hEsym.eq]
  have huK : 0 < dotProduct u (K.mulVec u) := by
    have hsub : dotProduct u ((K - E).mulVec u) =
        dotProduct u (K.mulVec u) - dotProduct u (E.mulVec u) := by
      simp only [sub_mulVec, dotProduct_sub]
    linarith
  refine ⟨?_, huK, hsym⟩
  set t₀ := -(dotProduct u (K.mulVec v)) / dotProduct u (K.mulVec u)
  rw [quad_add_smul hK.1 u v t₀]
  have hcs := hK.2 u v huK
  have hne : dotProduct u (K.mulVec u) ≠ 0 := huK.ne'
  have hcalc : t₀ ^ 2 * dotProduct u (K.mulVec u) +
      2 * t₀ * dotProduct u (K.mulVec v) + dotProduct v (K.mulVec v) =
      (dotProduct u (K.mulVec u) * dotProduct v (K.mulVec v) -
        (dotProduct u (K.mulVec v)) ^ 2) / dotProduct u (K.mulVec u) := by
    dsimp only [t₀]; field_simp [hne]; ring
  rw [hcalc]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) huK.le

/-- Subtracting a positive semidefinite quadratic form preserves Lorentzian signature. -/
theorem HasAtMostOnePosEig.sub_of_quad_nonneg {σ : Type*} [Fintype σ]
    {K E : Matrix σ σ ℝ} (hK : HasAtMostOnePosEig K) (hEsym : E.IsSymm)
    (hE : ∀ v : σ → ℝ, 0 ≤ dotProduct v (E.mulVec v)) :
    HasAtMostOnePosEig (K - E) := by
  have hsym : (K - E).IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, hK.1.eq, hEsym.eq]
  refine ⟨hsym, fun u v hu => ?_⟩
  obtain ⟨hwK, _, _⟩ := sub_quad_aux hK hEsym hu (hE u)
  set t₀ := -(dotProduct u (K.mulVec v)) / dotProduct u (K.mulVec u)
  have hwH : dotProduct (v + t₀ • u) ((K - E).mulVec (v + t₀ • u)) ≤ 0 := by
    have hsub : dotProduct (v + t₀ • u) ((K - E).mulVec (v + t₀ • u)) =
        dotProduct (v + t₀ • u) (K.mulVec (v + t₀ • u)) -
          dotProduct (v + t₀ • u) (E.mulVec (v + t₀ • u)) := by
      simp only [sub_mulVec, dotProduct_sub]
    linarith [hE (v + t₀ • u)]
  rw [quad_add_smul hsym u v t₀] at hwH
  have hsq : 0 ≤ (t₀ * dotProduct u ((K - E).mulVec u) + dotProduct u ((K - E).mulVec v)) ^ 2 :=
    sq_nonneg _
  nlinarith

/-- Subtracting a strictly positive definite quadratic form yields strict Lorentzian signature. -/
theorem HasAtMostOnePosEig.strict_sub_of_quad_pos {σ : Type*} [Fintype σ]
    {K E : Matrix σ σ ℝ} (hK : HasAtMostOnePosEig K) (hEsym : E.IsSymm)
    (hE : ∀ v : σ → ℝ, v ≠ 0 → 0 < dotProduct v (E.mulVec v))
    {u v : σ → ℝ} (hu : 0 < dotProduct u ((K - E).mulVec u)) (huv : ∀ c : ℝ, v ≠ c • u) :
    dotProduct u ((K - E).mulVec u) * dotProduct v ((K - E).mulVec v) <
      (dotProduct u ((K - E).mulVec v)) ^ 2 := by
  have hEu : 0 ≤ dotProduct u (E.mulVec u) := by
    by_cases h0 : u = 0
    · subst h0; simp only [mulVec_zero, dotProduct_zero, le_refl]
    · exact (hE u h0).le
  obtain ⟨hwK, _, hsym⟩ := sub_quad_aux hK hEsym hu hEu
  set t₀ := -(dotProduct u (K.mulVec v)) / dotProduct u (K.mulVec u)
  have hw_ne : v + t₀ • u ≠ 0 := fun h => by
    apply huv (-t₀)
    calc v = (v + t₀ • u) + (-t₀) • u := by rw [neg_smul]; abel
      _ = (-t₀) • u := by rw [h, zero_add]
  have hwH : dotProduct (v + t₀ • u) ((K - E).mulVec (v + t₀ • u)) < 0 := by
    have hsub : dotProduct (v + t₀ • u) ((K - E).mulVec (v + t₀ • u)) =
        dotProduct (v + t₀ • u) (K.mulVec (v + t₀ • u)) -
          dotProduct (v + t₀ • u) (E.mulVec (v + t₀ • u)) := by
      simp only [sub_mulVec, dotProduct_sub]
    linarith [hE (v + t₀ • u) hw_ne]
  rw [quad_add_smul hsym u v t₀] at hwH
  have hsq : 0 ≤ (t₀ * dotProduct u ((K - E).mulVec u) + dotProduct u ((K - E).mulVec v)) ^ 2 :=
    sq_nonneg _
  nlinarith

/-- Pointwise limit closure of `HasAtMostOnePosEig`. -/
theorem hasAtMostOnePosEig_of_tendsto {σ : Type*} [Fintype σ]
    {seq : ℕ → Matrix σ σ ℝ} {H : Matrix σ σ ℝ}
    (hseq : ∀ k, HasAtMostOnePosEig (seq k))
    (hlim : ∀ i j, Filter.Tendsto (fun k => seq k i j) Filter.atTop (nhds (H i j))) :
    HasAtMostOnePosEig H := by
  classical
  have hsym : H.IsSymm := by
    ext i j
    have h1 := hlim j i
    have h2 : Filter.Tendsto (fun k => seq k j i) Filter.atTop (nhds (H i j)) := by
      have heq : (fun k => seq k j i) = (fun k => seq k i j) := by
        funext k; exact (hseq k).1.apply i j
      rw [heq]; exact hlim i j
    exact tendsto_nhds_unique h1 h2
  have hdot : ∀ u v : σ → ℝ,
      Filter.Tendsto (fun k => dotProduct u ((seq k).mulVec v))
        Filter.atTop (nhds (dotProduct u (H.mulVec v))) := by
    intro u v
    simp only [dotProduct, mulVec]
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    refine Filter.Tendsto.const_mul (u i) ?_
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    exact (hlim i j).mul_const (v j)
  refine ⟨hsym, fun u v hu => ?_⟩
  have hev : ∀ᶠ k in Filter.atTop, 0 < dotProduct u ((seq k).mulVec u) :=
    (hdot u u).eventually (lt_mem_nhds hu)
  have hle : ∀ᶠ k in Filter.atTop,
      dotProduct u ((seq k).mulVec u) * dotProduct v ((seq k).mulVec v) ≤
        (dotProduct u ((seq k).mulVec v)) ^ 2 :=
    hev.mono fun k hk => (hseq k).2 u v hk
  exact le_of_tendsto_of_tendsto ((hdot u u).mul (hdot v v)) ((hdot u v).pow 2) hle

/-- **Discrete-polymatroid M-convexity** (Murota exchange axiom) on multi-index supports. -/
@[expose] def IsMConvexSupport {σ : Type*} (S : Finset (σ →₀ ℕ)) : Prop :=
  ∀ α ∈ S, ∀ β ∈ S, ∀ i : σ, β i < α i →
    ∃ j : σ, α j < β j ∧ α - Finsupp.single i 1 + Finsupp.single j 1 ∈ S

/-! ### Section 2: Strictly Lorentzian, Lorentzian & Strongly Log-Concave Polynomials -/

/-- Degree-`d` homogeneity with strictly positive coefficients on every degree-`d` monomial. -/
@[expose] def IsAllPosCoeff {σ : Type*} [Fintype σ] (d : ℕ) (P : MvPolynomial σ ℝ) : Prop :=
  P.IsHomogeneous d ∧ ∀ α : σ →₀ ℕ, (∑ i : σ, α i) = d → 0 < P.coeff α

open scoped Classical in
/-- Iterated partial derivative `∂^α P = (∏_i ∂_i^{α_i}) P` along `α : σ →₀ ℕ`. -/
noncomputable def iterPDeriv {σ : Type*} [Fintype σ]
    (α : σ →₀ ℕ) (P : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  let e := (Fintype.equivFin σ).symm
  (List.finRange (Fintype.card σ)).foldr
    (fun k Q => (MvPolynomial.pderiv (e k))^[α (e k)] Q) P

/-- Inductive definition of **strictly Lorentzian** degree-`d` polynomials (Brändén–Huh 2020). -/
@[expose] def IsStrictlyLorentzian {σ : Type*} [Fintype σ] :
    ℕ → MvPolynomial σ ℝ → Prop
  | 0, P => IsAllPosCoeff 0 P
  | 1, P => IsAllPosCoeff 1 P
  | 2, P => IsAllPosCoeff 2 P ∧
      ∀ u v : σ → ℝ, 0 < dotProduct u ((MvPolynomial.hessian 0 P).mulVec u) →
        (∀ c : ℝ, v ≠ c • u) →
        dotProduct u ((MvPolynomial.hessian 0 P).mulVec u) *
            dotProduct v ((MvPolynomial.hessian 0 P).mulVec v) <
          (dotProduct u ((MvPolynomial.hessian 0 P).mulVec v)) ^ 2
  | d + 3, P => IsAllPosCoeff (d + 3) P ∧
      ∀ i : σ, IsStrictlyLorentzian (d + 2) (MvPolynomial.pderiv i P)

/-- **Lorentzian** degree-`d` homogeneous polynomial (Brändén–Huh 2020, Theorem 2.25). -/
@[expose] def IsLorentzian {σ : Type*} [Fintype σ]
    (d : ℕ) (P : MvPolynomial σ ℝ) : Prop :=
  P.IsHomogeneous d ∧ (∀ α, 0 ≤ P.coeff α) ∧ IsMConvexSupport P.support ∧
    ∀ α : σ →₀ ℕ, (∑ i : σ, α i) + 2 = d →
      HasAtMostOnePosEig (MvPolynomial.hessian 0 (iterPDeriv α P))

/-- The positive orthant `ℝ_{>0}^σ`. -/
@[expose] def posOrthant (σ : Type*) : Set (σ → ℝ) :=
  {x | ∀ i, 0 < x i}

/-- **Gurvits strong log-concavity** on `posOrthant σ` (Gurvits 2009; Brändén–Huh 2020). -/
@[expose] def IsStronglyLogConcave {σ : Type*} [Fintype σ]
    (d : ℕ) (P : MvPolynomial σ ℝ) : Prop :=
  P.IsHomogeneous d ∧ (∀ α, 0 ≤ P.coeff α) ∧ ∀ α : σ →₀ ℕ,
    iterPDeriv α P = 0 ∨
      ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x (iterPDeriv α P)))

/-- Coefficientwise membership in the topological closure of `IsStrictlyLorentzian d`. -/
@[expose] def InStrictLorentzianClosure {σ : Type*} [Fintype σ]
    (d : ℕ) (P : MvPolynomial σ ℝ) : Prop :=
  P.IsHomogeneous d ∧ ∃ seq : ℕ → MvPolynomial σ ℝ,
    (∀ k, IsStrictlyLorentzian d (seq k)) ∧
    ∀ α : σ →₀ ℕ, Filter.Tendsto (fun k => (seq k).coeff α) Filter.atTop (nhds (P.coeff α))

/-- Directional derivative `∂_w P = ∑ i, w_i ∂_i P`. -/
@[expose] noncomputable def dirDeriv {σ : Type*} [Fintype σ]
    (w : σ → ℝ) (P : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ i : σ, MvPolynomial.C (w i) * MvPolynomial.pderiv i P

/-- Bivariate homogenization `∑_{k = 0}^d a k * X 0 ^ (d - k) * X 1 ^ k`. -/
@[expose] noncomputable def bivHomog (d : ℕ) (a : ℕ → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    MvPolynomial.C (a k) * MvPolynomial.X 0 ^ (d - k) * MvPolynomial.X 1 ^ k

/-! ### Internal Multivariate Calculus, `iterPDeriv`, Euler & Hessian Helpers -/

private lemma finsupp_weight_one_eq_sum {σ : Type*} [Fintype σ] (α : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℕ) α = ∑ i : σ, α i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp only [zero_smul])]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]

private lemma finsupp_eq_zero_of_sum_eq_zero {σ : Type*} [Fintype σ] {α : σ →₀ ℕ}
    (hα : ∑ i : σ, α i = 0) : α = 0 := by
  ext i
  have hle : α i ≤ ∑ j : σ, α j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

private lemma finsupp_single_le_of_pos {σ : Type*} {α : σ →₀ ℕ} {i : σ} (hi : 0 < α i) :
    Finsupp.single i (1 : ℕ) ≤ α := by
  classical
  intro k
  by_cases hk : k = i
  · rcases hk with rfl; simp only [Finsupp.single_eq_same]; omega
  · rw [Finsupp.single_eq_of_ne hk]; exact Nat.zero_le _

private lemma finsupp_sum_add_single {σ : Type*} [Fintype σ] (α : σ →₀ ℕ) (i : σ) :
    ∑ j : σ, (α + Finsupp.single i (1 : ℕ)) j = (∑ j : σ, α j) + 1 := by
  classical
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma finsupp_induction_single_one {σ : Type*} {p : (σ →₀ ℕ) → Prop}
    (h0 : p 0) (hstep : ∀ α i, p α → p (α + Finsupp.single i 1)) (α : σ →₀ ℕ) : p α := by
  induction α using Finsupp.induction with
  | zero => exact h0
  | single_add i k f _ _ ih =>
    suffices ∀ m : ℕ, p (Finsupp.single i m + f) from this k
    intro m
    induction m with
    | zero => simpa only [Finsupp.single_zero, zero_add] using ih
    | succ m ihm =>
      have h1 : Finsupp.single i (m + 1) + f =
          (Finsupp.single i m + f) + Finsupp.single i (1 : ℕ) := by
        rw [Finsupp.single_add]; abel
      rw [h1]
      exact hstep _ i ihm

private lemma mem_support_pderiv_iff {σ : Type*} {P : MvPolynomial σ ℝ} (i : σ) (γ : σ →₀ ℕ) :
    γ ∈ (MvPolynomial.pderiv i P).support ↔ γ + Finsupp.single i (1 : ℕ) ∈ P.support := by
  simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv, ne_eq, mul_eq_zero, not_or]
  have hne : ((γ i : ℝ) + 1) ≠ 0 := by positivity
  exact ⟨fun h => h.1, fun h => ⟨h, hne⟩⟩

private lemma finsupp_exists_sub_single {σ : Type*} [Fintype σ] {α : σ →₀ ℕ} {m : ℕ}
    (hα : ∑ i : σ, α i = m + 1) :
    ∃ i : σ, α = (α - Finsupp.single i (1 : ℕ)) + Finsupp.single i (1 : ℕ) ∧
      ∑ j : σ, (α - Finsupp.single i (1 : ℕ)) j = m := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ j : σ, α j ≠ 0)
  have hle : Finsupp.single i (1 : ℕ) ≤ α := finsupp_single_le_of_pos (Nat.pos_of_ne_zero hi)
  have heq : α = (α - Finsupp.single i (1 : ℕ)) + Finsupp.single i (1 : ℕ) :=
    (tsub_add_cancel_of_le hle).symm
  have hsum : ∑ j : σ, (α - Finsupp.single i (1 : ℕ)) j = m := by
    have h1 : ∑ j : σ, ((α - Finsupp.single i (1 : ℕ)) + Finsupp.single i (1 : ℕ)) j = m + 1 := by
      rw [← heq]; exact hα
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    omega
  exact ⟨i, heq, hsum⟩

private lemma finsupp_eq_single_of_sum_eq_one {σ : Type*} [Fintype σ] {α : σ →₀ ℕ}
    (hα : ∑ i : σ, α i = 1) {j : σ} (hj : α j ≠ 0) :
    α = Finsupp.single j (1 : ℕ) := by
  classical
  ext k
  by_cases hk : k = j
  · rcases hk with rfl
    have hle : α k ≤ ∑ m : σ, α m :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    simp only [Finsupp.single_eq_same]; omega
  · rw [Finsupp.single_eq_of_ne hk]
    have hpair : α j + α k ≤ ∑ m : σ, α m := by
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({j, k} : Finset σ))
        (f := fun m => α m) (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (Ne.symm hk)] at hs; exact hs
    omega

private lemma finset_sum_dec_at {σ : Type*} {s : Finset σ} {f g : σ → ℕ} {a : σ}
    (ha : a ∈ s) (hfa : 0 < f a)
    (hga : g a = f a - 1) (hrest : ∀ k ∈ s, k ≠ a → g k = f k) :
    ∑ k ∈ s, g k + 1 = ∑ k ∈ s, f k := by
  classical
  have hterm : ∀ k ∈ s, g k + (if k = a then 1 else 0) = f k := fun k hk => by
    by_cases hka : k = a
    · rcases hka with rfl; simp only [↓reduceIte, hga]; omega
    · simp only [hka, ↓reduceIte, add_zero, hrest k hk hka]
  calc ∑ k ∈ s, g k + 1
      = ∑ k ∈ s, g k + ∑ k ∈ s, (if k = a then 1 else 0) := by
        simp only [Finset.sum_ite_eq', ha, ↓reduceIte]
    _ = ∑ k ∈ s, (g k + if k = a then 1 else 0) := (Finset.sum_add_distrib).symm
    _ = ∑ k ∈ s, f k := Finset.sum_congr rfl hterm

private lemma finsupp_sum_filter_exchange {σ : Type*} (s : Finset σ)
    {γ : σ →₀ ℕ} {a b : σ} (ha : a ∈ s) (hγa : 0 < γ a) (hb : b ∉ s) :
    ∑ k ∈ s, (γ - Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)) k = (∑ k ∈ s, γ k) - 1 := by
  classical
  have h1 : (∑ k ∈ s, (γ - Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)) k) + 1 =
      ∑ k ∈ s, γ k := by
    refine finset_sum_dec_at ha hγa ?_ ?_
    · have hba : ¬ b = a := fun h => hb (h ▸ ha)
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply, ↓reduceIte, hba, add_zero]
    · intro k hk hka
      have hbk : ¬ b = k := fun h => hb (h ▸ hk)
      have hak : ¬ a = k := Ne.symm hka
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply, hbk, hak, ↓reduceIte, Nat.sub_zero, add_zero]
  omega

private lemma pderiv_rename_of_not_mem_range {σ τ : Type*} {f : σ → τ} {k : τ}
    (hk : ∀ j : σ, f j ≠ k) (R : MvPolynomial σ ℝ) :
    MvPolynomial.pderiv k (MvPolynomial.rename f R) = 0 := by
  classical
  induction R using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.rename_C, MvPolynomial.pderiv_C]
  | add R₁ R₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
  | mul_X R j ih =>
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, ih, zero_mul, zero_add,
      MvPolynomial.pderiv_X, Pi.single_apply]
    have hne : ¬ f j = k := hk j
    simp only [hne, ↓reduceIte, mul_zero]

private lemma isHomogeneous_coeff_eq_zero {σ : Type*} [Fintype σ] {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d) {α : σ →₀ ℕ}
    (hα : (∑ i : σ, α i) ≠ d) : P.coeff α = 0 := by
  by_contra hc
  exact hα ((finsupp_weight_one_eq_sum α).symm.trans (hP hc))

private lemma isHomogeneous_pderiv {σ : Type*} [Finite σ] {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous (d + 1)) (i : σ) :
    (MvPolynomial.pderiv i P).IsHomogeneous d := by
  classical
  have := Fintype.ofFinite σ
  intro α hα
  rw [MvPolynomial.coeff_pderiv] at hα
  have hne : P.coeff (α + Finsupp.single i (1 : ℕ)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hα; exact hα rfl
  have hdeg := hP hne
  rw [finsupp_weight_one_eq_sum] at hdeg ⊢
  have hsum : ∑ j : σ, (α + Finsupp.single i (1 : ℕ)) j = (∑ j : σ, α j) + 1 := by
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  omega

private lemma isNonnegCoeff_pderiv {σ : Type*} {P : MvPolynomial σ ℝ}
    (hP : ∀ α, 0 ≤ P.coeff α) (i : σ) : ∀ α, 0 ≤ (MvPolynomial.pderiv i P).coeff α := by
  intro α
  rw [MvPolynomial.coeff_pderiv]
  exact mul_nonneg (hP _) (by positivity)

private lemma isAllPosCoeff_isNonnegCoeff {σ : Type*} [Fintype σ] {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : IsAllPosCoeff d P) : ∀ α, 0 ≤ P.coeff α := by
  intro α
  by_cases h : (∑ i : σ, α i) = d
  · exact (hP.2 α h).le
  · rw [isHomogeneous_coeff_eq_zero hP.1 h]

private lemma isAllPosCoeff_pderiv {σ : Type*} [Fintype σ] {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : IsAllPosCoeff (d + 1) P) (i : σ) :
    IsAllPosCoeff d (MvPolynomial.pderiv i P) := by
  classical
  refine ⟨isHomogeneous_pderiv hP.1 i, fun α hα => ?_⟩
  rw [MvPolynomial.coeff_pderiv]
  have hsum : ∑ j : σ, (α + Finsupp.single i (1 : ℕ)) j = d + 1 := by
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hα]
  exact mul_pos (hP.2 _ hsum) (by positivity)

private lemma coeff_pderiv_iterate {σ : Type*} (i : σ) (k : ℕ)
    (P : MvPolynomial σ ℝ) (β : σ →₀ ℕ) :
    ((MvPolynomial.pderiv i)^[k] P).coeff β =
      P.coeff (β + Finsupp.single i k) *
        (((β i + k).factorial / (β i).factorial : ℕ) : ℝ) := by
  induction k generalizing P β with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finsupp.single_zero, add_zero,
      Nat.div_self (Nat.factorial_pos _), Nat.cast_one, mul_one]
  | succ k ih =>
    rw [Function.iterate_succ_apply', MvPolynomial.coeff_pderiv, ih]
    have hadd : β + Finsupp.single i (1 : ℕ) + Finsupp.single i k =
        β + Finsupp.single i (k + 1) := by
      rw [add_assoc, ← Finsupp.single_add, add_comm 1 k]
    rw [hadd, mul_assoc]
    congr 1
    have h1 : (β + Finsupp.single i (1 : ℕ)) i = β i + 1 := by
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
    rw [h1]
    have hdvd : (β i + 1).factorial ∣ (β i + 1 + k).factorial :=
      Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
    have hnat : ((β i + 1 + k).factorial / (β i + 1).factorial) * (β i + 1) =
        (β i + (k + 1)).factorial / (β i).factorial := by
      rw [mul_comm, ← Nat.mul_div_assoc _ hdvd, show β i + 1 + k = β i + (k + 1) by omega,
        Nat.factorial_succ (β i), Nat.mul_div_mul_left _ _ (Nat.succ_pos _)]
    have hcast : (((β i + 1 + k).factorial / (β i + 1).factorial : ℕ) : ℝ) * ((β i : ℝ) + 1) =
        (((β i + (k + 1)).factorial / (β i).factorial : ℕ) : ℝ) := by
      exact_mod_cast hnat
    exact hcast

private lemma foldr_pderiv_coeff {σ : Type*} [DecidableEq σ] (α : σ →₀ ℕ)
    (l : List σ) (hl : l.Nodup) (P : MvPolynomial σ ℝ) (β : σ →₀ ℕ) :
    (l.foldr (fun i Q => (MvPolynomial.pderiv i)^[α i] Q) P).coeff β =
      P.coeff (β + ∑ i ∈ l.toFinset, Finsupp.single i (α i)) *
        ∏ i ∈ l.toFinset, (((β i + α i).factorial / (β i).factorial : ℕ) : ℝ) := by
  induction l generalizing β with
  | nil =>
    simp only [List.foldr_nil, List.toFinset_nil, Finset.sum_empty, add_zero,
      Finset.prod_empty, mul_one]
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, coeff_pderiv_iterate, ih hl.2]
    have ha_not : a ∉ tl.toFinset := by simpa only [List.mem_toFinset] using hl.1
    have hβ_other : ∀ i ∈ tl.toFinset, (β + Finsupp.single a (α a)) i = β i := by
      intro i hi
      have hne : i ≠ a := fun h => ha_not (h ▸ hi)
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
    rw [List.toFinset_cons, Finset.sum_insert ha_not, Finset.prod_insert ha_not,
      add_assoc, add_comm (Finsupp.single a (α a)), ← add_assoc, mul_assoc]
    congr 1
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hβ_other i hi]

/-- Coefficient formula for the iterated partial derivative `iterPDeriv α P`. -/
theorem coeff_iterPDeriv {σ : Type*} [Fintype σ]
    (α : σ →₀ ℕ) (P : MvPolynomial σ ℝ) (β : σ →₀ ℕ) :
    (iterPDeriv α P).coeff β =
      P.coeff (β + α) *
        ∏ i : σ, (((β i + α i).factorial / (β i).factorial : ℕ) : ℝ) := by
  classical
  unfold iterPDeriv
  let e := (Fintype.equivFin σ).symm
  have hmap : (List.finRange (Fintype.card σ)).foldr
      (fun k Q => (MvPolynomial.pderiv (e k))^[α (e k)] Q) P =
      ((List.finRange (Fintype.card σ)).map e).foldr
        (fun i Q => (MvPolynomial.pderiv i)^[α i] Q) P := by
    rw [List.foldr_map]
  rw [hmap]
  have hnodup : ((List.finRange (Fintype.card σ)).map e).Nodup :=
    (List.nodup_finRange _).map e.injective
  have hfin : ((List.finRange (Fintype.card σ)).map e).toFinset = Finset.univ := by
    ext i
    simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Finset.mem_univ,
      iff_true]
    exact ⟨e.symm i, e.apply_symm_apply i⟩
  rw [foldr_pderiv_coeff α _ hnodup P β, hfin, Finsupp.univ_sum_single α]

/-- Zero-order iterated partial derivative is the identity. -/
@[simp] theorem iterPDeriv_zero {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ) :
    iterPDeriv 0 P = P := by
  ext β
  rw [coeff_iterPDeriv]
  simp only [add_zero, Finsupp.coe_zero, Pi.zero_apply, Nat.div_self (Nat.factorial_pos _),
    Nat.cast_one, Finset.prod_const_one, mul_one]

/-- Adding a single coordinate to `α` differentiates `iterPDeriv α P` once in that coordinate. -/
theorem iterPDeriv_add_single {σ : Type*} [Fintype σ]
    (α : σ →₀ ℕ) (i : σ) (P : MvPolynomial σ ℝ) :
    iterPDeriv (α + Finsupp.single i 1) P = MvPolynomial.pderiv i (iterPDeriv α P) := by
  classical
  ext β
  rw [coeff_iterPDeriv, MvPolynomial.coeff_pderiv, coeff_iterPDeriv, mul_assoc]
  have h1 : β + (α + Finsupp.single i (1 : ℕ)) = β + Finsupp.single i (1 : ℕ) + α := by abel
  rw [h1]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i,
      (((β j + (α + Finsupp.single i (1 : ℕ)) j).factorial / (β j).factorial : ℕ) : ℝ) =
      ∏ j ∈ Finset.univ.erase i,
        ((((β + Finsupp.single i (1 : ℕ)) j + α j).factorial /
          ((β + Finsupp.single i (1 : ℕ)) j).factorial : ℕ) : ℝ) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero, add_zero]
  rw [hrest, mul_comm _ ((β i : ℝ) + 1), ← mul_assoc]
  congr 1
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
  have hd1 : (β i + 1).factorial ∣ (β i + 1 + α i).factorial :=
    Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  have hnat : (β i + α i + 1).factorial / (β i).factorial =
      (β i + 1) * ((β i + 1 + α i).factorial / (β i + 1).factorial) := by
    rw [← Nat.mul_div_assoc _ hd1, show β i + 1 + α i = β i + α i + 1 by omega]
    have hfac : (β i + 1).factorial = (β i + 1) * (β i).factorial := Nat.factorial_succ (β i)
    rw [hfac, Nat.mul_div_mul_left _ _ (Nat.succ_pos _)]
  have hnat' : ((β i + (α i + 1)).factorial / (β i).factorial : ℕ) =
      (β i + 1) * ((β i + 1 + α i).factorial / (β i + 1).factorial) := by
    rw [← add_assoc]; exact hnat
  exact_mod_cast hnat'

/-- First-order iterated partial derivative along a basis vector equals `MvPolynomial.pderiv`. -/
theorem iterPDeriv_single {σ : Type*} [Fintype σ]
    (i : σ) (P : MvPolynomial σ ℝ) :
    iterPDeriv (Finsupp.single i 1) P = MvPolynomial.pderiv i P := by
  rw [← zero_add (Finsupp.single i 1), iterPDeriv_add_single, iterPDeriv_zero]

/-- Composition law `∂^(α + β) P = ∂^β (∂^α P)` for iterated partial derivatives. -/
theorem iterPDeriv_add {σ : Type*} [Fintype σ]
    (α β : σ →₀ ℕ) (P : MvPolynomial σ ℝ) :
    iterPDeriv (α + β) P = iterPDeriv β (iterPDeriv α P) := by
  refine finsupp_induction_single_one
    (p := fun β => iterPDeriv (α + β) P = iterPDeriv β (iterPDeriv α P)) ?_ ?_ β
  · rw [add_zero, iterPDeriv_zero]
  · intro γ i ih
    rw [← add_assoc, iterPDeriv_add_single, iterPDeriv_add_single, ih]

/-- Iterated partial derivatives commute with single partial derivatives. -/
theorem iterPDeriv_pderiv {σ : Type*} [Fintype σ]
    (α : σ →₀ ℕ) (i : σ) (P : MvPolynomial σ ℝ) :
    iterPDeriv α (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (iterPDeriv α P) := by
  rw [← iterPDeriv_single, ← iterPDeriv_add, add_comm, iterPDeriv_add_single]

/-- Iterated partial derivative of the zero polynomial is zero. -/
@[simp] theorem iterPDeriv_zero_poly {σ : Type*} [Fintype σ] (α : σ →₀ ℕ) :
    iterPDeriv α (0 : MvPolynomial σ ℝ) = 0 := by
  ext β
  rw [coeff_iterPDeriv]
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_mul]

/-- An iterated partial derivative of order `≤ d` of a degree-`d` homogeneous polynomial is
homogeneous of degree `d - ∑ i, α i`. -/
theorem isHomogeneous_iterPDeriv {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d) (α : σ →₀ ℕ)
    (hα : (∑ i : σ, α i) ≤ d) :
    (iterPDeriv α P).IsHomogeneous (d - ∑ i : σ, α i) := by
  intro β hβ
  rw [coeff_iterPDeriv] at hβ
  have hne : P.coeff (β + α) ≠ 0 := fun h => hβ (by rw [h, zero_mul])
  have hdeg := hP hne
  rw [finsupp_weight_one_eq_sum] at hdeg ⊢
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib] at hdeg
  omega

private lemma iterPDeriv_eq_zero_of_lt {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d) {α : σ →₀ ℕ}
    (hα : d < ∑ i : σ, α i) : iterPDeriv α P = 0 := by
  ext β
  rw [coeff_iterPDeriv]
  have hne : (∑ i : σ, (β + α) i) ≠ d := by
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]; omega
  rw [isHomogeneous_coeff_eq_zero hP hne, zero_mul]
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

private lemma isNonnegCoeff_iterPDeriv {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ ℝ} (hP : ∀ α, 0 ≤ P.coeff α) (α : σ →₀ ℕ) :
    ∀ β, 0 ≤ (iterPDeriv α P).coeff β := by
  intro β
  rw [coeff_iterPDeriv]
  exact mul_nonneg (hP _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)

private lemma eval_pos_of_nonneg_ne_zero {σ : Type*}
    {P : MvPolynomial σ ℝ} (hnn : ∀ α, 0 ≤ P.coeff α) (hne : P ≠ 0)
    {x : σ → ℝ} (hx : x ∈ posOrthant σ) : 0 < MvPolynomial.eval x P := by
  have hne_supp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨α₀, hα₀⟩ := hne_supp
  have hc0 : 0 < P.coeff α₀ :=
    lt_of_le_of_ne (hnn α₀) (Ne.symm (MvPolynomial.mem_support_iff.mp hα₀))
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_pos' (fun α _ => ?_) ⟨α₀, hα₀, ?_⟩
  · exact mul_nonneg (hnn α) (Finset.prod_nonneg fun i _ => pow_nonneg (hx i).le _)
  · exact mul_pos hc0 (Finset.prod_pos fun i _ => pow_pos (hx i) _)

private lemma euler_identity {σ : Type*} [Fintype σ] {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d) (x : σ → ℝ) :
    ∑ i : σ, x i * MvPolynomial.eval x (MvPolynomial.pderiv i P) =
      (d : ℝ) * MvPolynomial.eval x P := by
  classical
  have hpoly : ∑ i : σ, MvPolynomial.X i * MvPolynomial.pderiv i P =
      MvPolynomial.C (d : ℝ) * P := by
    ext α
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    have hterm : ∀ i : σ, (MvPolynomial.X i * MvPolynomial.pderiv i P).coeff α =
        (α i : ℝ) * P.coeff α := by
      intro i
      rw [MvPolynomial.coeff_X_mul']
      split_ifs with hmem
      · rw [MvPolynomial.coeff_pderiv]
        have hpos : 1 ≤ α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
        have hle : Finsupp.single i (1 : ℕ) ≤ α := finsupp_single_le_of_pos hpos
        have hsub : α - Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ) = α :=
          tsub_add_cancel_of_le hle
        have hsub_i : ((α - Finsupp.single i (1 : ℕ)) i : ℝ) + 1 = (α i : ℝ) := by
          simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
          exact_mod_cast Nat.sub_add_cancel hpos
        rw [hsub, hsub_i, mul_comm]
      · have h0 : α i = 0 := Finsupp.notMem_support_iff.mp hmem
        simp only [h0, Nat.cast_zero, zero_mul]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    by_cases hc : P.coeff α = 0
    · simp only [hc, mul_zero]
    · have hdeg : ∑ i : σ, α i = d := (finsupp_weight_one_eq_sum α).symm.trans (hP hc)
      rw [← Nat.cast_sum, hdeg]
  have := congrArg (MvPolynomial.eval x) hpoly
  simpa only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] using this

private lemma hessian_isSymm {σ : Type*} (P : MvPolynomial σ ℝ)
    (x : σ → ℝ) : (MvPolynomial.hessian x P).IsSymm := by
  ext i j
  simp only [MvPolynomial.hessian, transpose_apply, MvPolynomial.pderiv_comm]

private lemma hessian_zero {σ : Type*} (x : σ → ℝ) :
    MvPolynomial.hessian x (0 : MvPolynomial σ ℝ) = 0 := by
  ext i j
  simp only [MvPolynomial.hessian, map_zero, Matrix.zero_apply]

private lemma eval_eq_eval_zero_of_isHomogeneous_zero {σ : Type*} [Finite σ]
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous 0) (x : σ → ℝ) :
    MvPolynomial.eval x P = MvPolynomial.eval 0 P := by
  have := Fintype.ofFinite σ
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : ∑ i : σ, α i = 0 :=
    (finsupp_weight_one_eq_sum α).symm.trans (hP (MvPolynomial.mem_support_iff.mp hα))
  rw [finsupp_eq_zero_of_sum_eq_zero hdeg]
  simp only [Finsupp.support_zero, Finset.prod_empty]

private lemma hessian_eq_zero_eval_of_deg_two {σ : Type*} [Finite σ]
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous 2) (x : σ → ℝ) :
    MvPolynomial.hessian x P = MvPolynomial.hessian 0 P := by
  ext i j
  simp only [MvPolynomial.hessian]
  exact eval_eq_eval_zero_of_isHomogeneous_zero
    (isHomogeneous_pderiv (isHomogeneous_pderiv hP j) i) x

private lemma pderiv_eq_zero_of_isHomogeneous_zero {σ : Type*} [Finite σ]
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous 0) (i : σ) :
    MvPolynomial.pderiv i P = 0 := by
  classical
  have := Fintype.ofFinite σ
  ext α
  rw [MvPolynomial.coeff_pderiv]
  have hne : (∑ j : σ, (α + Finsupp.single i (1 : ℕ)) j) ≠ 0 := by
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    omega
  rw [isHomogeneous_coeff_eq_zero hP hne, zero_mul]
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

private lemma isMConvexSupport_of_isAllPosCoeff {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsAllPosCoeff d P) :
    IsMConvexSupport P.support := by
  classical
  intro α hα β hβ i hi
  have hdegα : ∑ k : σ, α k = d :=
    (finsupp_weight_one_eq_sum α).symm.trans (hP.1 (MvPolynomial.mem_support_iff.mp hα))
  have hdegβ : ∑ k : σ, β k = d :=
    (finsupp_weight_one_eq_sum β).symm.trans (hP.1 (MvPolynomial.mem_support_iff.mp hβ))
  have hex : ∃ j : σ, α j < β j := by
    by_contra hall
    push Not at hall
    have hlt : ∑ k : σ, β k < ∑ k : σ, α k :=
      Finset.sum_lt_sum (fun k _ => hall k) ⟨i, Finset.mem_univ i, hi⟩
    omega
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, hj, MvPolynomial.mem_support_iff.mpr (hP.2 _ ?_).ne'⟩
  have hle : Finsupp.single i (1 : ℕ) ≤ α := finsupp_single_le_of_pos (by omega)
  have hsum_sub : ∑ k : σ, (α - Finsupp.single i (1 : ℕ)) k + 1 = ∑ k : σ, α k := by
    have h1 : ∑ k : σ, (α - Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) k =
        ∑ k : σ, α k := by rw [tsub_add_cancel_of_le hle]
    simpa only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using h1
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  omega

/-- Zero polynomial is Lorentzian in every degree `d` and variable type `σ`. -/
theorem IsLorentzian.zero {σ : Type*} [Fintype σ] (d : ℕ) :
    IsLorentzian d (0 : MvPolynomial σ ℝ) := by
  refine ⟨MvPolynomial.isHomogeneous_zero _ _ _,
    fun _ => by simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, le_refl],
    fun α hα => by simp only [MvPolynomial.support_zero, Finset.notMem_empty] at hα, fun α _ => ?_⟩
  rw [iterPDeriv_zero_poly, hessian_zero]
  exact hasAtMostOnePosEig_zero

/-- Every strictly Lorentzian polynomial is Lorentzian. -/
theorem IsStrictlyLorentzian.isLorentzian {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsStrictlyLorentzian d P) :
    IsLorentzian d P := by
  induction d generalizing P with
  | zero =>
    exact ⟨hP.1, isAllPosCoeff_isNonnegCoeff hP, isMConvexSupport_of_isAllPosCoeff hP,
      fun _ h => by omega⟩
  | succ d ih =>
    cases d with
    | zero =>
      exact ⟨hP.1, isAllPosCoeff_isNonnegCoeff hP, isMConvexSupport_of_isAllPosCoeff hP,
        fun _ h => by omega⟩
    | succ d =>
      cases d with
      | zero =>
        refine ⟨hP.1.1, isAllPosCoeff_isNonnegCoeff hP.1, isMConvexSupport_of_isAllPosCoeff hP.1,
          fun α hα => ?_⟩
        rw [finsupp_eq_zero_of_sum_eq_zero (by omega : ∑ i : σ, α i = 0), iterPDeriv_zero]
        refine ⟨hessian_isSymm P 0, fun u v hu => ?_⟩
        by_cases hcol : ∃ c : ℝ, v = c • u
        · obtain ⟨c, rfl⟩ := hcol
          simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          linarith [sq_nonneg (c * dotProduct u ((MvPolynomial.hessian 0 P).mulVec u))]
        · push Not at hcol
          exact (hP.2 u v hu hcol).le
      | succ d =>
        refine ⟨hP.1.1, isAllPosCoeff_isNonnegCoeff hP.1, isMConvexSupport_of_isAllPosCoeff hP.1,
          fun α hα => ?_⟩
        obtain ⟨i, hα_eq, hsum'⟩ :=
          finsupp_exists_sub_single (m := d) (by omega : ∑ i : σ, α i = d + 1)
        have hiter : iterPDeriv α P =
            iterPDeriv (α - Finsupp.single i (1 : ℕ)) (MvPolynomial.pderiv i P) := by
          conv_lhs => rw [hα_eq]
          rw [add_comm, iterPDeriv_add, iterPDeriv_single]
        rw [hiter]
        exact (ih (hP.2 i)).2.2.2 _ (by omega)

/-- Partial derivatives preserve `IsLorentzian`. -/
theorem IsLorentzian.pderiv {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian (d + 1) P) (i : σ) :
    IsLorentzian d (MvPolynomial.pderiv i P) := by
  classical
  refine ⟨isHomogeneous_pderiv hP.1 i, isNonnegCoeff_pderiv hP.2.1 i, ?_, ?_⟩
  · intro α hα β hβ k hk
    have hα' := (mem_support_pderiv_iff i α).mp hα
    have hβ' := (mem_support_pderiv_iff i β).mp hβ
    have hk' : (β + Finsupp.single i (1 : ℕ)) k < (α + Finsupp.single i (1 : ℕ)) k := by
      simp only [Finsupp.coe_add, Pi.add_apply]; omega
    obtain ⟨j, hj', hstep⟩ := hP.2.2.1 _ hα' _ hβ' k hk'
    have hj : α j < β j := by
      simp only [Finsupp.coe_add, Pi.add_apply] at hj'; omega
    refine ⟨j, hj, (mem_support_pderiv_iff i _).mpr ?_⟩
    have hrew : (α - Finsupp.single k (1 : ℕ) + Finsupp.single j (1 : ℕ)) +
        Finsupp.single i (1 : ℕ) =
        (α + Finsupp.single i (1 : ℕ)) - Finsupp.single k (1 : ℕ) + Finsupp.single j (1 : ℕ) := by
      ext m
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      by_cases hmk : m = k
      · subst hmk; simp only [↓reduceIte]; omega
      · have hkm : ¬ k = m := Ne.symm hmk
        simp only [hkm, ↓reduceIte, Nat.sub_zero]; omega
    rw [hrew]
    exact hstep
  · intro α hα
    rw [iterPDeriv_pderiv, ← iterPDeriv_add_single]
    exact hP.2.2.2 _ (by rw [finsupp_sum_add_single]; omega)

/-- Iterated partial derivatives of order `≤ d` preserve `IsLorentzian`. -/
theorem IsLorentzian.iterPDeriv {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P) (α : σ →₀ ℕ)
    (hα : (∑ i : σ, α i) ≤ d) :
    IsLorentzian (d - ∑ i : σ, α i) (Lorentzian.iterPDeriv α P) := by
  induction n : ∑ i : σ, α i generalizing d α with
  | zero =>
    rw [finsupp_eq_zero_of_sum_eq_zero n, Nat.sub_zero, iterPDeriv_zero]
    exact hP
  | succ m ih =>
    obtain ⟨i, hα_eq, hsum'⟩ := finsupp_exists_sub_single n
    have hstep : IsLorentzian (d - m) (Lorentzian.iterPDeriv (α - Finsupp.single i (1 : ℕ)) P) :=
      ih hP _ (by omega) hsum'
    have hsub : d - m = (d - (m + 1)) + 1 := by omega
    rw [hsub] at hstep
    rw [hα_eq, iterPDeriv_add_single]
    exact hstep.pderiv i

/-! ### ALOV Local-to-Global Theorem & Log-Concavity -/

private lemma mconvex_graph_connected {σ : Type*} [Fintype σ] [DecidableEq σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous (d + 3))
    (hmc : IsMConvexSupport P.support) {S A : Finset σ}
    (hS : S = Finset.univ.filter (fun i => MvPolynomial.pderiv i P ≠ 0))
    (hAS : A ⊆ S) (hA_ne : A.Nonempty) (hB_ne : (S \ A).Nonempty)
    (hcut : ∀ i ∈ A, ∀ j ∈ S \ A, MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = 0) :
    False := by
  have hmem_pderiv : ∀ k : σ, ∀ γ ∈ P.support, 0 < γ k → MvPolynomial.pderiv k P ≠ 0 := by
    intro k γ hγ hk h0
    have hcoeff := congrArg (fun Q : MvPolynomial σ ℝ => Q.coeff (γ - Finsupp.single k (1 : ℕ))) h0
    rw [MvPolynomial.coeff_pderiv] at hcoeff
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    have hle : Finsupp.single k (1 : ℕ) ≤ γ := finsupp_single_le_of_pos hk
    rw [tsub_add_cancel_of_le hle] at hcoeff
    have hpos : ((γ - Finsupp.single k (1 : ℕ)) k : ℝ) + 1 ≠ 0 := by positivity
    have hc0 : P.coeff γ = 0 := (mul_eq_zero.mp hcoeff).resolve_right hpos
    exact (MvPolynomial.mem_support_iff.mp hγ) hc0
  have hno_cross : ∀ γ ∈ P.support, ∀ i ∈ A, ∀ j ∈ S \ A, γ i = 0 ∨ γ j = 0 := by
    intro γ hγ i hi j hj
    by_contra hboth
    push Not at hboth
    have hne : i ≠ j := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
    have hzero := hcut i hi j hj
    let γ' : σ →₀ ℕ := γ - Finsupp.single i (1 : ℕ) - Finsupp.single j (1 : ℕ)
    have hcoeff := congrArg (fun Q : MvPolynomial σ ℝ => Q.coeff γ') hzero
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at hcoeff
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    have hrew : γ' + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) = γ := by
      ext m
      simp only [γ', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      by_cases hmi : m = i
      · subst hmi
        have hji : ¬ j = m := Ne.symm hne
        simp only [↓reduceIte, hji]; omega
      · by_cases hmj : m = j
        · subst hmj
          have him : ¬ i = m := Ne.symm hmi
          simp only [him, ↓reduceIte]; omega
        · have him : ¬ i = m := Ne.symm hmi
          have hjm : ¬ j = m := Ne.symm hmj
          simp only [him, hjm, ↓reduceIte, Nat.sub_zero, add_zero]
    rw [hrew] at hcoeff
    have hp1 : ((γ' i : ℝ) + 1) ≠ 0 := by positivity
    have hp2 : (((γ' + Finsupp.single i (1 : ℕ)) j : ℝ) + 1) ≠ 0 := by positivity
    have hc0 : P.coeff γ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right hp1)).resolve_right hp2
    exact (MvPolynomial.mem_support_iff.mp hγ) hc0
  obtain ⟨i₀, hi₀⟩ := hA_ne
  obtain ⟨j₀, hj₀⟩ := hB_ne
  have hi₀_ne : MvPolynomial.pderiv i₀ P ≠ 0 := by
    have := hAS hi₀; rw [hS, Finset.mem_filter] at this; exact this.2
  have hj₀_ne : MvPolynomial.pderiv j₀ P ≠ 0 := by
    have := (Finset.mem_sdiff.mp hj₀).1; rw [hS, Finset.mem_filter] at this; exact this.2
  obtain ⟨α', hα'⟩ := MvPolynomial.support_nonempty.mpr hi₀_ne
  obtain ⟨β', hβ'⟩ := MvPolynomial.support_nonempty.mpr hj₀_ne
  let α := α' + Finsupp.single i₀ (1 : ℕ)
  let β := β' + Finsupp.single j₀ (1 : ℕ)
  have hα : α ∈ P.support := by
    rw [MvPolynomial.mem_support_iff] at hα' ⊢
    rw [MvPolynomial.coeff_pderiv] at hα'
    exact fun h0 => hα' (by rw [h0, zero_mul])
  have hβ : β ∈ P.support := by
    rw [MvPolynomial.mem_support_iff] at hβ' ⊢
    rw [MvPolynomial.coeff_pderiv] at hβ'
    exact fun h0 => hβ' (by rw [h0, zero_mul])
  have hαi₀ : 0 < α i₀ := by
    simp only [α, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
  have hβj₀ : 0 < β j₀ := by
    simp only [β, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
  have hβi₀ : β i₀ = 0 := (hno_cross β hβ i₀ hi₀ j₀ hj₀).resolve_right (by omega)
  obtain ⟨j, hj, hγ⟩ := hmc α hα β hβ i₀ (by omega)
  have hβj : 0 < β j := by omega
  have hjS : j ∈ S := by
    rw [hS, Finset.mem_filter]
    exact ⟨Finset.mem_univ j, hmem_pderiv j β hβ hβj⟩
  have hjB : j ∈ S \ A := by
    refine Finset.mem_sdiff.mpr ⟨hjS, fun hjA => ?_⟩
    exact absurd (hno_cross β hβ j hjA j₀ hj₀) (by omega)
  let γ := α - Finsupp.single i₀ (1 : ℕ) + Finsupp.single j (1 : ℕ)
  have hγj : 0 < γ j := by
    simp only [γ, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_same]
    omega
  have hα_out : ∀ k, k ∉ A → α k = 0 := by
    intro k hk
    by_contra hk0
    have hkpos : 0 < α k := Nat.pos_of_ne_zero hk0
    have hkS : k ∈ S := by
      rw [hS, Finset.mem_filter]
      exact ⟨Finset.mem_univ k, hmem_pderiv k α hα hkpos⟩
    have hkB : k ∈ S \ A := Finset.mem_sdiff.mpr ⟨hkS, hk⟩
    exact absurd (hno_cross α hα i₀ hi₀ k hkB) (by omega)
  have hα_sumA : ∑ k ∈ A, α k = d + 3 := by
    have htot : ∑ k : σ, α k = d + 3 :=
      (finsupp_weight_one_eq_sum α).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hα))
    rw [← htot, Finset.sum_subset (Finset.subset_univ A)]
    intro k _ hk; exact hα_out k hk
  have hγ_sumA : ∑ k ∈ A, γ k = d + 2 := by
    have hsubA : ∑ k ∈ A, γ k + 1 = ∑ k ∈ A, α k := by
      have hterm : ∀ k ∈ A, γ k + (if k = i₀ then 1 else 0) = α k := by
        intro k hk
        have hjk : ¬ j = k := fun h => (Finset.mem_sdiff.mp hjB).2 (h ▸ hk)
        simp only [γ, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply, hjk, ↓reduceIte, add_zero]
        by_cases hki : k = i₀
        · subst hki; simp only [↓reduceIte]; omega
        · have hi0k : ¬ i₀ = k := Ne.symm hki
          simp only [hki, hi0k, ↓reduceIte, Nat.sub_zero, add_zero]
      calc ∑ k ∈ A, γ k + 1
          = ∑ k ∈ A, γ k + ∑ k ∈ A, (if k = i₀ then 1 else 0) := by
            simp only [Finset.sum_ite_eq', hi₀, ↓reduceIte]
        _ = ∑ k ∈ A, (γ k + if k = i₀ then 1 else 0) := (Finset.sum_add_distrib).symm
        _ = ∑ k ∈ A, α k := Finset.sum_congr rfl hterm
    omega
  have hγ_posA : 0 < ∑ k ∈ A, γ k := by omega
  obtain ⟨i₁, hi₁A, hi₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ_posA.ne'
  exact absurd (hno_cross γ hγ i₁ hi₁A j hjB) (by omega)

private lemma isLorentzian_hessian_posOrthant {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P) :
    ∀ w ∈ posOrthant σ, HasAtMostOnePosEig (MvPolynomial.hessian w P) := by
  classical
  induction d generalizing P with
  | zero =>
    intro w _
    have hH : MvPolynomial.hessian w P = 0 := by
      ext i j
      simp only [MvPolynomial.hessian, pderiv_eq_zero_of_isHomogeneous_zero hP.1 j,
        map_zero, Matrix.zero_apply]
    rw [hH]; exact hasAtMostOnePosEig_zero
  | succ d ih =>
    cases d with
    | zero =>
      intro w _
      have hH : MvPolynomial.hessian w P = 0 := by
        ext i j
        simp only [MvPolynomial.hessian,
          pderiv_eq_zero_of_isHomogeneous_zero (isHomogeneous_pderiv hP.1 j) i,
          map_zero, Matrix.zero_apply]
      rw [hH]; exact hasAtMostOnePosEig_zero
    | succ d =>
      cases d with
      | zero =>
        intro w _
        rw [hessian_eq_zero_eval_of_deg_two hP.1 w]
        simpa only [iterPDeriv_zero] using hP.2.2.2 0 (by
          simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero, zero_add])
      | succ d =>
        intro w hw
        by_cases hP0 : P = 0
        · subst hP0; rw [hessian_zero]; exact hasAtMostOnePosEig_zero
        let H := MvPolynomial.hessian w P
        have hHsym : H.IsSymm := hessian_isSymm P w
        let S : Finset σ := Finset.univ.filter (fun i => MvPolynomial.pderiv i P ≠ 0)
        let g : σ → ℝ := fun i => MvPolynomial.eval w (MvPolynomial.pderiv i P)
        let π : σ → ℝ := fun i => w i * g i
        let c : ℝ := (d + 2 : ℝ)
        have hc : 0 < c := by positivity
        have hπ_pos : ∀ i ∈ S, 0 < π i := fun i hi => by
          have hne : MvPolynomial.pderiv i P ≠ 0 := (Finset.mem_filter.mp hi).2
          exact mul_pos (hw i)
            (eval_pos_of_nonneg_ne_zero (isNonnegCoeff_pderiv hP.2.1 i) hne hw)
        have hg_pos : ∀ i ∈ S, 0 < g i := fun i hi =>
          eval_pos_of_nonneg_ne_zero (isNonnegCoeff_pderiv hP.2.1 i)
            (Finset.mem_filter.mp hi).2 hw
        have hg_zero : ∀ i, i ∉ S → g i = 0 := fun i hi => by
          have h0 : MvPolynomial.pderiv i P = 0 := by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp only [g, h0, map_zero]
        have hH_zero_left : ∀ i, i ∉ S → ∀ j, H i j = 0 := fun i hi j => by
          have h0 : MvPolynomial.pderiv i P = 0 := by
            by_contra hne
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp only [H, MvPolynomial.hessian]
          rw [MvPolynomial.pderiv_comm, h0, map_zero, map_zero]
        have hH_zero_right : ∀ i j, j ∉ S → H i j = 0 := fun i j hj => by
          rw [← hHsym.apply i j]; exact hH_zero_left j hj i
        have hH_nonneg : ∀ i j, 0 ≤ H i j := fun i j => by
          by_cases h0 : MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = 0
          · simp only [H, MvPolynomial.hessian, h0, map_zero, le_refl]
          · exact (eval_pos_of_nonneg_ne_zero
              (isNonnegCoeff_pderiv (isNonnegCoeff_pderiv hP.2.1 j) i) h0 hw).le
        have heuler_g : ∀ i, ∑ j : σ, H i j * w j = c * g i := fun i => by
          have h1 := euler_identity (isHomogeneous_pderiv hP.1 i) w
          have hrew : ∑ j : σ, H i j * w j =
              ∑ j : σ, w j *
                MvPolynomial.eval w (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [H, MvPolynomial.hessian, MvPolynomial.pderiv_comm, mul_comm]
          rw [hrew, h1]
          simp only [c, g, Nat.cast_add, Nat.cast_ofNat]
        let M : (σ → ℝ) → (σ → ℝ) := fun x i =>
          if i ∈ S then (∑ j ∈ S, H i j * (w j * x j)) / (c * g i) else 0
        let ip : (σ → ℝ) → (σ → ℝ) → ℝ := fun x y => ∑ i ∈ S, π i * x i * y i
        have hM_quad : ∀ x y : σ → ℝ,
            ip x (M y) = (1 / c) *
              dotProduct (fun i => w i * x i) (H.mulVec (fun j => w j * y j)) := by
          intro x y
          simp only [ip, M, π, dotProduct, mulVec]
          rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun i hi => ?_
            simp only [hi, ↓reduceIte]
            have hgi : g i ≠ 0 := (hg_pos i hi).ne'
            have hsum_eq : ∑ j ∈ S, H i j * (w j * y j) = ∑ j : σ, H i j * (w j * y j) := by
              refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
              rw [hH_zero_right i j hj, zero_mul]
            rw [hsum_eq]
            field_simp [hc.ne', hgi]
          · intro i _ hi
            have hrow : ∑ j : σ, H i j * (w j * y j) = 0 :=
              Finset.sum_eq_zero fun j _ => by rw [hH_zero_left i hi j, zero_mul]
            rw [hrow, mul_zero, mul_zero]
        have hM_symm : ∀ x y : σ → ℝ, ip x (M y) = ip (M x) y := by
          intro x y
          have hsym_ip : ip (M x) y = ip y (M x) := by
            simp only [ip]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hsym_ip, hM_quad, hM_quad, dotProduct_mulVec_symm hHsym]
        have hM_one : ∀ i ∈ S, M (fun _ => 1) i = 1 := fun i hi => by
          simp only [M, hi, ↓reduceIte, mul_one]
          have hsum_eq : ∑ j ∈ S, H i j * w j = ∑ j : σ, H i j * w j := by
            refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
            rw [hH_zero_right i j hj, zero_mul]
          rw [hsum_eq, heuler_g i]
          exact div_self (mul_pos hc (hg_pos i hi)).ne'
        have hM_orth_one : ∀ x : σ → ℝ, ip (fun _ => 1) (M x) = ip (fun _ => 1) x := by
          intro x
          rw [hM_symm]
          simp only [ip]
          refine Finset.sum_congr rfl fun i hi => by rw [hM_one i hi]
        have hM_le_sq : ∀ x : σ → ℝ, ip x (M x) ≤ ip (M x) (M x) := by
          intro x
          let wx : σ → ℝ := fun k => w k * x k
          have h_each : ∀ i ∈ S,
              dotProduct wx ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec wx) ≤
                ((d + 1 : ℝ) * c * g i) * (M x i) ^ 2 := by
            intro i hi
            let Hi := MvPolynomial.hessian w (MvPolynomial.pderiv i P)
            have hHi : HasAtMostOnePosEig Hi := ih (hP.pderiv i) w hw
            have hHi_w : ∀ j, (Hi.mulVec w) j = (d + 1 : ℝ) * H i j := fun j => by
              simp only [Hi, mulVec, dotProduct, MvPolynomial.hessian]
              have h1 := euler_identity
                (isHomogeneous_pderiv (isHomogeneous_pderiv hP.1 i) j) w
              have hrew : ∑ k : σ,
                  MvPolynomial.eval w (MvPolynomial.pderiv j (MvPolynomial.pderiv k
                    (MvPolynomial.pderiv i P))) * w k =
                  ∑ k : σ, w k *
                    MvPolynomial.eval w (MvPolynomial.pderiv k (MvPolynomial.pderiv j
                      (MvPolynomial.pderiv i P))) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [mul_comm, MvPolynomial.pderiv_comm j k]
              rw [hrew, h1]
              simp only [H, MvPolynomial.hessian, MvPolynomial.pderiv_comm j i,
                Nat.cast_add, Nat.cast_one]
            have hwHiw : dotProduct w (Hi.mulVec w) = (d + 1 : ℝ) * c * g i := by
              simp only [dotProduct, hHi_w]
              have h2 : ∑ j : σ, w j * ((d + 1 : ℝ) * H i j) =
                  (d + 1 : ℝ) * ∑ j : σ, H i j * w j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
              rw [h2, heuler_g i, mul_assoc]
            have hwHiwx : dotProduct w (Hi.mulVec wx) = (d + 1 : ℝ) * c * g i * M x i := by
              rw [dotProduct_mulVec_symm hHi.1 w wx]
              simp only [dotProduct, hHi_w, M, hi, ↓reduceIte]
              have hsum_eq : ∑ j : σ, wx j * ((d + 1 : ℝ) * H i j) =
                  (d + 1 : ℝ) * ∑ j ∈ S, H i j * (w j * x j) := by
                rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
                · refine Finset.sum_congr rfl fun j _ => by simp only [wx]; ring
                · intro j _ hj; rw [hH_zero_right i j hj, mul_zero, mul_zero]
              rw [hsum_eq]
              have hgi : g i ≠ 0 := (hg_pos i hi).ne'
              field_simp [hc.ne', hgi]
            have hpos_den : 0 < (d + 1 : ℝ) * c * g i := by
              have h1 : (0 : ℝ) < d + 1 := by positivity
              exact mul_pos (mul_pos h1 hc) (hg_pos i hi)
            have hcs := hHi.2 w wx (by rw [hwHiw]; exact hpos_den)
            rw [hwHiw, hwHiwx] at hcs
            nlinarith
          have hsum_le : ∑ i ∈ S, w i *
              dotProduct wx ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec wx) ≤
              ∑ i ∈ S, w i * (((d + 1 : ℝ) * c * g i) * (M x i) ^ 2) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h_each i hi) (hw i).le
          have hlhs : ∑ i ∈ S, w i *
              dotProduct wx ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec wx) =
              (d + 1 : ℝ) * c * ip x (M x) := by
            rw [hM_quad]
            have hmul : (d + 1 : ℝ) * c * ((1 / c) * dotProduct wx (H.mulVec wx)) =
                (d + 1 : ℝ) * dotProduct wx (H.mulVec wx) := by field_simp [hc.ne']
            rw [hmul]
            have hext : ∑ i ∈ S, w i *
                dotProduct wx ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec wx) =
                ∑ i : σ, w i *
                  dotProduct wx ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec wx) := by
              refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
              have h0 : MvPolynomial.pderiv i P = 0 := by
                by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
              rw [h0, hessian_zero, zero_mulVec, dotProduct_zero, mul_zero]
            rw [hext]
            have hstep1 : ∑ i : σ, w i *
                dotProduct wx ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec wx) =
                ∑ i : σ, ∑ j : σ, w i * (wx j * ∑ k : σ,
                  MvPolynomial.eval w (MvPolynomial.pderiv j (MvPolynomial.pderiv k
                    (MvPolynomial.pderiv i P))) * wx k) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [dotProduct, mulVec, MvPolynomial.hessian, Finset.mul_sum]
            have hstep2 : (d + 1 : ℝ) * dotProduct wx (H.mulVec wx) =
                ∑ j : σ, (d + 1 : ℝ) * (wx j * ∑ k : σ, H j k * wx k) := by
              simp only [dotProduct, mulVec, Finset.mul_sum]
            rw [hstep1, hstep2, Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hinner : ∑ i : σ, w i * (wx j * ∑ k : σ,
                  MvPolynomial.eval w (MvPolynomial.pderiv j (MvPolynomial.pderiv k
                    (MvPolynomial.pderiv i P))) * wx k) =
                wx j * ∑ k : σ, wx k * ∑ i : σ,
                  w i * MvPolynomial.eval w (MvPolynomial.pderiv i (MvPolynomial.pderiv j
                    (MvPolynomial.pderiv k P))) := by
              calc ∑ i : σ, w i * (wx j * ∑ k : σ,
                      MvPolynomial.eval w (MvPolynomial.pderiv j (MvPolynomial.pderiv k
                        (MvPolynomial.pderiv i P))) * wx k)
                  = ∑ i : σ, ∑ k : σ, wx j * (wx k * (w i *
                      MvPolynomial.eval w (MvPolynomial.pderiv i (MvPolynomial.pderiv j
                        (MvPolynomial.pderiv k P))))) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [MvPolynomial.pderiv_comm k i, MvPolynomial.pderiv_comm j i]
                    ring
                _ = ∑ k : σ, ∑ i : σ, wx j * (wx k * (w i *
                      MvPolynomial.eval w (MvPolynomial.pderiv i (MvPolynomial.pderiv j
                        (MvPolynomial.pderiv k P))))) :=
                    Finset.sum_comm
                _ = wx j * ∑ k : σ, wx k * ∑ i : σ,
                      w i * MvPolynomial.eval w (MvPolynomial.pderiv i (MvPolynomial.pderiv j
                        (MvPolynomial.pderiv k P))) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [← Finset.mul_sum, ← Finset.mul_sum]
            rw [hinner]
            have heul : ∀ k : σ, ∑ i : σ,
                w i * MvPolynomial.eval w (MvPolynomial.pderiv i (MvPolynomial.pderiv j
                  (MvPolynomial.pderiv k P))) = (d + 1 : ℝ) * H j k := fun k => by
              have h1 := euler_identity
                (isHomogeneous_pderiv (isHomogeneous_pderiv hP.1 k) j) w
              simpa only [H, MvPolynomial.hessian, Nat.cast_add, Nat.cast_one] using h1
            simp_rw [heul]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          have hrhs : ∑ i ∈ S, w i * (((d + 1 : ℝ) * c * g i) * (M x i) ^ 2) =
              (d + 1 : ℝ) * c * ip (M x) (M x) := by
            simp only [ip, π, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hlhs, hrhs] at hsum_le
          have hpos : 0 < (d + 1 : ℝ) * c := mul_pos (by positivity) hc
          nlinarith
        have horth_ip : ∀ x : σ → ℝ, ip (fun _ => 1) x = 0 → ip x (M x) ≤ 0 := by
          intro x hx1
          let x₀ : σ → ℝ := fun i => if i ∈ S then x i else 0
          have hx0_1 : ip (fun _ => 1) x₀ = 0 := by
            rw [← hx1]; simp only [ip, x₀]
            refine Finset.sum_congr rfl fun i hi => by simp only [hi, ↓reduceIte]
          have hx0_M : ip x₀ (M x₀) = ip x (M x) := by
            simp only [ip, M, x₀]
            refine Finset.sum_congr rfl fun i hi => ?_
            simp only [hi, ↓reduceIte]
            congr 2
            refine Finset.sum_congr rfl fun j hj => by simp only [hj, ↓reduceIte]
          rw [← hx0_M]
          have hip_eq_zero : ∀ u : σ → ℝ, ip u u = 0 → ∀ i ∈ S, u i = 0 := fun u hu0 i hi => by
            have hnonneg : ∀ j ∈ S, 0 ≤ π j * u j * u j := fun j hj => by
              have := mul_nonneg (hπ_pos j hj).le (sq_nonneg (u j))
              linarith [sq (u j)]
            have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hu0 i hi
            have hsq0 : u i ^ 2 = 0 := by
              have h1 : π i * u i ^ 2 = 0 := by linarith [sq (u i)]
              exact (mul_eq_zero.mp h1).resolve_left (hπ_pos i hi).ne'
            exact sq_eq_zero_iff.mp hsq0
          by_cases hnorm0 : ip x₀ x₀ = 0
          · have hzero : ∀ i ∈ S, x₀ i = 0 := hip_eq_zero x₀ hnorm0
            have hval : ip x₀ (M x₀) = 0 := Finset.sum_eq_zero fun i hi => by
              rw [hzero i hi, mul_zero, zero_mul]
            rw [hval]
          · have hnorm_pos : 0 < ip x₀ x₀ := by
              refine lt_of_le_of_ne ?_ (Ne.symm hnorm0)
              exact Finset.sum_nonneg fun i hi => by
                have := mul_nonneg (hπ_pos i hi).le (sq_nonneg (x₀ i))
                linarith [sq (x₀ i)]
            let K : Set (σ → ℝ) :=
              {u | (∀ i, i ∉ S → u i = 0) ∧ ip u u = 1 ∧ ip (fun _ => 1) u = 0}
            have hnorm_mem_K : ∀ u : σ → ℝ,
                (∀ i, i ∉ S → u i = 0) → 0 < ip u u → ip (fun _ => 1) u = 0 →
                ((Real.sqrt (ip u u))⁻¹ • u) ∈ K := fun u hu_out hu_pos hu_1 => by
              let s := (Real.sqrt (ip u u))⁻¹
              refine ⟨fun i hi => by
                simp only [Pi.smul_apply, smul_eq_mul, hu_out i hi, mul_zero], ?_, ?_⟩
              · have h1 : ip (s • u) (s • u) = s ^ 2 * ip u u := by
                  simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => by ring
                rw [h1, show s ^ 2 = (ip u u)⁻¹ by simp only [s, inv_pow, Real.sq_sqrt hu_pos.le]]
                exact inv_mul_cancel₀ hu_pos.ne'
              · have h1 : ip (fun _ => 1) (s • u) = s * ip (fun _ => 1) u := by
                  simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => by ring
                rw [h1, hu_1, mul_zero]
            have hK_ne : K.Nonempty := ⟨_, hnorm_mem_K x₀
              (fun i hi => by simp only [x₀, hi, ↓reduceIte]) hnorm_pos hx0_1⟩
            have hip_cont : Continuous (fun u : σ → ℝ => ip u u) := by
              refine continuous_finsetSum S fun i _ => ?_
              exact (continuous_const.mul (continuous_apply i)).mul (continuous_apply i)
            have hip1_cont : Continuous (fun u : σ → ℝ => ip (fun _ => 1) u) := by
              refine continuous_finsetSum S fun i _ => ?_
              exact continuous_const.mul (continuous_apply i)
            have hK_closed : IsClosed K := by
              have h1 : IsClosed {u : σ → ℝ | ∀ i, i ∉ S → u i = 0} := by
                have heq : {u : σ → ℝ | ∀ i, i ∉ S → u i = 0} =
                    ⋂ i : σ, ⋂ (_ : i ∉ S), {u : σ → ℝ | u i = 0} := by
                  ext u; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
                rw [heq]
                exact isClosed_iInter fun i => isClosed_iInter fun _ =>
                  isClosed_eq (continuous_apply i) continuous_const
              have hK_eq : K = {u : σ → ℝ | ∀ i, i ∉ S → u i = 0} ∩
                  ({u : σ → ℝ | ip u u = 1} ∩ {u : σ → ℝ | ip (fun _ => 1) u = 0}) := by
                ext u; rfl
              rw [hK_eq]
              exact h1.inter ((isClosed_eq hip_cont continuous_const).inter
                (isClosed_eq hip1_cont continuous_const))
            have hK_bounded : Bornology.IsBounded K := by
              let B : ℝ := ∑ i ∈ S, (π i)⁻¹ + 1
              rw [Metric.isBounded_iff_subset_closedBall 0]
              refine ⟨Real.sqrt B, fun u hu => ?_⟩
              rw [Metric.mem_closedBall, dist_zero_right,
                pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg B)]
              intro i
              by_cases hi : i ∈ S
              · have hle : π i * u i ^ 2 ≤ ip u u := by
                  have hterm : π i * u i ^ 2 = π i * u i * u i := by ring
                  rw [hterm]
                  exact Finset.single_le_sum (f := fun j => π j * u j * u j) (fun j hj => by
                    have h1 : 0 ≤ π j * u j ^ 2 := mul_nonneg (hπ_pos j hj).le (sq_nonneg (u j))
                    have h2 : π j * u j * u j = π j * u j ^ 2 := by ring
                    linarith) hi
                rw [hu.2.1] at hle
                have hu2 : u i ^ 2 ≤ (π i)⁻¹ := by
                  have hpi := hπ_pos i hi
                  have hinv : 0 < (π i)⁻¹ := inv_pos.mpr hpi
                  nlinarith [mul_inv_cancel₀ hpi.ne']
                have hinv_le : (π i)⁻¹ ≤ B := by
                  have h1 : (π i)⁻¹ ≤ ∑ j ∈ S, (π j)⁻¹ :=
                    Finset.single_le_sum (fun j hj => inv_nonneg.mpr (hπ_pos j hj).le) hi
                  linarith
                have hsq : |u i| ^ 2 ≤ B := by rw [sq_abs]; linarith
                calc ‖u i‖ = |u i| := Real.norm_eq_abs _
                  _ = Real.sqrt (|u i| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
                  _ ≤ Real.sqrt B := Real.sqrt_le_sqrt hsq
              · rw [hu.1 i hi, norm_zero]; exact Real.sqrt_nonneg B
            have hK_compact : IsCompact K :=
              Metric.isCompact_of_isClosed_isBounded hK_closed hK_bounded
            have hΦ_cont : Continuous (fun u : σ → ℝ => ip u (M u)) := by
              refine continuous_finsetSum S fun i _ => ?_
              refine (continuous_const.mul (continuous_apply i)).mul ?_
              by_cases hi : i ∈ S
              · simp only [M, hi, ↓reduceIte]
                exact (continuous_finsetSum S fun j _ =>
                  continuous_const.mul (continuous_const.mul (continuous_apply j))).div_const _
              · simp only [M, hi, ↓reduceIte]; exact continuous_const
            obtain ⟨uStar, huStarK, huStarMax⟩ :=
              hK_compact.exists_isMaxOn hK_ne hΦ_cont.continuousOn
            set lam := ip uStar (M uStar)
            let r : σ → ℝ := M uStar - lam • uStar
            have hr_out : ∀ i, i ∉ S → r i = 0 := fun i hi => by
              simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, M, hi, ↓reduceIte,
                huStarK.1 i hi, mul_zero, sub_self]
            have hr_1 : ip (fun _ => 1) r = 0 := by
              have hsub : ip (fun _ => 1) r =
                  ip (fun _ => 1) (M uStar) - lam * ip (fun _ => 1) uStar := by
                simp only [ip, r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
                  ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [hsub, hM_orth_one, huStarK.2.2, mul_zero, sub_zero]
            have hr_u : ip uStar r = 0 := by
              have hsub : ip uStar r = ip uStar (M uStar) - lam * ip uStar uStar := by
                simp only [ip, r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
                  ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [hsub, huStarK.2.1, mul_one, sub_self]
            have hrr_nonneg : 0 ≤ ip r r := Finset.sum_nonneg fun i hi => by
              have := mul_nonneg (hπ_pos i hi).le (sq_nonneg (r i)); linarith [sq (r i)]
            have hrr_zero : ip r r = 0 := by
              by_contra hrr_ne
              have hrr_pos : 0 < ip r r := lt_of_le_of_ne hrr_nonneg (Ne.symm hrr_ne)
              have hquad_le : ∀ t : ℝ,
                  2 * t * ip r r + t ^ 2 * (ip r (M r) - lam * ip r r) ≤ 0 := by
                intro t
                let z : σ → ℝ := uStar + t • r
                have hz_norm : ip z z = 1 + t ^ 2 * ip r r := by
                  have hexp : ip z z = ip uStar uStar + 2 * t * ip uStar r + t ^ 2 * ip r r := by
                    simp only [ip, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
                      ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun i _ => by ring
                  rw [hexp, huStarK.2.1, hr_u, mul_zero, add_zero]
                have hz_pos : 0 < ip z z := by rw [hz_norm]; positivity
                let s := (Real.sqrt (ip z z))⁻¹
                have hszK : s • z ∈ K := hnorm_mem_K z
                  (fun i hi => by simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                    huStarK.1 i hi, hr_out i hi, mul_zero, add_zero])
                  hz_pos
                  (by
                    have h1 : ip (fun _ => 1) z =
                        ip (fun _ => 1) uStar + t * ip (fun _ => 1) r := by
                      simp only [ip, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
                        ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun i _ => by ring
                    rw [h1, huStarK.2.2, hr_1, mul_zero, add_zero])
                have hmax : ip (s • z) (M (s • z)) ≤ lam := huStarMax hszK
                have hMz : M (s • z) = s • (M uStar + t • M r) := by
                  ext i
                  by_cases hi : i ∈ S
                  · simp only [M, hi, ↓reduceIte, z, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
                    have hsum : ∑ j ∈ S, H i j * (w j * (s * (uStar j + t * r j))) =
                        s * (∑ j ∈ S, H i j * (w j * uStar j) +
                          t * ∑ j ∈ S, H i j * (w j * r j)) := by
                      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j _ => by ring
                    rw [hsum]; ring
                  · simp only [M, hi, ↓reduceIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
                      mul_zero, add_zero]
                have hΦsz : ip (s • z) (M (s • z)) =
                    s ^ 2 * (ip uStar (M uStar) + 2 * t * ip r (M uStar) + t ^ 2 * ip r (M r)) := by
                  rw [hMz]
                  have hcross : ip uStar (M r) = ip r (M uStar) := by
                    rw [hM_symm]; simp only [ip]; refine Finset.sum_congr rfl fun i _ => by ring
                  have hexp : ip (s • z) (s • (M uStar + t • M r)) =
                      s ^ 2 * (ip uStar (M uStar) + t * ip uStar (M r) + t * ip r (M uStar) +
                        t ^ 2 * ip r (M r)) := by
                    simp only [ip, z, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum,
                      ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun i _ => by ring
                  rw [hexp, hcross]; ring
                have hrMu : ip r (M uStar) = ip r r := by
                  have h1 : ip r (M uStar) = ip r r + lam * ip uStar r := by
                    simp only [ip, r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
                      ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun i _ => by ring
                  rw [h1, hr_u, mul_zero, add_zero]
                rw [hΦsz, hrMu, show s ^ 2 = (ip z z)⁻¹ by
                  simp only [s, inv_pow, Real.sq_sqrt hz_pos.le]] at hmax
                have hmul : lam + 2 * t * ip r r + t ^ 2 * ip r (M r) ≤ lam * ip z z := by
                  have := (inv_mul_le_iff₀ hz_pos).mp hmax
                  linarith
                rw [hz_norm] at hmul
                linarith
              let C := |ip r (M r) - lam * ip r r| + 1
              have hC : 0 < C := by positivity
              let t₀ := ip r r / C
              have ht₀ : 0 < t₀ := div_pos hrr_pos hC
              have hbad := hquad_le t₀
              have habs : -(ip r (M r) - lam * ip r r) ≤ C := by
                have := neg_le_abs (ip r (M r) - lam * ip r r); linarith
              have hgt : 0 < 2 * t₀ * ip r r + t₀ ^ 2 * (ip r (M r) - lam * ip r r) := by
                have h1 : t₀ * C = ip r r := div_mul_cancel₀ _ hC.ne'
                nlinarith [sq_nonneg t₀]
              linarith
            have hMeig : ∀ i ∈ S, M uStar i = lam * uStar i := fun i hi => by
              have hr0 : r i = 0 := hip_eq_zero r hrr_zero i hi
              simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at hr0
              exact hr0
            have hlam_sq : lam ≤ lam ^ 2 := by
              have hle := hM_le_sq uStar
              have hsq : ip (M uStar) (M uStar) = lam ^ 2 * ip uStar uStar := by
                simp only [ip, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i hi => by rw [hMeig i hi]; ring
              rw [hsq, huStarK.2.1, mul_one] at hle
              exact hle
            have hlam_lt_one : lam < 1 := by
              by_contra hge
              push Not at hge
              have hS_ne : S.Nonempty := by
                by_contra hSe
                rw [Finset.not_nonempty_iff_eq_empty] at hSe
                have := huStarK.2.1
                simp only [ip, hSe, Finset.sum_empty] at this
                norm_num at this
              obtain ⟨i_max, hi_maxS, hi_max⟩ := Finset.exists_max_image S uStar hS_ne
              let a := uStar i_max
              have ha_pos : 0 < a := by
                by_contra hle0
                push Not at hle0
                have hall_le : ∀ i ∈ S, uStar i ≤ 0 := fun i hi => (hi_max i hi).trans hle0
                have hzero_all : ∀ i ∈ S, uStar i = 0 := by
                  intro i hi
                  have hnonpos : ∀ j ∈ S, 0 ≤ -(π j * 1 * uStar j) := fun j hj => by
                    have := mul_nonpos_of_nonneg_of_nonpos (hπ_pos j hj).le (hall_le j hj)
                    linarith
                  have hsum0 : ∑ j ∈ S, -(π j * 1 * uStar j) = 0 := by
                    rw [Finset.sum_neg_distrib]
                    have := huStarK.2.2
                    simp only [ip] at this
                    linarith
                  have hti := (Finset.sum_eq_zero_iff_of_nonneg hnonpos).mp hsum0 i hi
                  have hprod0 : π i * uStar i = 0 := by linarith
                  exact (mul_eq_zero.mp hprod0).resolve_left (hπ_pos i hi).ne'
                have h1 := huStarK.2.1
                have h0 : ip uStar uStar = 0 := Finset.sum_eq_zero fun i hi => by
                  rw [hzero_all i hi, mul_zero]
                linarith
              let A : Finset σ := S.filter (fun i => uStar i = a)
              have hAS : A ⊆ S := Finset.filter_subset _ S
              have hA_ne : A.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨hi_maxS, rfl⟩⟩
              have hB_ne : (S \ A).Nonempty := by
                by_contra hBe
                rw [Finset.not_nonempty_iff_eq_empty] at hBe
                have hall_a : ∀ i ∈ S, uStar i = a := fun i hi => by
                  have hiA : i ∈ A := by
                    by_contra hnot
                    exact Finset.notMem_empty i (hBe ▸ Finset.mem_sdiff.mpr ⟨hi, hnot⟩)
                  exact (Finset.mem_filter.mp hiA).2
                have hsum_pos : 0 < ip (fun _ => 1) uStar := by
                  simp only [ip]
                  exact Finset.sum_pos (fun i hi => by
                    rw [hall_a i hi, mul_one]; exact mul_pos (hπ_pos i hi) ha_pos) hS_ne
                linarith [huStarK.2.2]
              have hcut : ∀ i ∈ A, ∀ j ∈ S \ A,
                  MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = 0 := by
                intro i hiA j hjB
                have hiS : i ∈ S := hAS hiA
                have hjS : j ∈ S := (Finset.mem_sdiff.mp hjB).1
                have hui : uStar i = a := (Finset.mem_filter.mp hiA).2
                have huj_lt : uStar j < a := lt_of_le_of_ne (hi_max j hjS) fun heq =>
                  (Finset.mem_sdiff.mp hjB).2 (Finset.mem_filter.mpr ⟨hjS, heq⟩)
                have hdiff_nonneg : ∀ k ∈ S, 0 ≤ H i k * w k * (a - uStar k) := fun k hk =>
                  mul_nonneg (mul_nonneg (hH_nonneg i k) (hw k).le)
                    (sub_nonneg.mpr (hi_max k hk))
                have hsum_diff : ∑ k ∈ S, H i k * w k * (a - uStar k) ≤ 0 := by
                  have hM_i : M uStar i = lam * a := by rw [hMeig i hiS, hui]
                  have hsum_u : ∑ k ∈ S, H i k * (w k * uStar k) = lam * a * (c * g i) := by
                    simp only [M, hiS, ↓reduceIte] at hM_i
                    exact (div_eq_iff (mul_pos hc (hg_pos i hiS)).ne').mp hM_i
                  have hsum_1 : ∑ k ∈ S, H i k * w k = c * g i := by
                    rw [← heuler_g i]
                    exact Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by
                      rw [hH_zero_right i k hk, zero_mul]
                  have hexp : ∑ k ∈ S, H i k * w k * (a - uStar k) =
                      a * (∑ k ∈ S, H i k * w k) - ∑ k ∈ S, H i k * (w k * uStar k) := by
                    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun k _ => by ring
                  rw [hexp, hsum_1, hsum_u]
                  have hpos_cg : 0 < c * g i := mul_pos hc (hg_pos i hiS)
                  have hpos_acg : 0 < a * (c * g i) := mul_pos ha_pos hpos_cg
                  have hfac : a * (c * g i) - lam * a * (c * g i) =
                      (1 - lam) * (a * (c * g i)) := by ring
                  rw [hfac]
                  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos_acg.le
                have hsum0 : ∑ k ∈ S, H i k * w k * (a - uStar k) = 0 :=
                  le_antisymm hsum_diff (Finset.sum_nonneg hdiff_nonneg)
                have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hsum0 j hjS
                have hHij0 : H i j = 0 := by
                  have hwj : w j ≠ 0 := (hw j).ne'
                  have hsub : a - uStar j ≠ 0 := (sub_pos.mpr huj_lt).ne'
                  exact (mul_eq_zero.mp
                    ((mul_eq_zero.mp hterm0).resolve_right hsub)).resolve_right hwj
                by_contra hpd_ne
                have hpos := eval_pos_of_nonneg_ne_zero
                  (isNonnegCoeff_pderiv (isNonnegCoeff_pderiv hP.2.1 j) i) hpd_ne hw
                simp only [H, MvPolynomial.hessian] at hHij0
                linarith
              exact mconvex_graph_connected hP.1 hP.2.2.1 rfl hAS hA_ne hB_ne hcut
            have hlam_nonpos : lam ≤ 0 := by nlinarith
            let s := (Real.sqrt (ip x₀ x₀))⁻¹
            have hsxK : s • x₀ ∈ K := hnorm_mem_K x₀
              (fun i hi => by simp only [x₀, hi, ↓reduceIte]) hnorm_pos hx0_1
            have hle_lam : ip (s • x₀) (M (s • x₀)) ≤ lam := huStarMax hsxK
            have hscale : ip (s • x₀) (M (s • x₀)) = s ^ 2 * ip x₀ (M x₀) := by
              rw [hM_quad, hM_quad]
              have h1 : dotProduct (fun i => w i * (s * x₀ i))
                    (H.mulVec (fun j => w j * (s * x₀ j))) =
                  s ^ 2 * dotProduct (fun i => w i * x₀ i) (H.mulVec (fun j => w j * x₀ j)) := by
                simp only [dotProduct, mulVec, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                refine Finset.sum_congr rfl fun j _ => by ring
              simpa only [Pi.smul_apply, smul_eq_mul] using by rw [h1]; ring
            rw [hscale, show s ^ 2 = (ip x₀ x₀)⁻¹ by
              simp only [s, inv_pow, Real.sq_sqrt hnorm_pos.le]] at hle_lam
            have hle0 : (ip x₀ x₀)⁻¹ * ip x₀ (M x₀) ≤ 0 := hle_lam.trans hlam_nonpos
            nlinarith [inv_pos.mpr hnorm_pos]
        refine hasAtMostOnePosEig_of_orth_nonpos hHsym (w := w) fun y hy => ?_
        let x : σ → ℝ := fun i => y i / w i
        have hwx : (fun i => w i * x i) = y := by
          ext i; exact mul_div_cancel₀ _ (hw i).ne'
        have hx1 : ip (fun _ => 1) x = 0 := by
          have h1 : dotProduct w (H.mulVec y) = c * ip (fun _ => 1) x := by
            rw [dotProduct_mulVec_symm hHsym w y]
            simp only [dotProduct, mulVec, ip, π, x]
            rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
            · refine Finset.sum_congr rfl fun i hi => ?_
              rw [heuler_g i]
              have hwi := (hw i).ne'
              field_simp [hwi]
            · intro i _ hi
              rw [heuler_g i, hg_zero i hi, mul_zero, mul_zero]
          rw [h1] at hy
          exact (mul_eq_zero.mp hy).resolve_left hc.ne'
        have hquad := hM_quad x x
        rw [hwx] at hquad
        have hle := horth_ip x hx1
        rw [hquad] at hle
        have h1 : 0 < 1 / c := one_div_pos.mpr hc
        nlinarith

private lemma convex_posOrthant (σ : Type*) : Convex ℝ (posOrthant σ) := by
  intro x hx y hy a b ha hb hab i
  simp only [posOrthant, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | hap
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, one_mul, zero_add]; exact hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos hap (hx i)) (mul_nonneg hb (hy i).le)

private lemma hasDerivAt_eval_line {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (x v : σ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => MvPolynomial.eval (x + s • v) P)
      (∑ i : σ, v i * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv i P)) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, mul_zero,
      Finset.sum_const_zero]
    exact hasDerivAt_const t r
  | add P Q ihP ihQ =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact ihP.add ihQ
  | mul_X P i ihP =>
    have hXi : HasDerivAt (fun s => x i + s * v i) (v i) t := by
      have h1 : HasDerivAt (fun _ : ℝ => x i) 0 t := hasDerivAt_const t (x i)
      have h2 : HasDerivAt (fun s : ℝ => s * v i) (1 * v i) t :=
        (hasDerivAt_id t).mul_const (v i)
      simpa only [zero_add, one_mul] using h1.fun_add h2
    have hmul := ihP.mul hXi
    have hfun : (fun s => MvPolynomial.eval (x + s • v) (P * MvPolynomial.X i)) =
        (fun s => MvPolynomial.eval (x + s • v) P * (x i + s * v i)) := by
      funext s; simp only [map_mul, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    convert hmul using 1
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
      MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hrew : ∀ j : σ,
        MvPolynomial.eval (x + t • v) (if i = j then (1 : MvPolynomial σ ℝ) else 0) =
          if j = i then 1 else 0 := fun j => by
      by_cases h : j = i
      · subst h; simp only [↓reduceIte, map_one]
      · have h' : ¬ i = j := Ne.symm h
        simp only [h, h', ↓reduceIte, map_zero]
    simp_rw [hrew]
    have hsplit : ∑ j : σ, v j *
        (MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv j P) * (x i + t * v i) +
          MvPolynomial.eval (x + t • v) P * (if j = i then 1 else 0)) =
        (∑ j : σ, v j * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv j P)) * (x i + t * v i) +
          ∑ j : σ, if j = i then MvPolynomial.eval (x + t • v) P * v i else 0 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hji
      · subst hji; ring
      · ring
    rw [hsplit]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma concaveOn_log_of_hessian_posOrthant {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous d) (hnn : ∀ α, 0 ≤ P.coeff α)
    (hhess : ∀ w ∈ posOrthant σ, HasAtMostOnePosEig (MvPolynomial.hessian w P)) :
    ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x P)) := by
  by_cases hP0 : P = 0
  · subst hP0
    have : (fun x : σ → ℝ => Real.log (MvPolynomial.eval x (0 : MvPolynomial σ ℝ))) =
        fun _ => 0 := by
      funext x; simp only [map_zero, Real.log_zero]
    rw [this]; exact concaveOn_const 0 (convex_posOrthant σ)
  refine ⟨convex_posOrthant σ, fun x hx y hy a b ha hb hab => ?_⟩
  let v : σ → ℝ := y - x
  let φ : ℝ → ℝ := fun t => MvPolynomial.eval (x + t • v) P
  let φ' : ℝ → ℝ := fun t => ∑ i : σ, v i * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv i P)
  let φ'' : ℝ → ℝ := fun t => dotProduct v ((MvPolynomial.hessian (x + t • v) P).mulVec v)
  let ψ : ℝ → ℝ := fun t => Real.log (φ t)
  have hmem_orth : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • v ∈ posOrthant σ := fun t ht => by
    have heq : x + t • v = (1 - t) • x + t • y := by
      ext i; simp only [v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact convex_posOrthant σ hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hφ_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ t := fun t ht =>
    eval_pos_of_nonneg_ne_zero hnn hP0 (hmem_orth t ht)
  have hdφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t => hasDerivAt_eval_line P x v t
  have hdφ' : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t => by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_eval_line (MvPolynomial.pderiv i P) x v t).const_mul (v i)
    convert hsum using 1
    simp only [φ'', dotProduct, mulVec, MvPolynomial.hessian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.pderiv_comm]; ring
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := fun t ht =>
    ((hdφ t).continuousAt.log (hφ_pos t ht).ne').continuousWithinAt
  have hψ' : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt ψ (φ' t / φ t) (interior (Set.Icc 0 1)) t := fun t ht => by
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    exact ((hdφ t).log (hφ_pos t htIcc).ne').hasDerivWithinAt
  have hψ'' : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt (fun s => φ' s / φ s) ((φ'' t * φ t - (φ' t) ^ 2) / (φ t) ^ 2)
        (interior (Set.Icc 0 1)) t := fun t ht => by
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    have hdiv := ((hdφ' t).div (hdφ t) (hφ_pos t htIcc).ne').hasDerivWithinAt
      (s := interior (Set.Icc 0 1))
    convert hdiv using 1
    ring
  have hψ''_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      (φ'' t * φ t - (φ' t) ^ 2) / (φ t) ^ 2 ≤ 0 := fun t ht => by
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    have hpos := hφ_pos t htIcc
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    let w := x + t • v
    have hw : w ∈ posOrthant σ := hmem_orth t htIcc
    cases d with
    | zero =>
      have h0' : φ' t = 0 := Finset.sum_eq_zero fun i _ => by
        rw [pderiv_eq_zero_of_isHomogeneous_zero hdeg i, map_zero, mul_zero]
      have h0'' : φ'' t = 0 := by
        simp only [φ'', dotProduct, mulVec, MvPolynomial.hessian,
          pderiv_eq_zero_of_isHomogeneous_zero hdeg, map_zero, zero_mul, Finset.sum_const_zero,
          mul_zero]
      rw [h0', h0'']; norm_num
    | succ d =>
      cases d with
      | zero =>
        have h0'' : φ'' t = 0 := by
          simp only [φ'', dotProduct, mulVec, MvPolynomial.hessian]
          refine Finset.sum_eq_zero fun i _ => ?_
          have : ∑ j : σ, MvPolynomial.eval w
              (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) * v j = 0 :=
            Finset.sum_eq_zero fun j _ => by
              rw [pderiv_eq_zero_of_isHomogeneous_zero (isHomogeneous_pderiv hdeg j) i,
                map_zero, zero_mul]
          rw [this, mul_zero]
        rw [h0'']; nlinarith [sq_nonneg (φ' t)]
      | succ d =>
        let Hw := MvPolynomial.hessian w P
        have hHw : HasAtMostOnePosEig Hw := hhess w hw
        have hHw_w : ∀ i, (Hw.mulVec w) i =
            (d + 1 : ℝ) * MvPolynomial.eval w (MvPolynomial.pderiv i P) := fun i => by
          simp only [Hw, mulVec, dotProduct, MvPolynomial.hessian]
          have h1 := euler_identity (isHomogeneous_pderiv hdeg i) w
          have hrew : ∑ j : σ, MvPolynomial.eval w
                (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) * w j =
              ∑ j : σ, w j *
                MvPolynomial.eval w (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) := by
            refine Finset.sum_congr rfl fun j _ => by rw [MvPolynomial.pderiv_comm, mul_comm]
          rw [hrew, h1]; push_cast; rfl
        have hwHw : dotProduct w (Hw.mulVec w) = (d + 2 : ℝ) * (d + 1 : ℝ) * φ t := by
          simp only [dotProduct, hHw_w]
          have h1 := euler_identity hdeg w
          have h2 : ∑ i : σ, w i * ((d + 1 : ℝ) * MvPolynomial.eval w (MvPolynomial.pderiv i P)) =
              (d + 1 : ℝ) * ∑ i : σ, w i * MvPolynomial.eval w (MvPolynomial.pderiv i P) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [h2, h1]
          simp only [φ, w, Nat.cast_add]
          ring
        have hwHv : dotProduct w (Hw.mulVec v) = (d + 1 : ℝ) * φ' t := by
          rw [dotProduct_mulVec_symm hHw.1 w v]
          simp only [dotProduct, hHw_w, φ', w, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hpos_w : 0 < dotProduct w (Hw.mulVec w) := by
          rw [hwHw]; positivity
        have hcs := hHw.2 w v hpos_w
        have hvv : dotProduct v (Hw.mulVec v) = φ'' t := rfl
        rw [hwHw, hwHv, hvv] at hcs
        have hd1 : (0 : ℝ) < d + 1 := by positivity
        have hd2 : (0 : ℝ) < d + 2 := by positivity
        have hcs' : (d + 2 : ℝ) * (φ t * φ'' t) ≤ (d + 1 : ℝ) * (φ' t) ^ 2 := by
          have hrew : (d + 2 : ℝ) * (d + 1 : ℝ) * φ t * φ'' t =
              (d + 1 : ℝ) * ((d + 2 : ℝ) * (φ t * φ'' t)) := by ring
          have hrew2 : ((d + 1 : ℝ) * φ' t) ^ 2 = (d + 1 : ℝ) * ((d + 1 : ℝ) * (φ' t) ^ 2) := by
            ring
          rw [hrew, hrew2] at hcs
          nlinarith
        nlinarith [sq_nonneg (φ' t)]
  have hconc := concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc (0 : ℝ) 1)
    hψ_cont hψ' hψ'' hψ''_nonpos
  have hineq := hconc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    ha hb hab
  have h0 : x + (0 : ℝ) • v = x := by simp only [zero_smul, add_zero]
  have h1 : x + (1 : ℝ) • v = y := by simp only [one_smul, v, add_sub_cancel]
  have hmid : x + (a * 0 + b * 1) • v = a • x + b • y := by
    ext i; simp only [v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have ha' : a = 1 - b := by linarith
    rw [ha']; ring
  simpa only [ψ, φ, smul_eq_mul, h0, h1, hmid] using hineq

/-- Log-concavity and positive-orthant Lorentzian Hessian of every Lorentzian polynomial. -/
theorem IsLorentzian.concaveOn_log_and_hessian {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P) :
    ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x P)) ∧
      ∀ w ∈ posOrthant σ, HasAtMostOnePosEig (MvPolynomial.hessian w P) :=
  ⟨concaveOn_log_of_hessian_posOrthant hP.1 hP.2.1 (isLorentzian_hessian_posOrthant hP),
    isLorentzian_hessian_posOrthant hP⟩

/-! ### Reverse Direction: Strong Log-Concavity → Lorentzian -/

private lemma isLorentzian_imp_isStronglyLogConcave {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P) :
    IsStronglyLogConcave d P := by
  refine ⟨hP.1, hP.2.1, fun α => ?_⟩
  by_cases hle : (∑ i : σ, α i) ≤ d
  · right
    exact (hP.iterPDeriv α hle).concaveOn_log_and_hessian.1
  · left
    exact iterPDeriv_eq_zero_of_lt hP.1 (by omega)

private lemma eval_deg_two_eq_half_quad {σ : Type*} [Fintype σ]
    {Q : MvPolynomial σ ℝ} (hQ : Q.IsHomogeneous 2) (x : σ → ℝ) :
    MvPolynomial.eval x Q = (1 / 2 : ℝ) * dotProduct x ((MvPolynomial.hessian 0 Q).mulVec x) := by
  have h1 := euler_identity hQ x
  have h2 : ∀ i : σ, MvPolynomial.eval x (MvPolynomial.pderiv i Q) =
      ((MvPolynomial.hessian 0 Q).mulVec x) i := fun i => by
    have hdeg1 : (MvPolynomial.pderiv i Q).IsHomogeneous 1 := isHomogeneous_pderiv hQ i
    have heul := euler_identity hdeg1 x
    simp only [Nat.cast_one, one_mul] at heul
    rw [← heul]
    simp only [mulVec, dotProduct, MvPolynomial.hessian]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    congr 1
    rw [MvPolynomial.pderiv_comm i j]
    exact eval_eq_eval_zero_of_isHomogeneous_zero (isHomogeneous_pderiv hdeg1 j) x
  simp_rw [h2] at h1
  have hdot : ∑ i : σ, x i * ((MvPolynomial.hessian 0 Q).mulVec x) i =
      dotProduct x ((MvPolynomial.hessian 0 Q).mulVec x) := rfl
  rw [hdot] at h1
  push_cast at h1
  linarith

private lemma hasAtMostOnePosEig_of_deg_two_concaveOn_log {σ : Type*} [Fintype σ]
    {Q : MvPolynomial σ ℝ} (hQ : Q.IsHomogeneous 2) (hnn : ∀ α, 0 ≤ Q.coeff α)
    (hconc : Q = 0 ∨ ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x Q))) :
    HasAtMostOnePosEig (MvPolynomial.hessian 0 Q) := by
  rcases hconc with rfl | hconc
  · rw [hessian_zero]; exact hasAtMostOnePosEig_zero
  by_cases hQ0 : Q = 0
  · subst hQ0; rw [hessian_zero]; exact hasAtMostOnePosEig_zero
  let H := MvPolynomial.hessian 0 Q
  have hHsym : H.IsSymm := hessian_isSymm Q 0
  let w : σ → ℝ := fun _ => 1
  have hw : w ∈ posOrthant σ := fun _ => zero_lt_one
  have hQw : 0 < MvPolynomial.eval w Q := eval_pos_of_nonneg_ne_zero hnn hQ0 hw
  refine hasAtMostOnePosEig_of_orth_nonpos hHsym (w := w) fun v hv => ?_
  let B : ℝ := 2 * (∑ i : σ, |v i|) + 2
  have hB : 0 < B := by
    have : 0 ≤ ∑ i : σ, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  let t : ℝ := 1 / B
  have ht : 0 < t := one_div_pos.mpr hB
  have htv_lt : ∀ i : σ, |t * v i| < 1 := fun i => by
    have hle : |v i| ≤ ∑ j : σ, |v j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
    rw [abs_mul, abs_of_pos ht]
    dsimp only [t]
    rw [one_div, inv_mul_lt_iff₀ hB]
    linarith
  have hmem_add : w + t • v ∈ posOrthant σ := fun i => by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [(abs_lt.mp (htv_lt i)).1]
  have hmem_sub : w - t • v ∈ posOrthant σ := fun i => by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [(abs_lt.mp (htv_lt i)).2]
  have heval_add : MvPolynomial.eval (w + t • v) Q =
      MvPolynomial.eval w Q + (1 / 2 : ℝ) * t ^ 2 * dotProduct v (H.mulVec v) := by
    rw [eval_deg_two_eq_half_quad hQ, eval_deg_two_eq_half_quad hQ,
      quad_add_smul hHsym v w t, dotProduct_mulVec_symm hHsym v w, hv]
    ring
  have hsub_eq : w - t • v = w + (-t) • v := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have heval_sub : MvPolynomial.eval (w - t • v) Q =
      MvPolynomial.eval w Q + (1 / 2 : ℝ) * t ^ 2 * dotProduct v (H.mulVec v) := by
    rw [hsub_eq, eval_deg_two_eq_half_quad hQ, eval_deg_two_eq_half_quad hQ,
      quad_add_smul hHsym v w (-t), dotProduct_mulVec_symm hHsym v w, hv]
    ring
  have hmid_pt : (1 / 2 : ℝ) • (w + t • v) + (1 / 2 : ℝ) • (w - t • v) = w := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hmid := hconc.2 hmem_add hmem_sub (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  dsimp only at hmid
  rw [hmid_pt, heval_add, heval_sub] at hmid
  simp only [smul_eq_mul] at hmid
  have hlog_le :
      Real.log (MvPolynomial.eval w Q + (1 / 2 : ℝ) * t ^ 2 * dotProduct v (H.mulVec v)) ≤
      Real.log (MvPolynomial.eval w Q) := by linarith
  have hpos_add : 0 < MvPolynomial.eval w Q + (1 / 2 : ℝ) * t ^ 2 * dotProduct v (H.mulVec v) := by
    rw [← heval_add]; exact eval_pos_of_nonneg_ne_zero hnn hQ0 hmem_add
  have hle := (Real.log_le_log_iff hpos_add hQw).mp hlog_le
  have ht2 : 0 < (1 / 2 : ℝ) * t ^ 2 := by positivity
  nlinarith

private lemma hessian_zero_coeff_eq {σ : Type*} [DecidableEq σ]
    (P : MvPolynomial σ ℝ) (i j : σ) :
    MvPolynomial.hessian 0 P i j =
      if i = j then 2 * P.coeff (Finsupp.single i 2)
      else P.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
  have heval0 : MvPolynomial.eval (0 : σ → ℝ) (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) =
      (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)).coeff 0 := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  simp only [MvPolynomial.hessian, heval0, MvPolynomial.coeff_pderiv]
  by_cases hij : i = j
  · subst hij
    have h1 : (0 : σ →₀ ℕ) + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ) =
        Finsupp.single i 2 := by
      rw [zero_add, ← Finsupp.single_add]
    have h2 : ((0 : σ →₀ ℕ) + Finsupp.single i (1 : ℕ)) i = 1 := by
      simp only [zero_add, Finsupp.single_eq_same]
    have h3 : (0 : σ →₀ ℕ) i = 0 := rfl
    simp only [↓reduceIte, h1, h2, h3]
    norm_num
    ring
  · have h1 : (0 : σ →₀ ℕ) + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) =
        Finsupp.single i 1 + Finsupp.single j 1 := by rw [zero_add]
    have h2 : ((0 : σ →₀ ℕ) + Finsupp.single i (1 : ℕ)) j = 0 := by
      rw [zero_add, Finsupp.single_eq_of_ne (Ne.symm hij)]
    have h3 : (0 : σ →₀ ℕ) i = 0 := rfl
    simp only [hij, ↓reduceIte, h1, h2, h3]
    norm_num

private lemma exists_pair_of_sum_eq_two {σ : Type*} [Fintype σ]
    {α : σ →₀ ℕ} (hα : ∑ k : σ, α k = 2) :
    ∃ a b : σ, α = Finsupp.single a 1 + Finsupp.single b 1 := by
  obtain ⟨a, hα_eq, hsum'⟩ := finsupp_exists_sub_single (m := 1) hα
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ k : σ, (α - Finsupp.single a (1 : ℕ)) k ≠ 0)
  have hα'eq : α - Finsupp.single a (1 : ℕ) = Finsupp.single b (1 : ℕ) :=
    finsupp_eq_single_of_sum_eq_one hsum' hb
  exact ⟨a, b, by rw [hα_eq, hα'eq, add_comm]⟩

private lemma isMConvexSupport_of_deg_two_lorentzian {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous 2) (hnn : ∀ α, 0 ≤ P.coeff α)
    (hH : HasAtMostOnePosEig (MvPolynomial.hessian 0 P)) :
    IsMConvexSupport P.support := by
  classical
  let H := MvPolynomial.hessian 0 P
  have hH_nonneg : ∀ a b, 0 ≤ H a b := fun a b => by
    rw [show H a b = MvPolynomial.hessian 0 P a b from rfl, hessian_zero_coeff_eq]
    split_ifs
    · linarith [hnn (Finsupp.single a 2)]
    · exact hnn _
  have hH_pos_iff : ∀ a b : σ,
      0 < H a b ↔ Finsupp.single a 1 + Finsupp.single b 1 ∈ P.support := fun a b => by
    rw [show H a b = MvPolynomial.hessian 0 P a b from rfl, hessian_zero_coeff_eq,
      MvPolynomial.mem_support_iff]
    by_cases hab : a = b
    · rcases hab with rfl
      have h2 : Finsupp.single a (1 : ℕ) + Finsupp.single a (1 : ℕ) = Finsupp.single a 2 := by
        rw [← Finsupp.single_add]
      simp only [↓reduceIte, h2]
      have hnn0 := hnn (Finsupp.single a 2)
      constructor
      · intro hpos h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
      · intro hne; exact mul_pos two_pos (lt_of_le_of_ne hnn0 (Ne.symm hne))
    · simp only [hab, ↓reduceIte]
      have hnn0 := hnn (Finsupp.single a 1 + Finsupp.single b 1)
      exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne hnn0 (Ne.symm h)⟩
  intro α hα β hβ i hi
  have hdegα : ∑ k : σ, α k = 2 :=
    (finsupp_weight_one_eq_sum α).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hα))
  have hdegβ : ∑ k : σ, β k = 2 :=
    (finsupp_weight_one_eq_sum β).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hβ))
  have hle_i : Finsupp.single i (1 : ℕ) ≤ α := finsupp_single_le_of_pos (by omega)
  have hsum_rem : ∑ m : σ, (α - Finsupp.single i (1 : ℕ)) m = 1 := by
    have h1 : ∑ m : σ, (α - Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) m = 2 := by
      rw [tsub_add_cancel_of_le hle_i]; exact hdegα
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ m : σ, (α - Finsupp.single i (1 : ℕ)) m ≠ 0)
  have hrem_eq : α - Finsupp.single i (1 : ℕ) = Finsupp.single k (1 : ℕ) := by
    ext m
    by_cases hm : m = k
    · rcases hm with rfl
      have hle_k : (α - Finsupp.single i (1 : ℕ)) m ≤
          ∑ j : σ, (α - Finsupp.single i (1 : ℕ)) j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
      simp only [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hm]
      have hpair : (α - Finsupp.single i (1 : ℕ)) k + (α - Finsupp.single i (1 : ℕ)) m ≤
          ∑ j : σ, (α - Finsupp.single i (1 : ℕ)) j := by
        have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({k, m} : Finset σ))
          (f := fun j => (α - Finsupp.single i (1 : ℕ)) j) (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hm)] at hs
        exact hs
      omega
  have hα_eq : α = Finsupp.single i 1 + Finsupp.single k 1 := by
    rw [← tsub_add_cancel_of_le hle_i, hrem_eq, add_comm]
  obtain ⟨a, b, hβ_eq⟩ := exists_pair_of_sum_eq_two hdegβ
  have hHki : 0 < H k i := (hH_pos_iff k i).mpr (by rw [add_comm, ← hα_eq]; exact hα)
  have hHab : 0 < H a b := (hH_pos_iff a b).mpr (by rw [← hβ_eq]; exact hβ)
  by_cases hka : k = a
  · refine ⟨b, ?_, ?_⟩
    · rw [hα_eq, hβ_eq, hka] at hi ⊢
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hi ⊢
      by_cases hib : i = b <;> by_cases hab : a = b <;> simp_all
    · rw [hrem_eq, hka, ← hβ_eq]; exact hβ
  · by_cases hkb : k = b
    · refine ⟨a, ?_, ?_⟩
      · rw [hα_eq, hβ_eq, hkb] at hi ⊢
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hi ⊢
        by_cases hia : i = a <;> by_cases hab : a = b <;> simp_all
      · rw [hrem_eq, hkb, add_comm, ← hβ_eq]; exact hβ
    · have hia : i ≠ a := by
        intro heq; subst heq
        rw [hα_eq, hβ_eq] at hi
        have hka' : ¬ k = i := hka
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ↓reduceIte, hka'] at hi
        omega
      have hib : i ≠ b := by
        intro heq; subst heq
        rw [hα_eq, hβ_eq] at hi
        have hkb' : ¬ k = i := hkb
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ↓reduceIte, hkb'] at hi
        omega
      have hlt_a : α a < β a := by
        rw [hα_eq, hβ_eq]
        have hia' : ¬ i = a := hia
        have hka' : ¬ k = a := hka
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, hia', hka', ↓reduceIte]
        omega
      have hlt_b : α b < β b := by
        rw [hα_eq, hβ_eq]
        have hib' : ¬ i = b := hib
        have hkb' : ¬ k = b := hkb
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, hib', hkb', ↓reduceIte]
        omega
      by_cases hHka : 0 < H k a
      · exact ⟨a, hlt_a, by rw [hrem_eq]; exact (hH_pos_iff k a).mp hHka⟩
      · by_cases hHkb : 0 < H k b
        · exact ⟨b, hlt_b, by rw [hrem_eq]; exact (hH_pos_iff k b).mp hHkb⟩
        · exfalso
          have hka0 : H k a = 0 := le_antisymm (not_lt.mp hHka) (hH_nonneg k a)
          have hkb0 : H k b = 0 := le_antisymm (not_lt.mp hHkb) (hH_nonneg k b)
          have hak0 : H a k = 0 := by
            have hsym := hH.1.apply k a
            change H a k = H k a at hsym
            rw [hsym, hka0]
          have hbk0 : H b k = 0 := by
            have hsym := hH.1.apply k b
            change H b k = H k b at hsym
            rw [hsym, hkb0]
          let u : σ → ℝ := Pi.single a 1 + Pi.single b 1
          have huHu : dotProduct u (H.mulVec u) = H a a + 2 * H a b + H b b := by
            have hba : H b a = H a b := hH.1.apply a b
            simp only [u, dotProduct, mulVec, Pi.add_apply, Pi.single_apply]
            have hstep : ∀ x : σ, ∑ y : σ, H x y * ((if y = a then (1 : ℝ) else 0) +
                if y = b then 1 else 0) = H x a + H x b := fun x => by
              simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            simp_rw [hstep]
            simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hba]
            ring
          have hu_pos : 0 < dotProduct u (H.mulVec u) := by
            rw [huHu]; linarith [hH_nonneg a a, hH_nonneg b b]
          let C := H a i + H b i
          let M : ℝ := C ^ 2 / (dotProduct u (H.mulVec u) * H k i) + 1
          have hM_pos : 0 < M := by positivity
          let v : σ → ℝ := M • Pi.single k 1 + Pi.single i 1
          have hHv_row : ∀ x : σ, (H.mulVec v) x = M * H x k + H x i := fun x => by
            simp only [v, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
              smul_eq_mul]
            have h1 : ∀ y : σ, H x y * (M * (if y = k then (1 : ℝ) else 0) +
                if y = i then 1 else 0) =
                (if y = k then M * H x k else 0) + (if y = i then H x i else 0) := fun y => by
              split_ifs with h1 h2 <;> subst_vars <;> ring
            simp_rw [h1]
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have huHv : dotProduct u (H.mulVec v) = C := by
            simp only [u, dotProduct, hHv_row, Pi.add_apply, Pi.single_apply]
            have h2 : ∀ x : σ, ((if x = a then (1 : ℝ) else 0) + if x = b then 1 else 0) *
                (M * H x k + H x i) =
                (if x = a then M * H a k + H a i else 0) +
                (if x = b then M * H b k + H b i else 0) := fun x => by
              split_ifs with h1 h2 <;> subst_vars <;> ring
            simp_rw [h2]
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              hak0, hbk0, mul_zero, zero_add, C]
          have hvHv : dotProduct v (H.mulVec v) = M ^ 2 * H k k + 2 * M * H k i + H i i := by
            have hik : H i k = H k i := hH.1.apply k i
            simp only [v, dotProduct, hHv_row, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
              smul_eq_mul]
            have h2 : ∀ x : σ, (M * (if x = k then (1 : ℝ) else 0) + if x = i then 1 else 0) *
                (M * H x k + H x i) =
                (if x = k then M * (M * H k k + H k i) else 0) +
                (if x = i then M * H i k + H i i else 0) := fun x => by
              split_ifs with h1 h2 <;> subst_vars <;> ring
            simp_rw [h2]
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hik]
            ring
          have hcs := hH.2 u v hu_pos
          rw [huHv, hvHv] at hcs
          have hv_ge : 2 * M * H k i ≤ M ^ 2 * H k k + 2 * M * H k i + H i i := by
            nlinarith [sq_nonneg M, hH_nonneg k k, hH_nonneg i i]
          have hmul_eq : dotProduct u (H.mulVec u) * (M * H k i) =
              C ^ 2 + dotProduct u (H.mulVec u) * H k i := by
            have hden : dotProduct u (H.mulVec u) * H k i ≠ 0 := (mul_pos hu_pos hHki).ne'
            dsimp only [M]; field_simp [hden]
          have hpos_p : 0 < dotProduct u (H.mulVec u) * H k i := mul_pos hu_pos hHki
          nlinarith

private lemma two_mul_three_pow_lt_four_pow (d : ℕ) :
    2 * (3 : ℝ) ^ (d + 3) < (4 : ℝ) ^ (d + 3) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have h4 : (0 : ℝ) < (4 : ℝ) ^ (d + 3) := by positivity
    have h4s : (4 : ℝ) ^ (d + 1 + 3) = 4 * (4 : ℝ) ^ (d + 3) := by
      rw [show d + 1 + 3 = (d + 3) + 1 by omega, pow_succ]; ring
    have h3s : (3 : ℝ) ^ (d + 1 + 3) = 3 * (3 : ℝ) ^ (d + 3) := by
      rw [show d + 1 + 3 = (d + 3) + 1 by omega, pow_succ]; ring
    linarith

private lemma exists_mixed_of_concaveOn_log {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous (d + 3)) (hnn : ∀ α, 0 ≤ P.coeff α)
    (hconc : ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x P)))
    {α β : σ →₀ ℕ} (hα : α ∈ P.support) (hβ : β ∈ P.support)
    (hdisj : ∀ k : σ, α k = 0 ∨ β k = 0) :
    (P.support.filter (fun γ =>
      (∃ a : σ, 0 < α a ∧ 0 < γ a) ∧
      (∃ b : σ, 0 < β b ∧ 0 < γ b) ∧
      ∀ k : σ, 0 < γ k → 0 < α k ∨ 0 < β k)).Nonempty := by
  classical
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  let SA := P.support.filter (fun γ => ∀ k : σ, 0 < γ k → 0 < α k)
  let SB := P.support.filter (fun γ => ∀ k : σ, 0 < γ k → 0 < β k)
  let A : ℝ := ∑ γ ∈ SA, P.coeff γ
  let B : ℝ := ∑ γ ∈ SB, P.coeff γ
  have hαSA : α ∈ SA := Finset.mem_filter.mpr ⟨hα, fun _ hk => hk⟩
  have hβSB : β ∈ SB := Finset.mem_filter.mpr ⟨hβ, fun _ hk => hk⟩
  have hA_pos : 0 < A := by
    have hα_pos : 0 < P.coeff α :=
      lt_of_le_of_ne (hnn α) (Ne.symm (MvPolynomial.mem_support_iff.mp hα))
    exact Finset.sum_pos' (fun γ _ => hnn γ) ⟨α, hαSA, hα_pos⟩
  have hB_pos : 0 < B := by
    have hβ_pos : 0 < P.coeff β :=
      lt_of_le_of_ne (hnn β) (Ne.symm (MvPolynomial.mem_support_iff.mp hβ))
    exact Finset.sum_pos' (fun γ _ => hnn γ) ⟨β, hβSB, hβ_pos⟩
  let D : ℕ := d + 3
  let a : ℝ := (1 / A) ^ (1 / (D : ℝ))
  let b : ℝ := (1 / B) ^ (1 / (D : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (one_div_pos.mpr hA_pos) _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (one_div_pos.mpr hB_pos) _
  have hD_ne : (D : ℝ) ≠ 0 := by positivity
  have hAa : A * a ^ D = 1 := by
    have h1 : a ^ D = 1 / A := by
      rw [← Real.rpow_natCast, show a = (1 / A) ^ (1 / (D : ℝ)) from rfl,
        ← Real.rpow_mul (one_div_nonneg.mpr hA_pos.le), one_div_mul_cancel hD_ne, Real.rpow_one]
    rw [h1]; exact mul_one_div_cancel hA_pos.ne'
  have hBb : B * b ^ D = 1 := by
    have h1 : b ^ D = 1 / B := by
      rw [← Real.rpow_natCast, show b = (1 / B) ^ (1 / (D : ℝ)) from rfl,
        ← Real.rpow_mul (one_div_nonneg.mpr hB_pos.le), one_div_mul_cancel hD_ne, Real.rpow_one]
    rw [h1]; exact mul_one_div_cancel hB_pos.ne'
  let mkPt : ℝ → ℝ → ℝ → σ → ℝ := fun t s ε k =>
    if 0 < α k then t else if 0 < β k then s else ε
  have hlim_eval : ∀ t s : ℝ, 0 < t → 0 < s →
      Filter.Tendsto (fun n : ℕ => MvPolynomial.eval (mkPt t s (1 / ((n : ℝ) + 1))) P)
        Filter.atTop (nhds (A * t ^ D + B * s ^ D)) := by
    intro t s ht hs
    have hlim_term : ∀ γ ∈ P.support,
        Filter.Tendsto (fun n : ℕ => P.coeff γ * ∏ k ∈ γ.support,
          (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k))
          Filter.atTop (nhds (if γ ∈ SA then P.coeff γ * t ^ D
            else if γ ∈ SB then P.coeff γ * s ^ D else 0)) := by
      intro γ hγ
      have hdegγ : ∑ k : σ, γ k = D :=
        (finsupp_weight_one_eq_sum γ).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hγ))
      have hconst_prod : ∀ (γ : σ →₀ ℕ) (v : ℝ), (∑ k : σ, γ k = D) →
          (∀ n : ℕ, ∀ k ∈ γ.support, mkPt t s (1 / ((n : ℝ) + 1)) k = v) →
          Filter.Tendsto (fun n : ℕ => P.coeff γ * ∏ k ∈ γ.support,
            (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k))
            Filter.atTop (nhds (P.coeff γ * v ^ D)) := by
        intro γ v hdegγ hv
        have hconst : ∀ n : ℕ, P.coeff γ * ∏ k ∈ γ.support,
            (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k) = P.coeff γ * v ^ D := fun n => by
          congr 1
          rw [Finset.prod_congr rfl fun k hk => by rw [hv n k hk], Finset.prod_pow_eq_pow_sum]
          congr 1
          rw [← hdegγ]
          exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk =>
            Finsupp.notMem_support_iff.mp hk
        simp_rw [hconst]; exact tendsto_const_nhds
      by_cases hγA : γ ∈ SA
      · simp only [hγA, ↓reduceIte]
        exact hconst_prod γ t hdegγ fun _ k hk => by
          have hαk : 0 < α k := (Finset.mem_filter.mp hγA).2 k
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
          simp only [mkPt, hαk, ↓reduceIte]
      · simp only [hγA, ↓reduceIte]
        by_cases hγB : γ ∈ SB
        · simp only [hγB, ↓reduceIte]
          exact hconst_prod γ s hdegγ fun _ k hk => by
            have hβk : 0 < β k := (Finset.mem_filter.mp hγB).2 k
              (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
            have hαk : ¬ 0 < α k := by rcases hdisj k with h0 | h0 <;> omega
            simp only [mkPt, hαk, hβk, ↓reduceIte]
        · simp only [hγB, ↓reduceIte]
          -- γ is neither in SA nor in SB, and Mix = ∅, so γ has a coord k₀ outside supp α ∪ supp β
          have hex_out : ∃ k₀ ∈ γ.support, α k₀ = 0 ∧ β k₀ = 0 := by
            by_contra hall
            push Not at hall
            have hin_union : ∀ k : σ, 0 < γ k → 0 < α k ∨ 0 < β k := by
              intro k hk
              have hmem : k ∈ γ.support := Finsupp.mem_support_iff.mpr hk.ne'
              by_contra hneither
              push Not at hneither
              have := hall k hmem (by omega)
              omega
            have hexA : ∃ a' : σ, 0 < α a' ∧ 0 < γ a' := by
              by_contra hnoA
              push Not at hnoA
              apply hγB
              refine Finset.mem_filter.mpr ⟨hγ, fun k hk => ?_⟩
              rcases hin_union k hk with hαk | hβk
              · exact absurd (hnoA k hαk) (by omega)
              · exact hβk
            have hexB : ∃ b' : σ, 0 < β b' ∧ 0 < γ b' := by
              by_contra hnoB
              push Not at hnoB
              apply hγA
              refine Finset.mem_filter.mpr ⟨hγ, fun k hk => ?_⟩
              rcases hin_union k hk with hαk | hβk
              · exact hαk
              · exact absurd (hnoB k hβk) (by omega)
            have hmemMix : γ ∈ P.support.filter (fun γ =>
                (∃ a : σ, 0 < α a ∧ 0 < γ a) ∧
                (∃ b : σ, 0 < β b ∧ 0 < γ b) ∧
                ∀ k : σ, 0 < γ k → 0 < α k ∨ 0 < β k) :=
              Finset.mem_filter.mpr ⟨hγ, hexA, hexB, hin_union⟩
            rw [hEmpty] at hmemMix
            exact Finset.notMem_empty γ hmemMix
          obtain ⟨k₀, hk₀, hα0, hβ0⟩ := hex_out
          have hγk₀ : 1 ≤ γ k₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk₀)
          let M : ℝ := max t (max s 1)
          have hM_ge1 : 1 ≤ M := le_trans (le_max_right s 1) (le_max_right t _)
          have hM_nonneg : 0 ≤ M := by linarith
          have hbound : ∀ n : ℕ,
              |P.coeff γ * ∏ k ∈ γ.support, (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k)| ≤
                (P.coeff γ * M ^ D) * (1 / ((n : ℝ) + 1)) := by
            intro n
            have hε_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
            have hε_le1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            have hprod_pos : 0 ≤ P.coeff γ * ∏ k ∈ γ.support,
                (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k) := by
              refine mul_nonneg (hnn γ) (Finset.prod_nonneg fun k _ => pow_nonneg ?_ _)
              simp only [mkPt]; split_ifs <;> linarith
            rw [abs_of_nonneg hprod_pos]
            rw [← Finset.mul_prod_erase _ _ hk₀]
            have hk0_eq : mkPt t s (1 / ((n : ℝ) + 1)) k₀ = 1 / ((n : ℝ) + 1) := by
              simp only [mkPt, hα0, hβ0, lt_self_iff_false, ↓reduceIte]
            rw [hk0_eq]
            have hpow_le : (1 / ((n : ℝ) + 1)) ^ (γ k₀) ≤ 1 / ((n : ℝ) + 1) := by
              have h1 : (1 / ((n : ℝ) + 1)) ^ (γ k₀) ≤ (1 / ((n : ℝ) + 1)) ^ 1 :=
                pow_le_pow_of_le_one hε_pos.le hε_le1 hγk₀
              simpa only [pow_one] using h1
            have hrest_le : ∏ k ∈ γ.support.erase k₀,
                (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k) ≤ M ^ D := by
              have hle_prod : ∏ k ∈ γ.support.erase k₀,
                  (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k) ≤
                  ∏ k ∈ γ.support.erase k₀, M ^ (γ k) := by
                have hgen : ∀ S : Finset σ,
                    ∏ k ∈ S, (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k) ≤
                    ∏ k ∈ S, M ^ (γ k) := by
                  intro S
                  induction S using Finset.induction_on with
                  | empty => simp only [Finset.prod_empty, le_refl]
                  | insert k S hk ihS =>
                    rw [Finset.prod_insert hk, Finset.prod_insert hk]
                    have hbase_nn : 0 ≤ mkPt t s (1 / ((n : ℝ) + 1)) k := by
                      simp only [mkPt]; split_ifs <;> linarith
                    have hbase_le : mkPt t s (1 / ((n : ℝ) + 1)) k ≤ M := by
                      simp only [mkPt]
                      split_ifs
                      · exact le_max_left _ _
                      · exact le_trans (le_max_left s 1) (le_max_right t _)
                      · exact hε_le1.trans hM_ge1
                    refine mul_le_mul (pow_le_pow_left₀ hbase_nn hbase_le _) ihS
                      (Finset.prod_nonneg fun j _ => pow_nonneg (by
                        simp only [mkPt]; split_ifs <;> linarith) _)
                      (pow_nonneg hM_nonneg _)
                exact hgen _
              calc ∏ k ∈ γ.support.erase k₀, (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k)
                  ≤ ∏ k ∈ γ.support.erase k₀, M ^ (γ k) := hle_prod
                _ = M ^ (∑ k ∈ γ.support.erase k₀, γ k) := Finset.prod_pow_eq_pow_sum _ _ _
                _ ≤ M ^ D := by
                    refine pow_le_pow_right₀ hM_ge1 ?_
                    rw [← hdegγ]
                    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun _ _ _ => Nat.zero_le _)
            have hmul1 : (1 / ((n : ℝ) + 1)) ^ (γ k₀) *
                ∏ k ∈ γ.support.erase k₀, (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k) ≤
                (1 / ((n : ℝ) + 1)) * M ^ D :=
              mul_le_mul hpow_le hrest_le (Finset.prod_nonneg fun k _ => pow_nonneg (by
                simp only [mkPt]; split_ifs <;> linarith) _) hε_pos.le
            have := mul_le_mul_of_nonneg_left hmul1 (hnn γ)
            linarith
          have hzero : Filter.Tendsto (fun n : ℕ => (P.coeff γ * M ^ D) * (1 / ((n : ℝ) + 1)))
              Filter.atTop (nhds 0) := by
            simpa only [mul_zero] using
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (P.coeff γ * M ^ D)
          exact squeeze_zero_norm hbound hzero
    have hsum_eval : ∀ n : ℕ, MvPolynomial.eval (mkPt t s (1 / ((n : ℝ) + 1))) P =
        ∑ γ ∈ P.support, P.coeff γ * ∏ k ∈ γ.support, (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k) :=
      fun n => MvPolynomial.eval_eq _ _
    simp_rw [hsum_eval]
    have htot := tendsto_finsetSum P.support hlim_term
    have hdisjAB : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro γ hγA hγB
      have hdegγ : ∑ k : σ, γ k = D :=
        (finsupp_weight_one_eq_sum γ).symm.trans
          (hdeg (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hγA).1))
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : σ, γ k ≠ 0)
      have hαk := (Finset.mem_filter.mp hγA).2 k (Nat.pos_of_ne_zero hk)
      have hβk := (Finset.mem_filter.mp hγB).2 k (Nat.pos_of_ne_zero hk)
      rcases hdisj k with h0 | h0 <;> omega
    have hrhs_eq : ∑ γ ∈ P.support,
        (if γ ∈ SA then P.coeff γ * t ^ D else if γ ∈ SB then P.coeff γ * s ^ D else 0) =
        A * t ^ D + B * s ^ D := by
      have hsplit : ∀ γ ∈ P.support,
          (if γ ∈ SA then P.coeff γ * t ^ D else if γ ∈ SB then P.coeff γ * s ^ D else 0) =
          (if γ ∈ SA then P.coeff γ * t ^ D else 0) +
          (if γ ∈ SB then P.coeff γ * s ^ D else 0) := fun γ _ => by
        by_cases h1 : γ ∈ SA
        · have h2 : γ ∉ SB := Finset.disjoint_left.mp hdisjAB h1
          simp only [h1, h2, ↓reduceIte, add_zero]
        · simp only [h1, ↓reduceIte, zero_add]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter]
      have hSA_eq : P.support.filter (fun γ => γ ∈ SA) = SA := by
        ext γ; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h => (Finset.mem_filter.mp h).1
      have hSB_eq : P.support.filter (fun γ => γ ∈ SB) = SB := by
        ext γ; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h => (Finset.mem_filter.mp h).1
      rw [hSA_eq, hSB_eq, ← Finset.sum_mul, ← Finset.sum_mul]
    rwa [hrhs_eq] at htot
  have hineq_n : ∀ n : ℕ,
      MvPolynomial.eval (mkPt (2 * a) b (1 / ((n : ℝ) + 1))) P *
        MvPolynomial.eval (mkPt a (2 * b) (1 / ((n : ℝ) + 1))) P ≤
      (MvPolynomial.eval (mkPt ((3 / 2 : ℝ) * a) ((3 / 2 : ℝ) * b) (1 / ((n : ℝ) + 1))) P) ^ 2 := by
    intro n
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hx1 : mkPt (2 * a) b (1 / ((n : ℝ) + 1)) ∈ posOrthant σ := fun k => by
      simp only [mkPt]; split_ifs <;> positivity
    have hx2 : mkPt a (2 * b) (1 / ((n : ℝ) + 1)) ∈ posOrthant σ := fun k => by
      simp only [mkPt]; split_ifs <;> positivity
    have hmid_pt : (1 / 2 : ℝ) • mkPt (2 * a) b (1 / ((n : ℝ) + 1)) +
        (1 / 2 : ℝ) • mkPt a (2 * b) (1 / ((n : ℝ) + 1)) =
        mkPt ((3 / 2 : ℝ) * a) ((3 / 2 : ℝ) * b) (1 / ((n : ℝ) + 1)) := by
      ext k; simp only [mkPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    have hmid := hconc.2 hx1 hx2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [hmid_pt] at hmid
    simp only [smul_eq_mul] at hmid
    have hPne : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨α, hα⟩
    have hp1 : 0 < MvPolynomial.eval (mkPt (2 * a) b (1 / ((n : ℝ) + 1))) P :=
      eval_pos_of_nonneg_ne_zero hnn hPne hx1
    have hp2 : 0 < MvPolynomial.eval (mkPt a (2 * b) (1 / ((n : ℝ) + 1))) P :=
      eval_pos_of_nonneg_ne_zero hnn hPne hx2
    have hpm : 0 < MvPolynomial.eval (mkPt ((3 / 2 : ℝ) * a) ((3 / 2 : ℝ) * b)
        (1 / ((n : ℝ) + 1))) P :=
      eval_pos_of_nonneg_ne_zero hnn hPne (fun k => by simp only [mkPt]; split_ifs <;> positivity)
    have hlog_mul : Real.log (MvPolynomial.eval (mkPt (2 * a) b (1 / ((n : ℝ) + 1))) P *
        MvPolynomial.eval (mkPt a (2 * b) (1 / ((n : ℝ) + 1))) P) ≤
        Real.log ((MvPolynomial.eval (mkPt ((3 / 2 : ℝ) * a) ((3 / 2 : ℝ) * b)
          (1 / ((n : ℝ) + 1))) P) ^ 2) := by
      rw [Real.log_mul hp1.ne' hp2.ne', Real.log_pow]
      push_cast
      linarith
    exact (Real.log_le_log_iff (mul_pos hp1 hp2) (sq_pos_of_pos hpm)).mp hlog_mul
  have hlim1 := hlim_eval (2 * a) b (by positivity) hb_pos
  have hlim2 := hlim_eval a (2 * b) ha_pos (by positivity)
  have hlim3 := hlim_eval ((3 / 2 : ℝ) * a) ((3 / 2 : ℝ) * b) (by positivity) (by positivity)
  have hlim_le := le_of_tendsto_of_tendsto (hlim1.mul hlim2) (hlim3.pow 2)
    (Filter.Eventually.of_forall hineq_n)
  have hv1 : A * (2 * a) ^ D + B * b ^ D = 2 ^ D + 1 := by
    rw [mul_pow, ← mul_assoc, mul_comm A, mul_assoc, hAa, hBb, mul_one]
  have hv2 : A * a ^ D + B * (2 * b) ^ D = 1 + 2 ^ D := by
    rw [mul_pow, ← mul_assoc, mul_comm B, mul_assoc, hAa, hBb, mul_one]
  have hv3 : A * ((3 / 2 : ℝ) * a) ^ D + B * ((3 / 2 : ℝ) * b) ^ D = 2 * (3 / 2 : ℝ) ^ D := by
    rw [mul_pow, mul_pow, ← mul_assoc, mul_comm A, mul_assoc, hAa, ← mul_assoc, mul_comm B,
      mul_assoc, hBb, mul_one]; ring
  rw [hv1, hv2, hv3] at hlim_le
  have hsq : ((2 : ℝ) ^ D + 1) ^ 2 ≤ (2 * (3 / 2 : ℝ) ^ D) ^ 2 := by linarith
  have hlin : (2 : ℝ) ^ D + 1 ≤ 2 * (3 / 2 : ℝ) ^ D := by
    have hp1 : 0 ≤ (2 : ℝ) ^ D + 1 := by positivity
    have hp2 : 0 ≤ 2 * (3 / 2 : ℝ) ^ D := by positivity
    nlinarith
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  have hmul : ((2 : ℝ) ^ D + 1) * 2 ^ D ≤ 2 * (3 / 2 : ℝ) ^ D * 2 ^ D :=
    mul_le_mul_of_nonneg_right hlin h2D.le
  have hpow4 : (2 : ℝ) ^ D * 2 ^ D = 4 ^ D := by rw [← mul_pow]; norm_num
  have hpow3 : (3 / 2 : ℝ) ^ D * 2 ^ D = 3 ^ D := by rw [← mul_pow]; norm_num
  have hbad : (4 : ℝ) ^ D + 2 ^ D ≤ 2 * 3 ^ D := by
    calc (4 : ℝ) ^ D + 2 ^ D = ((2 : ℝ) ^ D + 1) * 2 ^ D := by rw [add_mul, one_mul, hpow4]
      _ ≤ 2 * (3 / 2 : ℝ) ^ D * 2 ^ D := hmul
      _ = 2 * 3 ^ D := by rw [mul_assoc, hpow3]
  have hstrict := two_mul_three_pow_lt_four_pow d
  linarith

private lemma isStronglyLogConcave_pderiv {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsStronglyLogConcave (d + 1) P) (i : σ) :
    IsStronglyLogConcave d (MvPolynomial.pderiv i P) := by
  refine ⟨isHomogeneous_pderiv hP.1 i, isNonnegCoeff_pderiv hP.2.1 i, fun α => ?_⟩
  have hiter : iterPDeriv α (MvPolynomial.pderiv i P) =
      iterPDeriv (α + Finsupp.single i (1 : ℕ)) P := by
    rw [iterPDeriv_add_single, iterPDeriv_pderiv]
  rw [hiter]
  exact hP.2.2 _

private lemma isStronglyLogConcave_imp_isLorentzian {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsStronglyLogConcave d P) :
    IsLorentzian d P := by
  classical
  have hhess : ∀ α : σ →₀ ℕ, (∑ i : σ, α i) + 2 = d →
      HasAtMostOnePosEig (MvPolynomial.hessian 0 (iterPDeriv α P)) := by
    intro α hα
    have hdeg2 : (iterPDeriv α P).IsHomogeneous 2 := by
      have h := isHomogeneous_iterPDeriv hP.1 α (by omega)
      rwa [show d - ∑ i : σ, α i = 2 by omega] at h
    exact hasAtMostOnePosEig_of_deg_two_concaveOn_log hdeg2
      (isNonnegCoeff_iterPDeriv hP.2.1 α) (hP.2.2 α)
  refine ⟨hP.1, hP.2.1, ?_, hhess⟩
  clear hhess
  induction d generalizing P with
  | zero =>
    intro α hα β hβ i hi
    have hdegα : ∑ k : σ, α k = 0 :=
      (finsupp_weight_one_eq_sum α).symm.trans (hP.1 (MvPolynomial.mem_support_iff.mp hα))
    have hle : α i ≤ ∑ k : σ, α k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  | succ d ih =>
    cases d with
    | zero =>
      intro α hα β hβ i hi
      have hdegα : ∑ k : σ, α k = 1 :=
        (finsupp_weight_one_eq_sum α).symm.trans (hP.1 (MvPolynomial.mem_support_iff.mp hα))
      have hdegβ : ∑ k : σ, β k = 1 :=
        (finsupp_weight_one_eq_sum β).symm.trans (hP.1 (MvPolynomial.mem_support_iff.mp hβ))
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : σ, β k ≠ 0)
      have hα_eq : α = Finsupp.single i (1 : ℕ) :=
        finsupp_eq_single_of_sum_eq_one hdegα (by omega)
      have hβ_eq : β = Finsupp.single j (1 : ℕ) :=
        finsupp_eq_single_of_sum_eq_one hdegβ hj
      have hij : i ≠ j := by
        intro heq; subst heq; rw [hα_eq, hβ_eq] at hi; exact lt_irrefl _ hi
      refine ⟨j, ?_, ?_⟩
      · rw [hα_eq, hβ_eq, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hij)]; omega
      · rw [hα_eq, tsub_self, zero_add, ← hβ_eq]; exact hβ
    | succ d =>
      cases d with
      | zero =>
        have hH : HasAtMostOnePosEig (MvPolynomial.hessian 0 P) :=
          hasAtMostOnePosEig_of_deg_two_concaveOn_log hP.1 hP.2.1 (by
            simpa only [iterPDeriv_zero] using hP.2.2 0)
        exact isMConvexSupport_of_deg_two_lorentzian hP.1 hP.2.1 hH
      | succ d =>
        have hshared : ∀ γ ∈ P.support, ∀ δ ∈ P.support, ∀ k : σ, 0 < γ k → 0 < δ k →
            ∀ r : σ, δ r < γ r →
              ∃ j : σ, γ j < δ j ∧ γ - Finsupp.single r 1 + Finsupp.single j 1 ∈ P.support := by
          intro γ hγ δ hδ k hγk hδk r hr
          have hleγ : Finsupp.single k (1 : ℕ) ≤ γ := finsupp_single_le_of_pos hγk
          have hleδ : Finsupp.single k (1 : ℕ) ≤ δ := finsupp_single_le_of_pos hδk
          have hγ' : γ - Finsupp.single k (1 : ℕ) ∈ (MvPolynomial.pderiv k P).support :=
            (mem_support_pderiv_iff k _).mpr (by rw [tsub_add_cancel_of_le hleγ]; exact hγ)
          have hδ' : δ - Finsupp.single k (1 : ℕ) ∈ (MvPolynomial.pderiv k P).support :=
            (mem_support_pderiv_iff k _).mpr (by rw [tsub_add_cancel_of_le hleδ]; exact hδ)
          have hr' : (δ - Finsupp.single k (1 : ℕ)) r < (γ - Finsupp.single k (1 : ℕ)) r := by
            simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
            split_ifs with hkr
            · subst hkr; omega
            · omega
          obtain ⟨j, hj', hstep⟩ := ih (isStronglyLogConcave_pderiv hP k) _ hγ' _ hδ' r hr'
          have hj : γ j < δ j := by
            simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply] at hj'
            split_ifs at hj' with hkj
            · subst hkj; omega
            · omega
          refine ⟨j, hj, ?_⟩
          have hstep' := (mem_support_pderiv_iff k _).mp hstep
          have hrew : (γ - Finsupp.single k (1 : ℕ) - Finsupp.single r (1 : ℕ) +
              Finsupp.single j (1 : ℕ)) + Finsupp.single k (1 : ℕ) =
              γ - Finsupp.single r (1 : ℕ) + Finsupp.single j (1 : ℕ) := by
            ext m
            simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_apply]
            by_cases hmk : m = k
            · rcases hmk with rfl
              by_cases hmr : m = r
              · rcases hmr with rfl
                simp only [↓reduceIte]
                omega
              · have hrm : ¬ r = m := Ne.symm hmr
                simp only [↓reduceIte, hrm]
                omega
            · have hkm : ¬ k = m := Ne.symm hmk
              simp only [hkm, ↓reduceIte, Nat.sub_zero, add_zero]
          rwa [hrew] at hstep'
        intro α hα β hβ i hi
        by_cases hsh : ∃ k : σ, 0 < α k ∧ 0 < β k
        · obtain ⟨k, hαk, hβk⟩ := hsh
          exact hshared α hα β hβ k hαk hβk i hi
        · push Not at hsh
          have hdisj : ∀ k : σ, α k = 0 ∨ β k = 0 := fun k => by
            by_cases h0 : α k = 0
            · left; exact h0
            · right; have := hsh k (Nat.pos_of_ne_zero h0); omega
          have hPne : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨α, hα⟩
          have hconc : ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x P)) := by
            have h0 := hP.2.2 0
            rw [iterPDeriv_zero] at h0
            exact h0.resolve_left hPne
          let Mix := P.support.filter (fun γ =>
            (∃ a : σ, 0 < α a ∧ 0 < γ a) ∧
            (∃ b : σ, 0 < β b ∧ 0 < γ b) ∧
            ∀ k : σ, 0 < γ k → 0 < α k ∨ 0 < β k)
          have hMix_ne : Mix.Nonempty := exists_mixed_of_concaveOn_log hP.1 hP.2.1 hconc hα hβ hdisj
          let wB : (σ →₀ ℕ) → ℕ := fun γ => ∑ k ∈ Finset.univ.filter (fun k => 0 < β k), γ k
          have hstep_Mix : ∀ {μ : σ →₀ ℕ} {r a : σ},
              (∀ k : σ, 0 < μ k → 0 < α k ∨ 0 < β k) → 0 < α a →
              μ - Finsupp.single r 1 + Finsupp.single a 1 ∈ P.support →
              0 < wB (μ - Finsupp.single r 1 + Finsupp.single a 1) →
              μ - Finsupp.single r 1 + Finsupp.single a 1 ∈ Mix := by
            intro μ r a hsupp hαa hmem' hpos
            refine Finset.mem_filter.mpr ⟨hmem', ?_, ?_, ?_⟩
            · refine ⟨a, hαa, ?_⟩
              simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_eq_same]
              omega
            · obtain ⟨b', hb', hμ'b'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
              exact ⟨b', (Finset.mem_filter.mp hb').2, Nat.pos_of_ne_zero hμ'b'⟩
            · intro k hk
              by_cases hka : k = a
              · subst hka; left; exact hαa
              · have hak : ¬ a = k := Ne.symm hka
                simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_apply, hak, ↓reduceIte, add_zero] at hk
                exact hsupp k (by omega)
          obtain ⟨γ₀, hγ₀Mix, hγ₀min⟩ := Finset.exists_min_image Mix wB hMix_ne
          have hwB_eq1 : wB γ₀ = 1 := by
            have hγ₀_mem := Finset.mem_filter.mp hγ₀Mix
            obtain ⟨b₀, hβb₀, hγ₀b₀⟩ := hγ₀_mem.2.2.1
            have hwB_ge1 : 1 ≤ wB γ₀ := by
              have hle : γ₀ b₀ ≤ wB γ₀ := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hβb₀⟩)
              omega
            by_contra hne1
            have hwB_ge2 : 2 ≤ wB γ₀ := by omega
            obtain ⟨a₀, hαa₀, hγ₀a₀⟩ := hγ₀_mem.2.1
            have hαb₀ : α b₀ = 0 := (hdisj b₀).resolve_right (by omega)
            obtain ⟨j, hj, hγ₁⟩ := hshared γ₀ hγ₀_mem.1 α hα a₀ hγ₀a₀ hαa₀ b₀ (by omega)
            let γ₁ := γ₀ - Finsupp.single b₀ (1 : ℕ) + Finsupp.single j (1 : ℕ)
            have hαj : 0 < α j := by omega
            have hβj : β j = 0 := (hdisj j).resolve_left (by omega)
            have hwB_γ₁ : wB γ₁ = wB γ₀ - 1 :=
              finsupp_sum_filter_exchange (Finset.univ.filter (fun k => 0 < β k))
                (γ := γ₀) (a := b₀) (b := j)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hβb₀⟩) hγ₀b₀
                (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
            have hγ₁Mix : γ₁ ∈ Mix := hstep_Mix hγ₀_mem.2.2.2 hαj hγ₁ (by rw [hwB_γ₁]; omega)
            have hle := hγ₀min γ₁ hγ₁Mix
            omega
          let Mix1 := Mix.filter (fun γ => wB γ = 1)
          have hMix1_ne : Mix1.Nonempty := ⟨γ₀, Finset.mem_filter.mpr ⟨hγ₀Mix, hwB_eq1⟩⟩
          let excess : (σ →₀ ℕ) → ℕ :=
            fun γ => ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), (γ k - α k)
          obtain ⟨γ, hγMix1, hγmin⟩ := Finset.exists_min_image Mix1 excess hMix1_ne
          have hγMix := (Finset.mem_filter.mp hγMix1).1
          have hγwB : wB γ = 1 := (Finset.mem_filter.mp hγMix1).2
          have hγ_mem := Finset.mem_filter.mp hγMix
          have hexcess0 : excess γ = 0 := by
            by_contra hne0
            obtain ⟨a₁, ha₁, ha₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
            have hαa₁ : 0 < α a₁ := (Finset.mem_filter.mp ha₁).2
            have hlt_a₁ : α a₁ < γ a₁ := by omega
            obtain ⟨a₂, ha₂, hγ'⟩ := hshared γ hγ_mem.1 α hα a₁ (by omega) hαa₁ a₁ hlt_a₁
            let γ' := γ - Finsupp.single a₁ (1 : ℕ) + Finsupp.single a₂ (1 : ℕ)
            have hαa₂ : 0 < α a₂ := by omega
            have hβa₁ : β a₁ = 0 := (hdisj a₁).resolve_left (by omega)
            have hβa₂ : β a₂ = 0 := (hdisj a₂).resolve_left (by omega)
            have ha₁₂ : a₁ ≠ a₂ := fun h => by subst h; omega
            have hwB_γ' : wB γ' = 1 := by
              rw [← hγwB]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hβk : 0 < β k := (Finset.mem_filter.mp hk).2
              have h1 : ¬ a₁ = k := fun h => by rw [h] at hβa₁; omega
              have h2 : ¬ a₂ = k := fun h => by rw [h] at hβa₂; omega
              simp only [γ', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_apply, h1, h2, ↓reduceIte, Nat.sub_zero, add_zero]
            have hγ'Mix1 : γ' ∈ Mix1 :=
              Finset.mem_filter.mpr
                ⟨hstep_Mix hγ_mem.2.2.2 hαa₂ hγ' (by rw [hwB_γ']; omega), hwB_γ'⟩
            have hexcess_lt : excess γ' < excess γ := by
              have h1 : excess γ' + 1 = excess γ := by
                refine finset_sum_dec_at (a := a₁) ha₁ (by omega) ?_ ?_
                · have ha₂₁ : ¬ a₂ = a₁ := Ne.symm ha₁₂
                  simp only [γ', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                    Finsupp.single_apply, ↓reduceIte, ha₂₁, add_zero]
                  omega
                · intro k _ hka₁
                  have ha₁k : ¬ a₁ = k := Ne.symm hka₁
                  by_cases h2 : k = a₂
                  · rcases h2 with rfl
                    simp only [γ', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                      Finsupp.single_apply, ha₁k, ↓reduceIte, Nat.sub_zero]
                    omega
                  · have ha₂k : ¬ a₂ = k := Ne.symm h2
                    simp only [γ', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                      Finsupp.single_apply, ha₁k, ha₂k, ↓reduceIte, Nat.sub_zero, add_zero]
              omega
            have hle := hγmin γ' hγ'Mix1
            omega
          -- Now excess γ = 0 and wB γ = 1, so γ = α - e_{a₀} + e_{b₀}
          obtain ⟨b₀, hβb₀, hγb₀⟩ := hγ_mem.2.2.1
          have hαb₀ : α b₀ = 0 := (hdisj b₀).resolve_right (by omega)
          have hγ_le_α : ∀ k : σ, 0 < α k → γ k ≤ α k := fun k hαk => by
            have hk : k ∈ Finset.univ.filter (fun k => 0 < α k) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, hαk⟩
            have hterm0 := (Finset.sum_eq_zero_iff.mp hexcess0) k hk
            omega
          have hγ_on_B : ∀ k : σ, 0 < β k → γ k = if k = b₀ then 1 else 0 := fun k hβk => by
            by_cases hkb : k = b₀
            · rcases hkb with rfl
              have hle : γ k ≤ wB γ := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hβb₀⟩)
              simp only [↓reduceIte]; omega
            · simp only [hkb, ↓reduceIte]
              have hsub : ({b₀, k} : Finset σ) ⊆ Finset.univ.filter (fun m => 0 < β m) := by
                intro m hm
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
              have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun m => γ m)
                (fun _ _ _ => Nat.zero_le _)
              rw [Finset.sum_pair (Ne.symm hkb)] at hpair
              have hwB_def : ∑ m ∈ Finset.univ.filter (fun m => 0 < β m), γ m = wB γ := rfl
              rw [hwB_def] at hpair
              omega
          have hsumA_α : ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), α k = d + 3 := by
            have htot : ∑ k : σ, α k = d + 3 :=
              (finsupp_weight_one_eq_sum α).symm.trans (hP.1 (MvPolynomial.mem_support_iff.mp hα))
            rw [← htot, Finset.sum_subset (Finset.subset_univ _)]
            intro k _ hk
            have : ¬ 0 < α k := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
            omega
          have hsumA_γ : ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), γ k = d + 2 := by
            have htot : ∑ k : σ, γ k = d + 3 :=
              (finsupp_weight_one_eq_sum γ).symm.trans
                (hP.1 (MvPolynomial.mem_support_iff.mp hγ_mem.1))
            have hdisjF : Disjoint (Finset.univ.filter (fun k => 0 < α k))
                (Finset.univ.filter (fun k => 0 < β k)) := by
              rw [Finset.disjoint_left]
              intro k hkA hkB
              have h1 := (Finset.mem_filter.mp hkA).2
              have h2 := (Finset.mem_filter.mp hkB).2
              rcases hdisj k with h0 | h0 <;> omega
            have hunion : ∑ k ∈ Finset.univ.filter (fun k => 0 < α k) ∪
                Finset.univ.filter (fun k => 0 < β k), γ k = d + 3 := by
              rw [← htot, Finset.sum_subset (Finset.subset_univ _)]
              intro k _ hk
              by_contra hne0
              have := hγ_mem.2.2.2 k (Nat.pos_of_ne_zero hne0)
              apply hk
              rw [Finset.mem_union]
              rcases this with h1 | h2
              · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩
              · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, h2⟩
            rw [Finset.sum_union hdisjF] at hunion
            change (∑ k ∈ Finset.univ.filter (fun k => 0 < α k), γ k) + wB γ = d + 3 at hunion
            omega
          have hdiff_sum : ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), (α k - γ k) = 1 := by
            have hadd : (∑ k ∈ Finset.univ.filter (fun k => 0 < α k), (α k - γ k)) +
                ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), γ k =
                ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), α k := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k hk =>
                Nat.sub_add_cancel (hγ_le_α k (Finset.mem_filter.mp hk).2)
            omega
          obtain ⟨a₀, ha₀, ha₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
            ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), (α k - γ k) ≠ 0)
          have hγ_eq : γ = α - Finsupp.single a₀ (1 : ℕ) + Finsupp.single b₀ (1 : ℕ) := by
            ext k
            simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_apply]
            by_cases hαk : 0 < α k
            · have hb₀k : ¬ b₀ = k := fun h => by rw [← h] at hαk; omega
              simp only [hb₀k, ↓reduceIte, add_zero]
              have hkF : k ∈ Finset.univ.filter (fun m => 0 < α m) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ k, hαk⟩
              by_cases hka₀ : k = a₀
              · subst hka₀
                have hle : α k - γ k ≤ 1 := by
                  rw [← hdiff_sum]
                  exact Finset.single_le_sum (f := fun m => α m - γ m)
                    (fun _ _ => Nat.zero_le _) hkF
                have hle2 := hγ_le_α k hαk
                simp only [↓reduceIte]; omega
              · have ha₀k : ¬ a₀ = k := Ne.symm hka₀
                have hpair : (α a₀ - γ a₀) + (α k - γ k) ≤ 1 := by
                  rw [← hdiff_sum]
                  have hsub : ({a₀, k} : Finset σ) ⊆ Finset.univ.filter (fun m => 0 < α m) := by
                    intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with rfl | rfl <;> assumption
                  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun m => α m - γ m)
                    (fun _ _ _ => Nat.zero_le _)
                  rw [Finset.sum_pair ha₀k] at hs; exact hs
                have hle2 := hγ_le_α k hαk
                simp only [ha₀k, ↓reduceIte, Nat.sub_zero]; omega
            · have hαk0 : α k = 0 := by omega
              have ha₀k : ¬ a₀ = k := fun h => by
                have := (Finset.mem_filter.mp ha₀).2; rw [h] at this; omega
              simp only [hαk0, ha₀k, ↓reduceIte, Nat.sub_zero, zero_add]
              by_cases hβk : 0 < β k
              · rw [hγ_on_B k hβk]
                by_cases h : k = b₀
                · rcases h with rfl; simp only [↓reduceIte]
                · have h' : ¬ b₀ = k := Ne.symm h; simp only [h, h', ↓reduceIte]
              · have hb₀k : ¬ b₀ = k := fun h => by rw [← h] at hβk; exact hβk hβb₀
                simp only [hb₀k, ↓reduceIte]
                by_contra hne
                rcases hγ_mem.2.2.2 k (Nat.pos_of_ne_zero hne) with h1 | h2 <;> omega
          by_cases ha₀i : a₀ = i
          · refine ⟨b₀, by omega, ?_⟩
            rw [← ha₀i, ← hγ_eq]; exact hγ_mem.1
          · have hαi : 0 < α i := by omega
            have hβi : β i = 0 := (hdisj i).resolve_left (by omega)
            have hγi : γ i = α i := by
              rw [hγ_eq]
              have h1 : ¬ a₀ = i := ha₀i
              have h2 : ¬ b₀ = i := fun h => by rw [← h] at hβi; omega
              simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_apply, h1, h2, ↓reduceIte, Nat.sub_zero, add_zero]
            obtain ⟨b₁, hb₁, hδ⟩ := hshared γ hγ_mem.1 β hβ b₀ hγb₀ hβb₀ i (by omega)
            have hβb₁ : 0 < β b₁ := by omega
            have hαb₁ : α b₁ = 0 := (hdisj b₁).resolve_right (by omega)
            set δ := γ - Finsupp.single i (1 : ℕ) + Finsupp.single b₁ (1 : ℕ)
            have hsumA_δ : ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), δ k = d + 1 := by
              have hdec := finsupp_sum_filter_exchange (Finset.univ.filter (fun k => 0 < α k))
                (γ := γ) (a := i) (b := b₁)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hαi⟩) (by omega : 0 < γ i)
                (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
              change ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), δ k = _ at hdec
              omega
            obtain ⟨a₂, ha₂, hδa₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
              ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), δ k ≠ 0)
            have hδi : δ i < α i := by
              have hb₁i : ¬ b₁ = i := fun h => by rw [h] at hβb₁; omega
              simp only [δ, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_apply, ↓reduceIte, hb₁i, add_zero]
              omega
            obtain ⟨j, hj, hfinal⟩ := hshared α hα δ hδ a₂
              (Finset.mem_filter.mp ha₂).2 (Nat.pos_of_ne_zero hδa₂) i hδi
            have hj_mem : j = b₀ ∨ j = b₁ := by
              by_contra hneither
              push Not at hneither
              have hδj_le : δ j ≤ α j := by
                have hb₁j : ¬ b₁ = j := Ne.symm hneither.2
                have hb₀j : ¬ b₀ = j := Ne.symm hneither.1
                simp only [δ, hγ_eq, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_apply, hb₁j, hb₀j, ↓reduceIte, add_zero]
                omega
              omega
            refine ⟨j, ?_, hfinal⟩
            rcases hj_mem with rfl | rfl <;> omega

/-- **Brändén–Huh Theorem 2.30 (Lorentzian ↔ Strongly Log-Concave)**. -/
theorem isLorentzian_iff_isStronglyLogConcave {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} :
    IsLorentzian d P ↔ IsStronglyLogConcave d P :=
  ⟨isLorentzian_imp_isStronglyLogConcave, isStronglyLogConcave_imp_isLorentzian⟩

/-! ### Coefficientwise Limit Closure of `IsLorentzian` -/

private noncomputable def degFinset (σ : Type*) [Fintype σ] [DecidableEq σ] (d : ℕ) :
    Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (d + 1)).image Finsupp.equivFunOnFinite.symm

private lemma mem_degFinset_of_sum_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    {d : ℕ} {α : σ →₀ ℕ} (hα : (∑ i : σ, α i) ≤ d) :
    α ∈ degFinset σ d := by
  unfold degFinset
  rw [Finset.mem_image]
  refine ⟨Finsupp.equivFunOnFinite α, ?_, Finsupp.equivFunOnFinite.symm_apply_apply α⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hle : α i ≤ ∑ j : σ, α j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change α i < d + 1
  omega

private lemma eval_eq_sum_degFinset {σ : Type*} [Fintype σ] [DecidableEq σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d) (x : σ → ℝ) :
    MvPolynomial.eval x P =
      ∑ α ∈ degFinset σ d, P.coeff α * ∏ i : σ, (x i) ^ (α i) := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_subset ?_ ?_
  · intro α hα
    have hdeg : ∑ i : σ, α i = d :=
      (finsupp_weight_one_eq_sum α).symm.trans (hP (MvPolynomial.mem_support_iff.mp hα))
    exact mem_degFinset_of_sum_le hdeg.le
  · intro α _ hα
    rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]

private lemma isLorentzian_of_tendsto {σ : Type*} [Fintype σ]
    {d : ℕ} {seq : ℕ → MvPolynomial σ ℝ} {P : MvPolynomial σ ℝ}
    (hdegP : P.IsHomogeneous d) (hseq : ∀ k, IsLorentzian d (seq k))
    (hlim : ∀ α : σ →₀ ℕ,
      Filter.Tendsto (fun k => (seq k).coeff α) Filter.atTop (nhds (P.coeff α))) :
    IsLorentzian d P := by
  classical
  rw [isLorentzian_iff_isStronglyLogConcave]
  have hnnP : ∀ α, 0 ≤ P.coeff α := fun α =>
    ge_of_tendsto' (hlim α) fun k => (hseq k).2.1 α
  refine ⟨hdegP, hnnP, fun α => ?_⟩
  by_cases h0 : iterPDeriv α P = 0
  · left; exact h0
  · right
    have hle : (∑ i : σ, α i) ≤ d := by
      by_contra hgt
      exact h0 (iterPDeriv_eq_zero_of_lt hdegP (by omega))
    have hlim_iter : ∀ β : σ →₀ ℕ,
        Filter.Tendsto (fun k => (iterPDeriv α (seq k)).coeff β) Filter.atTop
          (nhds ((iterPDeriv α P).coeff β)) := fun β => by
      simp_rw [coeff_iterPDeriv]
      exact (hlim (β + α)).mul_const _
    have hlim_eval : ∀ x : σ → ℝ,
        Filter.Tendsto (fun k => MvPolynomial.eval x (iterPDeriv α (seq k))) Filter.atTop
          (nhds (MvPolynomial.eval x (iterPDeriv α P))) := fun x => by
      have hdeg_iter := isHomogeneous_iterPDeriv hdegP α hle
      have heq_seq : ∀ k, MvPolynomial.eval x (iterPDeriv α (seq k)) =
          ∑ β ∈ degFinset σ (d - ∑ i : σ, α i),
            (iterPDeriv α (seq k)).coeff β * ∏ i : σ, (x i) ^ (β i) := fun k =>
        eval_eq_sum_degFinset (isHomogeneous_iterPDeriv (hseq k).1 α hle) x
      rw [eval_eq_sum_degFinset hdeg_iter x]
      simp_rw [heq_seq]
      exact tendsto_finsetSum _ fun β _ => (hlim_iter β).mul_const _
    refine ⟨convex_posOrthant σ, fun x hx y hy a b ha hb hab => ?_⟩
    have hpos_x : 0 < MvPolynomial.eval x (iterPDeriv α P) :=
      eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hnnP α) h0 hx
    have hpos_y : 0 < MvPolynomial.eval y (iterPDeriv α P) :=
      eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hnnP α) h0 hy
    have hmid_orth : a • x + b • y ∈ posOrthant σ := convex_posOrthant σ hx hy ha hb hab
    have hpos_m : 0 < MvPolynomial.eval (a • x + b • y) (iterPDeriv α P) :=
      eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hnnP α) h0 hmid_orth
    have hlog_x := (hlim_eval x).log hpos_x.ne'
    have hlog_y := (hlim_eval y).log hpos_y.ne'
    have hlog_m := (hlim_eval (a • x + b • y)).log hpos_m.ne'
    have hne_ev : ∀ᶠ k in Filter.atTop, iterPDeriv α (seq k) ≠ 0 := by
      filter_upwards [(hlim_eval x).eventually (lt_mem_nhds hpos_x)] with k hk hzero
      rw [hzero, map_zero] at hk
      exact lt_irrefl 0 hk
    have hineq_ev : ∀ᶠ k in Filter.atTop,
        a * Real.log (MvPolynomial.eval x (iterPDeriv α (seq k))) +
          b * Real.log (MvPolynomial.eval y (iterPDeriv α (seq k))) ≤
        Real.log (MvPolynomial.eval (a • x + b • y) (iterPDeriv α (seq k))) := by
      filter_upwards [hne_ev] with k hk
      have hslc := (isLorentzian_imp_isStronglyLogConcave (hseq k)).2.2 α
      have hck := hslc.resolve_left hk
      simpa only [smul_eq_mul] using hck.2 hx hy ha hb hab
    simpa only [smul_eq_mul] using
      le_of_tendsto_of_tendsto ((hlog_x.const_mul a).add (hlog_y.const_mul b)) hlog_m hineq_ev

/-! ### Section 3: Lorentzian-Preserving Linear & Algebraic Operators -/

private lemma dirDeriv_isHomogeneous {σ : Type*} [Fintype σ] {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous (d + 1)) (w : σ → ℝ) :
    (dirDeriv w P).IsHomogeneous d := by
  unfold dirDeriv
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun i _ => ?_
  have hC : (MvPolynomial.C (w i) : MvPolynomial σ ℝ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C σ (w i)
  simpa only [zero_add] using hC.mul (isHomogeneous_pderiv hP i)

private lemma dirDeriv_isNonnegCoeff {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ ℝ} (hP : ∀ α, 0 ≤ P.coeff α) {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∀ α, 0 ≤ (dirDeriv w P).coeff α := by
  intro α
  unfold dirDeriv
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [MvPolynomial.coeff_C_mul]
    exact mul_nonneg (hw i) (isNonnegCoeff_pderiv hP i α)

private lemma dirDeriv_pderiv {σ : Type*} [Fintype σ]
    (w : σ → ℝ) (i : σ) (P : MvPolynomial σ ℝ) :
    MvPolynomial.pderiv i (dirDeriv w P) = dirDeriv w (MvPolynomial.pderiv i P) := by
  unfold dirDeriv
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_comm]

private lemma iterPDeriv_dirDeriv {σ : Type*} [Fintype σ]
    (α : σ →₀ ℕ) (w : σ → ℝ) (P : MvPolynomial σ ℝ) :
    iterPDeriv α (dirDeriv w P) = dirDeriv w (iterPDeriv α P) := by
  refine finsupp_induction_single_one
    (p := fun α => iterPDeriv α (dirDeriv w P) = dirDeriv w (iterPDeriv α P)) ?_ ?_ α
  · rw [iterPDeriv_zero, iterPDeriv_zero]
  · intro γ i ih
    rw [iterPDeriv_add_single, iterPDeriv_add_single, ih, dirDeriv_pderiv]

private lemma dirDeriv_isLorentzian_of_posOrthant {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian (d + 1) P)
    {w : σ → ℝ} (hw : w ∈ posOrthant σ) :
    IsLorentzian d (dirDeriv w P) := by
  classical
  refine ⟨dirDeriv_isHomogeneous hP.1 w,
    dirDeriv_isNonnegCoeff hP.2.1 (fun i => (hw i).le), ?_, ?_⟩
  · -- M-convexity of (dirDeriv w P).support
    have hmem : ∀ γ : σ →₀ ℕ,
        γ ∈ (dirDeriv w P).support ↔ ∃ k : σ, γ + Finsupp.single k (1 : ℕ) ∈ P.support := by
      intro γ
      rw [MvPolynomial.mem_support_iff]
      unfold dirDeriv
      rw [MvPolynomial.coeff_sum]
      have hterm_nn : ∀ k ∈ Finset.univ,
          0 ≤ (MvPolynomial.C (w k) * MvPolynomial.pderiv k P).coeff γ := fun k _ => by
        rw [MvPolynomial.coeff_C_mul]
        exact mul_nonneg (hw k).le (isNonnegCoeff_pderiv hP.2.1 k γ)
      constructor
      · intro hne
        by_contra hall
        push Not at hall
        apply hne
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv,
          MvPolynomial.notMem_support_iff.mp (hall k), zero_mul, mul_zero]
      · rintro ⟨k, hk⟩ hsum0
        have htk := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 k (Finset.mem_univ k)
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv] at htk
        have hwk : w k ≠ 0 := (hw k).ne'
        have hpos : ((γ k : ℝ) + 1) ≠ 0 := by positivity
        have hc0 : P.coeff (γ + Finsupp.single k (1 : ℕ)) = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp htk).resolve_left hwk)).resolve_right hpos
        exact (MvPolynomial.mem_support_iff.mp hk) hc0
    intro α hα β hβ i hi
    obtain ⟨k₁, hα'⟩ := (hmem α).mp hα
    obtain ⟨k₂, hβ'⟩ := (hmem β).mp hβ
    let α' := α + Finsupp.single k₁ (1 : ℕ)
    let β' := β + Finsupp.single k₂ (1 : ℕ)
    have hadd_comm_sub : ∀ (μ : σ →₀ ℕ) (a b c : σ), 0 < μ a →
        (μ - Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)) + Finsupp.single c (1 : ℕ) =
        (μ + Finsupp.single c (1 : ℕ)) - Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ) := by
      intro μ a b c hμa
      ext m
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      by_cases hma : m = a
      · subst hma; simp only [↓reduceIte]; omega
      · have ham : ¬ a = m := Ne.symm hma
        simp only [ham, ↓reduceIte, Nat.sub_zero]; omega
    by_cases hik₂ : i = k₂
    · rcases hik₂ with rfl
      by_cases hlt : β i + 1 < α' i
      · have hi' : β' i < α' i := by
          simp only [β', Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
        obtain ⟨j, hj', hstep⟩ := hP.2.2.1 α' hα' β' hβ' i hi'
        have hji : j ≠ i := fun h => by subst h; omega
        have hj : α j < β j := by
          simp only [α', β', Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
            Ne.symm hji, ↓reduceIte, add_zero] at hj'
          omega
        refine ⟨j, hj, (hmem _).mpr ⟨k₁, ?_⟩⟩
        rw [hadd_comm_sub α i j k₁ (by omega)]
        exact hstep
      · have hαi_eq : α i = β i + 1 := by
          simp only [α', Finsupp.coe_add, Pi.add_apply] at hlt; omega
        have hk₁i : k₁ ≠ i := by
          intro h; subst h
          simp only [α', Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hlt
          omega
        by_cases hk₁_lt : α k₁ < β k₁
        · refine ⟨k₁, hk₁_lt, (hmem _).mpr ⟨i, ?_⟩⟩
          have hrew : α - Finsupp.single i (1 : ℕ) + Finsupp.single k₁ (1 : ℕ) +
              Finsupp.single i (1 : ℕ) = α' := by
            ext m
            simp only [α', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_apply]
            by_cases hmi : m = i
            · rcases hmi with rfl; simp only [↓reduceIte]; omega
            · have him : ¬ i = m := Ne.symm hmi
              simp only [him, ↓reduceIte, Nat.sub_zero, add_zero]
          rw [hrew]; exact hα'
        · have hk₁' : β' k₁ < α' k₁ := by
            simp only [α', β', Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
              ↓reduceIte, Ne.symm hk₁i, add_zero]
            omega
          obtain ⟨j, hj', hstep⟩ := hP.2.2.1 α' hα' β' hβ' k₁ hk₁'
          have hjk₁ : j ≠ k₁ := fun h => by subst h; omega
          have hji : j ≠ i := by
            intro h; subst h
            simp only [α', β', Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
              ↓reduceIte, hk₁i, add_zero] at hj'
            omega
          have hj : α j < β j := by
            simp only [α', β', Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
              Ne.symm hjk₁, Ne.symm hji, ↓reduceIte, add_zero] at hj'
            omega
          refine ⟨j, hj, (hmem _).mpr ⟨i, ?_⟩⟩
          convert hstep using 1
          ext m
          simp only [α', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply]
          split_ifs <;> subst_vars <;> omega
    · have hi' : β' i < α' i := by
        simp only [α', β', Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
          Ne.symm hik₂, ↓reduceIte, add_zero]
        omega
      obtain ⟨j, hj', hstep⟩ := hP.2.2.1 α' hα' β' hβ' i hi'
      by_cases hjk₂ : j ≠ k₂
      · have hj : α j < β j := by
          simp only [α', β', Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
            Ne.symm hjk₂, ↓reduceIte, add_zero] at hj'
          omega
        refine ⟨j, hj, (hmem _).mpr ⟨k₁, ?_⟩⟩
        rw [hadd_comm_sub α i j k₁ (by omega)]
        exact hstep
      · push Not at hjk₂
        rcases hjk₂ with rfl
        by_cases hlt_k₂ : α j < β j
        · refine ⟨j, hlt_k₂, (hmem _).mpr ⟨k₁, ?_⟩⟩
          rw [hadd_comm_sub α i j k₁ (by omega)]
          exact hstep
        · have hαk₂_eq : α j = β j := by
            simp only [α', β', Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hj'
            omega
          have hk₁k₂ : k₁ ≠ j := by
            intro h; subst h
            simp only [α', β', Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hj'
            omega
          let γ := α' - Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)
          by_cases hk₁i : k₁ = i
          · rcases hk₁i with rfl
            have hγ_eq : γ = α + Finsupp.single j (1 : ℕ) := by
              ext m
              simp only [γ, α', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_apply]
              by_cases hmi : m = k₁
              · rcases hmi with rfl; simp only [↓reduceIte]; omega
              · have him : ¬ k₁ = m := Ne.symm hmi
                simp only [him, ↓reduceIte, add_zero, Nat.sub_zero]
            have hiγ : β' k₁ < γ k₁ := by
              rw [hγ_eq]
              simp only [β', Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
                Ne.symm hik₂, ↓reduceIte, add_zero]
              omega
            obtain ⟨j₂, hj₂', hstep2⟩ := hP.2.2.1 γ hstep β' hβ' k₁ hiγ
            have hj₂k₂ : j₂ ≠ j := by
              intro h; subst h
              rw [hγ_eq] at hj₂'
              simp only [β', Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hj₂'
              omega
            have hj₂ : α j₂ < β j₂ := by
              rw [hγ_eq] at hj₂'
              simp only [β', Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
                Ne.symm hj₂k₂, ↓reduceIte, add_zero] at hj₂'
              exact hj₂'
            refine ⟨j₂, hj₂, (hmem _).mpr ⟨j, ?_⟩⟩
            rw [hadd_comm_sub α k₁ j₂ j (by omega), ← hγ_eq]
            exact hstep2
          · by_cases hk₁_lt : α k₁ < β k₁
            · refine ⟨k₁, hk₁_lt, (hmem _).mpr ⟨j, ?_⟩⟩
              have hrew : α - Finsupp.single i (1 : ℕ) + Finsupp.single k₁ (1 : ℕ) +
                  Finsupp.single j (1 : ℕ) = γ := by
                rw [hadd_comm_sub α i k₁ j (by omega)]
                ext m
                simp only [γ, α', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_apply]
                by_cases hmi : m = i
                · rcases hmi with rfl
                  have hji : ¬ j = m := Ne.symm hik₂
                  simp only [↓reduceIte, hk₁i, hji]
                · have him : ¬ i = m := Ne.symm hmi
                  simp only [him, ↓reduceIte, Nat.sub_zero]; omega
              rw [hrew]; exact hstep
            · have hk₁γ : β' k₁ < γ k₁ := by
                have hjk₁ : ¬ j = k₁ := Ne.symm hk₁k₂
                have hik₁ : ¬ i = k₁ := Ne.symm hk₁i
                simp only [γ, α', β', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_apply, ↓reduceIte, hjk₁, hik₁, Nat.sub_zero, add_zero]
                omega
              obtain ⟨j₂, hj₂', hstep2⟩ := hP.2.2.1 γ hstep β' hβ' k₁ hk₁γ
              have hj₂k₂ : j₂ ≠ j := by
                intro h; subst h
                have hij : ¬ i = j₂ := hik₂
                simp only [γ, α', β', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_apply, ↓reduceIte, hk₁k₂, hij, Nat.sub_zero, add_zero] at hj₂'
                omega
              have hj₂k₁ : j₂ ≠ k₁ := fun h => by subst h; omega
              have hj₂i : j₂ ≠ i := by
                intro h; subst h
                have hji : ¬ j = j₂ := Ne.symm hik₂
                simp only [γ, α', β', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_apply, ↓reduceIte, hk₁i, hji, add_zero] at hj₂'
                omega
              have hj₂ : α j₂ < β j₂ := by
                have hk₁j₂ : ¬ k₁ = j₂ := Ne.symm hj₂k₁
                have hjj₂ : ¬ j = j₂ := Ne.symm hj₂k₂
                have hij₂ : ¬ i = j₂ := Ne.symm hj₂i
                simp only [γ, α', β', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_apply, hk₁j₂, hjj₂, hij₂, ↓reduceIte, Nat.sub_zero,
                  add_zero] at hj₂'
                exact hj₂'
              refine ⟨j₂, hj₂, (hmem _).mpr ⟨j, ?_⟩⟩
              have hrew : α - Finsupp.single i (1 : ℕ) + Finsupp.single j₂ (1 : ℕ) +
                  Finsupp.single j (1 : ℕ) =
                  γ - Finsupp.single k₁ (1 : ℕ) + Finsupp.single j₂ (1 : ℕ) := by
                ext m
                simp only [γ, α', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_apply]
                split_ifs <;> subst_vars <;> omega
              rw [hrew]; exact hstep2
  · -- Degree-2 Hessian condition: MvPolynomial.hessian 0 (iterPDeriv α (dirDeriv w P)) =
    -- MvPolynomial.hessian w (iterPDeriv α P)
    intro α hα
    rw [iterPDeriv_dirDeriv]
    have hQ : IsLorentzian 3 (iterPDeriv α P) := by
      have h := hP.iterPDeriv α (by omega)
      rwa [show d + 1 - ∑ i : σ, α i = 3 by omega] at h
    have hH_eq : MvPolynomial.hessian 0 (dirDeriv w (iterPDeriv α P)) =
        MvPolynomial.hessian w (iterPDeriv α P) := by
      ext i j
      simp only [MvPolynomial.hessian, dirDeriv_pderiv]
      unfold dirDeriv
      rw [map_sum]
      have hdeg1 :
          (MvPolynomial.pderiv i (MvPolynomial.pderiv j (iterPDeriv α P))).IsHomogeneous 1 :=
        isHomogeneous_pderiv (isHomogeneous_pderiv hQ.1 j) i
      have heul := euler_identity hdeg1 w
      simp only [Nat.cast_one, one_mul] at heul
      rw [← heul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, MvPolynomial.eval_C]
      congr 1
      exact (eval_eq_eval_zero_of_isHomogeneous_zero (isHomogeneous_pderiv hdeg1 k) w).symm
    rw [hH_eq]
    exact hQ.concaveOn_log_and_hessian.2 w hw

/-- Nonnegative directional derivatives `∂_w` (`w ≥ 0`) preserve `IsLorentzian`. -/
theorem IsLorentzian.dirDeriv {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian (d + 1) P)
    {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsLorentzian d (Lorentzian.dirDeriv w P) := by
  let wseq : ℕ → σ → ℝ := fun k i => w i + 1 / ((k : ℝ) + 1)
  have hwseq : ∀ k, wseq k ∈ posOrthant σ := fun k i => by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith [hw i]
  refine isLorentzian_of_tendsto (dirDeriv_isHomogeneous hP.1 w)
    (fun k => dirDeriv_isLorentzian_of_posOrthant hP (hwseq k)) fun α => ?_
  have hcoeff : ∀ v : σ → ℝ, (Lorentzian.dirDeriv v P).coeff α =
      ∑ i : σ, v i * (MvPolynomial.pderiv i P).coeff α := fun v => by
    unfold Lorentzian.dirDeriv
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => MvPolynomial.coeff_C_mul _ _ _
  simp_rw [hcoeff]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have hwlim : Filter.Tendsto (fun k : ℕ => w i + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds (w i)) := by
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (w i)
  exact hwlim.mul_const _

private lemma eval_linearSubst {σ τ : Type*} [Fintype τ] (A : Matrix σ τ ℝ)
    (P : MvPolynomial σ ℝ) (x : τ → ℝ) :
    MvPolynomial.eval x (MvPolynomial.linearSubst A P) =
      MvPolynomial.eval (A.mulVec x) P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.linearSubst, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      ← MvPolynomial.C_eq_smul_one, MvPolynomial.eval_C]
  | add P Q ihP ihQ => rw [map_add, map_add, map_add, ihP, ihQ]
  | mul_X P i ihP =>
    rw [map_mul, map_mul, map_mul, ihP, MvPolynomial.eval_X]
    congr 1
    unfold MvPolynomial.linearSubst
    rw [MvPolynomial.aeval_X, map_sum]
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mulVec, dotProduct]

private lemma isHomogeneous_linearSubst {σ τ : Type*} [Fintype τ] (A : Matrix σ τ ℝ)
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d) :
    (MvPolynomial.linearSubst A P).IsHomogeneous d := by
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum P.support _ _ fun α hα => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.linearSubst, MvPolynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, ← MvPolynomial.C_eq_smul_one, map_finsuppProd]
  have hC : (MvPolynomial.C (P.coeff α) : MvPolynomial τ ℝ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C τ (P.coeff α)
  have hprod : (∏ i ∈ α.support,
      (MvPolynomial.aeval (fun j => ∑ l : τ, MvPolynomial.C (A j l) * MvPolynomial.X l)
        ((MvPolynomial.X i : MvPolynomial σ ℝ) ^ α i))).IsHomogeneous (∑ i ∈ α.support, α i) := by
    refine MvPolynomial.IsHomogeneous.prod α.support
      (fun i => MvPolynomial.aeval (fun j => ∑ l : τ, MvPolynomial.C (A j l) * MvPolynomial.X l)
        ((MvPolynomial.X i : MvPolynomial σ ℝ) ^ α i))
      (fun i => α i) fun i _ => ?_
    rw [map_pow, MvPolynomial.aeval_X]
    have hlin :
        (∑ l : τ, MvPolynomial.C (A i l) * MvPolynomial.X l : MvPolynomial τ ℝ).IsHomogeneous
          1 := by
      refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun l _ => ?_
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C τ (A i l)).mul (MvPolynomial.isHomogeneous_X ℝ l)
    simpa only [one_mul] using hlin.pow (α i)
  have hdeg : ∑ i ∈ α.support, α i = d := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp hα)
    rw [Finsupp.weight_apply, Finsupp.sum] at h1
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using h1
  rw [hdeg] at hprod
  simpa only [zero_add, Finsupp.prod] using hC.mul hprod

private lemma isNonnegCoeff_mul {σ : Type*} {P Q : MvPolynomial σ ℝ}
    (hP : ∀ α, 0 ≤ P.coeff α) (hQ : ∀ α, 0 ≤ Q.coeff α) : ∀ α, 0 ≤ (P * Q).coeff α := fun α => by
  classical
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hP p.1) (hQ p.2)

private lemma isNonnegCoeff_pow {σ : Type*} {P : MvPolynomial σ ℝ}
    (hP : ∀ α, 0 ≤ P.coeff α) (n : ℕ) : ∀ α, 0 ≤ (P ^ n).coeff α := by
  classical
  induction n with
  | zero =>
    intro α
    rw [pow_zero, MvPolynomial.coeff_one]
    split_ifs <;> norm_num
  | succ n ih => rw [pow_succ]; exact isNonnegCoeff_mul ih hP

private lemma isNonnegCoeff_sum {σ ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ ℝ}
    (hf : ∀ i ∈ s, ∀ α, 0 ≤ (f i).coeff α) : ∀ α, 0 ≤ (∑ i ∈ s, f i).coeff α := fun α => by
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg fun i hi => hf i hi α

private lemma isNonnegCoeff_prod {σ ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ ℝ}
    (hf : ∀ i ∈ s, ∀ α, 0 ≤ (f i).coeff α) : ∀ α, 0 ≤ (∏ i ∈ s, f i).coeff α := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro α
    rw [Finset.prod_empty, MvPolynomial.coeff_one]
    split_ifs <;> norm_num
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isNonnegCoeff_mul (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma isNonnegCoeff_linearSubst {σ τ : Type*} [Fintype τ]
    {A : Matrix σ τ ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {P : MvPolynomial σ ℝ} (hP : ∀ α, 0 ≤ P.coeff α) :
    ∀ α, 0 ≤ (MvPolynomial.linearSubst A P).coeff α := by
  classical
  rw [P.as_sum, map_sum]
  refine isNonnegCoeff_sum P.support fun α _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.linearSubst, MvPolynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, ← MvPolynomial.C_eq_smul_one, map_finsuppProd]
  refine isNonnegCoeff_mul (fun β => by
    rw [MvPolynomial.coeff_C]; split_ifs
    · exact hP α
    · exact le_refl 0) ?_
  rw [Finsupp.prod]
  refine isNonnegCoeff_prod α.support fun i _ => ?_
  rw [map_pow, MvPolynomial.aeval_X]
  refine isNonnegCoeff_pow (isNonnegCoeff_sum Finset.univ fun l _ => ?_) (α i)
  intro β
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs
  · linarith [hA i l]
  · simp only [mul_zero, le_refl]

private lemma linearSubst_isLorentzian_of_pos {σ τ : Type*} [Fintype σ]
    [Fintype τ] {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P)
    {A : Matrix σ τ ℝ} (hA : ∀ i j, 0 < A i j) :
    IsLorentzian d (MvPolynomial.linearSubst A P) := by
  classical
  by_cases hτ : IsEmpty τ
  · cases d with
    | zero =>
      refine ⟨isHomogeneous_linearSubst A hP.1,
        isNonnegCoeff_linearSubst (fun i j => (hA i j).le) hP.2.1, ?_, fun _ h => by omega⟩
      intro α hα β _ i hi
      have := hτ.false i; exact this.elim
    | succ d =>
      have h0 : MvPolynomial.linearSubst A P = 0 := by
        ext α
        have hsum0 : ∑ j : τ, α j = 0 := Finset.sum_eq_zero fun j _ => (hτ.false j).elim
        rw [isHomogeneous_coeff_eq_zero (isHomogeneous_linearSubst A hP.1) (by omega)]
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      rw [h0]; exact IsLorentzian.zero (d + 1)
  · rw [not_isEmpty_iff] at hτ
    rw [isLorentzian_iff_isStronglyLogConcave]
    refine ⟨isHomogeneous_linearSubst A hP.1,
      isNonnegCoeff_linearSubst (fun i j => (hA i j).le) hP.2.1, fun β => ?_⟩
    have hstep : ∀ γ : τ →₀ ℕ,
        ∃ Q : MvPolynomial σ ℝ,
          ((∑ j : τ, γ j) ≤ d → IsLorentzian (d - ∑ j : τ, γ j) Q) ∧
          (d < (∑ j : τ, γ j) → Q = 0) ∧
          iterPDeriv γ (MvPolynomial.linearSubst A P) = MvPolynomial.linearSubst A Q := by
      intro γ
      induction γ using Finsupp.induction with
      | zero =>
        refine ⟨P, fun _ => by simpa only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero,
          Nat.sub_zero] using hP, fun h => by
          simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero] at h; omega,
          by rw [iterPDeriv_zero]⟩
      | single_add j k f _ _ ih =>
        suffices ∀ m : ℕ, ∃ Q : MvPolynomial σ ℝ,
            ((∑ l : τ, (Finsupp.single j m + f) l) ≤ d →
              IsLorentzian (d - ∑ l : τ, (Finsupp.single j m + f) l) Q) ∧
            (d < (∑ l : τ, (Finsupp.single j m + f) l) → Q = 0) ∧
            iterPDeriv (Finsupp.single j m + f) (MvPolynomial.linearSubst A P) =
              MvPolynomial.linearSubst A Q from this k
        intro m
        induction m with
        | zero => simpa only [Finsupp.single_zero, zero_add] using ih
        | succ m ihm =>
          obtain ⟨Q, hQlor, hQzero, hQeq⟩ := ihm
          let Q' := dirDeriv (fun i => A i j) Q
          have h1 : Finsupp.single j (m + 1) + f =
              (Finsupp.single j m + f) + Finsupp.single j (1 : ℕ) := by
            rw [Finsupp.single_add]; abel
          have hsum_add : ∑ l : τ, (Finsupp.single j (m + 1) + f) l =
              (∑ l : τ, (Finsupp.single j m + f) l) + 1 := by
            rw [h1]
            simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          refine ⟨Q', ?_, ?_, ?_⟩
          · intro hle
            have hQ1 : IsLorentzian ((d - ∑ l : τ, (Finsupp.single j (m + 1) + f) l) + 1) Q := by
              have hsub : d - ∑ l : τ, (Finsupp.single j m + f) l =
                  (d - ∑ l : τ, (Finsupp.single j (m + 1) + f) l) + 1 := by omega
              rw [← hsub]; exact hQlor (by omega)
            exact hQ1.dirDeriv (fun i => (hA i j).le)
          · intro hgt
            by_cases hgt' : d < ∑ l : τ, (Finsupp.single j m + f) l
            · unfold Q' dirDeriv
              rw [hQzero hgt']
              simp only [map_zero, mul_zero, Finset.sum_const_zero]
            · have heq : ∑ l : τ, (Finsupp.single j m + f) l = d := by omega
              have hQ0 : Q.IsHomogeneous 0 := by
                have := (hQlor (by omega)).1
                rwa [heq, Nat.sub_self] at this
              unfold Q' dirDeriv
              exact Finset.sum_eq_zero fun i _ => by
                rw [pderiv_eq_zero_of_isHomogeneous_zero hQ0 i, mul_zero]
          · rw [h1, iterPDeriv_add_single, hQeq, MvPolynomial.pderiv_linearSubst]
            unfold Q' dirDeriv
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul]
            change A i j • MvPolynomial.linearSubst A (MvPolynomial.pderiv i Q) =
              MvPolynomial.linearSubst A (MvPolynomial.C (A i j)) *
                MvPolynomial.linearSubst A (MvPolynomial.pderiv i Q)
            rw [MvPolynomial.linearSubst, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
              smul_mul_assoc, one_mul]
    obtain ⟨Q, hQlor, hQzero, hQeq⟩ := hstep β
    rw [hQeq]
    by_cases hle : (∑ j : τ, β j) ≤ d
    · right
      have hconcQ := (hQlor hle).concaveOn_log_and_hessian.1
      refine ⟨convex_posOrthant τ, fun x hx y hy a b ha hb hab => ?_⟩
      have hAx : A.mulVec x ∈ posOrthant σ := fun i => by
        simp only [mulVec, dotProduct]
        exact Finset.sum_pos (fun j _ => mul_pos (hA i j) (hx j)) Finset.univ_nonempty
      have hAy : A.mulVec y ∈ posOrthant σ := fun i => by
        simp only [mulVec, dotProduct]
        exact Finset.sum_pos (fun j _ => mul_pos (hA i j) (hy j)) Finset.univ_nonempty
      have hlin : A.mulVec (a • x + b • y) = a • A.mulVec x + b • A.mulVec y := by
        rw [mulVec_add, mulVec_smul, mulVec_smul]
      simp_rw [eval_linearSubst, hlin]
      exact hconcQ.2 hAx hAy ha hb hab
    · left
      rw [hQzero (by omega), map_zero]

private lemma tendsto_coeff_linearSubst {σ τ : Type*} [Fintype τ]
    {Aseq : ℕ → Matrix σ τ ℝ} {A : Matrix σ τ ℝ}
    (hlim : ∀ i j, Filter.Tendsto (fun k => Aseq k i j) Filter.atTop (nhds (A i j)))
    (P : MvPolynomial σ ℝ) :
    ∀ α : τ →₀ ℕ, Filter.Tendsto (fun k => (MvPolynomial.linearSubst (Aseq k) P).coeff α)
      Filter.atTop (nhds ((MvPolynomial.linearSubst A P).coeff α)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r =>
    intro α
    simp only [MvPolynomial.linearSubst, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact tendsto_const_nhds
  | add P Q ihP ihQ =>
    intro α
    simp only [map_add, AddMonoidAlgebra.coeff_add]
    exact (ihP α).add (ihQ α)
  | mul_X P i ihP =>
    intro α
    have hXi : ∀ B : Matrix σ τ ℝ,
        MvPolynomial.linearSubst B (P * MvPolynomial.X i) =
          MvPolynomial.linearSubst B P * ∑ j : τ, MvPolynomial.C (B i j) * MvPolynomial.X j := by
      intro B; rw [map_mul]; unfold MvPolynomial.linearSubst; rw [MvPolynomial.aeval_X]
    simp_rw [hXi, Finset.mul_sum, MvPolynomial.coeff_sum]
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    have hterm : ∀ B : Matrix σ τ ℝ,
        (MvPolynomial.linearSubst B P * (MvPolynomial.C (B i j) * MvPolynomial.X j)).coeff α =
          B i j * (if j ∈ α.support then
            (MvPolynomial.linearSubst B P).coeff (α - Finsupp.single j 1) else 0) := by
      intro B
      rw [← mul_assoc, mul_comm (MvPolynomial.linearSubst B P), mul_assoc,
        MvPolynomial.coeff_C_mul, mul_comm (MvPolynomial.linearSubst B P),
        MvPolynomial.coeff_X_mul']
    simp_rw [hterm]
    by_cases hmem : j ∈ α.support
    · simp only [hmem, ↓reduceIte]
      exact (hlim i j).mul (ihP _)
    · simp only [hmem, ↓reduceIte, mul_zero]; exact tendsto_const_nhds

/-- Nonnegative linear substitutions `MvPolynomial.linearSubst A` (`A ≥ 0`) preserve
`IsLorentzian` (Brändén–Huh 2020, Theorem 2.10). -/
theorem IsLorentzian.linearSubst {σ τ : Type*} [Fintype σ]
    [Fintype τ] {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P)
    {A : Matrix σ τ ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    IsLorentzian d (MvPolynomial.linearSubst A P) := by
  let Aseq : ℕ → Matrix σ τ ℝ := fun k => Matrix.of fun i j => A i j + 1 / ((k : ℝ) + 1)
  have hAseq_pos : ∀ k i j, 0 < Aseq k i j := fun k i j => by
    simp only [Aseq, Matrix.of_apply]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith [hA i j]
  have hAlim : ∀ i j, Filter.Tendsto (fun k => Aseq k i j) Filter.atTop (nhds (A i j)) := by
    intro i j
    simp only [Aseq, Matrix.of_apply]
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (A i j)
  exact isLorentzian_of_tendsto (isHomogeneous_linearSubst A hP.1)
    (fun k => linearSubst_isLorentzian_of_pos hP (hAseq_pos k))
    (tendsto_coeff_linearSubst hAlim P)

/-! ### Closure of Strictly Lorentzian Polynomials (Zero-Puiseux Perturbation) -/

private def wFac (ε : ℝ) (n : ℕ) : ℝ :=
  ∏ r ∈ Finset.range n, (1 - (r : ℝ) * ε)

private lemma wFac_zero (ε : ℝ) : wFac ε 0 = 1 := by
  simp only [wFac, Finset.range_zero, Finset.prod_empty]

private lemma wFac_succ (ε : ℝ) (n : ℕ) : wFac ε (n + 1) = wFac ε n * (1 - (n : ℝ) * ε) := by
  simp only [wFac, Finset.prod_range_succ]

private lemma wFac_pos {ε : ℝ} {d n : ℕ} (hε : 0 ≤ ε) (hεd : (d : ℝ) * ε < 1) (hn : n ≤ d) :
    0 < wFac ε n := by
  unfold wFac
  refine Finset.prod_pos fun r hr => ?_
  have hrlt : r < d := lt_of_lt_of_le (Finset.mem_range.mp hr) hn
  have hcast : (r : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hrlt
  have hmul : (r : ℝ) * ε ≤ (d : ℝ) * ε := mul_le_mul_of_nonneg_right hcast.le hε
  linarith

private lemma tendsto_wFac {εseq : ℕ → ℝ} (hlim : Filter.Tendsto εseq Filter.atTop (nhds 0))
    (n : ℕ) : Filter.Tendsto (fun k => wFac (εseq k) n) Filter.atTop (nhds 1) := by
  induction n with
  | zero => simp only [wFac_zero]; exact tendsto_const_nhds
  | succ n ih =>
    simp_rw [wFac_succ]
    have h1 : Filter.Tendsto (fun k => 1 - (n : ℝ) * εseq k) Filter.atTop (nhds 1) := by
      simpa only [mul_zero, sub_zero] using (hlim.const_mul (n : ℝ)).const_sub 1
    simpa only [mul_one] using ih.mul h1

private noncomputable def strictPerturb {σ : Type*} [Fintype σ]
    (ε : ℝ) (Q : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ α ∈ Q.support, MvPolynomial.monomial α ((∏ i : σ, wFac ε (α i)) * Q.coeff α)

private lemma coeff_strictPerturb {σ : Type*} [Fintype σ]
    (ε : ℝ) (Q : MvPolynomial σ ℝ) (α : σ →₀ ℕ) :
    (strictPerturb ε Q).coeff α = (∏ i : σ, wFac ε (α i)) * Q.coeff α := by
  classical
  unfold strictPerturb
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hα : α ∈ Q.support
  · simp only [Finset.sum_ite_eq', hα, ↓reduceIte]
  · rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero]
    exact Finset.sum_eq_zero fun β hβ => by
      have hne : ¬ β = α := fun h => hα (h ▸ hβ)
      simp only [hne, ↓reduceIte]

private lemma isStrictlyLorentzian_iff_iterPDeriv {σ : Type*} [Fintype σ]
    {d : ℕ} {R : MvPolynomial σ ℝ} :
    IsStrictlyLorentzian d R ↔
      IsAllPosCoeff d R ∧
        ∀ γ : σ →₀ ℕ, (∑ i : σ, γ i) + 2 = d →
          ∀ u v : σ → ℝ,
            0 < dotProduct u ((MvPolynomial.hessian 0 (iterPDeriv γ R)).mulVec u) →
            (∀ c : ℝ, v ≠ c • u) →
            dotProduct u ((MvPolynomial.hessian 0 (iterPDeriv γ R)).mulVec u) *
              dotProduct v ((MvPolynomial.hessian 0 (iterPDeriv γ R)).mulVec v) <
            (dotProduct u ((MvPolynomial.hessian 0 (iterPDeriv γ R)).mulVec v)) ^ 2 := by
  classical
  induction d generalizing R with
  | zero =>
    simp only [IsStrictlyLorentzian]
    exact ⟨fun h => ⟨h, fun _ hγ => by omega⟩, fun h => h.1⟩
  | succ d ih =>
    cases d with
    | zero =>
      simp only [IsStrictlyLorentzian]
      exact ⟨fun h => ⟨h, fun _ hγ => by omega⟩, fun h => h.1⟩
    | succ d =>
      cases d with
      | zero =>
        simp only [IsStrictlyLorentzian]
        constructor
        · rintro ⟨hpos, hstrict⟩
          refine ⟨hpos, fun γ hγ u v hu huv => ?_⟩
          rw [finsupp_eq_zero_of_sum_eq_zero (by omega : ∑ i : σ, γ i = 0), iterPDeriv_zero]
            at hu ⊢
          exact hstrict u v hu huv
        · rintro ⟨hpos, hstrict⟩
          refine ⟨hpos, fun u v hu huv => ?_⟩
          have h0 := hstrict 0 (by simp only [Finsupp.coe_zero, Pi.zero_apply,
            Finset.sum_const_zero, zero_add])
          rw [iterPDeriv_zero] at h0
          exact h0 u v hu huv
      | succ d =>
        simp only [IsStrictlyLorentzian]
        constructor
        · rintro ⟨hpos, hpderiv⟩
          refine ⟨hpos, fun γ hγ => ?_⟩
          obtain ⟨i, hγ_eq, hsum'⟩ := finsupp_exists_sub_single (m := d) (by omega :
            ∑ i : σ, γ i = d + 1)
          have hiter : iterPDeriv γ R =
              iterPDeriv (γ - Finsupp.single i (1 : ℕ)) (MvPolynomial.pderiv i R) := by
            conv_lhs => rw [hγ_eq]
            rw [add_comm, iterPDeriv_add, iterPDeriv_single]
          rw [hiter]
          exact ((ih.mp (hpderiv i)).2) _ (by omega)
        · rintro ⟨hpos, hstrict⟩
          refine ⟨hpos, fun i => ih.mpr ⟨isAllPosCoeff_pderiv hpos i, fun γ' hγ' => ?_⟩⟩
          rw [iterPDeriv_pderiv, ← iterPDeriv_add_single]
          exact hstrict _ (by rw [finsupp_sum_add_single]; omega)

private lemma hessian_iterPDeriv_zero_entry {σ : Type*} [Fintype σ]
    (γ : σ →₀ ℕ) (P : MvPolynomial σ ℝ) (i j : σ) :
    MvPolynomial.hessian 0 (iterPDeriv γ P) i j =
      P.coeff (γ + Finsupp.single i 1 + Finsupp.single j 1) *
        ∏ k : σ, (((γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) k).factorial : ℝ) := by
  have h1 : MvPolynomial.hessian 0 (iterPDeriv γ P) i j =
      (iterPDeriv (γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) P).coeff 0 := by
    simp only [MvPolynomial.hessian, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    rw [iterPDeriv_add_single, iterPDeriv_add_single, MvPolynomial.pderiv_comm]
  rw [h1, coeff_iterPDeriv]
  simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero, Nat.div_one]

private lemma strictPerturb_isStrictlyLorentzian {σ : Type*} [Fintype σ]
    {d : ℕ} {Q : MvPolynomial σ ℝ} (hQlor : IsLorentzian d Q) (hQpos : IsAllPosCoeff d Q)
    {ε : ℝ} (hε : 0 < ε) (hεd : (d : ℝ) * ε < 1) :
    IsStrictlyLorentzian d (strictPerturb ε Q) := by
  classical
  rw [isStrictlyLorentzian_iff_iterPDeriv]
  have hposF : IsAllPosCoeff d (strictPerturb ε Q) := by
    refine ⟨?_, ?_⟩
    · intro α hα
      rw [coeff_strictPerturb] at hα
      have hne : Q.coeff α ≠ 0 := fun h => hα (by rw [h, mul_zero])
      exact hQpos.1 hne
    · intro α hα
      rw [coeff_strictPerturb]
      refine mul_pos (Finset.prod_pos fun i _ => ?_) (hQpos.2 α hα)
      have hle : α i ≤ d := by
        rw [← hα]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact wFac_pos hε.le hεd hle
  refine ⟨hposF, fun γ hγ u v hu huv => ?_⟩
  let H_F := MvPolynomial.hessian 0 (iterPDeriv γ (strictPerturb ε Q))
  let H_Q := MvPolynomial.hessian 0 (iterPDeriv γ Q)
  let c : ℝ := ∏ k : σ, wFac ε (γ k)
  have hc : 0 < c := Finset.prod_pos fun k _ => by
    have hle : γ k ≤ d := by
      have : γ k ≤ ∑ m : σ, γ m :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    exact wFac_pos hε.le hεd hle
  let D : Matrix σ σ ℝ := Matrix.diagonal fun i => 1 - (γ i : ℝ) * ε
  let E : Matrix σ σ ℝ := Matrix.diagonal fun i => ε * (1 - (γ i : ℝ) * ε) * H_Q i i
  have hHF_eq : H_F = c • (Dᵀ * H_Q * D) - c • E := by
    ext i j
    have hDT : Dᵀ = D := Matrix.diagonal_transpose _
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, hDT,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [H_F, H_Q, smul_eq_mul, hessian_iterPDeriv_zero_entry, coeff_strictPerturb,
      E, Matrix.diagonal_apply]
    have hprod_split :
        ∏ k : σ, wFac ε ((γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) k) =
        c * if i = j then (1 - (γ i : ℝ) * ε) * (1 - ((γ i : ℝ) + 1) * ε)
          else (1 - (γ i : ℝ) * ε) * (1 - (γ j : ℝ) * ε) := by
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, c]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hrest : ∏ k ∈ Finset.univ.erase i,
              wFac ε ((γ + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) k) =
            ∏ k ∈ Finset.univ.erase i, wFac ε (γ k) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hne : k ≠ i := Finset.ne_of_mem_erase hk
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero, add_zero]
        have hi_eq : (γ + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) i = γ i + 1 + 1 := by
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        rw [hrest, hi_eq, wFac_succ, wFac_succ]
        push_cast
        ring
      · simp only [hij, ↓reduceIte, c]
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ hj_mem,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ hj_mem]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
              wFac ε ((γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) k) =
            ∏ k ∈ (Finset.univ.erase i).erase j, wFac ε (γ k) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj : k ≠ j := Finset.ne_of_mem_erase hk
          have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hki,
            Finsupp.single_eq_of_ne hkj, add_zero, add_zero]
        have hi_eq : (γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) i = γ i + 1 := by
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hij, add_zero]
        have hj_eq : (γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) j = γ j + 1 := by
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hij),
            Finsupp.single_eq_same, add_zero]
        rw [hrest, hi_eq, hj_eq, wFac_succ, wFac_succ]
        ring
    rw [hprod_split]
    split_ifs with hij
    · subst hij; ring
    · ring
  have hK : HasAtMostOnePosEig (c • (Dᵀ * H_Q * D)) :=
    hasAtMostOnePosEig_smul ((hQlor.2.2.2 γ hγ).transpose_mul D) hc.le
  have hEsym : (c • E).IsSymm := by
    rw [Matrix.IsSymm, transpose_smul, show Eᵀ = E from Matrix.diagonal_transpose _]
  have hEpos : ∀ w : σ → ℝ, w ≠ 0 → 0 < dotProduct w ((c • E).mulVec w) := by
    intro w hw0
    have hex : ∃ i : σ, w i ≠ 0 := by
      by_contra hall; push Not at hall; exact hw0 (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hdiag_pos : ∀ i : σ, 0 < c * (ε * (1 - (γ i : ℝ) * ε) * H_Q i i) := fun i => by
      have hγi_lt : γ i < d := by
        have : γ i ≤ ∑ m : σ, γ m :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have h1 : 0 < 1 - (γ i : ℝ) * ε := by
        have hcast : (γ i : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hγi_lt
        have hmul : (γ i : ℝ) * ε ≤ (d : ℝ) * ε := mul_le_mul_of_nonneg_right hcast.le hε.le
        linarith
      have hHQ_pos : 0 < H_Q i i := by
        rw [show H_Q i i = MvPolynomial.hessian 0 (iterPDeriv γ Q) i i from rfl,
          hessian_iterPDeriv_zero_entry]
        have hsum_d : ∑ k : σ, (γ + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) k = d := by
          simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          omega
        exact mul_pos (hQpos.2 _ hsum_d)
          (Finset.prod_pos fun k _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
      exact mul_pos hc (mul_pos (mul_pos hε h1) hHQ_pos)
    have hdot_eq : dotProduct w ((c • E).mulVec w) =
        ∑ i : σ, c * (ε * (1 - (γ i : ℝ) * ε) * H_Q i i) * (w i) ^ 2 := by
      simp only [dotProduct, smul_mulVec, Pi.smul_apply, smul_eq_mul, E, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdot_eq]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hdiag_pos i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hdiag_pos i₀) (sq_pos_of_ne_zero hi₀)⟩
  change dotProduct u (H_F.mulVec u) * dotProduct v (H_F.mulVec v) <
      (dotProduct u (H_F.mulVec v)) ^ 2
  change 0 < dotProduct u (H_F.mulVec u) at hu
  rw [hHF_eq] at hu ⊢
  exact hK.strict_sub_of_quad_pos hEsym hEpos hu huv

private lemma isAllPosCoeff_mul {σ : Type*} [Fintype σ] {d₁ d₂ : ℕ}
    {P Q : MvPolynomial σ ℝ} (hP : IsAllPosCoeff d₁ P) (hQ : IsAllPosCoeff d₂ Q) :
    IsAllPosCoeff (d₁ + d₂) (P * Q) := by
  classical
  refine ⟨hP.1.mul hQ.1, fun α hα => ?_⟩
  have hsplit : ∀ (m : ℕ) (γ : σ →₀ ℕ), m ≤ ∑ i : σ, γ i →
      ∃ γ₁ γ₂ : σ →₀ ℕ, γ₁ + γ₂ = γ ∧ ∑ i : σ, γ₁ i = m := by
    intro m
    induction m with
    | zero => intro γ _; exact ⟨0, γ, zero_add γ, by simp only [Finsupp.coe_zero, Pi.zero_apply,
        Finset.sum_const_zero]⟩
    | succ m ih =>
      intro γ hγ
      obtain ⟨γ₁, γ₂, hadd, hsum1⟩ := ih γ (by omega)
      have hsum2 : 0 < ∑ i : σ, γ₂ i := by
        have htot : ∑ i : σ, γ₁ i + ∑ i : σ, γ₂ i = ∑ i : σ, γ i := by
          rw [← Finset.sum_add_distrib, ← hadd]; rfl
        omega
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum2.ne'
      have hle : Finsupp.single i (1 : ℕ) ≤ γ₂ := finsupp_single_le_of_pos (Nat.pos_of_ne_zero hi)
      refine ⟨γ₁ + Finsupp.single i (1 : ℕ), γ₂ - Finsupp.single i (1 : ℕ), ?_, ?_⟩
      · rw [add_assoc, add_comm (Finsupp.single i (1 : ℕ)), tsub_add_cancel_of_le hle, hadd]
      · simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsum1]
  obtain ⟨α₁, α₂, hadd, hsum1⟩ := hsplit d₁ α (by omega)
  have hsum2 : ∑ i : σ, α₂ i = d₂ := by
    have htot : ∑ i : σ, α₁ i + ∑ i : σ, α₂ i = ∑ i : σ, α i := by
      rw [← Finset.sum_add_distrib, ← hadd]; rfl
    omega
  rw [MvPolynomial.coeff_mul]
  have hmem : (α₁, α₂) ∈ Finset.antidiagonal α := Finset.mem_antidiagonal.mpr hadd
  refine Finset.sum_pos' (fun p _ => mul_nonneg (isAllPosCoeff_isNonnegCoeff hP p.1)
    (isAllPosCoeff_isNonnegCoeff hQ p.2)) ⟨(α₁, α₂), hmem, mul_pos (hP.2 α₁ hsum1) (hQ.2 α₂ hsum2)⟩

private lemma isAllPosCoeff_pow {σ : Type*} [Fintype σ] {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : IsAllPosCoeff d P) (n : ℕ) :
    IsAllPosCoeff (n * d) (P ^ n) := by
  classical
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    refine ⟨by simpa only [map_one] using MvPolynomial.isHomogeneous_C σ (1 : ℝ), fun α hα => ?_⟩
    have hα0 : α = 0 := by
      ext i
      have hle : α i ≤ ∑ j : σ, α j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    subst hα0; rw [MvPolynomial.coeff_one]; simp only [↓reduceIte, zero_lt_one]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isAllPosCoeff_mul ih hP

private lemma linearSubst_pos_isAllPosCoeff {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous d) (hnn : ∀ α, 0 ≤ P.coeff α)
    (hne : P ≠ 0) {A : Matrix σ σ ℝ} (hA : ∀ i j, 0 < A i j) :
    IsAllPosCoeff d (MvPolynomial.linearSubst A P) := by
  classical
  refine ⟨isHomogeneous_linearSubst A hdeg, fun β hβ => ?_⟩
  obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hne
  have hα₀_pos : 0 < P.coeff α₀ :=
    lt_of_le_of_ne (hnn α₀) (Ne.symm (MvPolynomial.mem_support_iff.mp hα₀))
  have hdegα₀ : ∑ i : σ, α₀ i = d :=
    (finsupp_weight_one_eq_sum α₀).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hα₀))
  have hlin_pos : ∀ i : σ, IsAllPosCoeff 1 (MvPolynomial.linearSubst A (MvPolynomial.X i)) := by
    intro i
    have hval : MvPolynomial.linearSubst A (MvPolynomial.X i) =
        ∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j := by
      unfold MvPolynomial.linearSubst; rw [MvPolynomial.aeval_X]
    rw [hval]
    refine ⟨MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun j _ => by
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C σ (A i j)).mul (MvPolynomial.isHomogeneous_X ℝ j),
      fun γ hγ => ?_⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : σ, γ k ≠ 0)
    have hγ_eq : γ = Finsupp.single j₀ (1 : ℕ) :=
      finsupp_eq_single_of_sum_eq_one hγ hj₀
    rw [hγ_eq, MvPolynomial.coeff_sum]
    have hterm : ∀ j : σ, (MvPolynomial.C (A i j) * MvPolynomial.X j).coeff (Finsupp.single j₀ 1) =
        if j = j₀ then A i j else 0 := fun j => by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      by_cases h : j = j₀
      · subst h; simp only [↓reduceIte, mul_one]
      · have hne_s : ¬ Finsupp.single j (1 : ℕ) = Finsupp.single j₀ (1 : ℕ) := fun heq => by
          have := congrArg (fun f : σ →₀ ℕ => f j) heq
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h] at this; omega
        simp only [h, hne_s, ↓reduceIte, mul_zero]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hA i j₀
  have hprod_pos :
      IsAllPosCoeff d (∏ i : σ, (MvPolynomial.linearSubst A (MvPolynomial.X i)) ^ α₀ i) := by
    have hgen : ∀ s : Finset σ,
        IsAllPosCoeff (∑ i ∈ s, α₀ i)
          (∏ i ∈ s, (MvPolynomial.linearSubst A (MvPolynomial.X i)) ^ α₀ i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.prod_empty]
        refine ⟨by simpa only [map_one] using MvPolynomial.isHomogeneous_C σ (1 : ℝ),
          fun γ hγ => ?_⟩
        have hγ0 : γ = 0 := by
          ext i
          have hle : γ i ≤ ∑ j : σ, γ j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
        subst hγ0; rw [MvPolynomial.coeff_one]; simp only [↓reduceIte, zero_lt_one]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi]
        have hpi := isAllPosCoeff_pow (hlin_pos i) (α₀ i)
        rw [mul_one] at hpi
        exact isAllPosCoeff_mul hpi ih
    simpa only [hdegα₀] using hgen Finset.univ
  have hmon_pos :
      0 < (MvPolynomial.linearSubst A (MvPolynomial.monomial α₀ (P.coeff α₀))).coeff β := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.linearSubst, MvPolynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, ← MvPolynomial.C_eq_smul_one, MvPolynomial.coeff_C_mul,
      map_finsuppProd]
    have hprod_eq : Finsupp.prod α₀ (fun i k =>
          (MvPolynomial.aeval (fun j => ∑ l : σ, MvPolynomial.C (A j l) * MvPolynomial.X l)
            ((MvPolynomial.X i : MvPolynomial σ ℝ) ^ k))) =
        ∏ i : σ, (MvPolynomial.linearSubst A (MvPolynomial.X i)) ^ α₀ i := by
      rw [Finsupp.prod]
      have hcongr : ∏ i ∈ α₀.support,
            (MvPolynomial.aeval (fun j => ∑ l : σ, MvPolynomial.C (A j l) * MvPolynomial.X l)
              ((MvPolynomial.X i : MvPolynomial σ ℝ) ^ α₀ i)) =
          ∏ i ∈ α₀.support, (MvPolynomial.linearSubst A (MvPolynomial.X i)) ^ α₀ i :=
        Finset.prod_congr rfl fun i _ => by rw [map_pow]; rfl
      rw [hcongr]
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hprod_eq]
    exact mul_pos hα₀_pos (hprod_pos.2 β hβ)
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_pos' (fun α _ => ?_) ⟨α₀, hα₀, hmon_pos⟩
  have hnn_mon : ∀ γ, 0 ≤ (MvPolynomial.monomial α (P.coeff α)).coeff γ := fun γ => by
    rw [MvPolynomial.coeff_monomial]; split_ifs
    · exact hnn α
    · exact le_refl 0
  exact isNonnegCoeff_linearSubst (fun i j => (hA i j).le) hnn_mon β

private lemma sum_X_pow_isLorentzian {σ : Type*} [Fintype σ] (d : ℕ) :
    IsLorentzian d ((∑ i : σ, MvPolynomial.X i : MvPolynomial σ ℝ) ^ d) := by
  let A : Matrix (Fin 1) σ ℝ := Matrix.of fun _ _ => 1
  have hX0 : IsLorentzian d ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ d) := by
    have hdeg : ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ d).IsHomogeneous d := by
      simpa only [one_mul] using (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 1)).pow d
    have hnn : ∀ α, 0 ≤ ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ d).coeff α := by
      refine isNonnegCoeff_pow (fun α => ?_) d
      rw [MvPolynomial.coeff_X]; split_ifs <;> norm_num
    refine ⟨hdeg, hnn, ?_, ?_⟩
    · intro α hα β hβ i hi
      have hdegα : ∑ k : Fin 1, α k = d :=
        (finsupp_weight_one_eq_sum α).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hα))
      have hdegβ : ∑ k : Fin 1, β k = d :=
        (finsupp_weight_one_eq_sum β).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hβ))
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hdegα hdegβ
      omega
    · intro α _
      refine ⟨hessian_isSymm _ 0, fun u v hu => ?_⟩
      have h1 : ∀ x y : Fin 1 → ℝ,
          dotProduct x ((MvPolynomial.hessian 0 (iterPDeriv α ((MvPolynomial.X 0) ^ d))).mulVec y) =
            x 0 * y 0 * MvPolynomial.hessian 0 (iterPDeriv α ((MvPolynomial.X 0) ^ d)) 0 0 :=
        fun x y => by
          simp only [dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton]
          ring
      rw [h1 u u, h1 v v, h1 u v]
      linarith [sq_nonneg (u 0 * v 0 *
        MvPolynomial.hessian 0 (iterPDeriv α ((MvPolynomial.X 0) ^ d)) 0 0)]
  have hsubst := hX0.linearSubst (A := A) (fun _ _ => zero_le_one)
  have heq :
      MvPolynomial.linearSubst A ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ d) =
      (∑ i : σ, MvPolynomial.X i : MvPolynomial σ ℝ) ^ d := by
    rw [map_pow]
    congr 1
    unfold MvPolynomial.linearSubst
    rw [MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun i _ => by simp only [A, Matrix.of_apply, map_one, one_mul]
  rwa [heq] at hsubst

/-- **Brändén–Huh Theorems 2.25 & 2.30 (Lorentzian ↔ Closure of Strictly Lorentzian)**. -/
theorem isLorentzian_iff_inStrictLorentzianClosure {σ : Type*} [Fintype σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} :
    IsLorentzian d P ↔ InStrictLorentzianClosure d P := by
  classical
  constructor
  · intro hP
    refine ⟨hP.1, ?_⟩
    by_cases hP0 : P = 0
    · subst hP0
      cases d with
      | zero =>
        refine ⟨fun k => MvPolynomial.C (1 / ((k : ℝ) + 1)), fun k => ?_, fun α => ?_⟩
        · refine ⟨MvPolynomial.isHomogeneous_C σ _, fun α hα => ?_⟩
          have hα0 : α = 0 := by
            ext i
            have hle : α i ≤ ∑ j : σ, α j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
          subst hα0; rw [MvPolynomial.coeff_C]; simp only [↓reduceIte]; positivity
        · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_C]
          split_ifs
          · exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          · exact tendsto_const_nhds
      | succ d =>
        by_cases hσ : IsEmpty σ
        · refine ⟨fun _ => 0, fun _ => ?_, fun α => by exact tendsto_const_nhds⟩
          have hpos0 : IsAllPosCoeff (d + 1) (0 : MvPolynomial σ ℝ) :=
            ⟨MvPolynomial.isHomogeneous_zero _ _ _, fun α hα => by
              have hsum0 : ∑ i : σ, α i = 0 := Finset.sum_eq_zero fun i _ => (hσ.false i).elim
              omega⟩
          rw [isStrictlyLorentzian_iff_iterPDeriv]
          refine ⟨hpos0, fun γ _ u _ hu _ => ?_⟩
          rw [iterPDeriv_zero_poly, hessian_zero, zero_mulVec, dotProduct_zero] at hu
          exact absurd hu (lt_irrefl 0)
        · rw [not_isEmpty_iff] at hσ
          let Q : MvPolynomial σ ℝ := (∑ i : σ, MvPolynomial.X i) ^ (d + 1)
          have hQlor : IsLorentzian (d + 1) Q := sum_X_pow_isLorentzian (d + 1)
          have hQpos : IsAllPosCoeff (d + 1) Q := by
            have h1 : IsAllPosCoeff 1 (∑ i : σ, MvPolynomial.X i : MvPolynomial σ ℝ) := by
              refine ⟨MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun i _ =>
                MvPolynomial.isHomogeneous_X ℝ i, fun γ hγ => ?_⟩
              obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
                ∑ k : σ, γ k ≠ 0)
              have hγ_eq : γ = Finsupp.single j₀ (1 : ℕ) :=
                finsupp_eq_single_of_sum_eq_one hγ hj₀
              rw [hγ_eq, MvPolynomial.coeff_sum]
              have hterm : ∀ j : σ, (MvPolynomial.X j : MvPolynomial σ ℝ).coeff
                  (Finsupp.single j₀ 1) = if j = j₀ then 1 else 0 := fun j => by
                rw [MvPolynomial.coeff_X]
                by_cases h : j = j₀
                · subst h; simp only [↓reduceIte]
                · have hne_s : ¬ Finsupp.single j (1 : ℕ) = Finsupp.single j₀ (1 : ℕ) :=
                    fun heq => by
                      have := congrArg (fun f : σ →₀ ℕ => f j) heq
                      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h] at this; omega
                  simp only [h, hne_s, ↓reduceIte]
              simp_rw [hterm]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_lt_one]
            simpa only [mul_one] using isAllPosCoeff_pow h1 (d + 1)
          let ε₀ : ℝ := 1 / ((d + 2 : ℝ))
          have hε₀ : 0 < ε₀ := by positivity
          have hε₀d : ((d + 1 : ℕ) : ℝ) * ε₀ < 1 := by
            dsimp only [ε₀]; rw [mul_one_div, div_lt_one (by positivity)]; push_cast; linarith
          let R := strictPerturb ε₀ Q
          have hRstrict : IsStrictlyLorentzian (d + 1) R :=
            strictPerturb_isStrictlyLorentzian hQlor hQpos hε₀ hε₀d
          refine ⟨fun k => MvPolynomial.C (1 / ((k : ℝ) + 1)) * R, fun k => ?_, fun α => ?_⟩
          · have hck : 0 < 1 / ((k : ℝ) + 1) := by positivity
            rw [isStrictlyLorentzian_iff_iterPDeriv] at hRstrict ⊢
            refine ⟨⟨by simpa only [zero_add] using
              (MvPolynomial.isHomogeneous_C σ _).mul hRstrict.1.1, fun α hα => by
                rw [MvPolynomial.coeff_C_mul]; exact mul_pos hck (hRstrict.1.2 α hα)⟩,
              fun γ hγ u v hu huv => ?_⟩
            have hiter_C : iterPDeriv γ (MvPolynomial.C (1 / ((k : ℝ) + 1)) * R) =
                MvPolynomial.C (1 / ((k : ℝ) + 1)) * iterPDeriv γ R := by
              ext β
              rw [coeff_iterPDeriv, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
                coeff_iterPDeriv, mul_assoc]
            have hH_C :
                MvPolynomial.hessian 0 (iterPDeriv γ (MvPolynomial.C (1 / ((k : ℝ) + 1)) * R)) =
                (1 / ((k : ℝ) + 1)) • MvPolynomial.hessian 0 (iterPDeriv γ R) := by
              rw [hiter_C]
              ext i j
              simp only [MvPolynomial.hessian, Matrix.smul_apply, smul_eq_mul,
                MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C]
            rw [hH_C] at hu ⊢
            simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at hu ⊢
            have hu' : 0 < dotProduct u ((MvPolynomial.hessian 0 (iterPDeriv γ R)).mulVec u) :=
              pos_of_mul_pos_right hu hck.le
            have hstrict := hRstrict.2 γ hγ u v hu' huv
            have hck2 : 0 < (1 / ((k : ℝ) + 1)) ^ 2 := sq_pos_of_pos hck
            nlinarith
          · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_C_mul]
            simpa only [zero_mul] using
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (R.coeff α)
    · -- P ≠ 0: Q_k = linearSubst (1 + ε_k J) P, seq k = strictPerturb ε_k Q_k
      let εseq : ℕ → ℝ := fun k => 1 / (((d + 2 : ℝ)) * ((k : ℝ) + 1))
      have hε_pos : ∀ k, 0 < εseq k := fun k => by dsimp only [εseq]; positivity
      have hε_d : ∀ k, (d : ℝ) * εseq k < 1 := fun k => by
        dsimp only [εseq]
        rw [mul_one_div, div_lt_one (by positivity)]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      have hε_lim : Filter.Tendsto εseq Filter.atTop (nhds 0) := by
        have h1 : εseq = fun k : ℕ => (1 / (d + 2 : ℝ)) * (1 / ((k : ℝ) + 1)) := by
          funext k; dsimp only [εseq]; field_simp
        rw [h1]
        simpa only [mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / (d + 2 : ℝ))
      let Aseq : ℕ → Matrix σ σ ℝ := fun k =>
        Matrix.of fun i j => (if i = j then 1 else 0) + εseq k
      have hA_pos : ∀ k i j, 0 < Aseq k i j := fun k i j => by
        simp only [Aseq, Matrix.of_apply]
        split_ifs
        · linarith [hε_pos k]
        · linarith [hε_pos k]
      have hA_lim : ∀ i j, Filter.Tendsto (fun k => Aseq k i j) Filter.atTop
          (nhds ((1 : Matrix σ σ ℝ) i j)) := fun i j => by
        simp only [Aseq, Matrix.of_apply, Matrix.one_apply]
        simpa only [add_zero] using hε_lim.const_add (if i = j then (1 : ℝ) else 0)
      let Qseq : ℕ → MvPolynomial σ ℝ := fun k => MvPolynomial.linearSubst (Aseq k) P
      refine ⟨fun k => strictPerturb (εseq k) (Qseq k), fun k => ?_, fun α => ?_⟩
      · exact strictPerturb_isStrictlyLorentzian
          (hP.linearSubst (fun i j => (hA_pos k i j).le))
          (linearSubst_pos_isAllPosCoeff hP.1 hP.2.1 hP0 (hA_pos k))
          (hε_pos k) (hε_d k)
      · simp_rw [coeff_strictPerturb]
        have hQlim : Filter.Tendsto (fun k => (Qseq k).coeff α) Filter.atTop
            (nhds (P.coeff α)) := by
          have h1 := tendsto_coeff_linearSubst hA_lim P α
          rwa [MvPolynomial.linearSubst_one] at h1
        have hwlim : Filter.Tendsto (fun k => ∏ i : σ, wFac (εseq k) (α i))
            Filter.atTop (nhds 1) := by
          have hgen : ∀ s : Finset σ,
              Filter.Tendsto (fun k => ∏ i ∈ s, wFac (εseq k) (α i)) Filter.atTop (nhds 1) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
            | insert i s hi ih =>
              have hfun : (fun k => ∏ j ∈ insert i s, wFac (εseq k) (α j)) =
                  fun k => wFac (εseq k) (α i) * ∏ j ∈ s, wFac (εseq k) (α j) := by
                funext k; exact Finset.prod_insert hi
              rw [hfun]
              simpa only [mul_one] using (tendsto_wFac hε_lim (α i)).mul ih
          exact hgen Finset.univ
        simpa only [one_mul] using hwlim.mul hQlim
  · rintro ⟨hdeg, seq, hseq, hlim⟩
    exact isLorentzian_of_tendsto hdeg (fun k => (hseq k).isLorentzian) hlim

/-- Diagonalization / variable identification `MvPolynomial.rename f` preserves `IsLorentzian`. -/
theorem IsLorentzian.rename {σ τ : Type*} [Fintype σ]
    [Fintype τ] {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P)
    (f : σ → τ) :
    IsLorentzian d (MvPolynomial.rename f P) := by
  classical
  let A : Matrix σ τ ℝ := Matrix.of fun i j => if f i = j then 1 else 0
  have hA : ∀ i j, 0 ≤ A i j := fun i j => by
    simp only [A, Matrix.of_apply]; split_ifs <;> norm_num
  have heq : ∀ R : MvPolynomial σ ℝ, MvPolynomial.rename f R = MvPolynomial.linearSubst A R := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C r =>
      simp only [MvPolynomial.rename_C, MvPolynomial.linearSubst, MvPolynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, ← MvPolynomial.C_eq_smul_one]
    | add R₁ R₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | mul_X R i ih =>
      rw [map_mul, map_mul, ih, MvPolynomial.rename_X]
      congr 1
      unfold MvPolynomial.linearSubst
      rw [MvPolynomial.aeval_X]
      have hterm : ∀ j : τ, MvPolynomial.C (A i j) * MvPolynomial.X j =
          if f i = j then MvPolynomial.X j else 0 := fun j => by
        simp only [A, Matrix.of_apply]
        split_ifs
        · rw [map_one, one_mul]
        · rw [map_zero, zero_mul]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [heq P]
  exact hP.linearSubst hA

/-- Products preserve `IsLorentzian` (Brändén–Huh 2020, Corollary 2.32). -/
theorem IsLorentzian.mul {σ : Type*} [Fintype σ]
    {d e : ℕ} {P Q : MvPolynomial σ ℝ} (hP : IsLorentzian d P) (hQ : IsLorentzian e Q) :
    IsLorentzian (d + e) (P * Q) := by
  classical
  let Pl : MvPolynomial (σ ⊕ σ) ℝ := MvPolynomial.rename Sum.inl P
  let Qr : MvPolynomial (σ ⊕ σ) ℝ := MvPolynomial.rename Sum.inr Q
  have hprod_lor : IsLorentzian (d + e) (Pl * Qr) := by
    rw [isLorentzian_iff_isStronglyLogConcave]
    have hPl_lor : IsLorentzian d Pl := hP.rename Sum.inl
    have hQr_lor : IsLorentzian e Qr := hQ.rename Sum.inr
    refine ⟨hPl_lor.1.mul hQr_lor.1, isNonnegCoeff_mul hPl_lor.2.1 hQr_lor.2.1, fun α => ?_⟩
    let αL : σ →₀ ℕ := α.comapDomain Sum.inl Sum.inl_injective.injOn
    let αR : σ →₀ ℕ := α.comapDomain Sum.inr Sum.inr_injective.injOn
    have hiter_prod : Lorentzian.iterPDeriv α (Pl * Qr) =
        MvPolynomial.rename Sum.inl (Lorentzian.iterPDeriv αL P) *
          MvPolynomial.rename Sum.inr (Lorentzian.iterPDeriv αR Q) := by
      refine finsupp_induction_single_one
        (p := fun β => Lorentzian.iterPDeriv β (Pl * Qr) =
          MvPolynomial.rename Sum.inl
            (Lorentzian.iterPDeriv (β.comapDomain Sum.inl Sum.inl_injective.injOn) P) *
          MvPolynomial.rename Sum.inr
            (Lorentzian.iterPDeriv (β.comapDomain Sum.inr Sum.inr_injective.injOn) Q))
        ?_ ?_ α
      · have hL : (0 : σ ⊕ σ →₀ ℕ).comapDomain Sum.inl Sum.inl_injective.injOn = 0 := by
          ext i; simp only [Finsupp.comapDomain_apply, Finsupp.coe_zero, Pi.zero_apply]
        have hR : (0 : σ ⊕ σ →₀ ℕ).comapDomain Sum.inr Sum.inr_injective.injOn = 0 := by
          ext i; simp only [Finsupp.comapDomain_apply, Finsupp.coe_zero, Pi.zero_apply]
        rw [hL, hR, iterPDeriv_zero, iterPDeriv_zero, iterPDeriv_zero]
      · intro β s ih
        rw [iterPDeriv_add_single, ih]
        cases s with
        | inl i =>
          have hcL : (β + Finsupp.single (Sum.inl i) (1 : ℕ)).comapDomain Sum.inl
              Sum.inl_injective.injOn =
              β.comapDomain Sum.inl Sum.inl_injective.injOn + Finsupp.single i (1 : ℕ) := by
            ext j; simp only [Finsupp.comapDomain_apply, Finsupp.coe_add, Pi.add_apply,
              Finsupp.single_apply, Sum.inl.injEq]
          have hcR : (β + Finsupp.single (Sum.inl i) (1 : ℕ)).comapDomain Sum.inr
              Sum.inr_injective.injOn =
              β.comapDomain Sum.inr Sum.inr_injective.injOn := by
            ext j; simp only [Finsupp.comapDomain_apply, Finsupp.coe_add, Pi.add_apply,
              Finsupp.single_apply, reduceCtorEq, ↓reduceIte, add_zero]
          rw [hcL, hcR, iterPDeriv_add_single, MvPolynomial.pderiv_mul,
            pderiv_rename_of_not_mem_range (fun _ => Sum.inr_ne_inl),
            MvPolynomial.pderiv_rename Sum.inl_injective, mul_zero, add_zero]
        | inr i =>
          have hcL : (β + Finsupp.single (Sum.inr i) (1 : ℕ)).comapDomain Sum.inl
              Sum.inl_injective.injOn =
              β.comapDomain Sum.inl Sum.inl_injective.injOn := by
            ext j; simp only [Finsupp.comapDomain_apply, Finsupp.coe_add, Pi.add_apply,
              Finsupp.single_apply, reduceCtorEq, ↓reduceIte, add_zero]
          have hcR : (β + Finsupp.single (Sum.inr i) (1 : ℕ)).comapDomain Sum.inr
              Sum.inr_injective.injOn =
              β.comapDomain Sum.inr Sum.inr_injective.injOn + Finsupp.single i (1 : ℕ) := by
            ext j; simp only [Finsupp.comapDomain_apply, Finsupp.coe_add, Pi.add_apply,
              Finsupp.single_apply, Sum.inr.injEq]
          rw [hcL, hcR, iterPDeriv_add_single, MvPolynomial.pderiv_mul,
            pderiv_rename_of_not_mem_range (fun _ => Sum.inl_ne_inr),
            MvPolynomial.pderiv_rename Sum.inr_injective, zero_mul, zero_add]
    rw [hiter_prod]
    by_cases h0L : Lorentzian.iterPDeriv αL P = 0
    · left; rw [h0L, map_zero, zero_mul]
    · by_cases h0R : Lorentzian.iterPDeriv αR Q = 0
      · left; rw [h0R, map_zero, mul_zero]
      · right
        have hconcL := ((isLorentzian_imp_isStronglyLogConcave hP).2.2 αL).resolve_left h0L
        have hconcR := ((isLorentzian_imp_isStronglyLogConcave hQ).2.2 αR).resolve_left h0R
        refine ⟨convex_posOrthant (σ ⊕ σ), fun x hx y hy a b ha hb hab => ?_⟩
        have hxL : (fun i => x (Sum.inl i)) ∈ posOrthant σ := fun i => hx (Sum.inl i)
        have hyL : (fun i => y (Sum.inl i)) ∈ posOrthant σ := fun i => hy (Sum.inl i)
        have hxR : (fun i => x (Sum.inr i)) ∈ posOrthant σ := fun i => hx (Sum.inr i)
        have hyR : (fun i => y (Sum.inr i)) ∈ posOrthant σ := fun i => hy (Sum.inr i)
        have hlog_eq : ∀ z ∈ posOrthant (σ ⊕ σ),
            Real.log (MvPolynomial.eval z
              (MvPolynomial.rename Sum.inl (Lorentzian.iterPDeriv αL P) *
                MvPolynomial.rename Sum.inr (Lorentzian.iterPDeriv αR Q))) =
            Real.log (MvPolynomial.eval (fun i => z (Sum.inl i)) (Lorentzian.iterPDeriv αL P)) +
            Real.log (MvPolynomial.eval (fun i => z (Sum.inr i)) (Lorentzian.iterPDeriv αR Q)) := by
          intro z hz
          rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
          have hpL : 0 < MvPolynomial.eval (z ∘ Sum.inl) (Lorentzian.iterPDeriv αL P) :=
            eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hP.2.1 αL) h0L
              (fun i => hz (Sum.inl i))
          have hpR : 0 < MvPolynomial.eval (z ∘ Sum.inr) (Lorentzian.iterPDeriv αR Q) :=
            eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hQ.2.1 αR) h0R
              (fun i => hz (Sum.inr i))
          exact Real.log_mul hpL.ne' hpR.ne'
        dsimp only
        rw [hlog_eq x hx, hlog_eq y hy,
          hlog_eq (a • x + b • y) (convex_posOrthant _ hx hy ha hb hab)]
        have h1 := hconcL.2 hxL hyL ha hb hab
        have h2 := hconcR.2 hxR hyR ha hb hab
        dsimp only at h1 h2
        have hL : (fun i => (a • x + b • y) (Sum.inl i)) =
            a • (fun i => x (Sum.inl i)) + b • (fun i => y (Sum.inl i)) := rfl
        have hR : (fun i => (a • x + b • y) (Sum.inr i)) =
            a • (fun i => x (Sum.inr i)) + b • (fun i => y (Sum.inr i)) := rfl
        rw [hL, hR]
        simp only [smul_eq_mul] at h1 h2 ⊢
        linarith
  have hdiag := hprod_lor.rename (Sum.elim id id)
  have heq : MvPolynomial.rename (Sum.elim id id) (Pl * Qr) = P * Q := by
    rw [map_mul]
    simp only [Pl, Qr, MvPolynomial.rename_rename]
    have hL : Sum.elim (id : σ → σ) id ∘ Sum.inl = id := rfl
    have hR : Sum.elim (id : σ → σ) id ∘ Sum.inr = id := rfl
    rw [hL, hR, MvPolynomial.rename_id, AlgHom.id_apply, AlgHom.id_apply]
  rwa [heq] at hdiag

/-! ### Section 4: Bivariate Lorentzian Criterion & Newton's Ultra-Log-Concavity -/

private lemma fin2_ext {α β : Fin 2 →₀ ℕ} (h0 : α 0 = β 0) (h1 : α 1 = β 1) : α = β := by
  ext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

/-- Coefficient formula for the bivariate homogenization `bivHomog d a`. -/
theorem coeff_bivHomog (d : ℕ) (a : ℕ → ℝ) (α : Fin 2 →₀ ℕ) :
    (bivHomog d a).coeff α = if α 0 + α 1 = d then a (α 1) else 0 := by
  unfold bivHomog
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      (MvPolynomial.C (a k) * MvPolynomial.X (0 : Fin 2) ^ (d - k) *
        MvPolynomial.X (1 : Fin 2) ^ k).coeff α =
      if α = Finsupp.single 0 (d - k) + Finsupp.single 1 k then a k else 0 := fun k _ => by
    have hmon : MvPolynomial.C (a k) * MvPolynomial.X (0 : Fin 2) ^ (d - k) *
        MvPolynomial.X (1 : Fin 2) ^ k =
        MvPolynomial.monomial (Finsupp.single 0 (d - k) + Finsupp.single 1 k) (a k) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, mul_assoc,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases h : α = Finsupp.single 0 (d - k) + Finsupp.single 1 k
    · subst h; simp only [↓reduceIte]
    · have h' : ¬ Finsupp.single (0 : Fin 2) (d - k) + Finsupp.single 1 k = α := Ne.symm h
      simp only [h, h', ↓reduceIte]
  rw [Finset.sum_congr rfl hterm]
  by_cases hdeg : α 0 + α 1 = d
  · simp only [hdeg, ↓reduceIte]
    have hmem : α 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    have hiff : ∀ k ∈ Finset.range (d + 1),
        (if α = Finsupp.single (0 : Fin 2) (d - k) + Finsupp.single 1 k then a k else 0) =
        if k = α 1 then a k else 0 := fun k hk => by
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases h : k = α 1
      · rcases h with rfl
        have hαeq : α = Finsupp.single (0 : Fin 2) (d - α 1) + Finsupp.single 1 (α 1) := by
          refine fin2_ext ?_ ?_
          · rw [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]; omega
          · rw [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
        rw [← hαeq]; simp only [↓reduceIte]
      · have hne : ¬ α = Finsupp.single (0 : Fin 2) (d - k) + Finsupp.single 1 k := fun heq => by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          rw [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at this
          exact h this.symm
        simp only [h, hne, ↓reduceIte]
    rw [Finset.sum_congr rfl hiff]
    simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
  · simp only [hdeg, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne : ¬ α = Finsupp.single (0 : Fin 2) (d - k) + Finsupp.single 1 k := fun heq => by
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      rw [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at h0
      rw [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
      omega
    simp only [hne, ↓reduceIte]

/-- The bivariate homogenization `bivHomog d a` is homogeneous of degree `d`. -/
theorem bivHomog_isHomogeneous (d : ℕ) (a : ℕ → ℝ) :
    (bivHomog d a).IsHomogeneous d := by
  intro α hα
  rw [coeff_bivHomog] at hα
  split_ifs at hα with hdeg
  · rw [finsupp_weight_one_eq_sum, Fin.sum_univ_two]; exact hdeg
  · exact absurd rfl hα

private lemma hasAtMostOnePosEig_fin2_iff {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hHsym : H.IsSymm) (hH00 : 0 ≤ H 0 0) :
    HasAtMostOnePosEig H ↔ H 0 0 * H 1 1 ≤ H 0 1 ^ 2 := by
  have h10 : H 1 0 = H 0 1 := hHsym.apply 0 1
  constructor
  · intro hH
    rcases eq_or_lt_of_le hH00 with h0 | hpos
    · rw [← h0, zero_mul]; exact sq_nonneg _
    · have hcs := hH.2 (Pi.single 0 1) (Pi.single 1 1) (by
        simpa only [dotProduct, mulVec, Fin.sum_univ_two, Pi.single_apply,
          ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, mul_one, mul_zero, zero_mul,
          add_zero, one_mul] using hpos)
      simpa only [dotProduct, mulVec, Fin.sum_univ_two, Pi.single_apply,
        ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
        mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul] using hcs
  · intro hdet
    refine ⟨hHsym, fun u v _ => ?_⟩
    have hid : dotProduct u (H.mulVec u) * dotProduct v (H.mulVec v) -
        (dotProduct u (H.mulVec v)) ^ 2 =
        (H 0 0 * H 1 1 - H 0 1 ^ 2) * (u 0 * v 1 - u 1 * v 0) ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, h10]
      ring
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]

private lemma factorial_add_two (n : ℕ) :
    (n + 2).factorial = (n + 2) * (n + 1) * n.factorial := by
  rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]

/-- Exact bivariate Lorentzian characterization (nonnegativity, no internal zeros, ULC). -/
theorem isLorentzian_bivHomog_iff {d : ℕ} {a : ℕ → ℝ} :
    IsLorentzian d (bivHomog d a) ↔
      (∀ k ≤ d, 0 ≤ a k) ∧
      (∀ i k j, i < k → k < j → j ≤ d → 0 < a i → 0 < a j → 0 < a k) ∧
      (∀ k, 1 ≤ k → k < d →
        ((k + 1 : ℕ) : ℝ) * ((d - k + 1 : ℕ) : ℝ) * a (k - 1) * a (k + 1) ≤
          (k : ℝ) * ((d - k : ℕ) : ℝ) * a k ^ 2) := by
  have hnn_iff : (∀ α, 0 ≤ (bivHomog d a).coeff α) ↔ ∀ k ≤ d, 0 ≤ a k := by
    constructor
    · intro hnn k hk
      let α : Fin 2 →₀ ℕ := Finsupp.single 0 (d - k) + Finsupp.single 1 k
      have h := hnn α
      rw [coeff_bivHomog] at h
      have h0 : α 0 = d - k := by
        simp only [α, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
      have h1 : α 1 = k := by
        simp only [α, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
      rw [h0, h1, Nat.sub_add_cancel hk] at h
      simpa only [↓reduceIte] using h
    · intro hnn α
      rw [coeff_bivHomog]
      split_ifs with hdeg
      · exact hnn (α 1) (by omega)
      · exact le_refl 0
  have hhess_iff : (∀ k ≤ d, 0 ≤ a k) →
      ((∀ γ : Fin 2 →₀ ℕ, (∑ i : Fin 2, γ i) + 2 = d →
          HasAtMostOnePosEig (MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a)))) ↔
        ∀ k, 1 ≤ k → k < d →
          ((k + 1 : ℕ) : ℝ) * ((d - k + 1 : ℕ) : ℝ) * a (k - 1) * a (k + 1) ≤
            (k : ℝ) * ((d - k : ℕ) : ℝ) * a k ^ 2) := by
    intro hnn
    have hcalc : ∀ (γ : Fin 2 →₀ ℕ) (k : ℕ), γ 1 = k - 1 → γ 0 = d - k - 1 → 1 ≤ k → k < d →
        (HasAtMostOnePosEig (MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a))) ↔
          ((k + 1 : ℕ) : ℝ) * ((d - k + 1 : ℕ) : ℝ) * a (k - 1) * a (k + 1) ≤
            (k : ℝ) * ((d - k : ℕ) : ℝ) * a k ^ 2) := by
      intro γ k hγ1 hγ0 hk1 hkd
      have hH00 : MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a)) 0 0 =
          a (k - 1) * ((d - k + 1).factorial : ℝ) * ((k - 1).factorial : ℝ) := by
        rw [hessian_iterPDeriv_zero_entry, coeff_bivHomog, Fin.prod_univ_two]
        have e0 : (γ + Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 =
            d - k + 1 := by
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hγ0]; omega
        have e1 : (γ + Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 =
            k - 1 := by
          simp only [Finsupp.coe_add, Pi.add_apply,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, hγ1]
        rw [e0, e1, show d - k + 1 + (k - 1) = d by omega]
        simp only [↓reduceIte, mul_assoc]
      have hH01 : MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a)) 0 1 =
          a k * ((d - k).factorial : ℝ) * (k.factorial : ℝ) := by
        rw [hessian_iterPDeriv_zero_entry, coeff_bivHomog, Fin.prod_univ_two]
        have e0 : (γ + Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 =
            d - k := by
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, hγ0]; omega
        have e1 : (γ + Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 =
            k := by
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, hγ1]; omega
        rw [e0, e1, show d - k + k = d by omega]
        simp only [↓reduceIte, mul_assoc]
      have hH11 : MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a)) 1 1 =
          a (k + 1) * ((d - k - 1).factorial : ℝ) * ((k + 1).factorial : ℝ) := by
        rw [hessian_iterPDeriv_zero_entry, coeff_bivHomog, Fin.prod_univ_two]
        have e0 : (γ + Finsupp.single (1 : Fin 2) (1 : ℕ) + Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 =
            d - k - 1 := by
          simp only [Finsupp.coe_add, Pi.add_apply,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, hγ0]
        have e1 : (γ + Finsupp.single (1 : Fin 2) (1 : ℕ) + Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 =
            k + 1 := by
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hγ1]; omega
        rw [e0, e1, show d - k - 1 + (k + 1) = d by omega]
        simp only [↓reduceIte, mul_assoc]
      have hH00_nn : 0 ≤ MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a)) 0 0 := by
        rw [hH00]; exact mul_nonneg (mul_nonneg (hnn (k - 1) (by omega)) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      rw [hasAtMostOnePosEig_fin2_iff (hessian_isSymm _ 0) hH00_nn, hH00, hH01, hH11]
      have hf1 : ((d - k + 1).factorial : ℝ) =
          ((d - k + 1 : ℕ) : ℝ) * ((d - k : ℕ) : ℝ) * ((d - k - 1).factorial : ℝ) := by
        have h1 : (d - k + 1).factorial = (d - k + 1) * (d - k) * (d - k - 1).factorial := by
          have := factorial_add_two (d - k - 1)
          rwa [show d - k - 1 + 2 = d - k + 1 by omega,
            show d - k - 1 + 1 = d - k by omega] at this
        exact_mod_cast h1
      have hf2 : ((d - k).factorial : ℝ) = ((d - k : ℕ) : ℝ) * ((d - k - 1).factorial : ℝ) := by
        have h1 : (d - k).factorial = (d - k) * (d - k - 1).factorial := by
          have := Nat.factorial_succ (d - k - 1)
          rwa [show d - k - 1 + 1 = d - k by omega] at this
        exact_mod_cast h1
      have hf3 : ((k + 1).factorial : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (k : ℝ) * ((k - 1).factorial : ℝ) := by
        have h1 : (k + 1).factorial = (k + 1) * k * (k - 1).factorial := by
          have := factorial_add_two (k - 1)
          rwa [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at this
        exact_mod_cast h1
      have hf4 : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        have h1 : k.factorial = k * (k - 1).factorial := by
          have := Nat.factorial_succ (k - 1)
          rwa [show k - 1 + 1 = k by omega] at this
        exact_mod_cast h1
      rw [hf1, hf2, hf3, hf4]
      let C : ℝ := ((d - k - 1).factorial : ℝ) ^ 2 * ((k - 1).factorial : ℝ) ^ 2 *
        ((d - k : ℕ) : ℝ) * (k : ℝ)
      have hC_pos : 0 < C := by
        have h1 : (0 : ℝ) < ((d - k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have h2 : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have h3 : (0 : ℝ) < ((d - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h4 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      have hlhs : a (k - 1) * (((d - k + 1 : ℕ) : ℝ) * ((d - k : ℕ) : ℝ) *
            ((d - k - 1).factorial : ℝ)) * ((k - 1).factorial : ℝ) *
          (a (k + 1) * ((d - k - 1).factorial : ℝ) *
            (((k + 1 : ℕ) : ℝ) * (k : ℝ) * ((k - 1).factorial : ℝ))) =
          C * (((k + 1 : ℕ) : ℝ) * ((d - k + 1 : ℕ) : ℝ) * a (k - 1) * a (k + 1)) := by
        dsimp only [C]; ring
      have hrhs : (a k * (((d - k : ℕ) : ℝ) * ((d - k - 1).factorial : ℝ)) *
            ((k : ℝ) * ((k - 1).factorial : ℝ))) ^ 2 =
          C * ((k : ℝ) * ((d - k : ℕ) : ℝ) * a k ^ 2) := by
        dsimp only [C]; ring
      rw [hlhs, hrhs]
      exact mul_le_mul_iff_right₀ hC_pos
    constructor
    · intro hH k hk1 hkd
      let γ : Fin 2 →₀ ℕ := Finsupp.single 0 (d - k - 1) + Finsupp.single 1 (k - 1)
      have hγ0 : γ 0 = d - k - 1 := by
        simp only [γ, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
      have hγ1 : γ 1 = k - 1 := by
        simp only [γ, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
      have hsum : (∑ i : Fin 2, γ i) + 2 = d := by
        rw [Fin.sum_univ_two, hγ0, hγ1]; omega
      exact (hcalc γ k hγ1 hγ0 hk1 hkd).mp (hH γ hsum)
    · intro hulc γ hγ
      rw [Fin.sum_univ_two] at hγ
      exact (hcalc γ (γ 1 + 1) (by omega) (by omega) (by omega) (by omega)).mpr
        (hulc (γ 1 + 1) (by omega) (by omega))
  constructor
  · intro hL
    have hnn := hnn_iff.mp hL.2.1
    refine ⟨hnn, ?_, (hhess_iff hnn).mp hL.2.2.2⟩
    intro i k j hik hkj hjd hai haj
    have hstep_ind : ∀ m : ℕ, i + m ≤ j → 0 < a (i + m) := by
      intro m
      induction m with
      | zero => intro _; simpa only [add_zero] using hai
      | succ m ih =>
        intro hle
        by_cases heq : i + (m + 1) = j
        · rw [heq]; exact haj
        · have hprev : 0 < a (i + m) := ih (by omega)
          let α : Fin 2 →₀ ℕ := Finsupp.single 0 (d - (i + m)) + Finsupp.single 1 (i + m)
          let β : Fin 2 →₀ ℕ := Finsupp.single 0 (d - j) + Finsupp.single 1 j
          have hα0 : α 0 = d - (i + m) := by
            simp only [α, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
          have hα1 : α 1 = i + m := by
            simp only [α, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
          have hβ0 : β 0 = d - j := by
            simp only [β, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
          have hβ1 : β 1 = j := by
            simp only [β, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
          have hαsupp : α ∈ (bivHomog d a).support := by
            rw [MvPolynomial.mem_support_iff, coeff_bivHomog, hα0, hα1,
              show d - (i + m) + (i + m) = d by omega]
            simp only [↓reduceIte]; exact hprev.ne'
          have hβsupp : β ∈ (bivHomog d a).support := by
            rw [MvPolynomial.mem_support_iff, coeff_bivHomog, hβ0, hβ1,
              show d - j + j = d by omega]
            simp only [↓reduceIte]; exact haj.ne'
          obtain ⟨r, hr, hnext⟩ := hL.2.2.1 α hαsupp β hβsupp 0 (by omega)
          match r with
          | ⟨0, _⟩ =>
            change α 0 < β 0 at hr
            omega
          | ⟨1, _⟩ =>
            rw [MvPolynomial.mem_support_iff, coeff_bivHomog] at hnext
            have hn0 : (α - Finsupp.single (0 : Fin 2) (1 : ℕ) +
                Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = d - (i + (m + 1)) := by
              simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
                add_zero, hα0]
              omega
            have hn1 : (α - Finsupp.single (0 : Fin 2) (1 : ℕ) +
                Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = i + (m + 1) := by
              simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
                Nat.sub_zero, hα1]
              omega
            change (if (α - Finsupp.single (0 : Fin 2) (1 : ℕ) +
                Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 +
              (α - Finsupp.single (0 : Fin 2) (1 : ℕ) +
                Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = d then
              a ((α - Finsupp.single (0 : Fin 2) (1 : ℕ) +
                Finsupp.single (1 : Fin 2) (1 : ℕ)) 1) else 0) ≠ 0 at hnext
            rw [hn0, hn1, show d - (i + (m + 1)) + (i + (m + 1)) = d by omega] at hnext
            simp only [↓reduceIte] at hnext
            exact lt_of_le_of_ne (hnn _ (by omega)) (Ne.symm hnext)
    have h := hstep_ind (k - i) (by omega)
    rwa [Nat.add_sub_cancel' hik.le] at h
  · rintro ⟨hnn, hnozero, hulc⟩
    refine ⟨bivHomog_isHomogeneous d a, hnn_iff.mpr hnn, ?_, (hhess_iff hnn).mpr hulc⟩
    intro α hα β hβ r hr
    rw [MvPolynomial.mem_support_iff, coeff_bivHomog] at hα hβ
    split_ifs at hα with hdegα
    · split_ifs at hβ with hdegβ
      · have haα : 0 < a (α 1) := lt_of_le_of_ne (hnn (α 1) (by omega)) (Ne.symm hα)
        have haβ : 0 < a (β 1) := lt_of_le_of_ne (hnn (β 1) (by omega)) (Ne.symm hβ)
        match r with
        | ⟨0, _⟩ =>
          change β 0 < α 0 at hr
          refine ⟨1, by omega, ?_⟩
          rw [MvPolynomial.mem_support_iff, coeff_bivHomog]
          have hn0 : (α - Finsupp.single (0 : Fin 2) (1 : ℕ) +
              Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = α 0 - 1 := by
            simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              add_zero]
          have hn1 : (α - Finsupp.single (0 : Fin 2) (1 : ℕ) +
              Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = α 1 + 1 := by
            simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
              Nat.sub_zero]
          change (if (α - Finsupp.single (0 : Fin 2) (1 : ℕ) +
              Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 +
            (α - Finsupp.single (0 : Fin 2) (1 : ℕ) +
              Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = d then
            a ((α - Finsupp.single (0 : Fin 2) (1 : ℕ) +
              Finsupp.single (1 : Fin 2) (1 : ℕ)) 1) else 0) ≠ 0
          rw [hn0, hn1, show α 0 - 1 + (α 1 + 1) = d by omega]
          simp only [↓reduceIte]
          by_cases heq : α 1 + 1 = β 1
          · rw [heq]; exact haβ.ne'
          · exact (hnozero (α 1) (α 1 + 1) (β 1) (by omega) (by omega) (by omega) haα haβ).ne'
        | ⟨1, _⟩ =>
          change β 1 < α 1 at hr
          refine ⟨0, by omega, ?_⟩
          rw [MvPolynomial.mem_support_iff, coeff_bivHomog]
          have hn0 : (α - Finsupp.single (1 : Fin 2) (1 : ℕ) +
              Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = α 0 + 1 := by
            simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              Nat.sub_zero]
          have hn1 : (α - Finsupp.single (1 : Fin 2) (1 : ℕ) +
              Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = α 1 - 1 := by
            simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
              add_zero]
          change (if (α - Finsupp.single (1 : Fin 2) (1 : ℕ) +
              Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 +
            (α - Finsupp.single (1 : Fin 2) (1 : ℕ) +
              Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = d then
            a ((α - Finsupp.single (1 : Fin 2) (1 : ℕ) +
              Finsupp.single (0 : Fin 2) (1 : ℕ)) 1) else 0) ≠ 0
          rw [hn0, hn1, show α 0 + 1 + (α 1 - 1) = d by omega]
          simp only [↓reduceIte]
          by_cases heq : β 1 = α 1 - 1
          · rw [← heq]; exact haβ.ne'
          · exact (hnozero (β 1) (α 1 - 1) (α 1) (by omega) (by omega) (by omega) haβ haα).ne'
      · exact absurd rfl hβ
    · exact absurd rfl hα

private lemma bivHomog_mul_poly {d₁ d₂ : ℕ} {p q : Polynomial ℝ}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    bivHomog (d₁ + d₂) (p * q).coeff = bivHomog d₁ p.coeff * bivHomog d₂ q.coeff := by
  ext α
  rw [coeff_bivHomog, MvPolynomial.coeff_mul]
  by_cases hdeg : α 0 + α 1 = d₁ + d₂
  · simp only [hdeg, ↓reduceIte, Polynomial.coeff_mul]
    let f : ℕ × ℕ → (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) := fun y =>
      (Finsupp.single 0 (d₁ - y.1) + Finsupp.single 1 y.1,
        Finsupp.single 0 (d₂ - y.2) + Finsupp.single 1 y.2)
    let S := (Finset.antidiagonal (α 1)).filter (fun y => y.1 ≤ d₁ ∧ y.2 ≤ d₂)
    let T := (Finset.antidiagonal α).filter
      (fun x => x.1 0 + x.1 1 = d₁ ∧ x.2 0 + x.2 1 = d₂)
    have hS : ∑ y ∈ Finset.antidiagonal (α 1), p.coeff y.1 * q.coeff y.2 =
        ∑ y ∈ S, p.coeff y.1 * q.coeff y.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
      have hgt : d₁ < y.1 ∨ d₂ < y.2 := by
        by_contra hall; push Not at hall
        exact hnot (Finset.mem_filter.mpr ⟨hy, hall⟩)
      rcases hgt with hgt1 | hgt2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt1), zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hgt2), mul_zero]
    have hT : ∑ x ∈ Finset.antidiagonal α, (bivHomog d₁ p.coeff).coeff x.1 *
          (bivHomog d₂ q.coeff).coeff x.2 =
        ∑ x ∈ T, (bivHomog d₁ p.coeff).coeff x.1 * (bivHomog d₂ q.coeff).coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      rw [coeff_bivHomog, coeff_bivHomog]
      by_cases h1 : x.1 0 + x.1 1 = d₁
      · have h2 : ¬ x.2 0 + x.2 1 = d₂ := fun h2 => hnot (Finset.mem_filter.mpr ⟨hx, h1, h2⟩)
        simp only [h1, h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
    rw [hS, hT]
    refine Finset.sum_nbij' f (fun x => (x.1 1, x.2 1)) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨hyA, hy1, hy2⟩ := Finset.mem_filter.mp hy
      have hysum : y.1 + y.2 = α 1 := Finset.mem_antidiagonal.mp hyA
      refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, ?_, ?_⟩
      · refine fin2_ext ?_ ?_
        · simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]; omega
        · simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]; omega
      · simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]; omega
      · simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]; omega
    · intro x hx
      obtain ⟨hxA, hx1, hx2⟩ := Finset.mem_filter.mp hx
      have hadd : x.1 + x.2 = α := Finset.mem_antidiagonal.mp hxA
      have h1 : x.1 1 + x.2 1 = α 1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) hadd
      exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr h1, by omega, by omega⟩
    · intro y _
      ext
      · simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
      · simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
    · intro x hx
      obtain ⟨_, hx1, hx2⟩ := Finset.mem_filter.mp hx
      refine Prod.ext (fin2_ext ?_ ?_) (fin2_ext ?_ ?_)
      · simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]; omega
      · simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
      · simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]; omega
      · simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
    · intro y hy
      obtain ⟨_, hy1, hy2⟩ := Finset.mem_filter.mp hy
      rw [coeff_bivHomog, coeff_bivHomog]
      have h10 : (f y).1 0 = d₁ - y.1 := by
        simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
      have h11 : (f y).1 1 = y.1 := by
        simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
      have h20 : (f y).2 0 = d₂ - y.2 := by
        simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
      have h21 : (f y).2 1 = y.2 := by
        simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
      rw [h10, h11, h20, h21, Nat.sub_add_cancel hy1, Nat.sub_add_cancel hy2]
      simp only [↓reduceIte]
  · simp only [hdeg, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_bivHomog, coeff_bivHomog]
    have hadd : x.1 + x.2 = α := Finset.mem_antidiagonal.mp hx
    have h0 : x.1 0 + x.2 0 = α 0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) hadd
    have h1 : x.1 1 + x.2 1 = α 1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) hadd
    split_ifs with c1 c2
    · omega
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

/-- **Newton's Ultra-Log-Concavity Theorem** for real-rooted nonnegative univariate polynomials. -/
theorem newton_ultraLogConcave_of_splits {d : ℕ} {p : Polynomial ℝ}
    (hsplit : p.Splits) (hdeg : p.natDegree ≤ d) (hnn : ∀ k, 0 ≤ p.coeff k) :
    IsLorentzian d (bivHomog d p.coeff) ∧
      ∀ k, 1 ≤ k → k < d →
        ((k + 1 : ℕ) : ℝ) * ((d - k + 1 : ℕ) : ℝ) * p.coeff (k - 1) * p.coeff (k + 1) ≤
          (k : ℝ) * ((d - k : ℕ) : ℝ) * p.coeff k ^ 2 := by
  have hlor : IsLorentzian d (bivHomog d p.coeff) := by
    by_cases hp0 : p = 0
    · subst hp0
      have hb0 : bivHomog d (0 : Polynomial ℝ).coeff = 0 := by
        ext α; rw [coeff_bivHomog]
        simp only [ite_self, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      rw [hb0]; exact IsLorentzian.zero d
    · have hlc_pos : 0 < p.leadingCoeff :=
        lt_of_le_of_ne (hnn p.natDegree) (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hp0))
      have hroots_nonpos : ∀ r ∈ p.roots, r ≤ 0 := by
        intro r hr
        by_contra hpos
        push Not at hpos
        have heval0 : p.eval r = 0 := (Polynomial.mem_roots hp0).mp hr
        have heval_pos : 0 < p.eval r := by
          rw [Polynomial.eval_eq_sum_range]
          refine Finset.sum_pos' (fun k _ => mul_nonneg (hnn k) (pow_nonneg hpos.le k))
            ⟨p.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _),
              mul_pos hlc_pos (pow_pos hpos _)⟩
        linarith
      have hfac := hsplit.eq_prod_roots
      have hcard : p.roots.card = p.natDegree := by
        have h1 : (Polynomial.C p.leadingCoeff *
            (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod).natDegree =
            p.roots.card := by
          rw [Polynomial.natDegree_C_mul hlc_pos.ne',
            Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
        rw [← h1, ← hfac]
      have hprod_lor : ∀ (S : Multiset ℝ), (∀ r ∈ S, r ≤ 0) →
          IsLorentzian S.card
            (bivHomog S.card (S.map fun r => Polynomial.X - Polynomial.C r).prod.coeff) := by
        intro S
        induction S using Multiset.induction_on with
        | empty =>
          intro _
          simp only [Multiset.card_zero, Multiset.map_zero, Multiset.prod_zero]
          rw [isLorentzian_bivHomog_iff]
          refine ⟨fun k hk => ?_, fun i k j hik hkj hjd => by omega, fun k hk1 hkd => by omega⟩
          have hk0 : k = 0 := by omega
          subst hk0; simp only [Polynomial.coeff_one, ↓reduceIte, zero_le_one]
        | cons r S ih =>
          intro hS
          have hr : r ≤ 0 := hS r (Multiset.mem_cons_self r S)
          have hS' := ih fun x hx => hS x (Multiset.mem_cons_of_mem hx)
          rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, add_comm S.card 1]
          rw [bivHomog_mul_poly (d₁ := 1) (d₂ := S.card)
            (Polynomial.natDegree_X_sub_C r).le
            (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card (s := S)).le]
          have hlin : IsLorentzian 1 (bivHomog 1 (Polynomial.X - Polynomial.C r).coeff) := by
            rw [isLorentzian_bivHomog_iff]
            refine ⟨fun k hk => ?_, fun i k j hik hkj hjd => by omega, fun k hk1 hkd => by omega⟩
            have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl
            · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
                zero_sub]; linarith
            · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C_succ,
                sub_zero, zero_le_one]
          exact hlin.mul hS'
      have hC_lor : IsLorentzian 0 (bivHomog 0 (Polynomial.C p.leadingCoeff).coeff) := by
        rw [isLorentzian_bivHomog_iff]
        refine ⟨fun k hk => ?_, fun i k j hik hkj hjd => by omega, fun k hk1 hkd => by omega⟩
        have hk0 : k = 0 := by omega
        subst hk0; simp only [Polynomial.coeff_C_zero]; exact hlc_pos.le
      have hp_deg_lor : IsLorentzian p.natDegree (bivHomog p.natDegree p.coeff) := by
        have hfac_biv : bivHomog p.natDegree p.coeff =
            bivHomog 0 (Polynomial.C p.leadingCoeff).coeff *
              bivHomog p.roots.card
                (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod.coeff := by
          rw [← bivHomog_mul_poly (d₁ := 0) (d₂ := p.roots.card) (Polynomial.natDegree_C _).le
            (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card (s := p.roots)).le,
            zero_add, hcard, ← hfac]
        rw [hfac_biv, show p.natDegree = 0 + p.roots.card by omega]
        exact hC_lor.mul (hprod_lor p.roots hroots_nonpos)
      have hpad_lor : IsLorentzian (d - p.natDegree)
          (bivHomog (d - p.natDegree) (1 : Polynomial ℝ).coeff) := by
        rw [isLorentzian_bivHomog_iff]
        refine ⟨fun k _ => ?_, fun i k j hik hkj _ hai haj => ?_, fun k hk1 _ => ?_⟩
        · rw [Polynomial.coeff_one]; split_ifs <;> norm_num
        · have hj0 : ¬ j = 0 := by omega
          simp only [Polynomial.coeff_one, hj0, ↓reduceIte] at haj
          exact absurd haj (lt_irrefl 0)
        · have hk1ne : ¬ k + 1 = 0 := by omega
          simp only [Polynomial.coeff_one, hk1ne, ↓reduceIte, mul_zero]
          positivity
      have hpad_eq : bivHomog d p.coeff =
          bivHomog p.natDegree p.coeff * bivHomog (d - p.natDegree) (1 : Polynomial ℝ).coeff := by
        have h1 := bivHomog_mul_poly (d₁ := p.natDegree) (d₂ := d - p.natDegree) (p := p)
          (q := (1 : Polynomial ℝ)) le_rfl (by simp only [Polynomial.natDegree_one, Nat.zero_le])
        rw [mul_one, Nat.add_sub_cancel' hdeg] at h1
        exact h1
      rw [hpad_eq]
      have hd_eq : p.natDegree + (d - p.natDegree) = d := Nat.add_sub_cancel' hdeg
      simpa only [hd_eq] using hp_deg_lor.mul hpad_lor
  exact ⟨hlor, (isLorentzian_bivHomog_iff.mp hlor).2.2⟩

end Cslib.Lorentzian
