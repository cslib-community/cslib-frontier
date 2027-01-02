/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Multilinear.ProductSpace.Wolff
public import CslibFrontier.Foundations.Probability.Gaussian.Correlated
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.BooleanAnalysis.CentralLimit
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.MeasureTheory.Integral.MinkowskiIntegral
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensorization, Multilinear Moment Bounds, and Matching Gaussian Ensembles

General measure-space hypercontractivity, tensorization across independent ensembles, degree-`d`
and vector-valued multilinear `L^q` moment bounds, Gaussian hypercontractivity via the central
limit theorem, and Cholesky-free matching Gaussian ensembles for finite probability spaces,
following [MosselODonnellOleszkiewicz2010] (Section 3), [ODonnell2014] (Chapter 10),
[Mossel2010] (Section 3), and [Raghavendra2009Thesis] (Chapter 3).

## Main definitions

* `Cslib.Probability.ProductSpace.MeasureEnsemble`: orthonormal basis ensemble
  `{χ_0 = 1, χ_1, ..., χ_dim}` on an arbitrary probability space `(Ω, μ)`
  ([Mossel2010, Definition 3.2]).
* `Cslib.Probability.ProductSpace.MeasureEnsemble.IsHypercontractive`: single-coordinate
  `(p, q, η)`-hypercontractivity predicate ([Mossel2010, Definition 3.12]).
* `Cslib.Probability.ProductSpace.OrthonormalBasisEnsemble.toMeasureEnsemble`: canonical embedding
  of a finite-space `OrthonormalBasisEnsemble` as a `MeasureEnsemble`.
* `Cslib.Probability.ProductSpace.stdGaussianEnsemble`: standard `m`-dimensional Gaussian ensemble
  on `EuclideanSpace ℝ (Fin m)`.
* `Cslib.Probability.ProductSpace.matchingGaussianVec`,
  `Cslib.Probability.ProductSpace.matchingGaussian`,
  `Cslib.Probability.ProductSpace.OrthonormalBasisEnsemble.toMatchingGaussianEnsemble`:
  Cholesky-free matching Gaussian random variables and ensembles matching all first and second
  moments of a finite probability space.

## Main results

* `Cslib.Probability.ProductSpace.integral_toPMF_toMeasure`,
  `Cslib.Probability.ProductSpace.lintegral_toPMF_abs_rpow`,
  `Cslib.Probability.ProductSpace.prodDist_toPMF_toMeasure`: `MeasureTheory` bridges identifying
  `FinDist.toPMF.toMeasure` integration and product measures with `FinDist.expect` and `prodDist`.
* `Cslib.Probability.ProductSpace.lintegral_evalPoly_noise_le`: tensorization of
  `(p, q, η)`-hypercontractivity across independent `MeasureEnsemble`s
  ([Mossel2010, Proposition 3.14]).
* `Cslib.Probability.ProductSpace.finLpMean_noiseOp_le`: product-space Wolff
  `(2, q, η)`-hypercontractivity on finite product spaces for `2 ≤ q`
  ([Mossel2010, Proposition 3.14 & Theorem 3.17]).
* `Cslib.Probability.ProductSpace.integral_evalPoly_sq`: Parseval identity for multilinear
  polynomials on independent `MeasureEnsemble`s ([Mossel2010, Proposition 3.6]).
* `Cslib.Probability.ProductSpace.integral_abs_evalPoly_rpow_le`: degree-`d` `L^q` moment bound
  ([Mossel2010, Proposition 3.15]).
* `Cslib.Probability.ProductSpace.integral_prod_abs_evalPoly_pow_le`: vector-valued multilinear
  moment bound ([Mossel2010, Proposition 3.19]).
* `Cslib.Probability.ProductSpace.integral_abs_add_mul_gaussianReal_le`,
  `Cslib.Probability.ProductSpace.isHypercontractive_stdGaussianEnsemble`: 1D and multivariate
  Gaussian `(2, q, η)`-hypercontractivity ([Mossel2010, Theorem 3.16]).
* `Cslib.Probability.ProductSpace.hasGaussianLaw_matchingGaussian`,
  `Cslib.Probability.ProductSpace.integral_matchingGaussian`,
  `Cslib.Probability.ProductSpace.integral_matchingGaussian_mul`,
  `Cslib.Probability.ProductSpace.matchingGaussian_map_pair_eq_correlatedGaussian`,
  `OrthonormalBasisEnsemble.isHypercontractive_toMatchingGaussianEnsemble`: matching Gaussian
  moment/law agreements and hypercontractivity.

## References

* [E. Mossel, R. O'Donnell, and K. Oleszkiewicz, *Noise stability of functions with low
  influences: invariance and optimality*][MosselODonnellOleszkiewicz2010], Section 3
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Chapter 10
* [E. Mossel, *Gaussian Bounds for Noise Correlation of Functions*][Mossel2010], Section 3
  (Definitions 3.2, 3.12; Propositions 3.6, 3.14, 3.15, 3.19; Theorems 3.16, 3.17)
* [P. Raghavendra, *Approximating NP-Hard Problems: Efficient Algorithms and their
  Limits*][Raghavendra2009Thesis], Chapter 3 (Theorem 3.2)
* Builds on in-repo Minkowski integral inequality authored by Abdulrahman Diaa
  (`CslibFrontier.Foundations.MeasureTheory.Integral.MinkowskiIntegral`) and Gaussian/central
  limit theorem modules authored by Vincent Liew
  (`CslibFrontier.Foundations.BooleanAnalysis.CentralLimit`,
  `CslibFrontier.Foundations.Probability.Gaussian.Correlated`, and
  `CslibFrontier.Foundations.Probability.Gaussian.Moments`)
-/

public section

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped BigOperators BoundedContinuousFunction ENNReal RealInnerProductSpace

namespace Cslib.Probability.ProductSpace

/-! ### 1. Measure ensembles -/

/-- An orthonormal basis ensemble `{χ_0 = 1, χ_1, ..., χ_dim}` on an arbitrary probability space
`(Ω, μ)` ([Mossel2010, Definition 3.2]). -/
structure MeasureEnsemble (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Number of non-constant basis functions. -/
  dim : ℕ
  /-- The basis functions `χ_0, ..., χ_dim : Ω → ℝ`. -/
  basis : Fin (dim + 1) → Ω → ℝ
  /-- The zeroth basis function is identically `1`. -/
  basis_zero : ∀ ω, basis 0 ω = 1
  /-- Every basis function is measurable. -/
  measurable : ∀ j, Measurable (basis j)
  /-- Every basis function is square-integrable under `μ`. -/
  memLp_two : ∀ j, MemLp (basis j) 2 μ
  /-- Orthonormality under `μ`: `∫ χ_j χ_k dμ = δ_{j, k}`. -/
  orthonormal : ∀ j k, ∫ ω, basis j ω * basis k ω ∂μ = if j = k then 1 else 0

namespace MeasureEnsemble

/-- A `MeasureEnsemble` is `(p, q, η)`-hypercontractive if the single-coordinate noise operator
`c_0 + η ∑_{j ≠ 0} c_j χ_j` contracts `L^p(μ)` into `L^q(μ)` ([Mossel2010, Definition 3.12]). -/
@[expose] def IsHypercontractive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (E : MeasureEnsemble Ω μ) (p q η : ℝ) : Prop :=
  ∀ c : Fin (E.dim + 1) → ℝ,
    (∫⁻ ω, ENNReal.ofReal |c 0 + η * ∑ j : Fin E.dim, c j.succ * E.basis j.succ ω| ^ q ∂μ) ^
        q⁻¹ ≤
      (∫⁻ ω, ENNReal.ofReal |∑ j : Fin (E.dim + 1), c j * E.basis j ω| ^ p ∂μ) ^ p⁻¹

end MeasureEnsemble

/-- Bochner integration against `D.toPMF.toMeasure` coincides with `D.expect`. -/
theorem integral_toPMF_toMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (D : FinDist ℝ Ω) (f : Ω → ℝ) :
    ∫ ω, f ω ∂D.toPMF.toMeasure = D.expect f := by
  rw [integral_fintype .of_finite, FinDist.expect]
  refine sum_congr rfl fun ω _ => ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
    D.toPMF_apply_toReal, smul_eq_mul]

/-- Lebesgue integration of `|f| ^ q` against `D.toPMF.toMeasure` equals
`ENNReal.ofReal (D.expect fun ω => |f ω| ^ q)` for `0 ≤ q`. -/
theorem lintegral_toPMF_abs_rpow {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (D : FinDist ℝ Ω) {q : ℝ} (hq : 0 ≤ q) (f : Ω → ℝ) :
    ∫⁻ ω, ENNReal.ofReal |f ω| ^ q ∂D.toPMF.toMeasure =
      ENNReal.ofReal (D.expect fun ω => |f ω| ^ q) := by
  rw [lintegral_fintype, FinDist.expect,
    ENNReal.ofReal_sum_of_nonneg fun ω _ =>
      mul_nonneg (D.nonneg ω) (Real.rpow_nonneg (abs_nonneg _) _)]
  refine sum_congr rfl fun ω _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω), D.toPMF_apply,
    ENNReal.ofReal_mul (D.nonneg ω), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq, mul_comm]

/-- The discrete measure `(prodDist P).toPMF.toMeasure` equals the product measure
`Measure.pi fun i => (P i).dist.toPMF.toMeasure`. -/
theorem prodDist_toPMF_toMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, MeasurableSpace (Ω i)] [∀ i, DiscreteMeasurableSpace (Ω i)]
    (P : ∀ i, FiniteProbSpace (Ω i)) :
    (prodDist P).toPMF.toMeasure = Measure.pi fun i => (P i).dist.toPMF.toMeasure := by
  symm
  refine Measure.pi_eq fun s _ => ?_
  rw [PMF.toMeasure_apply_fintype]
  have h1 : (∑ x : ∀ i, Ω i, (Set.univ.pi s).indicator (fun y => (prodDist P).toPMF y) x) =
      ∑ x : ∀ i, Ω i, ∏ i, (s i).indicator (fun a => (P i).dist.toPMF a) (x i) := by
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, FinDist.toPMF_apply, prodDist_pmf,
        ENNReal.ofReal_prod_of_nonneg fun i _ => (P i).dist.nonneg (x i)]
      exact prod_congr rfl fun i _ => by
        rw [Set.indicator_of_mem (hx i (Set.mem_univ i)), FinDist.toPMF_apply]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact (prod_eq_zero (mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [h1, ← Fintype.prod_sum]
  exact prod_congr rfl fun i _ => by rw [PMF.toMeasure_apply_fintype]

/-- Every `OrthonormalBasisEnsemble P` induces a `MeasureEnsemble Ω P.dist.toPMF.toMeasure`. -/
@[expose] noncomputable def OrthonormalBasisEnsemble.toMeasureEnsemble {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {P : FiniteProbSpace Ω}
    (E : OrthonormalBasisEnsemble P) : MeasureEnsemble Ω P.dist.toPMF.toMeasure where
  dim := E.dim
  basis := E.basis
  basis_zero := E.basis_zero
  measurable _ := measurable_of_finite _
  memLp_two _ := MemLp.of_discrete
  orthonormal j k := by
    rw [integral_toPMF_toMeasure]
    exact E.orthonormal j k

@[simp, scoped grind =]
theorem OrthonormalBasisEnsemble.toMeasureEnsemble_dim {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {P : FiniteProbSpace Ω}
    (E : OrthonormalBasisEnsemble P) : E.toMeasureEnsemble.dim = E.dim := rfl

@[simp, scoped grind =]
theorem OrthonormalBasisEnsemble.toMeasureEnsemble_basis {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {P : FiniteProbSpace Ω}
    (E : OrthonormalBasisEnsemble P) (j : Fin (E.dim + 1)) (ω : Ω) :
    E.toMeasureEnsemble.basis j ω = E.basis j ω := rfl

/-- Wolff hypercontractivity in `MeasureEnsemble` form ([Mossel2010, Theorem 3.17]). -/
theorem OrthonormalBasisEnsemble.isHypercontractive_toMeasureEnsemble {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {P : FiniteProbSpace Ω}
    (E : OrthonormalBasisEnsemble P) {q α η : ℝ} (hq : 2 ≤ q) (hα0 : 0 < α)
    (hmin : α ≤ P.minAtom) (hη : |η| ≤ wolffEta q α) :
    E.toMeasureEnsemble.IsHypercontractive 2 q η := by
  change ∀ c : Fin (E.dim + 1) → ℝ,
    (∫⁻ ω, ENNReal.ofReal |c 0 + η * ∑ j : Fin E.dim, c j.succ * E.basis j.succ ω| ^ q
        ∂P.dist.toPMF.toMeasure) ^ q⁻¹ ≤
      (∫⁻ ω, ENNReal.ofReal |∑ j : Fin (E.dim + 1), c j * E.basis j ω| ^ (2 : ℝ)
        ∂P.dist.toPMF.toMeasure) ^ (2 : ℝ)⁻¹
  intro c
  let f : Ω → ℝ := fun ω => ∑ j : Fin (E.dim + 1), c j * E.basis j ω
  have hexp : P.dist.expect f = c 0 := by
    have h1 : P.dist.expect f = ∑ j : Fin (E.dim + 1), c j * P.dist.expect (E.basis j) := by
      simp only [f, P.dist.expect_sum, P.dist.expect_const_mul]
    rw [h1, Fin.sum_univ_succ]
    have hzero : ∑ j : Fin E.dim, c j.succ * P.dist.expect (E.basis j.succ) = 0 :=
      sum_eq_zero fun j _ => by rw [E.expect_basis_of_ne_zero (Fin.succ_ne_zero j), mul_zero]
    rw [hzero, add_zero, show E.basis 0 = fun _ => 1 from funext E.basis_zero,
      P.dist.expect_const, mul_one]
  have hTf (ω : Ω) : c 0 + η * ∑ j : Fin E.dim, c j.succ * E.basis j.succ ω =
      (1 - η) * P.dist.expect f + η * f ω := by
    rw [hexp]
    simp only [f, Fin.sum_univ_succ, E.basis_zero, mul_one]
    ring
  have hw := finLpMean_noiseOp_one_le P hq hα0 hmin hη f
  rw [finLpMean_of_ne_zero P.dist (by linarith : q ≠ 0),
    finLpMean_of_ne_zero P.dist two_ne_zero] at hw
  simp_rw [hTf, lintegral_toPMF_abs_rpow P.dist (by linarith : (0 : ℝ) ≤ q),
    lintegral_toPMF_abs_rpow P.dist zero_le_two]
  rw [ENNReal.ofReal_rpow_of_nonneg
      (P.dist.expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) q)
      (inv_nonneg.mpr (by linarith)),
    ENNReal.ofReal_rpow_of_nonneg
      (P.dist.expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) 2) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hw

/-! ### 2. Tensorization of hypercontractivity across independent ensembles -/

/-- Degree of a `Fin.cons` multi-index splits as `(if j = 0 then 0 else 1) + multiDeg τ`. -/
theorem multiDeg_cons {n : ℕ} {m : Fin (n + 1) → ℕ}
    (j : Fin (m 0 + 1)) (τ : ∀ i : Fin n, Fin (m i.succ + 1)) :
    multiDeg (Fin.cons (α := fun i => Fin (m i + 1)) j τ) =
      (if j = 0 then 0 else 1) + multiDeg τ := by
  simp only [multiDeg, multiSupport]
  have hcard := Finset.card_bij
    (s := (univ.filter fun i : Fin (n + 1) =>
      Fin.cons (α := fun i => Fin (m i + 1)) j τ i ≠ 0).erase 0)
    (t := univ.filter fun i : Fin n => τ i ≠ 0)
    (i := fun i hi => i.pred (mem_erase.mp hi).1)
    (fun i hi => mem_filter.mpr ⟨mem_univ _, by
      have hne := (mem_filter.mp (mem_erase.mp hi).2).2
      rwa [← Fin.succ_pred i (mem_erase.mp hi).1, Fin.cons_succ] at hne⟩)
    (fun i₁ h₁ i₂ h₂ heq => by
      have := congrArg Fin.succ heq
      rwa [Fin.succ_pred i₁ (mem_erase.mp h₁).1, Fin.succ_pred i₂ (mem_erase.mp h₂).1] at this)
    (fun k hk => ⟨k.succ, mem_erase.mpr ⟨Fin.succ_ne_zero k,
      mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hk).2⟩⟩, Fin.pred_succ k⟩)
  by_cases hj : j = 0
  · have h0 : (0 : Fin (n + 1)) ∉ univ.filter (fun i : Fin (n + 1) =>
        Fin.cons (α := fun i => Fin (m i + 1)) j τ i ≠ 0) := by simp [hj]
    rw [ite_eq_left hj, zero_add, ← hcard, erase_eq_of_notMem h0]
  · have h0 : (0 : Fin (n + 1)) ∈ univ.filter (fun i : Fin (n + 1) =>
        Fin.cons (α := fun i => Fin (m i + 1)) j τ i ≠ 0) := by simp [hj]
    rw [ite_eq_right hj, ← hcard, add_comm 1 _, card_erase_add_one h0]

/-- Splitting a noise-scaled multilinear polynomial along coordinate `0`. -/
theorem evalPoly_cons_split {n : ℕ} {m : Fin (n + 1) → ℕ}
    (coeff : (∀ i, Fin (m i + 1)) → ℝ) (v₀ : Fin (m 0 + 1) → ℝ)
    (v' : ∀ i : Fin n, Fin (m i.succ + 1) → ℝ) (r : ℝ) :
    evalPoly (fun σ => r ^ multiDeg σ * coeff σ)
        (Fin.cons (α := fun i => Fin (m i + 1) → ℝ) v₀ v') =
      ∑ j : Fin (m 0 + 1), (if j = 0 then (1 : ℝ) else r) *
        evalPoly (fun τ => r ^ multiDeg τ * coeff (Fin.cons j τ)) v' * v₀ j := by
  simp only [evalPoly, sum_mul, mul_sum]
  rw [← Equiv.sum_comp (Fin.consEquiv fun i => Fin (m i + 1)), Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun τ _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, multiDeg_cons, pow_add,
    Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> ring

/-- Single-coordinate hypercontractivity inequality applied along coordinate `0` of a multilinear
polynomial on `Fin (n + 1)`. -/
theorem evalPoly_cons_one_coord_le {n : ℕ}
    {Ω : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} (E : ∀ i, MeasureEnsemble (Ω i) (μ i))
    {p q η : ℝ} (hq0 : 0 < q) (hhyp0 : (E 0).IsHypercontractive p q η)
    (coeff : (∀ i, Fin ((E i).dim + 1)) → ℝ) (b : ∀ i : Fin n, Ω i.succ) :
    ∫⁻ a, ENNReal.ofReal |evalPoly (fun σ => η ^ multiDeg σ * coeff σ)
      (fun i j => (E i).basis j (Fin.cons a b i))| ^ q ∂μ 0 ≤
      (∫⁻ a, ENNReal.ofReal |evalPoly (fun τ => η ^ multiDeg τ *
        ∑ j, coeff (Fin.cons j τ) * (E 0).basis j a)
        (fun i k => (E i.succ).basis k (b i))| ^ p ∂μ 0) ^ (q / p) := by
  have hbas (a : Ω 0) :
      (fun i j => (E i).basis j (Fin.cons a b i)) =
        Fin.cons (α := fun i => Fin ((E i).dim + 1) → ℝ)
          (fun j => (E 0).basis j a) (fun i k => (E i.succ).basis k (b i)) :=
    funext fun i => by cases i using Fin.cases <;> rfl
  have hH_eq (a : Ω 0) :
      ∑ j : Fin ((E 0).dim + 1),
        evalPoly (fun τ => η ^ multiDeg τ * coeff (Fin.cons j τ))
          (fun i k => (E i.succ).basis k (b i)) * (E 0).basis j a =
      evalPoly (fun τ => η ^ multiDeg τ * ∑ j, coeff (Fin.cons j τ) * (E 0).basis j a)
        (fun i k => (E i.succ).basis k (b i)) := by
    simp only [evalPoly, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h1 := ENNReal.rpow_le_rpow (hhyp0 (fun j =>
    evalPoly (fun τ => η ^ multiDeg τ * coeff (Fin.cons j τ))
      (fun i k => (E i.succ).basis k (b i)))) hq0.le
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, inv_mul_eq_div] at h1
  have hrew (a : Ω 0) : evalPoly (fun σ => η ^ multiDeg σ * coeff σ)
      (fun i j => (E i).basis j (Fin.cons a b i)) =
      evalPoly (fun τ => η ^ multiDeg τ * coeff (Fin.cons 0 τ))
        (fun i k => (E i.succ).basis k (b i)) +
        η * ∑ j : Fin (E 0).dim, evalPoly (fun τ => η ^ multiDeg τ * coeff (Fin.cons j.succ τ))
          (fun i k => (E i.succ).basis k (b i)) * (E 0).basis j.succ a := by
    rw [hbas a, evalPoly_cons_split, Fin.sum_univ_succ]
    simp only [↓reduceIte, one_mul, (E 0).basis_zero, mul_one, Fin.succ_ne_zero, mul_sum]
    exact congrArg _ (sum_congr rfl fun _ _ => by ring)
  simpa only [hrew, hH_eq] using h1

/-- Evaluating a multilinear polynomial along `Fin.cons` folds coordinate `0` into the remaining
coefficients. -/
theorem evalPoly_cons_eq {n : ℕ} {m : Fin (n + 1) → ℕ}
    (coeff : (∀ i, Fin (m i + 1)) → ℝ) (v₀ : Fin (m 0 + 1) → ℝ)
    (v' : ∀ i : Fin n, Fin (m i.succ + 1) → ℝ) :
    evalPoly coeff (Fin.cons (α := fun i => Fin (m i + 1) → ℝ) v₀ v') =
      evalPoly (fun τ => ∑ j, coeff (Fin.cons j τ) * v₀ j) v' := by
  have h1 := evalPoly_cons_split coeff v₀ v' 1
  simp only [one_pow, one_mul, ite_self, evalPoly, sum_mul, mul_sum] at h1 ⊢
  rw [h1, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Splitting a product `lintegral` on `Fin (n + 1)` into coordinate `0` and the tail `Fin n`. -/
private theorem lintegral_pi_cons_swap {n : ℕ}
    {Ω : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {g : (∀ i : Fin (n + 1), Ω i) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂Measure.pi μ =
      ∫⁻ b, ∫⁻ a, g (Fin.cons a b) ∂μ 0 ∂Measure.pi fun i => μ i.succ) ∧
    (∫⁻ x, g x ∂Measure.pi μ =
      ∫⁻ a, ∫⁻ b, g (Fin.cons a b) ∂(Measure.pi fun i => μ i.succ) ∂μ 0) := by
  have hcons_eq : (fun y : Ω 0 × (∀ i : Fin n, Ω i.succ) => Fin.cons y.1 y.2) =
      (MeasurableEquiv.piFinSuccAbove (fun i => Ω i) 0).symm :=
    funext fun y => funext fun i => by cases i using Fin.cases <;> rfl
  have hcons_m : Measurable (fun y : Ω 0 × (∀ i : Fin n, Ω i.succ) => Fin.cons y.1 y.2) := by
    rw [hcons_eq]
    exact (MeasurableEquiv.piFinSuccAbove (fun i => Ω i) 0).symm.measurable
  have hprod : ∫⁻ x, g x ∂Measure.pi μ =
      ∫⁻ y : Ω 0 × (∀ i : Fin n, Ω i.succ),
        g (Fin.cons y.1 y.2) ∂((μ 0).prod (Measure.pi fun i => μ i.succ)) := by
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    exact lintegral_congr fun y => congrArg g (congrFun hcons_eq y).symm
  exact ⟨hprod.trans (lintegral_prod_symm _ (hg.comp hcons_m).aemeasurable),
    hprod.trans (lintegral_prod _ (hg.comp hcons_m).aemeasurable)⟩

/-- Inductive step of hypercontractivity tensorization from `n` to `n + 1` coordinates. -/
private theorem lintegral_evalPoly_noise_le_fin_step {n : ℕ}
    {Ω : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    (E : ∀ i, MeasureEnsemble (Ω i) (μ i))
    {p q η : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hhyp0 : (E 0).IsHypercontractive p q η)
    (ih : ∀ c : (∀ i : Fin n, Fin ((E i.succ).dim + 1)) → ℝ,
      (∫⁻ b, ENNReal.ofReal |evalPoly (fun τ => η ^ multiDeg τ * c τ)
        (fun i k => (E i.succ).basis k (b i))| ^ q ∂Measure.pi fun i => μ i.succ) ^ q⁻¹ ≤
      (∫⁻ b, ENNReal.ofReal |evalPoly c (fun i k => (E i.succ).basis k (b i))| ^ p
        ∂Measure.pi fun i => μ i.succ) ^ p⁻¹)
    (coeff : (∀ i, Fin ((E i).dim + 1)) → ℝ) :
    (∫⁻ x, ENNReal.ofReal
      |evalPoly (fun σ => η ^ multiDeg σ * coeff σ) (fun i j => (E i).basis j (x i))| ^ q
        ∂Measure.pi μ) ^ q⁻¹ ≤
    (∫⁻ x, ENNReal.ofReal
      |evalPoly coeff (fun i j => (E i).basis j (x i))| ^ p ∂Measure.pi μ) ^ p⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hmeas_p (c : (∀ i, Fin ((E i).dim + 1)) → ℝ) (r : ℝ) :
      Measurable (fun x : ∀ i, Ω i =>
        ENNReal.ofReal |evalPoly c (fun i j => (E i).basis j (x i))| ^ r) := by
    dsimp only [evalPoly]
    refine (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ?_)).pow_const r
    exact Finset.measurable_sum univ fun σ _ => measurable_const.mul
      (Finset.measurable_prod univ fun i _ => ((E i).measurable (σ i)).comp (measurable_pi_apply i))
  let H (b : ∀ i : Fin n, Ω i.succ) (a : Ω 0) : ℝ :=
    evalPoly (fun τ => η ^ multiDeg τ * ∑ j, coeff (Fin.cons j τ) * (E 0).basis j a)
      (fun i k => (E i.succ).basis k (b i))
  have hmeas_H : Measurable (Function.uncurry fun a b => ENNReal.ofReal |H b a| ^ p) := by
    dsimp only [Function.uncurry, H, evalPoly]
    refine (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ?_)).pow_const p
    refine Finset.measurable_sum univ fun τ _ => Measurable.mul ?_ ?_
    · exact measurable_const.mul (Finset.measurable_sum univ fun j _ =>
        measurable_const.mul (((E 0).measurable j).comp measurable_fst))
    · exact (Finset.measurable_prod univ fun i _ =>
        ((E i.succ).measurable (τ i)).comp (measurable_pi_apply i)).comp measurable_snd
  let μ' := Measure.pi fun i : Fin n => μ i.succ
  have hmink := Cslib.ForMathlib.MeasureTheory.lintegral_rpow_lintegral_le_lintegral_lintegral_rpow
    (μ := μ 0) (ν := μ') (F := fun a b => ENNReal.ofReal |H b a| ^ p)
    ((one_le_div hp0).mpr hpq) hmeas_H.aemeasurable
  rw [one_div] at hmink
  rw [(lintegral_pi_cons_swap (μ := μ) (hmeas_p (fun σ => η ^ multiDeg σ * coeff σ) q)).1,
    (lintegral_pi_cons_swap (μ := μ) (hmeas_p coeff p)).2]
  calc (∫⁻ b, ∫⁻ a, ENNReal.ofReal |evalPoly (fun σ => η ^ multiDeg σ * coeff σ)
        (fun i j => (E i).basis j (Fin.cons a b i))| ^ q ∂μ 0 ∂μ') ^ q⁻¹
      ≤ (∫⁻ b, (∫⁻ a, ENNReal.ofReal |H b a| ^ p ∂μ 0) ^ (q / p) ∂μ') ^ q⁻¹ :=
        ENNReal.rpow_le_rpow
          (lintegral_mono fun b => evalPoly_cons_one_coord_le E hq0 hhyp0 coeff b)
          (inv_nonneg.mpr hq0.le)
    _ = ((∫⁻ b, (∫⁻ a, ENNReal.ofReal |H b a| ^ p ∂μ 0) ^ (q / p) ∂μ') ^ (q / p)⁻¹) ^ p⁻¹ := by
        rw [← ENNReal.rpow_mul, inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ hp0.ne', one_div]
    _ ≤ (∫⁻ a, (∫⁻ b, (ENNReal.ofReal |H b a| ^ p) ^ (q / p) ∂μ') ^ (q / p)⁻¹ ∂μ 0) ^ p⁻¹ :=
        ENNReal.rpow_le_rpow hmink (inv_nonneg.mpr hp0.le)
    _ ≤ (∫⁻ a, ∫⁻ b, ENNReal.ofReal
          |evalPoly coeff (fun i j => (E i).basis j (Fin.cons a b i))| ^ p ∂μ' ∂μ 0) ^ p⁻¹ := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun a => ?_) (inv_nonneg.mpr hp0.le)
        have hpow1 (b : ∀ i : Fin n, Ω i.succ) :
            (ENNReal.ofReal |H b a| ^ p) ^ (q / p) = ENNReal.ofReal |H b a| ^ q := by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp0.ne']
        have hP (b : ∀ i : Fin n, Ω i.succ) :
            evalPoly coeff (fun i j => (E i).basis j (Fin.cons a b i)) =
              evalPoly (fun τ => ∑ j, coeff (Fin.cons j τ) * (E 0).basis j a)
                (fun i k => (E i.succ).basis k (b i)) := by
          rw [show (fun i j => (E i).basis j (Fin.cons a b i)) =
              Fin.cons (α := fun i => Fin ((E i).dim + 1) → ℝ)
                (fun j => (E 0).basis j a) (fun i k => (E i.succ).basis k (b i)) from
            funext fun i => by cases i using Fin.cases <;> rfl]
          exact evalPoly_cons_eq coeff _ _
        simp_rw [hpow1, hP]
        dsimp only [H]
        have hih := ENNReal.rpow_le_rpow
          (ih (fun τ => ∑ j, coeff (Fin.cons j τ) * (E 0).basis j a)) hp0.le
        rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one,
          inv_mul_eq_div, ← inv_div] at hih

/-- Tensorization on `Fin n` coordinates for independent `MeasureEnsemble`s. -/
private theorem lintegral_evalPoly_noise_le_fin {n : ℕ}
    {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    (E : ∀ i, MeasureEnsemble (Ω i) (μ i))
    {p q η : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hhyp : ∀ i, (E i).IsHypercontractive p q η)
    (coeff : (∀ i, Fin ((E i).dim + 1)) → ℝ) :
    (∫⁻ x, ENNReal.ofReal
      |evalPoly (fun σ => η ^ multiDeg σ * coeff σ) (fun i j => (E i).basis j (x i))| ^ q
        ∂Measure.pi μ) ^ q⁻¹ ≤
    (∫⁻ x, ENNReal.ofReal
      |evalPoly coeff (fun i j => (E i).basis j (x i))| ^ p ∂Measure.pi μ) ^ p⁻¹ := by
  induction n with
  | zero =>
    simp [evalPoly, multiDeg, multiSupport, ← ENNReal.rpow_mul,
      mul_inv_cancel₀ (by linarith : q ≠ 0), mul_inv_cancel₀ (by linarith : p ≠ 0)]
  | succ n ih =>
    exact lintegral_evalPoly_noise_le_fin_step E hp hpq (hhyp 0)
      (fun c => ih (fun i => E i.succ) (fun i => hhyp i.succ) c) coeff

/-- **Tensorization of hypercontractivity for independent `MeasureEnsemble`s**
([Mossel2010, Proposition 3.14]). -/
theorem lintegral_evalPoly_noise_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    (E : ∀ i, MeasureEnsemble (Ω i) (μ i))
    {p q η : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hhyp : ∀ i, (E i).IsHypercontractive p q η)
    (coeff : (∀ i, Fin ((E i).dim + 1)) → ℝ) :
    (∫⁻ x, ENNReal.ofReal
      |evalPoly (fun σ => η ^ multiDeg σ * coeff σ) (fun i j => (E i).basis j (x i))| ^ q
        ∂Measure.pi μ) ^ q⁻¹ ≤
    (∫⁻ x, ENNReal.ofReal
      |evalPoly coeff (fun i j => (E i).basis j (x i))| ^ p ∂Measure.pi μ) ^ p⁻¹ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let mp := measurePreserving_piCongrLeft μ e
  let E' : ∀ k : Fin (Fintype.card ι), MeasureEnsemble (Ω (e k)) (μ (e k)) := fun k => E (e k)
  let σE : (∀ k, Fin ((E' k).dim + 1)) ≃ (∀ i, Fin ((E i).dim + 1)) :=
    Equiv.piCongrLeft (fun i => Fin ((E i).dim + 1)) e
  let coeff' (τ : ∀ k, Fin ((E' k).dim + 1)) : ℝ := coeff (σE τ)
  have hdeg (τ : ∀ k, Fin ((E' k).dim + 1)) : multiDeg (σE τ) = multiDeg τ :=
    Finset.card_bij (fun i _ => e.symm i)
      (fun i hi => mem_filter.mpr ⟨mem_univ _, by
        have h := (mem_filter.mp hi).2
        rw [← e.apply_symm_apply i] at h
        simpa [σE, Equiv.piCongrLeft_apply_apply] using h⟩)
      (fun _ _ _ _ h => e.symm.injective h)
      (fun k hk => ⟨e k, mem_filter.mpr ⟨mem_univ _, by
        simpa [σE, Equiv.piCongrLeft_apply_apply] using (mem_filter.mp hk).2⟩,
        e.symm_apply_apply k⟩)
  have hre (c : (∀ i, Fin ((E i).dim + 1)) → ℝ) (r : ℝ) :
      (∫⁻ x, ENNReal.ofReal |evalPoly c (fun i j => (E i).basis j (x i))| ^ r ∂Measure.pi μ) =
        ∫⁻ y, ENNReal.ofReal |evalPoly (fun τ => c (σE τ)) (fun k j => (E' k).basis j (y k))| ^ r
          ∂Measure.pi (fun k => μ (e k)) := by
    rw [← mp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    refine lintegral_congr fun y => congrArg (fun t => ENNReal.ofReal |t| ^ r) ?_
    simp only [evalPoly]
    rw [← Equiv.sum_comp σE]
    refine sum_congr rfl fun τ _ => congrArg (c (σE τ) * ·) ?_
    rw [← Equiv.prod_comp e]
    exact prod_congr rfl fun k _ => by
      simp [E', σE, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [hre _ q, hre _ p]
  simpa only [hdeg] using lintegral_evalPoly_noise_le_fin E' hp hpq (fun k => hhyp (e k)) coeff'

/-- **Product-space Wolff `(2, q, η)`-hypercontractivity** on any finite product space with
`α ≤ (P i).minAtom` for all `i`: `‖T_η f‖_q ≤ ‖f‖_2` for `2 ≤ q`, `0 < α`, and
`|η| ≤ wolffEta q α` ([Mossel2010, Proposition 3.14 & Theorem 3.17]). -/
theorem finLpMean_noiseOp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (P : ∀ i, FiniteProbSpace (Ω i)) {q α η : ℝ} (hq : 2 ≤ q) (hα0 : 0 < α)
    (hmin : ∀ i, α ≤ (P i).minAtom) (hη : |η| ≤ wolffEta q α) (f : (∀ i, Ω i) → ℝ) :
    finLpMean (prodDist P) q (noiseOp (fun i => (P i).dist) η f) ≤
      finLpMean (prodDist P) 2 f := by
  let _ : ∀ i, MeasurableSpace (Ω i) := fun _ => ⊤
  have _ : ∀ i, DiscreteMeasurableSpace (Ω i) := fun _ => ⟨fun _ => trivial⟩
  let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
  have hten := lintegral_evalPoly_noise_le (fun i => (E i).toMeasureEnsemble)
    (by norm_num : (1 : ℝ) ≤ 2) hq
    (fun i => (E i).isHypercontractive_toMeasureEnsemble hq hα0 (hmin i) hη)
    (fourierCoeff E f)
  have hLHS (x : ∀ i, Ω i) :
      evalPoly (fun σ => η ^ multiDeg σ * fourierCoeff E f σ)
        (fun i j => (E i).basis j (x i)) = noiseOp (fun i => (P i).dist) η f x := by
    rw [show (fun σ => η ^ multiDeg σ * fourierCoeff E f σ) =
      fourierCoeff E (noiseOp (fun i => (P i).dist) η f) from
        funext fun σ => (fourierCoeff_noiseOp E η f σ).symm]
    exact evalPoly_fourierCoeff E (noiseOp (fun i => (P i).dist) η f) x
  have hRHS (x : ∀ i, Ω i) :
      evalPoly (fourierCoeff E f) (fun i j => (E i).basis j (x i)) = f x :=
    evalPoly_fourierCoeff E f x
  have hpi : Measure.pi (fun i => (P i).dist.toPMF.toMeasure) = (prodDist P).toPMF.toMeasure :=
    (prodDist_toPMF_toMeasure P).symm
  change (∫⁻ x, ENNReal.ofReal
      |evalPoly (fun σ => η ^ multiDeg σ * fourierCoeff E f σ)
        (fun i j => (E i).basis j (x i))| ^ q
      ∂Measure.pi fun i => (P i).dist.toPMF.toMeasure) ^ q⁻¹ ≤
    (∫⁻ x, ENNReal.ofReal
      |evalPoly (fourierCoeff E f) (fun i j => (E i).basis j (x i))| ^ (2 : ℝ)
        ∂Measure.pi fun i => (P i).dist.toPMF.toMeasure) ^ (2 : ℝ)⁻¹ at hten
  simp_rw [hLHS, hRHS, hpi, lintegral_toPMF_abs_rpow (prodDist P) (by linarith : (0 : ℝ) ≤ q),
    lintegral_toPMF_abs_rpow (prodDist P) zero_le_two] at hten
  rw [ENNReal.ofReal_rpow_of_nonneg
      ((prodDist P).expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) q)
      (inv_nonneg.mpr (by linarith)),
    ENNReal.ofReal_rpow_of_nonneg
      ((prodDist P).expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) 2) (by positivity)]
    at hten
  rw [finLpMean_of_ne_zero (prodDist P) (by linarith : q ≠ 0),
    finLpMean_of_ne_zero (prodDist P) two_ne_zero]
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
    ((prodDist P).expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) 2) _)).mp hten

/-! ### 3. Parseval, degree-`d` `L^q` bounds, and vector-valued moment bounds -/

/-- Parseval identity for multilinear polynomials on independent `MeasureEnsemble`s. -/
theorem integral_evalPoly_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    (E : ∀ i, MeasureEnsemble (Ω i) (μ i))
    (coeff : (∀ i, Fin ((E i).dim + 1)) → ℝ) :
    ∫ x, evalPoly coeff (fun i j => (E i).basis j (x i)) ^ 2 ∂Measure.pi μ =
      ∑ σ, coeff σ ^ 2 := by
  have hint (σ τ : ∀ i, Fin ((E i).dim + 1)) :
      Integrable (fun x : ∀ i, Ω i => ∏ i, ((E i).basis (σ i) (x i) * (E i).basis (τ i) (x i)))
        (Measure.pi μ) :=
    Integrable.fintype_prod_dep fun i =>
      ((E i).memLp_two (σ i)).integrable_mul ((E i).memLp_two (τ i))
  have horth (σ τ : ∀ i, Fin ((E i).dim + 1)) :
      ∫ x, (∏ i, (E i).basis (σ i) (x i)) * (∏ i, (E i).basis (τ i) (x i)) ∂Measure.pi μ =
        if σ = τ then 1 else 0 := by
    simp_rw [← prod_mul_distrib]
    rw [integral_fintype_prod_eq_prod (f := fun i z => (E i).basis (σ i) z * (E i).basis (τ i) z)]
    simp_rw [fun i => (E i).orthonormal (σ i) (τ i)]
    by_cases h : σ = τ
    · subst h
      simp
    · rw [ite_eq_right h]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i₀) (ite_eq_right hi₀)
  have hsq : (fun x : ∀ i, Ω i => evalPoly coeff (fun i j => (E i).basis j (x i)) ^ 2) =
      fun x => ∑ σ, ∑ τ, (coeff σ * coeff τ) *
        ((∏ i, (E i).basis (σ i) (x i)) * (∏ i, (E i).basis (τ i) (x i))) := funext fun _ => by
    simp only [evalPoly, sq, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hsq, integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => by
    simpa [← prod_mul_distrib] using (hint σ τ).const_mul (coeff σ * coeff τ)]
  refine sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ fun τ _ => by
    simpa [← prod_mul_distrib] using (hint σ τ).const_mul (coeff σ * coeff τ)]
  simp_rw [integral_const_mul, horth, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single σ (fun _ _ h => by simp [Ne.symm h]) (fun h => absurd (mem_univ σ) h)]
  simp [sq]

/-- `L^q` integrability and rescaled Parseval bound for multilinear polynomials on
`(2, q, η)`-hypercontractive independent `MeasureEnsemble`s. -/
theorem integrable_and_integral_abs_evalPoly_rpow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    (E : ∀ i, MeasureEnsemble (Ω i) (μ i))
    {q η : ℝ} (hq : 2 ≤ q) (hη0 : 0 < η)
    (hhyp : ∀ i, (E i).IsHypercontractive 2 q η)
    (coeff : (∀ i, Fin ((E i).dim + 1)) → ℝ) :
    let c' : (∀ i, Fin ((E i).dim + 1)) → ℝ := fun σ => (η ^ multiDeg σ)⁻¹ * coeff σ
    Integrable (fun x => |evalPoly coeff (fun i j => (E i).basis j (x i))| ^ q) (Measure.pi μ) ∧
      ∫ x, |evalPoly coeff (fun i j => (E i).basis j (x i))| ^ q ∂Measure.pi μ ≤
        (∑ σ, c' σ ^ 2) ^ (q / 2) := by
  intro c'
  have hq0 : 0 < q := by linarith
  have hcan (σ : ∀ i, Fin ((E i).dim + 1)) : η ^ multiDeg σ * c' σ = coeff σ := by
    simp [c', mul_inv_cancel_left₀ (pow_pos hη0 _).ne']
  have hten := lintegral_evalPoly_noise_le E (by norm_num : (1 : ℝ) ≤ 2) hq hhyp c'
  simp_rw [hcan] at hten
  have hmeas : Measurable (fun x : ∀ i, Ω i => evalPoly coeff (fun i j => (E i).basis j (x i))) :=
    Finset.measurable_sum _ fun σ _ => measurable_const.mul
      (Finset.measurable_prod _ fun i _ => ((E i).measurable (σ i)).comp (measurable_pi_apply i))
  have hint_sq : Integrable (fun x => evalPoly c' (fun i j => (E i).basis j (x i)) ^ 2)
      (Measure.pi μ) := by
    have hsq : (fun x : ∀ i, Ω i => evalPoly c' (fun i j => (E i).basis j (x i)) ^ 2) =
        fun x => ∑ σ, ∑ τ, (c' σ * c' τ) *
          ∏ i, ((E i).basis (σ i) (x i) * (E i).basis (τ i) (x i)) := funext fun _ => by
      simp only [evalPoly, sq, sum_mul, mul_sum, prod_mul_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [hsq]
    exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ =>
      (Integrable.fintype_prod_dep fun i =>
        ((E i).memLp_two (σ i)).integrable_mul ((E i).memLp_two (τ i))).const_mul _
  have hL2 : ∫⁻ x, ENNReal.ofReal |evalPoly c' (fun i j => (E i).basis j (x i))| ^ (2 : ℝ)
      ∂Measure.pi μ = ENNReal.ofReal (∑ σ, c' σ ^ 2) := by
    have hrew (x : ∀ i, Ω i) :
        ENNReal.ofReal |evalPoly c' (fun i j => (E i).basis j (x i))| ^ (2 : ℝ) =
          ENNReal.ofReal (evalPoly c' (fun i j => (E i).basis j (x i)) ^ 2) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
    simp_rw [hrew]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ => sq_nonneg _),
      integral_evalPoly_sq E c']
  rw [hL2] at hten
  have hLq_lint : ∫⁻ x, ENNReal.ofReal |evalPoly coeff (fun i j => (E i).basis j (x i))| ^ q
      ∂Measure.pi μ ≤ ENNReal.ofReal ((∑ σ, c' σ ^ 2) ^ (q / 2)) := by
    have hpow := ENNReal.rpow_le_rpow hten hq0.le
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
      inv_mul_eq_div,
      ENNReal.ofReal_rpow_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)] at hpow
  have hrew_q (x : ∀ i, Ω i) :
      ENNReal.ofReal (|evalPoly coeff (fun i j => (E i).basis j (x i))| ^ q) =
        ENNReal.ofReal |evalPoly coeff (fun i j => (E i).basis j (x i))| ^ q :=
    (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le).symm
  have hint_q : Integrable (fun x => |evalPoly coeff (fun i j => (E i).basis j (x i))| ^ q)
      (Measure.pi μ) := by
    refine ⟨((Real.continuous_rpow_const hq0.le).measurable.comp
      (continuous_abs.measurable.comp hmeas)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) q)]
    simp_rw [hrew_q]
    exact lt_of_le_of_lt hLq_lint ENNReal.ofReal_lt_top
  refine ⟨hint_q, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _),
    ofReal_integral_eq_lintegral_ofReal hint_q
      (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) q)]
  simpa only [hrew_q] using hLq_lint

/-- **Degree-`d` `L^q` moment bound** ([Mossel2010, Proposition 3.15]): for a degree-`≤ d`
multilinear polynomial on `(2, q, η)`-hypercontractive independent `MeasureEnsemble`s
(`2 ≤ q`, `0 < η ≤ 1`),
`∫ |P(E · x)|^q ≤ (η ^ (-d) * √(∑ σ, coeff σ ^ 2)) ^ q`. -/
theorem integral_abs_evalPoly_rpow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    (E : ∀ i, MeasureEnsemble (Ω i) (μ i))
    {q η : ℝ} (hq : 2 ≤ q) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hhyp : ∀ i, (E i).IsHypercontractive 2 q η)
    {d : ℕ} {coeff : (∀ i, Fin ((E i).dim + 1)) → ℝ}
    (hdeg : ∀ σ, d < multiDeg σ → coeff σ = 0) :
    ∫ x, |evalPoly coeff (fun i j => (E i).basis j (x i))| ^ q ∂Measure.pi μ ≤
      (η ^ (-(d : ℝ)) * √(∑ σ, coeff σ ^ 2)) ^ q := by
  have hcore := (integrable_and_integral_abs_evalPoly_rpow_le E hq hη0 hhyp coeff).2
  have hsum_le : ∑ σ, ((η ^ multiDeg σ)⁻¹ * coeff σ) ^ 2 ≤
      (η ^ (-(d : ℝ)) * √(∑ σ, coeff σ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), mul_sum]
    refine sum_le_sum fun σ _ => ?_
    by_cases hd : multiDeg σ ≤ d
    · rw [mul_pow, inv_pow, Real.rpow_neg hη0.le, Real.rpow_natCast, inv_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← pow_mul, ← pow_mul]
      exact inv_anti₀ (pow_pos hη0 _) (pow_le_pow_of_le_one hη0.le hη1 (Nat.mul_le_mul_right 2 hd))
    · simp [hdeg σ (not_le.mp hd)]
  refine hcore.trans ((Real.rpow_le_rpow (sum_nonneg fun _ _ => sq_nonneg _) hsum_le
    (by positivity : 0 ≤ q / 2)).trans_eq ?_)
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- Pointwise weighted AM-GM bound splitting `∏ j, |a j| ^ α j` into normalized `q`-th powers. -/
theorem prod_abs_pow_le_weighted_sum {k q : ℕ} (hq : 0 < q) (a s : Fin k → ℝ)
    (α : Fin k → ℕ) (hα : ∑ j, α j = q) (hspos : ∀ j, α j ≠ 0 → 0 < s j) :
    ∏ j, |a j| ^ α j ≤
      (∏ j, s j ^ α j) * ∑ j, ((α j : ℝ) / q) * (if α j = 0 then 0 else |a j| / s j) ^ q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let w (j : Fin k) : ℝ := (α j : ℝ) / q
  let g (j : Fin k) : ℝ := if α j = 0 then 0 else |a j| / s j
  have hw_nn : ∀ j ∈ (univ : Finset (Fin k)), 0 ≤ w j := fun _ _ => by positivity
  have hw_sum : ∑ j : Fin k, w j = 1 := by
    simp only [w, ← sum_div, ← Nat.cast_sum, hα, div_self hq_pos.ne']
  have hfac : ∏ j, |a j| ^ α j = (∏ j, s j ^ α j) * ∏ j, (g j ^ q) ^ w j := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : α j = 0
    · simp [hj, w]
    · have hqw : (q : ℝ) * w j = (α j : ℝ) := by
        simp only [w]
        field_simp [hq_pos.ne']
      simp only [g, ite_eq_right hj]
      rw [← Real.rpow_natCast (|a j| / s j) q,
        ← Real.rpow_mul (div_nonneg (abs_nonneg _) (hspos j hj).le), hqw,
        Real.rpow_natCast, div_pow, mul_div_cancel₀ _ (pow_pos (hspos j hj) _).ne']
  rw [hfac]
  exact mul_le_mul_of_nonneg_left
    (Real.geom_mean_le_arith_mean_weighted univ w (fun j => g j ^ q) hw_nn hw_sum
      fun j _ => pow_nonneg (by
        dsimp only [g]
        split_ifs with hj
        · exact le_rfl
        · exact div_nonneg (abs_nonneg _) (hspos j hj).le) q)
    (prod_nonneg fun j _ => by
      by_cases hj : α j = 0
      · simp [hj]
      · exact pow_nonneg (hspos j hj).le _)

/-- Normalized `q`-th moment bound for a single degree-`≤ d` polynomial. -/
private theorem integral_div_norm_evalPoly_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    (E : ∀ i, MeasureEnsemble (Ω i) (μ i))
    {q d : ℕ} {η : ℝ} (hq : 2 ≤ q) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hhyp : ∀ i, (E i).IsHypercontractive 2 (q : ℝ) η)
    {coeff : (∀ i, Fin ((E i).dim + 1)) → ℝ} (hdeg : ∀ σ, d < multiDeg σ → coeff σ = 0)
    (hs : 0 < √(∑ σ, coeff σ ^ 2)) :
    ∫ x, (|evalPoly coeff (fun i r => (E i).basis r (x i))| / √(∑ σ, coeff σ ^ 2)) ^ q
      ∂Measure.pi μ ≤ η ^ (-((d * q : ℕ) : ℝ)) := by
  have hrew (x : ∀ i, Ω i) :
      (|evalPoly coeff (fun i r => (E i).basis r (x i))| / √(∑ σ, coeff σ ^ 2)) ^ q =
        (√(∑ σ, coeff σ ^ 2) ^ q)⁻¹ *
          |evalPoly coeff (fun i r => (E i).basis r (x i))| ^ (q : ℝ) := by
    rw [div_pow, Real.rpow_natCast, div_eq_inv_mul]
  simp_rw [hrew, integral_const_mul]
  have hb := integral_abs_evalPoly_rpow_le E (by exact_mod_cast hq) hη0 hη1 hhyp hdeg
  rw [Real.mul_rpow (Real.rpow_nonneg hη0.le _) (Real.sqrt_nonneg _),
    ← Real.rpow_mul hη0.le, Real.rpow_natCast] at hb
  have hst := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (pow_pos hs q).le)
  rw [mul_left_comm, inv_mul_cancel₀ (pow_pos hs q).ne', mul_one] at hst
  simpa [Nat.cast_mul, neg_mul] using hst

/-- **Vector-valued multilinear moment bound** ([Mossel2010, Proposition 3.19]): for `k`
degree-`≤ d` multilinear polynomials `Q : Fin k → ...` and exponents `α : Fin k → ℕ` summing to
`q ≥ 2` on `(2, q, η)`-hypercontractive independent `MeasureEnsemble`s (`0 < η ≤ 1`),
`∫ ∏ j, |Q_j(E · x)|^(α j) ≤ η^(-(d * q)) * ∏ j, (∑ σ, Q_j σ ^ 2)^(α j / 2)`. -/
theorem integral_prod_abs_evalPoly_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    (E : ∀ i, MeasureEnsemble (Ω i) (μ i))
    {k q d : ℕ} {η : ℝ} (hq : 2 ≤ q) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hhyp : ∀ i, (E i).IsHypercontractive 2 (q : ℝ) η)
    (Q : Fin k → (∀ i, Fin ((E i).dim + 1)) → ℝ)
    (hdeg : ∀ j σ, d < multiDeg σ → Q j σ = 0)
    (α : Fin k → ℕ) (hα : ∑ j, α j = q) :
    ∫ x, (∏ j, |evalPoly (Q j) (fun i r => (E i).basis r (x i))| ^ α j) ∂Measure.pi μ ≤
      η ^ (-((d * q : ℕ) : ℝ)) * ∏ j, (∑ σ, Q j σ ^ 2) ^ ((α j : ℝ) / 2) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  by_cases hzero : ∃ j, α j ≠ 0 ∧ ∑ σ, Q j σ ^ 2 = 0
  · obtain ⟨j₀, hα0, hQ0⟩ := hzero
    have hc0 (σ : ∀ i, Fin ((E i).dim + 1)) : Q j₀ σ = 0 :=
      sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hQ0 σ (mem_univ σ))
    simp_rw [show ∀ x : ∀ i, Ω i,
        ∏ j, |evalPoly (Q j) (fun i r => (E i).basis r (x i))| ^ α j = 0 from
      fun _ => prod_eq_zero (mem_univ j₀) (by simp [evalPoly, hc0, zero_pow hα0]), integral_zero]
    exact mul_nonneg (Real.rpow_nonneg hη0.le _)
      (prod_nonneg fun _ _ => Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _)
  · push Not at hzero
    let s (j : Fin k) : ℝ := √(∑ σ, Q j σ ^ 2)
    let w (j : Fin k) : ℝ := (α j : ℝ) / q
    let g (j : Fin k) (x : ∀ i, Ω i) : ℝ :=
      if α j = 0 then 0 else |evalPoly (Q j) (fun i r => (E i).basis r (x i))| / s j
    have hs_pos (j : Fin k) (hj : α j ≠ 0) : 0 < s j :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm (hzero j hj)))
    have hpw (x : ∀ i, Ω i) := prod_abs_pow_le_weighted_sum (by omega : 0 < q)
      (fun j => evalPoly (Q j) (fun i r => (E i).basis r (x i))) s α hα hs_pos
    have hint_g (j : Fin k) : Integrable (fun x => g j x ^ q) (Measure.pi μ) := by
      by_cases hj : α j = 0
      · simp [g, hj, zero_pow (by omega : q ≠ 0)]
      · simp_rw [show ∀ x, g j x ^ q = (s j ^ q)⁻¹ *
            |evalPoly (Q j) (fun i r => (E i).basis r (x i))| ^ (q : ℝ) from fun _ => by
          simp only [g, ite_eq_right hj]
          rw [div_pow, Real.rpow_natCast, div_eq_inv_mul]]
        exact (integrable_and_integral_abs_evalPoly_rpow_le E (by exact_mod_cast hq) hη0 hhyp
          (Q j)).1.const_mul _
    have hint_rhs : Integrable (fun x => (∏ j, s j ^ α j) * ∑ j, w j * g j x ^ q) (Measure.pi μ) :=
      (integrable_finsetSum _ fun j _ => (hint_g j).const_mul (w j)).const_mul _
    have hint_lhs : Integrable (fun x => ∏ j, |evalPoly (Q j) (fun i r => (E i).basis r (x i))| ^
        α j) (Measure.pi μ) :=
      hint_rhs.mono' (Finset.measurable_prod _ fun j _ => (continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun σ _ => measurable_const.mul (Finset.measurable_prod _
          fun i _ => ((E i).measurable (σ i)).comp (measurable_pi_apply i)))).pow_const
        _).aestronglyMeasurable (ae_of_all _ fun x =>
          (Real.norm_of_nonneg (prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)).symm ▸ hpw x)
    calc ∫ x, (∏ j, |evalPoly (Q j) (fun i r => (E i).basis r (x i))| ^ α j) ∂Measure.pi μ
        ≤ ∫ x, (∏ j, s j ^ α j) * ∑ j, w j * g j x ^ q ∂Measure.pi μ :=
          integral_mono hint_lhs hint_rhs hpw
      _ = (∏ j, s j ^ α j) * ∑ j, w j * ∫ x, g j x ^ q ∂Measure.pi μ := by
          simp_rw [integral_const_mul, integral_finsetSum _ fun j _ => (hint_g j).const_mul (w j),
            integral_const_mul]
      _ ≤ (∏ j, s j ^ α j) * ∑ j, w j * η ^ (-((d * q : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
            by_cases hj : α j = 0
            · simpa [g, hj, zero_pow (by omega : q ≠ 0)] using Real.rpow_nonneg hη0.le _
            · simpa [g, hj] using
                integral_div_norm_evalPoly_pow_le E hq hη0 hη1 hhyp (hdeg j) (hs_pos j hj))
            (by positivity)) (prod_nonneg fun _ _ => pow_nonneg (Real.sqrt_nonneg _) _)
      _ = η ^ (-((d * q : ℕ) : ℝ)) * ∏ j, (∑ σ, Q j σ ^ 2) ^ ((α j : ℝ) / 2) := by
          rw [← sum_mul, show ∑ j : Fin k, w j = 1 by
            simp only [w, ← sum_div, ← Nat.cast_sum, hα, div_self hq_pos.ne'], one_mul, mul_comm]
          exact congrArg _ (prod_congr rfl fun j _ => by
            simp only [s]
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
              ← Real.rpow_mul (sum_nonneg fun _ _ => sq_nonneg _), one_div, div_eq_mul_inv,
              mul_comm])

/-! ### 4. Gaussian hypercontractivity and matching Gaussian ensembles -/

/-- Second moment of the normalized sign sum `a + b * (√n)⁻¹ * ∑ signVal (x i)` on `{±1}ⁿ`. -/
private theorem lpNorm_two_normalized_signSum {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    Cslib.lpNorm 2 (fun x : Fin n → Bool =>
      a + b * ((√n)⁻¹ * ∑ i : Fin n, Cslib.BitString.signVal (x i))) = √(a ^ 2 + b ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsign (i : Fin n) (x : Fin n → Bool) :
      Cslib.BitString.signVal (x i) = Cslib.BitString.chi ℝ {i} x := by
    rw [Cslib.BitString.chi_singleton, Cslib.BitString.signVal_eq_neg_one_pow]
  have hexp1 : 𝔼 x : Fin n → Bool, ∑ i : Fin n, Cslib.BitString.signVal (x i) = 0 := by
    rw [Finset.expect_sum_comm]
    exact sum_eq_zero fun i _ => by
      simp_rw [hsign i, Cslib.BitString.expect_chi]
      exact ite_eq_right (Finset.singleton_nonempty i).ne_empty
  have hexp2 : 𝔼 x : Fin n → Bool, (∑ i : Fin n, Cslib.BitString.signVal (x i)) ^ 2 = n := by
    simp_rw [sq, sum_mul, mul_sum, hsign]
    rw [Finset.expect_sum_comm]
    exact (sum_congr rfl fun i _ => by
      rw [Finset.expect_sum_comm]
      simp_rw [Cslib.BitString.expect_chi_mul_chi]
      rw [sum_eq_single i (fun _ _ h => by simp [Ne.symm h]) (fun h => absurd (mem_univ i) h)]
      simp : _ = ∑ _ : Fin n, (1 : ℝ)).trans (by simp)
  rw [Cslib.lpNorm_two, show (fun x : Fin n → Bool =>
      (a + b * ((√n)⁻¹ * ∑ i : Fin n, Cslib.BitString.signVal (x i))) ^ 2) = fun x =>
      a ^ 2 + 2 * a * b * (√n)⁻¹ * (∑ i : Fin n, Cslib.BitString.signVal (x i)) +
        b ^ 2 * ((√n)⁻¹) ^ 2 * (∑ i : Fin n, Cslib.BitString.signVal (x i)) ^ 2 from
    funext fun _ => by ring, Finset.expect_add_distrib, Finset.expect_add_distrib,
    Finset.expect_const univ_nonempty, ← Finset.mul_expect, ← Finset.mul_expect, hexp1, hexp2,
    inv_pow, Real.sq_sqrt hn0.le]
  congr 1
  field_simp [hn0.ne']
  ring

/-- Truncated 1D Gaussian hypercontractivity via CLT from Boolean hypercontractivity. -/
private theorem integral_min_abs_add_mul_gaussianReal_le {q ρ : ℝ} (hq : 2 ≤ q) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ (√(q - 1))⁻¹) (a b : ℝ) (M : ℕ) :
    ∫ z, min (|a + ρ * b * z| ^ q) (M : ℝ) ∂gaussianReal 0 1 ≤ √(a ^ 2 + b ^ 2) ^ q := by
  have hq0 : 0 < q := by linarith
  have hnn (z : ℝ) : 0 ≤ min (|a + ρ * b * z| ^ q) (M : ℝ) :=
    le_min (Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg M)
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun z => min (|a + ρ * b * z| ^ q) (M : ℝ),
      (((Real.continuous_rpow_const hq0.le).comp
        (continuous_abs.comp (continuous_const.add (continuous_const.mul continuous_id)))).min
        continuous_const)⟩ (M : ℝ) fun x y => by
    rw [Real.dist_eq, abs_le]
    dsimp only [ContinuousMap.coe_mk]
    exact ⟨by linarith [hnn x, min_le_right (|a + ρ * b * y| ^ q) (M : ℝ)],
      by linarith [hnn y, min_le_right (|a + ρ * b * x| ^ q) (M : ℝ)]⟩
  refine le_of_tendsto (Cslib.BitString.tendsto_expect_inv_sqrt_mul_sum_signVal g) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let fn : (Fin n → Bool) → ℝ := fun x =>
    a + b * ((√n)⁻¹ * ∑ i : Fin n, Cslib.BitString.signVal (x i))
  have hTfn (x : Fin n → Bool) : Cslib.BitString.noiseOp ρ fn x =
      a + ρ * b * ((√n)⁻¹ * ∑ i : Fin n, Cslib.BitString.signVal (x i)) := by
    rw [← Cslib.BitString.noiseOpₗ_apply, show fn = (fun _ => a) +
        ∑ i : Fin n, (b * (√n)⁻¹) • Cslib.BitString.chi ℝ {i} from funext fun _ => by
      simp only [fn, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Cslib.BitString.chi_singleton, Cslib.BitString.signVal_eq_neg_one_pow, ← mul_sum]
      ring, map_add, map_sum]
    simp only [Pi.add_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      Cslib.BitString.noiseOpₗ_apply, Cslib.BitString.noiseOp_const, Cslib.BitString.noiseOp_chi,
      card_singleton, pow_one, Cslib.BitString.chi_singleton, mul_sum]
    exact congrArg (a + ·) (sum_congr rfl fun _ _ => by ring)
  have hhyp_b := Real.rpow_le_rpow (Cslib.lpNorm_nonneg q _)
    (Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two hq hρ0 (by simpa [one_div] using hρ1) fn) hq0.le
  rw [Cslib.lpNorm_rpow hq0.ne', lpNorm_two_normalized_signSum hn a b] at hhyp_b
  exact (Finset.expect_le_expect fun x _ =>
    (min_le_left _ _).trans_eq (by rw [hTfn x])).trans hhyp_b

/-- **One-dimensional standard Gaussian `(2, q, η)`-hypercontractivity** for `2 ≤ q` and
`|η| ≤ (√(q - 1))⁻¹` ([Mossel2010, Theorem 3.16]), via CLT from Boolean hypercontractivity. -/
theorem integral_abs_add_mul_gaussianReal_le {q η : ℝ} (hq : 2 ≤ q)
    (hη : |η| ≤ (√(q - 1))⁻¹) (a b : ℝ) :
    (∫⁻ z, ENNReal.ofReal |a + η * b * z| ^ q ∂gaussianReal 0 1) ^ q⁻¹ ≤
      ENNReal.ofReal √(a ^ 2 + b ^ 2) := by
  have hq0 : 0 < q := by linarith
  have hsym : ∫⁻ z, ENNReal.ofReal |a + η * b * z| ^ q ∂gaussianReal 0 1 =
      ∫⁻ z, ENNReal.ofReal |a + |η| * b * z| ^ q ∂gaussianReal 0 1 := by
    rcases le_total 0 η with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      conv_lhs => rw [← (by simpa using gaussianReal_map_neg (μ := 0) (v := 1) :
        (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1)]
      rw [lintegral_map (by fun_prop) measurable_neg]
      exact lintegral_congr fun _ => by simp
  have hcont (M : ℕ) : Continuous fun z : ℝ => min (|a + |η| * b * z| ^ q) (M : ℝ) :=
    ((Real.continuous_rpow_const hq0.le).comp
      (continuous_abs.comp (continuous_const.add (continuous_const.mul continuous_id)))).min
      continuous_const
  have hpos : ∫⁻ z, ENNReal.ofReal |a + |η| * b * z| ^ q ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (√(a ^ 2 + b ^ 2) ^ q) := by
    rw [show ∫⁻ z, ENNReal.ofReal |a + |η| * b * z| ^ q ∂gaussianReal 0 1 =
        ⨆ M : ℕ, ∫⁻ z, ENNReal.ofReal (min (|a + |η| * b * z| ^ q) (M : ℝ))
          ∂gaussianReal 0 1 by
      rw [← lintegral_iSup (fun M => (hcont M).measurable.ennreal_ofReal)
        (fun _ _ h z => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr h)))]
      refine lintegral_congr fun z => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
      refine le_antisymm ?_ (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨M, hM⟩ := exists_nat_ge (|a + |η| * b * z| ^ q)
      exact (le_of_eq (by rw [min_eq_left hM])).trans (le_iSup _ M)]
    refine iSup_le fun M => ?_
    have hnn (z : ℝ) : 0 ≤ min (|a + |η| * b * z| ^ q) (M : ℝ) :=
      le_min (Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg M)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound (hcont M).aestronglyMeasurable (M : ℝ)
        (ae_of_all _ fun z => by simp [Real.norm_of_nonneg (hnn z)])) (ae_of_all _ hnn)]
    exact ENNReal.ofReal_le_ofReal
      (integral_min_abs_add_mul_gaussianReal_le hq (abs_nonneg η) hη a b M)
  rw [hsym]
  simpa [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) q)
      (inv_nonneg.mpr hq0.le), Real.rpow_rpow_inv (Real.sqrt_nonneg _) hq0.ne'] using
    ENNReal.rpow_le_rpow hpos (inv_nonneg.mpr hq0.le)

/-- Shared projection hypercontractivity under `stdGaussian E`: for any vector `v : E`,
`‖a + η ⟪v, Z⟫‖_q ≤ ‖a + ⟪v, Z⟫‖_2` when `2 ≤ q` and `|η| ≤ (√(q - 1))⁻¹`. -/
private theorem lintegral_abs_add_mul_inner_stdGaussian_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {q η : ℝ} (hq : 2 ≤ q) (hη : |η| ≤ (√(q - 1))⁻¹)
    (a : ℝ) (v : E) :
    (∫⁻ z, ENNReal.ofReal |a + η * ⟪v, z⟫| ^ q ∂stdGaussian E) ^ q⁻¹ ≤
      (∫⁻ z, ENNReal.ofReal |a + ⟪v, z⟫| ^ (2 : ℝ) ∂stdGaussian E) ^ (2 : ℝ)⁻¹ := by
  have hmap : (stdGaussian E).map (fun z => ⟪v, z⟫) = (gaussianReal 0 1).map (‖v‖ * ·) := by
    rw [stdGaussian_map_inner v, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
  have hlaw (r p : ℝ) :
      ∫⁻ z, ENNReal.ofReal |a + r * ⟪v, z⟫| ^ p ∂stdGaussian E =
        ∫⁻ t, ENNReal.ofReal |a + r * ‖v‖ * t| ^ p ∂gaussianReal 0 1 := by
    have hm : Measurable (fun t : ℝ => ENNReal.ofReal |a + r * t| ^ p) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).pow_const p
    have h1 := lintegral_map hm (by fun_prop : Measurable fun z => ⟪v, z⟫) (μ := stdGaussian E)
    rw [hmap, lintegral_map hm (by fun_prop : Measurable fun t : ℝ => ‖v‖ * t)] at h1
    simpa [mul_assoc] using h1.symm
  have hL2 : (∫⁻ z, ENNReal.ofReal |a + ⟪v, z⟫| ^ (2 : ℝ) ∂stdGaussian E) ^ (2 : ℝ)⁻¹ =
      ENNReal.ofReal √(a ^ 2 + ‖v‖ ^ 2) := by
    have h1 : Integrable (fun t : ℝ => ‖v‖ ^ 2 * t ^ 2) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq).const_mul (‖v‖ ^ 2)
    have h2 : Integrable (fun t : ℝ => 2 * a * ‖v‖ * t) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).const_mul (2 * a * ‖v‖)
    have h12 : Integrable (fun t : ℝ => a ^ 2 + 2 * a * ‖v‖ * t) (gaussianReal 0 1) :=
      (integrable_const (a ^ 2)).add h2
    have hrew : (fun t : ℝ => (a + ‖v‖ * t) ^ 2) =
        fun t => a ^ 2 + 2 * a * ‖v‖ * t + ‖v‖ ^ 2 * t ^ 2 := funext fun _ => by ring
    have hint : Integrable (fun t : ℝ => (a + ‖v‖ * t) ^ 2) (gaussianReal 0 1) := by
      rw [hrew]
      exact h12.add h1
    have heval : ∫ t : ℝ, (a + ‖v‖ * t) ^ 2 ∂gaussianReal 0 1 = a ^ 2 + ‖v‖ ^ 2 := by
      rw [hrew, integral_add h12 h1, integral_add (integrable_const (a ^ 2)) h2,
        integral_const, integral_const_mul, integral_const_mul,
        integral_id_gaussianReal, integral_sq_gaussianReal]
      simp
    have hlint2 : ∫⁻ z, ENNReal.ofReal |a + ⟪v, z⟫| ^ (2 : ℝ) ∂stdGaussian E =
        ENNReal.ofReal (a ^ 2 + ‖v‖ ^ 2) := by
      have h := hlaw 1 2
      simp only [one_mul] at h
      rw [h]
      have hsq (t : ℝ) : ENNReal.ofReal |a + ‖v‖ * t| ^ (2 : ℝ) =
          ENNReal.ofReal ((a + ‖v‖ * t) ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
      simp_rw [hsq]
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _), heval]
    rw [hlint2, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.sqrt_eq_rpow, one_div]
  rw [hlaw η q, hL2]
  exact integral_abs_add_mul_gaussianReal_le hq hη a ‖v‖

/-- The standard `m`-dimensional Gaussian `MeasureEnsemble` on `EuclideanSpace ℝ (Fin m)`. -/
@[expose] noncomputable def stdGaussianEnsemble (m : ℕ) :
    MeasureEnsemble (EuclideanSpace ℝ (Fin m)) (stdGaussian (EuclideanSpace ℝ (Fin m))) where
  dim := m
  basis := fun j z => Fin.cases 1 (fun k => z k) j
  basis_zero _ := rfl
  measurable := Fin.cases measurable_const fun k => (EuclideanSpace.proj k).continuous.measurable
  memLp_two := Fin.cases (memLp_const 1) fun k => by
    simpa using IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin m)))
      (EuclideanSpace.proj k) 2 (by simp)
  orthonormal j k := by
    have hmean (i : Fin m) :
        ∫ z : EuclideanSpace ℝ (Fin m), z i ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = 0 := by
      have h : (fun z : EuclideanSpace ℝ (Fin m) => z i) =
          fun z => ⟪EuclideanSpace.single i 1, z⟫ :=
        funext fun _ => by simp [EuclideanSpace.inner_single_left]
      rw [h]
      simpa [innerSL_apply_apply] using
        integral_strongDual_stdGaussian (E := EuclideanSpace ℝ (Fin m))
          (innerSL ℝ (EuclideanSpace.single i 1))
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => simp
      | succ k => simp [hmean k, (Fin.succ_ne_zero k).symm]
    | succ j =>
      cases k using Fin.cases with
      | zero => simp [hmean j, Fin.succ_ne_zero j]
      | succ k =>
        have hcov := covarianceBilin_apply (μ := stdGaussian (EuclideanSpace ℝ (Fin m)))
          IsGaussian.memLp_two_id (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
        simp only [covarianceBilin_stdGaussian, id_eq, integral_id_stdGaussian, sub_zero,
          EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul] at hcov
        simp only [Fin.cases_succ, Fin.succ_inj]
        rw [← hcov, innerSL_apply_apply, EuclideanSpace.inner_single_left, PiLp.single_apply]
        by_cases h : j = k <;> simp [h]

@[simp, scoped grind =]
theorem stdGaussianEnsemble_dim (m : ℕ) : (stdGaussianEnsemble m).dim = m := rfl

@[simp, scoped grind =]
theorem stdGaussianEnsemble_basis_zero (m : ℕ) (z : EuclideanSpace ℝ (Fin m)) :
    (stdGaussianEnsemble m).basis 0 z = 1 := rfl

@[simp, scoped grind =]
theorem stdGaussianEnsemble_basis_succ (m : ℕ) (k : Fin m) (z : EuclideanSpace ℝ (Fin m)) :
    (stdGaussianEnsemble m).basis k.succ z = z k := rfl

/-- **Multivariate Gaussian `(2, q, η)`-hypercontractivity** ([Mossel2010, Theorem 3.16]). -/
theorem isHypercontractive_stdGaussianEnsemble (m : ℕ) {q η : ℝ} (hq : 2 ≤ q)
    (hη : |η| ≤ (√(q - 1))⁻¹) :
    (stdGaussianEnsemble m).IsHypercontractive 2 q η := by
  change ∀ c : Fin (m + 1) → ℝ,
    (∫⁻ z, ENNReal.ofReal |c 0 + η * ∑ j : Fin m, c j.succ * Fin.cases 1 (fun k => z k) j.succ| ^ q
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ q⁻¹ ≤
      (∫⁻ z, ENNReal.ofReal |∑ j : Fin (m + 1), c j * Fin.cases 1 (fun k => z k) j| ^ (2 : ℝ)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ (2 : ℝ)⁻¹
  intro c
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j => c j.succ
  have hsum (z : EuclideanSpace ℝ (Fin m)) :
      ∑ j : Fin m, c j.succ * Fin.cases 1 (fun k => z k) j.succ = ⟪v, z⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact sum_congr rfl fun _ _ => by simp [v, mul_comm]
  have hlin (z : EuclideanSpace ℝ (Fin m)) :
      ∑ j : Fin (m + 1), c j * Fin.cases 1 (fun k => z k) j = c 0 + ⟪v, z⟫ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, mul_one]
    exact congrArg (c 0 + ·) (hsum z)
  simp_rw [hsum, hlin]
  exact lintegral_abs_add_mul_inner_stdGaussian_le hq hη (c 0) v

/-- Cholesky-free weighted centered embedding of `f : Ω → ℝ` into `EuclideanSpace ℝ Ω`. -/
@[expose] noncomputable def matchingGaussianVec {Ω : Type*} [Fintype Ω] (D : FinDist ℝ Ω)
    (f : Ω → ℝ) : EuclideanSpace ℝ Ω :=
  WithLp.toLp 2 fun ω => √(D.pmf ω) * (f ω - D.expect f)

/-- Matching Gaussian random variable on `(EuclideanSpace ℝ Ω, stdGaussian)` with the same mean
and pairwise covariances as `f` under `D` ([Mossel2010, Section 3]; [Raghavendra2009Thesis,
Theorem 3.2]). -/
@[expose] noncomputable def matchingGaussian {Ω : Type*} [Fintype Ω] (D : FinDist ℝ Ω)
    (f : Ω → ℝ) (z : EuclideanSpace ℝ Ω) : ℝ :=
  D.expect f + ⟪matchingGaussianVec D f, z⟫

section MatchingGaussian

variable {Ω : Type*} [Fintype Ω]

/-- Inner product of two `matchingGaussianVec`s equals their covariance under `D`. -/
theorem inner_matchingGaussianVec (D : FinDist ℝ Ω) (f g : Ω → ℝ) :
    ⟪matchingGaussianVec D f, matchingGaussianVec D g⟫ =
      D.expect (fun ω => f ω * g ω) - D.expect f * D.expect g := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp_rw [Pi.star_apply]
  have hsum : ∑ ω, WithLp.ofLp (matchingGaussianVec D g) ω *
      star (WithLp.ofLp (matchingGaussianVec D f) ω) =
      D.expect fun ω => (f ω - D.expect f) * (g ω - D.expect g) :=
    sum_congr rfl fun ω _ => by
      simp only [matchingGaussianVec, star_trivial, WithLp.ofLp_toLp]
      calc √(D.pmf ω) * (g ω - D.expect g) * (√(D.pmf ω) * (f ω - D.expect f))
          = (√(D.pmf ω) * √(D.pmf ω)) * ((f ω - D.expect f) * (g ω - D.expect g)) := by ring
        _ = D.pmf ω * ((f ω - D.expect f) * (g ω - D.expect g)) := by
              rw [Real.mul_self_sqrt (D.nonneg ω)]
  have hexp : (fun ω => (f ω - D.expect f) * (g ω - D.expect g)) =
      fun ω => f ω * g ω - D.expect g * f ω - D.expect f * g ω + D.expect f * D.expect g :=
    funext fun _ => by ring
  rw [hsum, hexp, D.expect_add, D.expect_sub, D.expect_sub, D.expect_const_mul,
    D.expect_const_mul, D.expect_const]
  ring

/-- Any finite tuple of `matchingGaussian` variables is jointly Gaussian under `stdGaussian`. -/
theorem hasGaussianLaw_matchingGaussian {κ : Type*} [Finite κ] (D : FinDist ℝ Ω)
    (L : κ → Ω → ℝ) :
    HasGaussianLaw (fun z : EuclideanSpace ℝ Ω => fun k => matchingGaussian D (L k) z)
      (stdGaussian (EuclideanSpace ℝ Ω)) := by
  let _ := Fintype.ofFinite κ
  let A : EuclideanSpace ℝ Ω →L[ℝ] (κ → ℝ) :=
    ContinuousLinearMap.pi fun k => innerSL ℝ (matchingGaussianVec D (L k))
  let m : κ → ℝ := fun k => D.expect (L k)
  have hlin : HasGaussianLaw (fun z => A z) (stdGaussian (EuclideanSpace ℝ Ω)) :=
    IsGaussian.hasGaussianLaw_id.map_fun A
  have heq : (fun z => fun k => matchingGaussian D (L k) z) = (fun v => v + m) ∘ fun z => A z :=
    funext fun _ => funext fun _ => by simp [A, m, matchingGaussian, add_comm]
  rw [heq]
  have _ : IsGaussian ((stdGaussian (EuclideanSpace ℝ Ω)).map fun z => A z) := hlin.isGaussian_map
  have hmap : ((stdGaussian (EuclideanSpace ℝ Ω)).map fun z => A z).map (fun v => v + m) =
      (stdGaussian (EuclideanSpace ℝ Ω)).map ((fun v => v + m) ∘ fun z => A z) :=
    Measure.map_map (measurable_id.add_const m) (by fun_prop)
  have hG : IsGaussian
      (((stdGaussian (EuclideanSpace ℝ Ω)).map fun z => A z).map (fun v => v + m)) := inferInstance
  rw [hmap] at hG
  exact IsGaussian.hasGaussianLaw (by fun_prop)

/-- Exact first-moment match: `E[matchingGaussian D f] = E_D[f]`. -/
@[simp, scoped grind =]
theorem integral_matchingGaussian (D : FinDist ℝ Ω) (f : Ω → ℝ) :
    ∫ z, matchingGaussian D f z ∂stdGaussian (EuclideanSpace ℝ Ω) = D.expect f := by
  have hlin : ∫ z, ⟪matchingGaussianVec D f, z⟫ ∂stdGaussian (EuclideanSpace ℝ Ω) = 0 := by
    simpa [innerSL_apply_apply] using
      integral_strongDual_stdGaussian (E := EuclideanSpace ℝ Ω)
        (innerSL ℝ (matchingGaussianVec D f))
  have hint : Integrable (fun z => ⟪matchingGaussianVec D f, z⟫)
      (stdGaussian (EuclideanSpace ℝ Ω)) :=
    (IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ Ω))
      (innerSL ℝ (matchingGaussianVec D f)) 2 (by simp)).integrable one_le_two
  simp only [matchingGaussian]
  rw [integral_add (integrable_const _) hint, integral_const, hlin]
  simp

/-- Exact second-moment match: `E[matchingGaussian D f * matchingGaussian D g] = E_D[f * g]`. -/
@[simp]
theorem integral_matchingGaussian_mul (D : FinDist ℝ Ω) (f g : Ω → ℝ) :
    ∫ z, matchingGaussian D f z * matchingGaussian D g z ∂stdGaussian (EuclideanSpace ℝ Ω) =
      D.expect (fun ω => f ω * g ω) := by
  have hm1 : MemLp (fun z => ⟪matchingGaussianVec D f, z⟫) 2 (stdGaussian (EuclideanSpace ℝ Ω)) :=
    IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ Ω))
      (innerSL ℝ (matchingGaussianVec D f)) 2 (by simp)
  have hm2 : MemLp (fun z => ⟪matchingGaussianVec D g, z⟫) 2 (stdGaussian (EuclideanSpace ℝ Ω)) :=
    IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ Ω))
      (innerSL ℝ (matchingGaussianVec D g)) 2 (by simp)
  have hcov := covarianceBilin_apply (μ := stdGaussian (EuclideanSpace ℝ Ω))
    IsGaussian.memLp_two_id (matchingGaussianVec D f) (matchingGaussianVec D g)
  simp only [covarianceBilin_stdGaussian, id_eq, integral_id_stdGaussian, sub_zero] at hcov
  have h0f : ∫ z, ⟪matchingGaussianVec D f, z⟫ ∂stdGaussian (EuclideanSpace ℝ Ω) = 0 := by
    simpa [innerSL_apply_apply] using integral_strongDual_stdGaussian (E := EuclideanSpace ℝ Ω)
      (innerSL ℝ (matchingGaussianVec D f))
  have h0g : ∫ z, ⟪matchingGaussianVec D g, z⟫ ∂stdGaussian (EuclideanSpace ℝ Ω) = 0 := by
    simpa [innerSL_apply_apply] using integral_strongDual_stdGaussian (E := EuclideanSpace ℝ Ω)
      (innerSL ℝ (matchingGaussianVec D g))
  have hexp : (fun z => matchingGaussian D f z * matchingGaussian D g z) =
      fun z => D.expect f * D.expect g + D.expect f * ⟪matchingGaussianVec D g, z⟫ +
        D.expect g * ⟪matchingGaussianVec D f, z⟫ +
        ⟪matchingGaussianVec D f, z⟫ * ⟪matchingGaussianVec D g, z⟫ :=
    funext fun _ => by
      simp only [matchingGaussian]
      ring
  have hi1 : Integrable (fun z => D.expect f * ⟪matchingGaussianVec D g, z⟫)
      (stdGaussian (EuclideanSpace ℝ Ω)) :=
    (hm2.integrable one_le_two).const_mul (D.expect f)
  have hi2 : Integrable (fun z => D.expect g * ⟪matchingGaussianVec D f, z⟫)
      (stdGaussian (EuclideanSpace ℝ Ω)) :=
    (hm1.integrable one_le_two).const_mul (D.expect g)
  have hi01 : Integrable (fun z => D.expect f * D.expect g +
      D.expect f * ⟪matchingGaussianVec D g, z⟫) (stdGaussian (EuclideanSpace ℝ Ω)) :=
    (integrable_const _).add hi1
  have hi012 : Integrable (fun z => D.expect f * D.expect g +
      D.expect f * ⟪matchingGaussianVec D g, z⟫ +
      D.expect g * ⟪matchingGaussianVec D f, z⟫) (stdGaussian (EuclideanSpace ℝ Ω)) :=
    hi01.add hi2
  have hi3 : Integrable (fun z => ⟪matchingGaussianVec D f, z⟫ * ⟪matchingGaussianVec D g, z⟫)
      (stdGaussian (EuclideanSpace ℝ Ω)) := hm1.integrable_mul hm2
  rw [hexp, integral_add hi012 hi3, integral_add hi01 hi2,
    integral_add (integrable_const _) hi1, integral_const, integral_const_mul,
    integral_const_mul, h0f, h0g, ← hcov, innerSL_apply_apply, inner_matchingGaussianVec]
  simp

/-- Pair law match to `correlatedGaussian` for centered unit-variance functions on `D`. -/
theorem matchingGaussian_map_pair_eq_correlatedGaussian (D : FinDist ℝ Ω) {f g : Ω → ℝ}
    (hf0 : D.expect f = 0) (hg0 : D.expect g = 0)
    (hf1 : D.expect (fun ω => f ω ^ 2) = 1) (hg1 : D.expect (fun ω => g ω ^ 2) = 1) :
    (stdGaussian (EuclideanSpace ℝ Ω)).map
      (fun z => (matchingGaussian D f z, matchingGaussian D g z)) =
      correlatedGaussian (D.expect fun ω => f ω * g ω) := by
  have huf : ‖matchingGaussianVec D f‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_matchingGaussianVec]
    simp only [sq] at hf1
    simp [hf0, hf1]
  have hug : ‖matchingGaussianVec D g‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_matchingGaussianVec]
    simp only [sq] at hg1
    simp [hg0, hg1]
  have hpair : (fun z => (matchingGaussian D f z, matchingGaussian D g z)) =
      fun z => (⟪matchingGaussianVec D f, z⟫, ⟪matchingGaussianVec D g, z⟫) :=
    funext fun _ => by simp [matchingGaussian, hf0, hg0]
  rw [hpair, stdGaussian_map_inner_prod_eq_correlatedGaussian huf hug, inner_matchingGaussianVec,
    hf0, hg0, mul_zero, sub_zero]

/-- Constant functions map to constant `matchingGaussian` random variables. -/
@[simp]
theorem matchingGaussian_const (D : FinDist ℝ Ω) (c : ℝ) (z : EuclideanSpace ℝ Ω) :
    matchingGaussian D (fun _ => c) z = c := by
  have hv : matchingGaussianVec D (fun _ => c) = 0 := by
    ext ω
    simp [matchingGaussianVec, D.expect_const]
  simp [matchingGaussian, D.expect_const, hv]

/-- Matching Gaussian `MeasureEnsemble` for any `OrthonormalBasisEnsemble P`. -/
@[expose] noncomputable def OrthonormalBasisEnsemble.toMatchingGaussianEnsemble
    {P : FiniteProbSpace Ω} (E : OrthonormalBasisEnsemble P) :
    MeasureEnsemble (EuclideanSpace ℝ Ω) (stdGaussian (EuclideanSpace ℝ Ω)) where
  dim := E.dim
  basis := fun j z => matchingGaussian P.dist (E.basis j) z
  basis_zero z := by
    rw [show E.basis 0 = fun _ => 1 from funext E.basis_zero]
    exact matchingGaussian_const P.dist 1 z
  measurable j := by
    dsimp only [matchingGaussian]
    fun_prop
  memLp_two j :=
    (memLp_const _).add (IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ Ω))
      (innerSL ℝ (matchingGaussianVec P.dist (E.basis j))) 2 (by simp))
  orthonormal j k := by
    rw [integral_matchingGaussian_mul, E.orthonormal]

@[simp, scoped grind =]
theorem OrthonormalBasisEnsemble.toMatchingGaussianEnsemble_dim {P : FiniteProbSpace Ω}
    (E : OrthonormalBasisEnsemble P) : E.toMatchingGaussianEnsemble.dim = E.dim := rfl

@[simp, scoped grind =]
theorem OrthonormalBasisEnsemble.toMatchingGaussianEnsemble_basis {P : FiniteProbSpace Ω}
    (E : OrthonormalBasisEnsemble P) (j : Fin (E.dim + 1)) (z : EuclideanSpace ℝ Ω) :
    E.toMatchingGaussianEnsemble.basis j z = matchingGaussian P.dist (E.basis j) z := rfl

/-- Every matching Gaussian ensemble `E.toMatchingGaussianEnsemble` is `(2, q, η)`-hypercontractive
for all `2 ≤ q` and `|η| ≤ (√(q - 1))⁻¹`. -/
theorem OrthonormalBasisEnsemble.isHypercontractive_toMatchingGaussianEnsemble
    {P : FiniteProbSpace Ω} (E : OrthonormalBasisEnsemble P)
    {q η : ℝ} (hq : 2 ≤ q) (hη : |η| ≤ (√(q - 1))⁻¹) :
    E.toMatchingGaussianEnsemble.IsHypercontractive 2 q η := by
  change ∀ c : Fin (E.dim + 1) → ℝ,
    (∫⁻ z, ENNReal.ofReal |c 0 + η * ∑ j : Fin E.dim,
        c j.succ * matchingGaussian P.dist (E.basis j.succ) z| ^ q
        ∂stdGaussian (EuclideanSpace ℝ Ω)) ^ q⁻¹ ≤
      (∫⁻ z, ENNReal.ofReal |∑ j : Fin (E.dim + 1),
        c j * matchingGaussian P.dist (E.basis j) z| ^ (2 : ℝ)
        ∂stdGaussian (EuclideanSpace ℝ Ω)) ^ (2 : ℝ)⁻¹
  intro c
  let v : EuclideanSpace ℝ Ω :=
    ∑ j : Fin E.dim, c j.succ • matchingGaussianVec P.dist (E.basis j.succ)
  have hsum (z : EuclideanSpace ℝ Ω) :
      ∑ j : Fin E.dim, c j.succ * matchingGaussian P.dist (E.basis j.succ) z = ⟪v, z⟫ := by
    simp only [v, sum_inner, real_inner_smul_left]
    exact sum_congr rfl fun j _ => by
      simp [matchingGaussian, E.expect_basis_of_ne_zero (Fin.succ_ne_zero j)]
  have hlin (z : EuclideanSpace ℝ Ω) :
      ∑ j : Fin (E.dim + 1), c j * matchingGaussian P.dist (E.basis j) z = c 0 + ⟪v, z⟫ := by
    rw [Fin.sum_univ_succ, show E.basis 0 = fun _ => 1 from funext E.basis_zero,
      matchingGaussian_const, mul_one]
    exact congrArg (c 0 + ·) (hsum z)
  simp_rw [hsum, hlin]
  exact lintegral_abs_add_mul_inner_stdGaussian_le hq hη (c 0) v

end MatchingGaussian

end Cslib.Probability.ProductSpace
