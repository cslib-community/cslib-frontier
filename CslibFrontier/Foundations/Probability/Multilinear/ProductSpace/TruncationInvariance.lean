/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Multilinear.ProductSpace.VectorInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries -- shake: keep
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Basic -- shake: keep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-Free Truncation, Mollification, and Non-Smooth Vector Invariance Infrastructure
Intermediate mollification, low-degree truncation, and convex-distance or Lipschitz vector
invariance infrastructure extending `VectorInvariance.lean` to arbitrary-degree multilinear
polynomials with decaying high-degree variance tails or `T_{1 - ε}` noise smoothing (background
context: [Mossel2010], Section 4, Theorem 4.2 & Corollary 4.3; [Raghavendra2009Thesis], Chapter 3,
Proposition 3.0.11 & Theorem 3.2; standalone source-checked results registration and CSP rounding
soundness remain downstream).
As in `VectorInvariance.lean`, the `MeasureEnsemble` statements under product measure `Measure.pi`
require independence only across blocks `i` while allowing dependence within each block `i`,
whereas Mossel's Hypothesis H3 ([Mossel2010], Section 4.1, p. 20) makes all comparison variables
independent (recovered by the canonical Gaussian specialization `(E i).toMatchingGaussianEnsemble`).
## Main definitions
* `Cslib.Probability.ProductSpace.vecPolyTailVar`: high-degree tail variance of formal vector
  multilinear polynomial coefficients.
* `Cslib.Probability.ProductSpace.clamp01`, `cubeDistSq`, `cubeProd`, `unitCube`, `probSimplex`,
  `distSqConvex`, `simplexDistSq`: cube/simplex geometry and squared-distance tests.
* `Cslib.Probability.ProductSpace.bumpKernel`, `bumpConst`, `mollify`: compactly-supported even
  `C^∞` bump mollification on `Fin d → ℝ`.
* `Cslib.Probability.ProductSpace.evalFamilyVars`, `evalFamilyGauss`, `evalFamilyGaussShift`:
  multilinear polynomial evaluation on correlated discrete and matching Gaussian families.
## Main results
* `Cslib.Probability.ProductSpace.truncation_invariance_distSqConvex`,
  `truncation_invariance_lipschitz`: degree-free vector invariance for general closed convex
  squared-distance and Lipschitz tests on block-independent hypercontractive `MeasureEnsemble`s.
* `Cslib.Probability.ProductSpace.mossel_truncation_invariance_cubeDistSq`,
  `mossel_truncation_invariance_cubeProd`: cube-distance and clamped-product degree-free truncation
  invariance bounds (background context: [Mossel2010], Theorem 4.2).
* `Cslib.Probability.ProductSpace.mossel_correlated_invariance_cubeDistSq`,
  `mossel_correlated_invariance_cubeProd`: correlated matching-Gaussian degree-free bounds
  (background context: [Mossel2010], Corollary 4.3).
* `Cslib.Probability.ProductSpace.evalVecPoly_noiseShift_eq_vecNoiseOp`: affine noise-shift
  identity relating `evalFamilyVars` and `vecNoiseOp` (background context: [Raghavendra2009Thesis],
  Proposition 3.0.11).
* `Cslib.Probability.ProductSpace.raghavendra_invariance_contDiff`,
  `raghavendra_invariance_distSqConvex`, `raghavendra_invariance_simplexDistSq`,
  `raghavendra_invariance_cubeDistSq`: `T_{1 - ε}`-smoothed correlated matching-Gaussian invariance
  for `C^3` and convex squared-distance tests (background context: [Raghavendra2009Thesis],
  Theorem 3.2).
## References
* [E. Mossel, *Gaussian Bounds for Noise Correlation of Functions*][Mossel2010], Section 4
  (background context: Theorem 4.2, Corollary 4.3).
* [E. Mossel, R. O'Donnell, and K. Oleszkiewicz, *Noise stability of functions with low
  influences: invariance and optimality*][MosselODonnellOleszkiewicz2010], Section 3.
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Chapter 11.
* [P. Raghavendra, *Approximating NP-hard Problems: Efficient Algorithms and their
  Limits*][Raghavendra2009Thesis], background context: Chapter 3 (Proposition 3.0.11, Theorem 3.2).
-/

public section
open Finset MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped BigOperators Convolution ENNReal RealInnerProductSpace Topology
namespace Cslib.Probability.ProductSpace

/-! ### 1. Degree-`k` truncation, noise attenuation, and orthogonal `L^2` tail bounds -/

section TruncationTail
variable {ι : Type*} [Fintype ι] {m : ι → ℕ} {d : ℕ} (coeff : (∀ i, Fin (m i + 1)) → Fin d → ℝ)
private def truncPoly (k : ℕ) (σ : ∀ i, Fin (m i + 1)) (r : Fin d) : ℝ :=
  if multiDeg σ ≤ k then coeff σ r else 0
private theorem truncPoly_eq_zero_of_lt {k : ℕ} {σ : ∀ i, Fin (m i + 1)} (r : Fin d)
    (h : k < multiDeg σ) : truncPoly coeff k σ r = 0 := by simp [truncPoly, not_le.mpr h]
private def noisePoly (ρ : ℝ) (σ : ∀ i, Fin (m i + 1)) (r : Fin d) : ℝ :=
  ρ ^ multiDeg σ * coeff σ r
private theorem noisePoly_fourierCoeff [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    {P : ∀ i, FiniteProbSpace (Ω i)} (E : ∀ i, OrthonormalBasisEnsemble (P i))
    (ρ : ℝ) (F : (∀ i, Ω i) → Fin d → ℝ) (σ : ∀ i, Fin ((E i).dim + 1)) (r : Fin d) :
    noisePoly (fun τ s => fourierCoeff E (fun x => F x s) τ) ρ σ r =
      fourierCoeff E (fun x => vecNoiseOp (fun i => (P i).dist) ρ F x r) σ := by
  simp only [noisePoly, vecNoiseOp, fourierCoeff_noiseOp]
section PolyStats
variable [DecidableEq ι]
/-- High-degree tail variance `∑ r, ∑_{|σ| > k} coeff σ r ^ 2`. -/
def vecPolyTailVar (k : ℕ) : ℝ := ∑ r : Fin d, ∑ σ with k < multiDeg σ, coeff σ r ^ 2
/-- Unfolding equation for `vecPolyTailVar`. -/
theorem vecPolyTailVar_eq (k : ℕ) : vecPolyTailVar coeff k =
    ∑ r : Fin d, ∑ σ with k < multiDeg σ, coeff σ r ^ 2 := by rw [vecPolyTailVar]
/-- `vecPolyTailVar` is nonnegative. -/
theorem vecPolyTailVar_nonneg (k : ℕ) : 0 ≤ vecPolyTailVar coeff k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
scoped grind_pattern vecPolyTailVar_nonneg => vecPolyTailVar coeff k
/-- Tail variance of the zero polynomial vanishes. -/
@[simp, scoped grind =] theorem vecPolyTailVar_zero (k : ℕ) :
    vecPolyTailVar (0 : (∀ i, Fin (m i + 1)) → Fin d → ℝ) k = 0 := by simp [vecPolyTailVar]
private def vecPolyLowDegInf (k : ℕ) (i : ι) : ℝ :=
  ∑ r : Fin d, ∑ σ with σ i ≠ 0 ∧ multiDeg σ ≤ k, coeff σ r ^ 2
private theorem vecPolyLowDegInf_fourierCoeff {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    {P : ∀ i, FiniteProbSpace (Ω i)} (E : ∀ i, OrthonormalBasisEnsemble (P i))
    (k : ℕ) (F : (∀ i, Ω i) → Fin d → ℝ) (i : ι) :
    vecPolyLowDegInf (fun σ r => fourierCoeff E (fun x => F x r) σ) k i =
      vecLowDegInfluence (fun j => (P j).dist) k i F :=
  sum_congr rfl fun r _ => (lowDegInfluence_eq_sum_fourierCoeff E k i (fun x => F x r)).symm
private theorem vecPolyLowDegInf_le_vecPolyInf (k : ℕ) (i : ι) :
    vecPolyLowDegInf coeff k i ≤ vecPolyInf coeff i := by
  rw [vecPolyInf_eq]
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg
    (fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩) fun _ _ _ => sq_nonneg _
private theorem vecPolyVar_truncPoly_le (k : ℕ) :
    vecPolyVar (truncPoly coeff k) ≤ vecPolyVar coeff := by
  rw [vecPolyVar_eq, vecPolyVar_eq]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by
    simp only [truncPoly]
    split_ifs <;> simp [sq_nonneg]
private theorem vecPolyInf_truncPoly (k : ℕ) (i : ι) :
    vecPolyInf (truncPoly coeff k) i = vecPolyLowDegInf coeff k i := by
  rw [vecPolyInf_eq, vecPolyLowDegInf]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_filter, sum_filter]
  exact sum_congr rfl fun σ _ => by
    by_cases h1 : σ i ≠ 0 <;> by_cases h2 : multiDeg σ ≤ k <;> simp [truncPoly, h1, h2]
private theorem vecPolyVar_noisePoly_le {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    vecPolyVar (noisePoly coeff ρ) ≤ vecPolyVar coeff := by
  rw [vecPolyVar_eq, vecPolyVar_eq]
  refine sum_le_sum fun r _ => sum_le_sum fun σ _ => ?_
  rw [noisePoly, mul_pow]
  have hsq : (ρ ^ multiDeg σ) ^ 2 ≤ 1 := sq_abs (ρ ^ multiDeg σ) ▸ abs_pow ρ (multiDeg σ) ▸
    pow_le_one₀ (pow_nonneg (abs_nonneg _) _) (pow_le_one₀ (abs_nonneg _) hρ)
  nlinarith [sq_nonneg (coeff σ r)]
private theorem vecPolyTailVar_noisePoly_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℕ) :
    vecPolyTailVar (noisePoly coeff ρ) k ≤ ρ ^ (2 * (k + 1)) * vecPolyVar coeff := by
  rw [vecPolyTailVar_eq, vecPolyVar_eq, mul_sum]
  refine sum_le_sum fun _ _ => ?_
  rw [mul_sum]
  refine (sum_le_sum fun σ hσ => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun _ hσ =>
    mem_filter.mpr ⟨mem_univ _, fun h0 => by simpa [h0] using (mem_filter.mp hσ).2⟩)
      fun _ _ _ => by positivity)
  rw [noisePoly, mul_pow, ← pow_mul, mul_comm (multiDeg σ) 2]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hρ0 hρ1 (Nat.mul_le_mul_left 2 (mem_filter.mp hσ).2)) (sq_nonneg _)
private theorem evalVecPoly_sub_trunc (k : ℕ) (v : ∀ i, Fin (m i + 1) → ℝ) (r : Fin d) :
    evalVecPoly coeff v r - evalVecPoly (truncPoly coeff k) v r =
      evalPoly (fun σ => coeff σ r - truncPoly coeff k σ r) v := by
  simp only [evalVecPoly, evalPoly, sub_mul, sum_sub_distrib]
private abbrev evalEns {Ω₀ : ι → Type*} [∀ i, MeasurableSpace (Ω₀ i)] {ρ : ∀ i, Measure (Ω₀ i)}
    (H : ∀ i, MeasureEnsemble (Ω₀ i) (ρ i)) (c : (∀ i, Fin ((H i).dim + 1)) → Fin d → ℝ)
    (x : ∀ i, Ω₀ i) : Fin d → ℝ := evalVecPoly c fun i j => (H i).basis j (x i)
variable {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
variable [∀ i, IsProbabilityMeasure (μ i)] (E : ∀ i, MeasureEnsemble (Ω i) (μ i))
private theorem integrable_evalPoly_mul_evalPoly (a b : (∀ i, Fin ((E i).dim + 1)) → ℝ) :
    Integrable (fun x : ∀ i, Ω i => evalPoly a (fun i j => (E i).basis j (x i)) *
      evalPoly b (fun i j => (E i).basis j (x i))) (Measure.pi μ) := by
  rw [show (fun x : ∀ i, Ω i => evalPoly a (fun i j => (E i).basis j (x i)) *
      evalPoly b (fun i j => (E i).basis j (x i))) = fun x => ∑ σ, ∑ τ, (a σ * b τ) *
      ∏ i, ((E i).basis (σ i) (x i) * (E i).basis (τ i) (x i)) from funext fun _ => by
        simp only [evalPoly, sum_mul, mul_sum, prod_mul_distrib]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    (Integrable.fintype_prod_dep fun i =>
      ((E i).memLp_two _).integrable_mul ((E i).memLp_two _)).const_mul _
private theorem integral_evalPoly_mul_evalPoly (a b : (∀ i, Fin ((E i).dim + 1)) → ℝ) :
    ∫ x, evalPoly a (fun i j => (E i).basis j (x i)) *
      evalPoly b (fun i j => (E i).basis j (x i)) ∂Measure.pi μ = ∑ σ, a σ * b σ := by
  let v (x : ∀ i, Ω i) i j := (E i).basis j (x i)
  have hsq c : Integrable (fun x => evalPoly c (v x) ^ 2) (Measure.pi μ) := by
    simpa only [sq] using integrable_evalPoly_mul_evalPoly E c c
  rw [show (fun x => evalPoly a (v x) * evalPoly b (v x)) = fun x => (1 / 4 : ℝ) *
      (evalPoly (a + b) (v x) ^ 2 - evalPoly (a - b) (v x) ^ 2) from funext fun _ => by
      simp only [evalPoly, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, sum_add_distrib,
        sum_sub_distrib]
      ring, integral_const_mul, integral_sub (hsq _) (hsq _), integral_evalPoly_sq E (a + b),
    integral_evalPoly_sq E (a - b), ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => by
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
private theorem integral_sum_sq_sub_truncPoly (k : ℕ) (c : (∀ i, Fin ((E i).dim + 1)) → Fin d → ℝ) :
    ∫ x, ∑ r : Fin d, (evalVecPoly c (fun i j => (E i).basis j (x i)) r -
        evalVecPoly (truncPoly c k) (fun i j => (E i).basis j (x i)) r) ^ 2
        ∂Measure.pi μ = vecPolyTailVar c k := by
  simp_rw [evalVecPoly_sub_trunc]
  rw [integral_finsetSum _ fun _ _ => by
      simpa only [sq] using integrable_evalPoly_mul_evalPoly E _ _, vecPolyTailVar_eq]
  exact sum_congr rfl fun _ _ => (integral_evalPoly_sq E _).trans
    ((sum_congr rfl fun σ _ => by by_cases h : multiDeg σ ≤ k <;> simp [truncPoly, h, not_lt]
      ).trans (sum_filter ..).symm)
private theorem integral_sum_truncPoly_mul_sub (k : ℕ)
    (c : (∀ i, Fin ((E i).dim + 1)) → Fin d → ℝ) :
    ∫ x, ∑ r : Fin d, evalVecPoly (truncPoly c k) (fun i j => (E i).basis j (x i)) r *
        (evalVecPoly c (fun i j => (E i).basis j (x i)) r -
          evalVecPoly (truncPoly c k) (fun i j => (E i).basis j (x i)) r) ∂Measure.pi μ = 0 := by
  simp_rw [evalVecPoly_sub_trunc, evalVecPoly]
  rw [integral_finsetSum _ fun _ _ => integrable_evalPoly_mul_evalPoly E _ _]
  exact sum_eq_zero fun _ _ => (integral_evalPoly_mul_evalPoly E _ _).trans
    (sum_eq_zero fun σ _ => by by_cases h : multiDeg σ ≤ k <;> simp [truncPoly, h])
end PolyStats
end TruncationTail

/-! ### 2. Convex squared distance, unit cube, probability simplex, and `L^2` truncation -/

section ConvexDistance
/-- Clamp a real number to `[0, 1]`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)
theorem clamp01_eq (t : ℝ) : clamp01 t = max 0 (min t 1) := by rw [clamp01]
@[simp, scoped grind =] theorem clamp01_zero : clamp01 0 = 0 := by simp [clamp01]
@[simp, scoped grind =] theorem clamp01_one : clamp01 1 = 1 := by simp [clamp01]
theorem clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
theorem abs_clamp01_sub_clamp01_le (s t : ℝ) : |clamp01 s - clamp01 t| ≤ |s - t| := by
  rw [clamp01_eq, clamp01_eq, max_comm 0 (min s 1), max_comm 0 (min t 1)]
  exact (abs_max_sub_max_le_abs _ _ 0).trans (by simpa using abs_min_sub_min_le_max s 1 t 1)
variable {d : ℕ}
/-- Squared Euclidean distance to `[0, 1]^d` ([Mossel2010] `ζ`, [Raghavendra2009Thesis] `ξ`). -/
def cubeDistSq (x : Fin d → ℝ) : ℝ := ∑ r : Fin d, (x r - clamp01 (x r)) ^ 2
theorem cubeDistSq_eq (x : Fin d → ℝ) :
    cubeDistSq x = ∑ r : Fin d, (x r - clamp01 (x r)) ^ 2 := by rw [cubeDistSq]
theorem cubeDistSq_nonneg (x : Fin d → ℝ) : 0 ≤ cubeDistSq x := sum_nonneg fun _ _ => sq_nonneg _
scoped grind_pattern cubeDistSq_nonneg => cubeDistSq x
@[simp, scoped grind =] theorem cubeDistSq_zero : cubeDistSq (0 : Fin d → ℝ) = 0 := by
  simp [cubeDistSq]
/-- Clamped coordinate product `∏ r, clamp01 (x r)` ([Mossel2010] `χ`). -/
def cubeProd (x : Fin d → ℝ) : ℝ := ∏ r : Fin d, clamp01 (x r)
theorem cubeProd_eq (x : Fin d → ℝ) : cubeProd x = ∏ r : Fin d, clamp01 (x r) := by rw [cubeProd]
theorem cubeProd_nonneg (x : Fin d → ℝ) : 0 ≤ cubeProd x :=
  cubeProd_eq x ▸ prod_nonneg fun _ _ => (clamp01_mem_Icc _).1
scoped grind_pattern cubeProd_nonneg => cubeProd x
theorem cubeProd_le_one (x : Fin d → ℝ) : cubeProd x ≤ 1 := cubeProd_eq x ▸
  Finset.prod_le_one₀ (fun _ _ => (clamp01_mem_Icc _).1) fun _ _ => (clamp01_mem_Icc _).2
private theorem abs_cubeProd_sub_cubeProd_le_sum (x y : Fin d → ℝ) :
    |cubeProd x - cubeProd y| ≤ ∑ r : Fin d, |x r - y r| := by
  have hle1 {u v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : |u * v| ≤ |u| := by
    rw [abs_mul, abs_of_nonneg hv0]
    exact mul_le_of_le_one_right (abs_nonneg u) hv1
  have hprod (s : Finset (Fin d)) : |∏ r ∈ s, clamp01 (x r) - ∏ r ∈ s, clamp01 (y r)| ≤
      ∑ r ∈ s, |clamp01 (x r) - clamp01 (y r)| := s.induction_on (by simp) fun j s hj ih => by
    rw [prod_insert hj, prod_insert hj, sum_insert hj,
      show clamp01 (x j) * ∏ r ∈ s, clamp01 (x r) - clamp01 (y j) * ∏ r ∈ s, clamp01 (y r) =
        (clamp01 (x j) - clamp01 (y j)) * ∏ r ∈ s, clamp01 (x r) +
          clamp01 (y j) * (∏ r ∈ s, clamp01 (x r) - ∏ r ∈ s, clamp01 (y r)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hle1 (prod_nonneg fun _ _ => (clamp01_mem_Icc _).1)
        (prod_le_one₀ (fun _ _ => (clamp01_mem_Icc _).1) fun _ _ => (clamp01_mem_Icc _).2))
      ((mul_comm (∏ r ∈ s, clamp01 (x r) - ∏ r ∈ s, clamp01 (y r)) (clamp01 (y j)) ▸
        hle1 (clamp01_mem_Icc (y j)).1 (clamp01_mem_Icc (y j)).2).trans ih))
  exact cubeProd_eq x ▸ cubeProd_eq y ▸
    (hprod univ).trans (sum_le_sum fun _ _ => abs_clamp01_sub_clamp01_le _ _)
theorem abs_cubeProd_sub_cubeProd_le_pi (x y : Fin d → ℝ) :
    |cubeProd x - cubeProd y| ≤ (d : ℝ) * ‖x - y‖ :=
  (abs_cubeProd_sub_cubeProd_le_sum x y).trans ((sum_le_sum fun r _ =>
    (Real.norm_eq_abs (x r - y r)).symm ▸ norm_le_pi_norm (x - y) r).trans_eq (by simp))
theorem abs_cubeProd_sub_cubeProd_le_euclid (x y : Fin d → ℝ) :
    |cubeProd x - cubeProd y| ≤ √(d : ℝ) * √(∑ r : Fin d, (x r - y r) ^ 2) :=
  (abs_cubeProd_sub_cubeProd_le_sum x y).trans (sum_abs_le_sqrt_sum_sq (x - y))
/-- Unit hypercube `[0, 1]^d` inside `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {w | ∀ r : Fin d, w r ∈ Set.Icc (0 : ℝ) 1}
theorem unitCube_eq (d : ℕ) : unitCube d = {w | ∀ r, w r ∈ Set.Icc (0 : ℝ) 1} := by rw [unitCube]
@[simp, scoped grind =] theorem mem_unitCube {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ unitCube d ↔ ∀ r : Fin d, w r ∈ Set.Icc (0 : ℝ) 1 := by simp [unitCube]
/-- Standard probability simplex `Δ_d` inside `EuclideanSpace ℝ (Fin d)`. -/
def probSimplex (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {w | (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1}
theorem probSimplex_eq (d : ℕ) :
    probSimplex d = {w | (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1} := by rw [probSimplex]
@[simp, scoped grind =] theorem mem_probSimplex {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ probSimplex d ↔ (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 := by simp [probSimplex]
private theorem norm_sq_toLp (u : Fin d → ℝ) : ‖WithLp.toLp 2 u‖ ^ 2 = ∑ r : Fin d, u r ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  exact sum_congr rfl fun _ _ => by simp [Real.norm_eq_abs, sq_abs]
private theorem inner_toLp (u v : EuclideanSpace ℝ (Fin d)) : ⟪u, v⟫_ℝ = ∑ r : Fin d, u r * v r :=
  by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
/-- `unitCube d` is nonempty, closed, convex, and contained in the ball of radius `√d`. -/
theorem unitCube_props (d : ℕ) : (unitCube d).Nonempty ∧ IsClosed (unitCube d) ∧
    Convex ℝ (unitCube d) ∧ unitCube d ⊆ Metric.closedBall 0 √(d : ℝ) :=
  ⟨⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩, (Set.ext fun _ => by simp [mem_unitCube, Set.mem_iInter] :
      unitCube d = ⋂ r : Fin d, (EuclideanSpace.proj r) ⁻¹' Set.Icc (0 : ℝ) 1) ▸
      isClosed_iInter fun r => isClosed_Icc.preimage (EuclideanSpace.proj r).continuous,
    fun _ hx _ hy _ _ ha hb hab r => ⟨add_nonneg (mul_nonneg ha (hx r).1) (mul_nonneg hb (hy r).1),
      by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [(hx r).2, (hy r).2]⟩,
    fun w hw => Metric.mem_closedBall.mpr <| dist_zero_right w ▸ EuclideanSpace.norm_eq w ▸
      Real.sqrt_le_sqrt ((sum_le_sum (g := fun _ => (1 : ℝ)) fun r _ => by
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [(hw r).1, (hw r).2]).trans_eq (by simp))⟩
/-- For `0 < d`, `probSimplex d` is nonempty, closed, convex, and contained in the unit ball. -/
theorem probSimplex_props {d : ℕ} (hd : 0 < d) : (probSimplex d).Nonempty ∧
    IsClosed (probSimplex d) ∧ Convex ℝ (probSimplex d) ∧ probSimplex d ⊆ Metric.closedBall 0 1 :=
  ⟨⟨WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1), ⟨fun r => by by_cases h : r = ⟨0, hd⟩ <;> simp [h],
      by simp⟩⟩,
    (Set.ext fun _ => by simp [mem_probSimplex, Set.mem_inter_iff, Set.mem_iInter] :
      probSimplex d = (⋂ r : Fin d, (EuclideanSpace.proj r) ⁻¹' Set.Ici (0 : ℝ)) ∩
        (fun w : EuclideanSpace ℝ (Fin d) => ∑ r : Fin d, w r) ⁻¹' {1}) ▸
      (isClosed_iInter fun r => isClosed_Ici.preimage (EuclideanSpace.proj r).continuous).inter
        (isClosed_singleton.preimage (by fun_prop)),
    fun _ hx _ hy _ _ ha hb hab => ⟨fun r => add_nonneg (mul_nonneg ha (hx.1 r))
      (mul_nonneg hb (hy.1 r)), by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        sum_add_distrib, ← mul_sum, hx.2, hy.2, mul_one, hab]⟩,
    fun w hw => Metric.mem_closedBall.mpr <| dist_zero_right w ▸ EuclideanSpace.norm_eq w ▸
      (Real.sqrt_le_sqrt ((sum_le_sum fun r _ => by
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [hw.1 r, (single_le_sum (fun s _ => hw.1 s) (mem_univ r)).trans_eq hw.2]).trans_eq
        hw.2)).trans_eq Real.sqrt_one⟩
/-- Squared Euclidean distance from `x : Fin d → ℝ` to `K ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def distSqConvex (K : Set (EuclideanSpace ℝ (Fin d))) (x : Fin d → ℝ) : ℝ :=
  Metric.infDist (WithLp.toLp 2 x) K ^ 2
theorem distSqConvex_eq (K : Set (EuclideanSpace ℝ (Fin d))) (x : Fin d → ℝ) :
    distSqConvex K x = Metric.infDist (WithLp.toLp 2 x) K ^ 2 := by rw [distSqConvex]
theorem distSqConvex_nonneg (K : Set (EuclideanSpace ℝ (Fin d))) (x : Fin d → ℝ) :
    0 ≤ distSqConvex K x := sq_nonneg _
scoped grind_pattern distSqConvex_nonneg => distSqConvex K x
theorem continuous_distSqConvex {K : Set (EuclideanSpace ℝ (Fin d))} :
    Continuous (distSqConvex K) :=
  ((Metric.continuous_infDist_pt K).comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))).pow 2
/-- Squared Euclidean distance to the probability simplex `Δ_d`. -/
noncomputable def simplexDistSq (x : Fin d → ℝ) : ℝ := distSqConvex (probSimplex d) x
theorem simplexDistSq_eq (x : Fin d → ℝ) :
    simplexDistSq x = distSqConvex (probSimplex d) x := by rw [simplexDistSq]
theorem simplexDistSq_nonneg (x : Fin d → ℝ) : 0 ≤ simplexDistSq x := distSqConvex_nonneg _ _
scoped grind_pattern simplexDistSq_nonneg => simplexDistSq x
/-- `distSqConvex (unitCube d)` agrees identically with Mossel's `cubeDistSq` (`ζ` / `ξ`). -/
theorem distSqConvex_unitCube (x : Fin d → ℝ) : distSqConvex (unitCube d) x = cubeDistSq x :=
  have hmin : ‖WithLp.toLp 2 x - WithLp.toLp 2 fun r => clamp01 (x r)‖ =
      ⨅ w : unitCube d, ‖WithLp.toLp 2 x - w‖ :=
    (norm_eq_iInf_iff_real_inner_le_zero (unitCube_props d).2.2.1
      fun r => clamp01_mem_Icc (x r)).mpr fun w hw => inner_toLp _ _ ▸ sum_nonpos fun r _ => by
        change (x r - clamp01 (x r)) * (w r - clamp01 (x r)) ≤ 0
        simp only [clamp01_eq, max_def, min_def]
        split_ifs <;> nlinarith [(hw r).1, (hw r).2]
  by rw [distSqConvex_eq, Metric.infDist_eq_iInf.trans ((congrArg iInf (funext fun _ =>
    dist_eq_norm _ _)).trans hmin.symm), show WithLp.toLp 2 x - WithLp.toLp 2 (fun r =>
    clamp01 (x r)) = WithLp.toLp 2 fun r => x r - clamp01 (x r) from rfl, norm_sq_toLp,
    cubeDistSq_eq]
private theorem infDist_sq_sub_bounds {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) (u : EuclideanSpace ℝ (Fin d)) :
    ∃ p ∈ K, ∀ v : EuclideanSpace ℝ (Fin d),
      2 * ⟪u - p, v - u⟫_ℝ ≤ Metric.infDist v K ^ 2 - Metric.infDist u K ^ 2 ∧
      Metric.infDist v K ^ 2 - Metric.infDist u K ^ 2 ≤ 2 * ⟪u - p, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
  have hinf z : Metric.infDist z K = ⨅ w : K, ‖z - w‖ :=
    Metric.infDist_eq_iInf.trans (congrArg iInf (funext fun _ => dist_eq_norm _ _))
  obtain ⟨p, hpK, hpmin⟩ := exists_norm_eq_iInf_of_complete_convex hKne hKcl.isComplete hKconv u
  refine ⟨p, hpK, fun v => ?_⟩
  obtain ⟨q, hqK, hqmin⟩ := exists_norm_eq_iInf_of_complete_convex hKne hKcl.isComplete hKconv v
  have hup : ‖v - q‖ ^ 2 ≤ ‖v - p‖ ^ 2 := hqmin ▸ hinf v ▸ pow_le_pow_left₀ Metric.infDist_nonneg
    ((Metric.infDist_le_dist_of_mem hpK).trans_eq (dist_eq_norm v p)) 2
  have h1 : ‖v - p‖ ^ 2 = ‖u - p‖ ^ 2 + 2 * ⟪u - p, v - u⟫_ℝ + ‖v - u‖ ^ 2 :=
    (show v - p = (u - p) + (v - u) by abel) ▸ (norm_add_sq_real ..).trans (by ring)
  have hsub : ⟪u - p, (v - q) - (u - p)⟫_ℝ = ⟪u - p, v - u⟫_ℝ - ⟪u - p, q - p⟫_ℝ := by
    rw [show (v - q) - (u - p) = (v - u) - (q - p) by abel, inner_sub_right]
  have hns : ‖v - q‖ ^ 2 = ‖u - p‖ ^ 2 + 2 * (⟪u - p, v - u⟫_ℝ - ⟪u - p, q - p⟫_ℝ) +
      ‖(v - q) - (u - p)‖ ^ 2 :=
    ((congrArg (‖·‖ ^ 2) (by abel : v - q = (u - p) + ((v - q) - (u - p)))).trans
      (norm_add_sq_real ..)).trans (by rw [hsub])
  rw [hinf u, hinf v, ← hpmin, ← hqmin]
  exact ⟨by linarith [sq_nonneg ‖(v - q) - (u - p)‖,
    (norm_eq_iInf_iff_real_inner_le_zero hKconv hpK).mp hpmin q hqK], by linarith⟩
private theorem continuous_of_pi_lipschitz {d : ℕ} {f : (Fin d → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y => (Real.dist_eq ..).trans_le
    ((hf x y).trans_eq (congrArg (L * ·) (dist_eq_norm x y).symm))).continuous
private theorem continuous_of_euclid_lipschitz {d : ℕ} {f : (Fin d → ℝ) → ℝ} {L₂ : ℝ}
    (hL₂ : 0 ≤ L₂) (hf : ∀ x y, |f x - f y| ≤ L₂ * √(∑ r : Fin d, (x r - y r) ^ 2)) :
    Continuous f := continuous_of_pi_lipschitz (by positivity : 0 ≤ L₂ * √(d : ℝ)) fun x y => by
  have hsq : ∑ r : Fin d, (x r - y r) ^ 2 ≤ (d : ℝ) * ‖x - y‖ ^ 2 := (sum_le_sum
    (g := fun _ => ‖x - y‖ ^ 2) fun r _ => by
      rw [← sq_abs (x r - y r), ← Real.norm_eq_abs (x r - y r)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x - y) r) 2).trans_eq (by simp)
  exact (hf x y).trans ((mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hsq).trans_eq <| by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg _)]) hL₂).trans_eq
    (mul_assoc ..).symm)
private theorem radius_nonneg {K : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hKne : K.Nonempty) (hKR : K ⊆ Metric.closedBall 0 R) : 0 ≤ R := let ⟨p, hp⟩ := hKne
  (dist_nonneg (x := p) (y := 0)).trans (Metric.mem_closedBall.mp (hKR hp))
section L2Trunc
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} {Ω : ι → Type*}
variable [∀ i, MeasurableSpace (Ω i)] {ρ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (ρ i)]
variable (H : ∀ i, MeasureEnsemble (Ω i) (ρ i))
private theorem nonneg_or_truncPoly_eq {m : ι → ℕ} {c : (∀ i, Fin (m i + 1)) → Fin d → ℝ}
    {k : ℕ} {γ V : ℝ} (hγ1 : γ ≤ 1) (htail : vecPolyTailVar c k ≤ V * (1 - γ) ^ (2 * k)) :
    0 ≤ V ∨ (truncPoly c k = c ∧ (1 - γ) ^ k = 0) := by
  rcases lt_or_ge 0 ((1 - γ) ^ (2 * k)) with hpos | hle
  · exact Or.inl (nonneg_of_mul_nonneg_left ((vecPolyTailVar_nonneg c k).trans htail) hpos)
  · have h0 : (1 - γ) ^ (2 * k) = 0 := le_antisymm hle (pow_nonneg (by linarith) _)
    have ht0 : vecPolyTailVar c k = 0 :=
      le_antisymm (by simpa [h0] using htail) (vecPolyTailVar_nonneg c k)
    refine Or.inr ⟨funext fun σ => funext fun r => ?_,
      (eq_zero_of_pow_eq_zero h0).symm ▸ zero_pow (fun hk => by simp [hk] at h0)⟩
    by_cases hk : multiDeg σ ≤ k
    · simp [truncPoly, hk]
    · have hr := (sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).mp
        (vecPolyTailVar_eq c k ▸ ht0) r (mem_univ r)
      simpa [truncPoly, hk, eq_comm] using
        (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hr σ
          (mem_filter.mpr ⟨mem_univ σ, not_le.mp hk⟩)
private theorem evalVecPoly_meas_and_sq (c : (∀ i, Fin ((H i).dim + 1)) → Fin d → ℝ) :
    Measurable (evalEns H c) ∧ ∀ r, Integrable (fun x => evalEns H c x r ^ 2) (Measure.pi ρ) :=
  ⟨measurable_pi_iff.mpr fun _ => Finset.measurable_sum _ fun _ _ => (Finset.measurable_prod _
      fun i _ => ((H i).measurable _).comp (measurable_pi_apply i)).const_mul _,
    fun r => by simpa only [evalEns, evalVecPoly, sq] using integrable_evalPoly_mul_evalPoly H _ _⟩
private theorem integrable_of_quad_growth (c : (∀ i, Fin ((H i).dim + 1)) → Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) {A B : ℝ}
    (hbd : ∀ v, |f v| ≤ A + B * ∑ r : Fin d, v r ^ 2) :
    Integrable (fun x => f (evalEns H c x)) (Measure.pi ρ) :=
  ((integrable_const A).add ((integrable_finsetSum _ fun r _ =>
    (evalVecPoly_meas_and_sq H c).2 r).const_mul B)).mono' (hf.comp_aestronglyMeasurable
      (evalVecPoly_meas_and_sq H c).1.aestronglyMeasurable)
    (ae_of_all _ fun _ => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hbd _)
private theorem integrable_distSqConvex_evalVecPoly (c : (∀ i, Fin ((H i).dim + 1)) → Fin d → ℝ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty) {R : ℝ}
    (hKR : K ⊆ Metric.closedBall 0 R) :
    Integrable (fun x => distSqConvex K (evalEns H c x)) (Measure.pi ρ) := let ⟨w₀, hw₀⟩ := hKne
  integrable_of_quad_growth H c continuous_distSqConvex (A := 2 * R ^ 2) (B := 2) fun v => by
    rw [abs_of_nonneg (distSqConvex_nonneg K v), distSqConvex_eq]
    nlinarith [pow_le_pow_left₀ Metric.infDist_nonneg ((Metric.infDist_le_dist_of_mem hw₀).trans_eq
      (dist_eq_norm (WithLp.toLp 2 v) w₀)) 2, norm_sub_le (WithLp.toLp 2 v) w₀,
      sq_nonneg (‖WithLp.toLp 2 v‖ - ‖w₀‖), norm_nonneg (WithLp.toLp 2 v - w₀),
      norm_nonneg (WithLp.toLp 2 v), norm_nonneg w₀, norm_sq_toLp v, pow_le_pow_left₀
        (norm_nonneg w₀) (by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hw₀) 2]
private theorem integrable_euclid_lipschitz_evalVecPoly (c : (∀ i, Fin ((H i).dim + 1)) → Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) {L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hf : ∀ x y, |f x - f y| ≤ L₂ * √(∑ r : Fin d, (x r - y r) ^ 2)) :
    Integrable (fun x => f (evalEns H c x)) (Measure.pi ρ) :=
  integrable_of_quad_growth H c hf_cont (A := |f 0| + L₂) (B := L₂) fun v => by
    have h0 : |f v - f 0| ≤ L₂ * √(∑ r : Fin d, v r ^ 2) := by simpa using hf v 0
    nlinarith [abs_sub_abs_le_abs_sub (f v) (f 0), mul_le_mul_of_nonneg_left
      (by nlinarith [Real.sq_sqrt (sum_nonneg (s := univ) fun r _ => sq_nonneg (v r)),
        sq_nonneg (√(∑ r : Fin d, v r ^ 2) - 1)] : √(∑ r : Fin d, v r ^ 2) ≤ 1 + ∑ r, v r ^ 2) hL₂]
private theorem tail_sqrt_and_int (k : ℕ) (c : (∀ i, Fin ((H i).dim + 1)) → Fin d → ℝ)
    {γ V : ℝ} (hγ1 : γ ≤ 1) (hV0 : 0 ≤ V) (htail : vecPolyTailVar c k ≤ V * (1 - γ) ^ (2 * k)) :
    let b x r := evalEns H c x r - evalEns H (truncPoly c k) x r
    Integrable (fun x => ∑ r : Fin d, b x r ^ 2) (Measure.pi ρ) ∧
    Integrable (fun x => √(∑ r : Fin d, b x r ^ 2)) (Measure.pi ρ) ∧
    ∫ x, √(∑ r : Fin d, b x r ^ 2) ∂Measure.pi ρ ≤ √V * (1 - γ) ^ k := by
  intro b
  have hb_sq : Integrable (fun x => ∑ r : Fin d, b x r ^ 2) (Measure.pi ρ) :=
    integrable_finsetSum _ fun r _ => by
      simpa only [b, evalEns, evalVecPoly_sub_trunc, sq] using
        integrable_evalPoly_mul_evalPoly H (fun σ => c σ r - truncPoly c k σ r) _
  have hb_n : Integrable (fun x => √(∑ r : Fin d, b x r ^ 2)) (Measure.pi ρ) :=
    ((integrable_const (1 : ℝ)).add hb_sq).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
      hb_sq.aestronglyMeasurable) (ae_of_all _ fun x => (Real.norm_of_nonneg
        (Real.sqrt_nonneg _)).symm ▸ by
      dsimp only [Pi.add_apply]
      nlinarith [Real.sq_sqrt (sum_nonneg (s := univ) fun r _ => sq_nonneg (b x r)),
        sq_nonneg (√(∑ r : Fin d, b x r ^ 2) - 1)])
  have hvar := ProbabilityTheory.variance_nonneg (fun x => √(∑ r : Fin d, b x r ^ 2)) (Measure.pi ρ)
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hb_n.aestronglyMeasurable).mpr <| by
    simpa only [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] using hb_sq)] at hvar
  simp only [Pi.pow_apply, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), b, evalEns,
    integral_sum_sq_sub_truncPoly H k c] at hvar
  exact ⟨hb_sq, hb_n, (Real.le_sqrt_of_sq_le (by linarith)).trans <| (Real.sqrt_le_sqrt
    htail).trans_eq (by rw [Real.sqrt_mul hV0, show 2 * k = k * 2 by ring, pow_mul,
      Real.sqrt_sq (pow_nonneg (by linarith) k)])⟩
private theorem abs_integral_distSqConvex_sub_truncPoly (k : ℕ)
    (c : (∀ i, Fin ((H i).dim + 1)) → Fin d → ℝ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) {R γ V : ℝ} (hKR : K ⊆ Metric.closedBall 0 R) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (htail : vecPolyTailVar c k ≤ V * (1 - γ) ^ (2 * k)) :
    |∫ x, distSqConvex K (evalVecPoly c fun i j => (H i).basis j (x i)) ∂Measure.pi ρ -
      ∫ x, distSqConvex K (evalVecPoly (truncPoly c k) fun i j => (H i).basis j (x i))
        ∂Measure.pi ρ| ≤ (2 * R * √V + V) * (1 - γ) ^ k := by
  have hR := radius_nonneg hKne hKR
  rcases nonneg_or_truncPoly_eq hγ1 htail with hV0 | ⟨htr, hpow⟩
  · let a := evalEns H (truncPoly c k)
    let cF := evalEns H c
    let b x := cF x - a x
    have hpw x : |distSqConvex K (cF x) - distSqConvex K (a x) - 2 * ∑ r : Fin d, a x r * b x r| ≤
        2 * R * √(∑ r : Fin d, b x r ^ 2) + ∑ r : Fin d, b x r ^ 2 := by
      obtain ⟨p, hpK, hp⟩ := infDist_sq_sub_bounds hKne hKcl hKconv (WithLp.toLp 2 (a x))
      obtain ⟨hlo, hhi⟩ := hp (WithLp.toLp 2 (cF x))
      rw [show WithLp.toLp 2 (cF x) - WithLp.toLp 2 (a x) = WithLp.toLp 2 (b x) from rfl,
        ← distSqConvex_eq, ← distSqConvex_eq, inner_sub_left, inner_toLp] at hlo hhi
      have hpR : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hpK
      have habs := abs_le.mp ((abs_real_inner_le_norm p (WithLp.toLp 2 (b x))).trans
        ((mul_le_mul_of_nonneg_right hpR (norm_nonneg _)).trans_eq (congrArg (R * ·)
          ((Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt (norm_sq_toLp (b x)))))))
      rw [norm_sq_toLp] at hhi
      exact abs_le.mpr ⟨by linarith [sum_nonneg (s := univ) fun r _ => sq_nonneg (b x r)], by
        linarith⟩
    obtain ⟨hbsq, hbn, hcs⟩ := tail_sqrt_and_int H k c hγ1 hV0 htail
    have hint c' := integrable_distSqConvex_evalVecPoly H c' hKne hKR
    have hip : Integrable (fun x => 2 * ∑ r : Fin d, a x r * b x r) (Measure.pi ρ) :=
      (integrable_finsetSum _ fun r _ => by
        simp_rw [b, a, cF, evalEns, Pi.sub_apply, evalVecPoly_sub_trunc, evalVecPoly]
        exact integrable_evalPoly_mul_evalPoly H _ _).const_mul 2
    have hle := abs_integral_le_integral_abs.trans (integral_mono (((hint c).sub (hint _)).sub
      hip).abs ((hbn.const_mul (2 * R)).add hbsq) hpw)
    dsimp only [Pi.add_apply, Pi.sub_apply] at hle
    rw [integral_sub (f := fun x => distSqConvex K (cF x) - distSqConvex K (a x))
        ((hint c).sub (hint _)) hip, integral_sub (hint c) (hint _),
      show ∫ x, 2 * ∑ r : Fin d, a x r * b x r ∂Measure.pi ρ = 0 by simp only
        [a, b, cF, evalEns, Pi.sub_apply, integral_const_mul, integral_sum_truncPoly_mul_sub H k c,
          mul_zero], sub_zero, integral_add (hbn.const_mul (2 * R)) hbsq, integral_const_mul,
      integral_sum_sq_sub_truncPoly H k c] at hle
    linarith [mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * R),
      htail.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) (by linarith)
        (by omega) : (1 - γ) ^ (2 * k) ≤ (1 - γ) ^ k) hV0)]
  · rw [htr, hpow, sub_self, abs_zero, mul_zero]
private theorem abs_integral_lipschitz_sub_truncPoly (k : ℕ)
    (c : (∀ i, Fin ((H i).dim + 1)) → Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} {L₂ γ V : ℝ} (hL₂ : 0 ≤ L₂)
    (hf : ∀ x y, |f x - f y| ≤ L₂ * √(∑ r : Fin d, (x r - y r) ^ 2))
    (hγ1 : γ ≤ 1) (htail : vecPolyTailVar c k ≤ V * (1 - γ) ^ (2 * k)) :
    |∫ x, f (evalVecPoly c fun i j => (H i).basis j (x i)) ∂Measure.pi ρ -
      ∫ x, f (evalVecPoly (truncPoly c k) fun i j => (H i).basis j (x i)) ∂Measure.pi ρ| ≤
      L₂ * √V * (1 - γ) ^ k := by
  rcases nonneg_or_truncPoly_eq hγ1 htail with hV0 | ⟨htr, hpow⟩
  · have hfc := continuous_of_euclid_lipschitz hL₂ hf
    obtain ⟨_, hbn, hcs⟩ := tail_sqrt_and_int H k c hγ1 hV0 htail
    have hint c' := integrable_euclid_lipschitz_evalVecPoly H c' hfc hL₂ hf
    exact (integral_sub (hint c) (hint _)) ▸ (abs_integral_le_integral_abs.trans ((integral_mono
      ((hint c).sub (hint _)).abs (hbn.const_mul L₂) fun _ => hf _ _).trans_eq
      (integral_const_mul _ _))).trans ((mul_le_mul_of_nonneg_left hcs hL₂).trans_eq (by ring))
  · rw [htr, hpow, sub_self, abs_zero, mul_zero]
end L2Trunc
end ConvexDistance

/-! ### 3. Compactly-supported even `C^∞` bump mollification on `Fin d → ℝ` -/

section Mollifier
/-- Normalized compactly-supported even `C^∞` 1D bump kernel supported in `[-1, 1]`. -/
noncomputable def bumpKernel (t : ℝ) : ℝ :=
  (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).normed volume t
theorem bumpKernel_eq (t : ℝ) : bumpKernel t =
    (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).normed volume t := by
  rw [bumpKernel]
/-- Universal `L^1` derivative constant `≥ 1` for `bumpKernel` up to order `3`. -/
noncomputable def bumpConst : ℝ := 1 + ∑ m ∈ Finset.range 4, ∫ t : ℝ, |iteratedDeriv m bumpKernel t|
theorem bumpConst_eq : bumpConst =
    1 + ∑ m ∈ Finset.range 4, ∫ t : ℝ, |iteratedDeriv m bumpKernel t| := by rw [bumpConst]
theorem one_le_bumpConst : 1 ≤ bumpConst := bumpConst_eq.symm ▸ le_add_of_nonneg_right
  (sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
scoped grind_pattern one_le_bumpConst => bumpConst
private noncomputable abbrev unitBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
private theorem bumpKernel_fun : bumpKernel = unitBump.normed volume := funext bumpKernel_eq
private theorem contDiff_bumpDeriv (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m bumpKernel) :=
  contDiff_of_differentiable_iteratedDeriv fun k _ =>
    (Nat.rec (by simp) (fun n ih => by rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ,
        Nat.succ_add]) k : iteratedDeriv k (iteratedDeriv m bumpKernel) =
      iteratedDeriv (k + m) bumpKernel) ▸
      ((bumpKernel_fun ▸ unitBump.contDiff_normed (n := (⊤ : ℕ∞))).differentiable_iteratedDeriv
        (k + m) (by exact_mod_cast ENat.natCast_lt_top (k + m)))
private theorem bumpDeriv_eq_zero_of_lt (m : ℕ) {t : ℝ} (ht : 1 < |t|) :
    iteratedDeriv m bumpKernel t = 0 := by
  have hsub : tsupport (iteratedDeriv m bumpKernel) ⊆ Set.Icc (-1 : ℝ) 1 := by
    induction m with
    | zero =>
      rw [iteratedDeriv_zero, bumpKernel_fun, ContDiffBump.tsupport_normed_eq]
      exact fun _ hs => abs_le.mp (by simpa [Metric.mem_closedBall, Real.dist_eq] using hs)
    | succ n ih => exact (iteratedDeriv_succ (n := n) (f := bumpKernel)) ▸
        tsupport_deriv_subset.trans ih
  exact image_eq_zero_of_notMem_tsupport fun hmem => not_le.mpr ht (abs_le.mpr (hsub hmem))
private theorem hasCompactSupport_bumpDeriv (m : ℕ) :
    HasCompactSupport (iteratedDeriv m bumpKernel) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun _ ht =>
    abs_le.mp <| not_lt.mp fun hlt => ht (bumpDeriv_eq_zero_of_lt m hlt)
/-- `bumpKernel` integrates to `1` over `ℝ`. -/
@[simp] theorem integral_bumpKernel : ∫ t : ℝ, bumpKernel t = 1 :=
  bumpKernel_fun ▸ unitBump.integral_normed
/-- All positive-order derivatives of `bumpKernel` have vanishing integral over `ℝ`. -/
theorem integral_iteratedDeriv_bumpKernel {m : ℕ} (hm : 1 ≤ m) :
    ∫ t : ℝ, iteratedDeriv m bumpKernel t = 0 := let ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm
  hk ▸ integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => (iteratedDeriv_succ (n := k) (f := bumpKernel)) ▸
      ((contDiff_bumpDeriv k).differentiable (by simp) t).hasDerivAt)
    ((contDiff_bumpDeriv _).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_bumpDeriv _)) ((contDiff_bumpDeriv k).continuous
        |>.integrable_of_hasCompactSupport (hasCompactSupport_bumpDeriv k))
/-- First moment of `iteratedDeriv m bumpKernel` vanishes for `m = 0` (evenness) and `m ≥ 2`. -/
theorem integral_mul_iteratedDeriv_bumpKernel {m : ℕ} (hm : m = 0 ∨ 2 ≤ m) :
    ∫ t : ℝ, t * iteratedDeriv m bumpKernel t = 0 := by
  rcases hm with rfl | h2
  · have hodd : (∫ t : ℝ, t * bumpKernel t) = -(∫ t : ℝ, t * bumpKernel t) :=
      (integral_neg_eq_self (fun t : ℝ => t * bumpKernel t) volume).symm.trans <| by
        simp only [bumpKernel_eq, ContDiffBump.normed_neg, neg_mul, integral_neg]
    simpa only [iteratedDeriv_zero] using show ∫ t : ℝ, t * bumpKernel t = 0 by linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h2
    have hd j t := (iteratedDeriv_succ (n := j) (f := bumpKernel)) ▸
      ((contDiff_bumpDeriv j).differentiable (by simp) t).hasDerivAt
    have hmul j := (continuous_id.mul (contDiff_bumpDeriv j).continuous)
      |>.integrable_of_hasCompactSupport ((hasCompactSupport_bumpDeriv j).mul_left (f := id))
        (μ := volume)
    exact integral_eq_zero_of_hasDerivAt_of_integrable (f := fun s => s * iteratedDeriv (k + 1)
      bumpKernel s - iteratedDeriv k bumpKernel s) (fun t => (((hasDerivAt_id t).mul
        (hd (k + 1) t)).sub (hd k t)).congr_deriv (by
          simp only [id_eq]
          ring)) (hmul (k + 2)) ((hmul (k + 1)).sub ((contDiff_bumpDeriv k).continuous
        |>.integrable_of_hasCompactSupport (hasCompactSupport_bumpDeriv k) (μ := volume)))
/-- `L^1` derivative bound `∫ |bumpKernel⁽ᵐ⁾| ≤ bumpConst ^ m` for `m ≤ 3`. -/
theorem integral_abs_iteratedDeriv_bumpKernel_le {m : ℕ} (hm : m ≤ 3) :
    ∫ t : ℝ, |iteratedDeriv m bumpKernel t| ≤ bumpConst ^ m := by
  cases m with
  | zero =>
    rw [pow_zero, integral_congr_ae (ae_of_all _ fun t => abs_of_nonneg (by
      rw [iteratedDeriv_zero, bumpKernel_eq]
      exact ContDiffBump.nonneg_normed _ _))]
    simpa only [iteratedDeriv_zero] using integral_bumpKernel.le
  | succ k => exact (bumpConst_eq.symm ▸ le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
                (f := fun j => ∫ s : ℝ, |iteratedDeriv j bumpKernel s|)
                (fun _ _ => integral_nonneg fun _ => abs_nonneg _)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))).trans
                (le_self_pow₀ one_le_bumpConst (Nat.succ_ne_zero k))
private noncomputable def scaleBumpDeriv (m : ℕ) (h t : ℝ) : ℝ :=
  h⁻¹ ^ (m + 1) * iteratedDeriv m bumpKernel (t / h)
private theorem hasDerivAt_scaleBumpDeriv (m : ℕ) (h t : ℝ) :
    HasDerivAt (scaleBumpDeriv m h) (scaleBumpDeriv (m + 1) h t) t :=
  ((((iteratedDeriv_succ (n := m) (f := bumpKernel)) ▸ ((contDiff_bumpDeriv m).differentiable
    (by simp) (t / h)).hasDerivAt).comp t ((hasDerivAt_id t).div_const h)).const_mul
      (h⁻¹ ^ (m + 1))).congr_deriv (by
    simp only [scaleBumpDeriv, pow_succ, div_eq_mul_inv]
    ring)
private theorem scaleBumpDeriv_integrals {m : ℕ} (hm : m ≤ 3) {h : ℝ} (hh : 0 < h) :
    (m = 0 → ∫ t : ℝ, scaleBumpDeriv m h t = 1) ∧ (1 ≤ m → ∫ t : ℝ, scaleBumpDeriv m h t = 0) ∧
    (m = 0 ∨ 2 ≤ m → ∫ t : ℝ, t * scaleBumpDeriv m h t = 0) ∧
    ∫ t : ℝ, |scaleBumpDeriv m h t| ≤ (bumpConst / h) ^ m := by
  have hsub (g : ℝ → ℝ) : ∫ t : ℝ, h⁻¹ ^ (m + 1) * g (t / h) = h⁻¹ ^ m * ∫ s : ℝ, g s := by
    rw [integral_const_mul, Measure.integral_comp_div g h, smul_eq_mul, abs_of_pos hh, pow_succ,
      mul_assoc, ← mul_assoc h⁻¹ h, inv_mul_cancel₀ hh.ne', one_mul]
  refine ⟨fun hm0 => by
      subst hm0
      exact (hsub (iteratedDeriv 0 bumpKernel)).trans (by simp),
    fun hge => (hsub _).trans (by rw [integral_iteratedDeriv_bumpKernel hge, mul_zero]),
    fun hcase => by
      rw [show (fun t : ℝ => t * scaleBumpDeriv m h t) = fun t => h * (h⁻¹ ^ (m + 1) *
          ((t / h) * iteratedDeriv m bumpKernel (t / h))) from funext fun _ => by
            simp only [scaleBumpDeriv]
            field_simp [hh.ne'], integral_const_mul,
        hsub (fun s => s * iteratedDeriv m bumpKernel s),
        integral_mul_iteratedDeriv_bumpKernel hcase, mul_zero, mul_zero], ?_⟩
  rw [show (fun t : ℝ => |scaleBumpDeriv m h t|) = fun t => h⁻¹ ^ (m + 1) *
      |iteratedDeriv m bumpKernel (t / h)| from funext fun _ => by
        rw [scaleBumpDeriv, abs_mul, abs_of_nonneg (by positivity)],
    hsub (fun s => |iteratedDeriv m bumpKernel s|), div_eq_mul_inv, mul_pow, mul_comm (h⁻¹ ^ m)]
  exact mul_le_mul_of_nonneg_right (integral_abs_iteratedDeriv_bumpKernel_le hm) (by positivity)
variable {d : ℕ}
private noncomputable def prodBumpOrd (ord : Fin d → ℕ) (h : ℝ) (u : Fin d → ℝ) : ℝ :=
  ∏ r : Fin d, scaleBumpDeriv (ord r) h (u r)
private theorem contDiff_prodBumpOrd (ord : Fin d → ℕ) (h : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (prodBumpOrd ord h) := contDiff_prod fun r _ => contDiff_const.mul
  ((contDiff_bumpDeriv (ord r)).comp ((contDiff_apply ℝ (fun _ : Fin d => ℝ) r).div_const h))
private theorem prodBumpOrd_eq_zero_of_lt_norm (ord : Fin d → ℕ) {h : ℝ} (hh : 0 < h)
    {u : Fin d → ℝ} (hu : h < ‖u‖) : prodBumpOrd ord h u = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (hu.not_ge ((congrArg norm (Subsingleton.elim u 0)).trans norm_zero ▸ hh.le)).elim
  · have hne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, mem_univ _⟩
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' hne fun r => ‖u r‖₊
    have hnu : h < |u r₀| := by rwa [Pi.norm_def, ← Finset.sup'_eq_sup hne, hr₀] at hu
    exact prod_eq_zero (mem_univ r₀) (by simp [scaleBumpDeriv, bumpDeriv_eq_zero_of_lt _
      ((abs_div (u r₀) h).symm ▸ (abs_of_pos hh).symm ▸ (one_lt_div hh).mpr hnu)])
private theorem hasCompactSupport_prodBumpOrd (ord : Fin d → ℕ) {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (prodBumpOrd ord h) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin d → ℝ) h) fun _ hu =>
    by_contra fun hnot => hu (prodBumpOrd_eq_zero_of_lt_norm ord hh
      (by rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hnot))
private theorem fderiv_prodBumpOrd_single (ord : Fin d → ℕ) (h : ℝ) (u : Fin d → ℝ) (r₀ : Fin d) :
    fderiv ℝ (prodBumpOrd ord h) u (Pi.single r₀ 1) =
      prodBumpOrd (fun r => ord r + if r = r₀ then 1 else 0) h u := by
  let v : Fin d → ℝ := Pi.single r₀ 1
  have hline := ((show u + (0 : ℝ) • v = u by simp) ▸
    (((contDiff_prodBumpOrd ord h).differentiable (by simp)) u).hasFDerivAt).comp_hasDerivAt 0
      ((((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u).congr_deriv (one_smul ℝ v))
  have heq := hline.unique ((((hasDerivAt_scaleBumpDeriv (ord r₀) h (u r₀ + id 0)).comp (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).const_add (u r₀))).const_smul
    (∏ r ∈ univ.erase r₀, scaleBumpDeriv (ord r) h (u r))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by
      simp only [Function.comp_apply, id_eq, prodBumpOrd]
      rw [← mul_prod_erase univ _ (mem_univ r₀), mul_comm]
      exact congrArg₂ (· * ·) (prod_congr rfl fun _ hr => by
        simp [v, Pi.single_eq_of_ne (mem_erase.mp hr).1]) (by simp [v])))
  simp only [id_eq, zero_smul, add_zero, smul_eq_mul, mul_one] at heq
  rw [heq, prodBumpOrd, ← mul_prod_erase univ _ (mem_univ r₀), mul_comm (scaleBumpDeriv _ _ _)]
  exact congrArg₂ (· * ·) (prod_congr rfl fun _ hr => by simp [ite_eq_right (mem_erase.mp hr).1])
    (by simp)
private def multiOrder (r₁ r₂ r₃ r : Fin d) : ℕ :=
  (if r = r₁ then 1 else 0) + (if r = r₂ then 1 else 0) + (if r = r₃ then 1 else 0)
private theorem prodBumpOrd_zero_or_three (ord : Fin d → ℕ)
    (hsum : ∑ r : Fin d, ord r = 0 ∨ ∑ r : Fin d, ord r = 3) {h : ℝ} (hh : 0 < h) :
    (∑ r : Fin d, ord r = 0 → ∫ u : Fin d → ℝ, prodBumpOrd ord h u = 1) ∧
    (∑ r : Fin d, ord r = 3 → ∫ u : Fin d → ℝ, prodBumpOrd ord h u = 0) ∧
    (∀ s : Fin d, ∫ u : Fin d → ℝ, u s * prodBumpOrd ord h u = 0) ∧
    ∫ u : Fin d → ℝ, |prodBumpOrd ord h u| ≤ (bumpConst / h) ^ (∑ r : Fin d, ord r) := by
  have hle3 r : ord r ≤ 3 :=
    (single_le_sum (f := ord) (fun _ _ => Nat.zero_le _) (mem_univ r)).trans (by omega)
  refine ⟨fun h0 => (integral_fintype_prod_volume_eq_prod _).trans <| prod_eq_one fun r _ =>
      (scaleBumpDeriv_integrals (hle3 r) hh).1 ((Finset.sum_eq_zero_iff.mp h0) r (mem_univ r)),
    fun h3 => by
      obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin d, ord r₀ ≠ 0 := by
        simpa using (Finset.sum_eq_zero_iff (s := univ) (f := ord)).not.mp (by omega)
      exact (integral_fintype_prod_volume_eq_prod _).trans <| prod_eq_zero (mem_univ r₀)
        ((scaleBumpDeriv_integrals (hle3 r₀) hh).2.1 (Nat.one_le_iff_ne_zero.mpr hr₀)), fun s => by
      rw [show (fun u : Fin d → ℝ => u s * prodBumpOrd ord h u) = fun u : Fin d → ℝ =>
          ∏ r : Fin d, (if r = s then u r else 1) * scaleBumpDeriv (ord r) h (u r) from
        funext fun _ => by
          rw [prod_mul_distrib]
          simp [prodBumpOrd], integral_fintype_prod_volume_eq_prod
            (f := fun r t => (if r = s then t else 1) * scaleBumpDeriv (ord r) h t)]
      by_cases h1 : ord s = 1
      · obtain ⟨r₀, hr₀, hne⟩ : ∃ r₀ : Fin d, r₀ ≠ s ∧ ord r₀ ≠ 0 := by
          have := add_sum_erase univ ord (mem_univ s)
          simpa using (Finset.sum_eq_zero_iff (s := univ.erase s) (f := ord)).not.mp (by omega)
        exact prod_eq_zero (mem_univ r₀) <| by simpa only [ite_eq_right hr₀, one_mul] using
          (scaleBumpDeriv_integrals (hle3 r₀) hh).2.1 (Nat.one_le_iff_ne_zero.mpr hne)
      · exact prod_eq_zero (mem_univ s) <| by
          simpa only [↓reduceIte] using (scaleBumpDeriv_integrals (hle3 s) hh).2.2.1 (by omega), by
      simp only [prodBumpOrd, Finset.abs_prod, integral_fintype_prod_volume_eq_prod
        (f := fun r t => |scaleBumpDeriv (ord r) h t|)]
      exact (Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => abs_nonneg _)
        fun r _ => (scaleBumpDeriv_integrals (hle3 r) hh).2.2.2).trans_eq
        (Finset.prod_pow_eq_pow_sum _ _ _)⟩
/-- `d`-dimensional `C^∞` bump mollification of `f` at scale `h`. -/
noncomputable def mollify (h : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] prodBumpOrd (fun _ => 0) h) x
theorem mollify_eq (h : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    mollify h f x = ∫ u : Fin d → ℝ, f (x - u) * ∏ r : Fin d, h⁻¹ * bumpKernel (u r / h) :=
  (convolution_mul_swap ..).trans (integral_congr_ae (ae_of_all _ fun _ => by
    simp [prodBumpOrd, scaleBumpDeriv]))
/-- Mollification of any continuous function `f` with width `h > 0` is `C^∞` (hence `C^3`). -/
theorem contDiff_mollify {h : ℝ} (hh : 0 < h) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify h f) :=
  (hasCompactSupport_prodBumpOrd (fun _ => 0) hh).contDiff_convolution_right _
    hf.locallyIntegrable (contDiff_prodBumpOrd _ h)
/-- Third directional partial derivative of `mollify h f` expressed as convolution with scaled
derivatives of `bumpKernel`. -/
theorem iteratedFDeriv_three_mollify_single {h : ℝ} (hh : 0 < h) {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (x : Fin d → ℝ) (r₁ r₂ r₃ : Fin d) :
    iteratedFDeriv ℝ 3 (mollify h f) x ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1] =
      ∫ u : Fin d → ℝ, f (x - u) * ∏ r : Fin d,
        let m := (if r = r₁ then 1 else 0) + (if r = r₂ then 1 else 0) + if r = r₃ then 1 else 0
        h⁻¹ ^ (m + 1) * iteratedDeriv m bumpKernel (u r / h) := by
  have hstep (k : ℕ) ord (m : Fin (k + 1) → Fin d → ℝ) r₀ (hm : m 0 = Pi.single r₀ 1)
      (hprev : ∀ z, iteratedFDeriv ℝ k (mollify h f) z (Fin.tail m) =
        (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] prodBumpOrd ord h) z) v :
      iteratedFDeriv ℝ (k + 1) (mollify h f) v m = (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        prodBumpOrd (fun r => ord r + if r = r₀ then 1 else 0) h) v := by
    rw [(((contDiff_mollify hh hf).differentiable_iteratedFDeriv (by simp : (k : WithTop ℕ∞) <
      (⊤ : ℕ∞))) v).iteratedFDeriv_succ_apply_left', hm]
    simp_rw [hprev]
    rw [((hasCompactSupport_prodBumpOrd ord hh).hasFDerivAt_convolution_right _ hf.locallyIntegrable
      ((contDiff_prodBumpOrd ord h).of_le (by simp)) v).fderiv, convolution_precompR_apply _
      hf.locallyIntegrable ((hasCompactSupport_prodBumpOrd ord hh).fderiv ℝ)
      ((contDiff_prodBumpOrd ord h).continuous_fderiv (by simp)) v (Pi.single r₀ 1)]
    simp_rw [fderiv_prodBumpOrd_single ord h _ r₀]
  rw [hstep 2 _ _ r₁ rfl (hstep 1 _ _ r₂ rfl (hstep 0 (fun _ => 0) _ r₃ rfl
    fun _ => iteratedFDeriv_zero_apply ..)) x, convolution_mul_swap]
  exact integral_congr_ae (ae_of_all _ fun u => congrArg (f (x - u) * ·)
    (prod_congr rfl fun r _ => congrArg (fun k => scaleBumpDeriv k h (u r)) (by
      dsimp only
      split_ifs <;> omega)))
private theorem integral_rem_mul_prodBumpOrd_le {h M : ℝ} (hh : 0 < h) (ord : Fin d → ℕ)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (x g : Fin d → ℝ)
    (hrem : ∀ u : Fin d → ℝ, ‖u‖ ≤ h → |f (x - u) - f x - ∑ s : Fin d, g s * (-u s)| ≤ M)
    (hlin0 : ∀ s : Fin d, ∫ u : Fin d → ℝ, u s * prodBumpOrd ord h u = 0) :
    |(∫ u : Fin d → ℝ, f (x - u) * prodBumpOrd ord h u) -
      f x * ∫ u : Fin d → ℝ, prodBumpOrd ord h u| ≤ M * ∫ u : Fin d → ℝ, |prodBumpOrd ord h u| := by
  let K := prodBumpOrd ord h
  have hint q (hq : Continuous q) : Integrable (fun u => q u * K u) volume :=
    (hq.mul (contDiff_prodBumpOrd ord h).continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_prodBumpOrd ord hh).mul_left (f := q))
  have hL0 : ∫ u : Fin d → ℝ, (∑ s : Fin d, g s * (-u s)) * K u = 0 :=
    (funext fun _ => by simp only [sum_mul, mul_neg, neg_mul, mul_assoc] :
      (fun u => (∑ s : Fin d, g s * (-u s)) * K u) = fun u => ∑ s, -(g s * (u s * K u))) ▸
      (integral_finsetSum _ fun s _ => ((hint _ (continuous_apply s)).const_mul (g s)).neg).trans
        (sum_eq_zero fun s _ => by simp [K, integral_neg, integral_const_mul, hlin0 s])
  have hf_sub : Continuous (fun u : Fin d → ℝ => f (x - u)) := by fun_prop
  have hdiff : (∫ u : Fin d → ℝ, f (x - u) * K u) - f x * ∫ u : Fin d → ℝ, K u =
      ∫ u : Fin d → ℝ, (f (x - u) - f x - ∑ s : Fin d, g s * (-u s)) * K u := by
    rw [← integral_const_mul, ← integral_sub (hint _ hf_sub) (hint _ continuous_const),
      ← sub_zero (∫ _, _), ← hL0, ← integral_sub (f := fun u => f (x - u) * K u - f x * K u)
        (g := fun u => (∑ s : Fin d, g s * (-u s)) * K u)
        ((hint _ hf_sub).sub (hint _ continuous_const)) (hint _ (by fun_prop))]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  exact hdiff ▸ abs_integral_le_integral_abs.trans ((integral_mono (hint _ (by fun_prop)).abs
    ((((contDiff_prodBumpOrd ord h).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_prodBumpOrd ord hh)).abs).const_mul M) fun u =>
      (le_or_gt ‖u‖ h).elim (fun hu => (abs_mul ..).trans_le
          (mul_le_mul_of_nonneg_right (hrem u hu) (abs_nonneg _)))
        fun hu => by simp [K, prodBumpOrd_eq_zero_of_lt_norm _ hh hu]).trans_eq
    (integral_const_mul _ _))
private theorem mollify_bounds {a : ℕ} (ha : a = 1 ∨ a = 2) {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (happrox : ∀ x, ∃ g : Fin d → ℝ, ∀ u : Fin d → ℝ, ‖u‖ ≤ h →
      |f (x - u) - f x - ∑ s : Fin d, g s * (-u s)| ≤ C * h ^ a) :
    (∀ x, |mollify h f x - f x| ≤ C * h ^ a) ∧ (∀ x r₁ r₂ r₃, |iteratedFDeriv ℝ 3 (mollify h f) x
        ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ bumpConst ^ 3 * C / h ^ (3 - a)) := by
  have hstep ord (hsum : ∑ r, ord r = 0 ∨ ∑ r, ord r = 3) x :
      |(∫ u, f (x - u) * prodBumpOrd ord h u) - f x * ∫ u, prodBumpOrd ord h u| ≤
        C * h ^ a * (bumpConst / h) ^ (∑ r, ord r) := let ⟨g, hg⟩ := happrox x
    let ⟨_, _, hlin, habs⟩ := prodBumpOrd_zero_or_three ord hsum hh
    (integral_rem_mul_prodBumpOrd_le hh ord hf x g hg hlin).trans
      (mul_le_mul_of_nonneg_left habs (by positivity))
  refine ⟨fun x => by
      simpa [(prodBumpOrd_zero_or_three (fun _ : Fin d => 0) (Or.inl (by simp)) hh).1 (by simp),
        mollify, convolution_mul_swap] using hstep (fun _ => 0) (Or.inl (by simp)) x,
    fun x r₁ r₂ r₃ => by
      have hsum : ∑ r : Fin d, multiOrder r₁ r₂ r₃ r = 3 := by simp [multiOrder, sum_add_distrib]
      have hs := hstep (multiOrder r₁ r₂ r₃) (Or.inr hsum) x
      rw [(prodBumpOrd_zero_or_three _ (Or.inr hsum) hh).2.1 hsum, mul_zero, sub_zero, hsum,
        div_pow, show h ^ 3 = h ^ a * h ^ (3 - a) from
          (congrArg (h ^ ·) (by omega : 3 = a + (3 - a))).trans (pow_add h a (3 - a))] at hs
      exact (iteratedFDeriv_three_mollify_single hh hf x r₁ r₂ r₃).symm ▸
        hs.trans_eq (by field_simp [hh.ne'])⟩
/-- Uniform `O(h²)` approximation and `O(h⁻¹)` third-partial bounds for `distSqConvex K`. -/
theorem mollify_bounds_of_distSqConvex {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) {h : ℝ} (hh : 0 < h) :
    (∀ x, |mollify h (distSqConvex K) x - distSqConvex K x| ≤ (d : ℝ) * h ^ 2) ∧
    (∀ x r₁ r₂ r₃, |iteratedFDeriv ℝ 3 (mollify h (distSqConvex K)) x
        ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ bumpConst ^ 3 * (d : ℝ) / h) := by
  have hlin (x : Fin d → ℝ) (p : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ) :
      ∑ r : Fin d, 2 * (x r - p r) * (-u r) =
        2 * ⟪WithLp.toLp 2 x - p, WithLp.toLp 2 (x - u) - WithLp.toLp 2 x⟫_ℝ :=
    (inner_toLp .. ▸ mul_sum ..).symm ▸ sum_congr rfl fun _ _ => by
      simp only [PiLp.sub_apply, Pi.sub_apply]
      ring
  simpa only [show 3 - 2 = 1 by rfl, pow_one] using mollify_bounds (a := 2) (Or.inr rfl) hh
    (Nat.cast_nonneg d) continuous_distSqConvex fun x =>
      let ⟨p, _, hp⟩ := infDist_sq_sub_bounds hKne hKcl hKconv (WithLp.toLp 2 x)
      ⟨fun r => 2 * (x r - p r), fun u hu => by
        obtain ⟨hlo, hhi⟩ := hp (WithLp.toLp 2 (x - u))
        have hnu : ‖WithLp.toLp 2 (x - u) - WithLp.toLp 2 x‖ ^ 2 ≤ (d : ℝ) * h ^ 2 := by
          rw [show WithLp.toLp 2 (x - u) - WithLp.toLp 2 x = WithLp.toLp 2 (-u) from
            PiLp.ext fun _ => by simp, norm_sq_toLp]
          exact (sum_le_sum (g := fun _ => h ^ 2) fun r _ => by
            simp only [Pi.neg_apply, neg_sq]
            nlinarith [(Real.norm_eq_abs (u r) ▸ norm_le_pi_norm u r).trans hu, sq_abs (u r),
              abs_nonneg (u r)]).trans_eq (by simp)
        rw [distSqConvex_eq, distSqConvex_eq, hlin, abs_le]
        exact ⟨by linarith [sq_nonneg ‖WithLp.toLp 2 (x - u) - WithLp.toLp 2 x‖], by linarith⟩⟩
/-- Uniform `O(h)` approximation and `O(h⁻²)` third-partial bounds for Pi-norm `L`-Lipschitz `f`. -/
theorem mollify_bounds_of_lipschitz {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    {f : (Fin d → ℝ) → ℝ} (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) :
    (∀ x, |mollify h f x - f x| ≤ L * h) ∧ (∀ x r₁ r₂ r₃, |iteratedFDeriv ℝ 3 (mollify h f) x
        ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ bumpConst ^ 3 * L / h ^ 2) := by
  simpa only [pow_one, show 3 - 1 = 2 by rfl] using mollify_bounds (a := 1) (Or.inl rfl) hh hL
    (continuous_of_pi_lipschitz hL hf) fun x => ⟨0, fun u hu => by
      simpa only [Pi.zero_apply, zero_mul, sum_const_zero, sub_zero, pow_one] using (hf (x - u) x
        ).trans (by simpa [sub_sub_cancel_left, norm_neg] using mul_le_mul_of_nonneg_left hu hL)⟩
private theorem mollify_opt {a : ℕ} (ha : a = 1 ∨ a = 2) {D C B M : ℝ} (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hbound : ∀ h : ℝ, 0 < h → D ≤ 2 * C * h ^ a + B * C * M / h ^ (3 - a)) :
    D ≤ (2 + B) * C * M ^ ((a : ℝ) / 3) := by
  rcases hM.eq_or_lt with rfl | hMpos
  · rw [Real.zero_rpow (by rcases ha with rfl | rfl <;> norm_num), mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let h := min 1 (ε / (2 * C + 1))
    have hh : 0 < h := lt_min zero_lt_one (by positivity)
    have h1 : D ≤ 2 * C * h ^ a := by simpa only [mul_zero, zero_div, add_zero] using hbound h hh
    have hlt : 2 * C * (ε / (2 * C + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    linarith [mul_le_mul_of_nonneg_left (((pow_le_pow_of_le_one hh.le (min_le_left _ _)
      (by rcases ha with rfl | rfl <;> decide : 1 ≤ a)).trans_eq (pow_one h)).trans
      (min_le_right _ _)) (by positivity : 0 ≤ 2 * C)]
  · let h := M ^ ((1 : ℝ) / 3)
    have hh : 0 < h := Real.rpow_pos_of_pos hMpos _
    have hpow (n : ℕ) : h ^ n = M ^ ((n : ℝ) / 3) := (Real.rpow_natCast h n).symm.trans
      ((Real.rpow_mul hMpos.le _ _).symm.trans (congrArg (M ^ ·) (by ring)))
    have h1 := hbound h hh
    rw [hpow a, mul_div_assoc, show M / h ^ (3 - a) = M ^ ((a : ℝ) / 3) from
      (div_eq_iff (pow_pos hh (3 - a)).ne').mpr <| by
        rw [hpow (3 - a), ← Real.rpow_add hMpos]
        rcases ha with rfl | rfl <;> norm_num] at h1
    linarith
private theorem abs_integral_mollify_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {Ω₀ : ι → Type*} [∀ i, MeasurableSpace (Ω₀ i)] {ρ : ∀ i, Measure (Ω₀ i)}
    [∀ i, IsProbabilityMeasure (ρ i)] (H : ∀ i, MeasureEnsemble (Ω₀ i) (ρ i))
    (c : (∀ i, Fin ((H i).dim + 1)) → Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    {h δ : ℝ} (hh : 0 < h) (hclose : ∀ z, |mollify h f z - f z| ≤ δ)
    (hint : Integrable (fun x => f (evalEns H c x)) (Measure.pi ρ)) :
    |∫ x, mollify h f (evalEns H c x) ∂Measure.pi ρ -
      ∫ x, f (evalEns H c x) ∂Measure.pi ρ| ≤ δ := by
  have hsub : Integrable (fun x => mollify h f (evalEns H c x) - f (evalEns H c x))
      (Measure.pi ρ) := (integrable_const δ).mono' (((contDiff_mollify hh hf).continuous.sub
        hf).comp_aestronglyMeasurable (evalVecPoly_meas_and_sq H c).1.aestronglyMeasurable)
      (ae_of_all _ fun _ => by simpa only [Real.norm_eq_abs] using hclose _)
  rw [← integral_sub (hsub.add hint |>.congr (ae_of_all _ fun _ => sub_add_cancel _ _)) hint]
  exact abs_integral_le_integral_abs.trans ((integral_mono hsub.abs (integrable_const _)
    fun _ => hclose _).trans_eq (by simp))
end Mollifier

/-! ### 4. Degree-free optimization and [Mossel2010], Theorem 4.2 -/

section DegreeFreeInvariance
private theorem mossel_growth_le_exp {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) (k : ℕ) :
    (k : ℝ) * (8 * α ^ (-(1 / 2 : ℝ))) ^ k ≤ Real.exp (5 * (k : ℝ) * Real.log (1 / α)) := by
  have h2α : (2 : ℝ) ≤ 1 / α := (le_div_iff₀ hα0).mpr (by linarith)
  have hbase : 8 * α ^ (-(1 / 2 : ℝ)) ≤ (1 / α) ^ ((7 : ℝ) / 2) :=
    (by rw [Real.rpow_neg hα0.le, ← Real.inv_rpow hα0.le, ← one_div] :
      α ^ (-(1 / 2 : ℝ)) = (1 / α) ^ ((1 : ℝ) / 2)) ▸ (mul_le_mul_of_nonneg_right
      ((Real.rpow_natCast (1 / α) 3).symm ▸ (by norm_num : (8 : ℝ) = 2 ^ 3).trans_le
        (pow_le_pow_left₀ zero_le_two h2α 3)) (by positivity)).trans_eq
      ((Real.rpow_add (by positivity) ..).symm.trans (by norm_num))
  have hmul := mul_le_mul ((by exact_mod_cast Nat.lt_two_pow_self.le : (k : ℝ) ≤ (2 : ℝ) ^ k).trans
    (pow_le_pow_left₀ zero_le_two h2α k)) ((pow_le_pow_left₀ (by positivity) hbase k).trans_eq <| by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]) (by positivity) (by positivity)
  rw [show Real.exp (5 * (k : ℝ) * Real.log (1 / α)) = (1 / α) ^ (5 * (k : ℝ)) from
    (Real.rpow_def_of_pos (by positivity : 0 < 1 / α) _).symm ▸ congrArg Real.exp (by ring)]
  exact (hmul.trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)])).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
private theorem truncation_opt_rpow {α γ τ p C_tail C_inv : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 10)
    (hCt : 0 ≤ C_tail) (hCi : 0 ≤ C_inv) :
    let K := Real.log (1 / α)
    let k := ⌊(p / 10) * Real.log (1 / τ) / K⌋₊
    k ≤ ⌊Real.log (1 / τ) / K⌋₊ ∧
    C_tail * (1 - γ) ^ k + C_inv * (k : ℝ) * (8 * α ^ (-(1 / 2 : ℝ))) ^ k * τ ^ p ≤
      (3 * C_tail + C_inv) * τ ^ (p * γ / (10 * K)) := by
  intro K k
  set L := Real.log (1 / τ)
  have hK_half : (1 / 2 : ℝ) < K := (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2)
    |>.trans_le (Real.log_le_log zero_lt_two ((le_div_iff₀ hα0).mpr (by linarith)))
  have hKpos : 0 < K := by linarith
  have hlogτ : 0 ≤ L := Real.log_nonneg ((one_le_div hτ0).mpr hτ1)
  have hτ_pow (e : ℝ) : τ ^ e = Real.exp (-e * L) := (Real.rpow_def_of_pos hτ0 e).trans <|
    congrArg Real.exp ((mul_comm _ _).trans (by simp [L, one_div]))
  have h1 : (1 - γ) ^ k ≤ 3 * τ ^ (p * γ / (10 * K)) :=
    ((pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-γ)]) k).trans_eq
      ((Real.exp_natCast_mul k (-γ)).symm.trans (congrArg Real.exp (by ring)))).trans <|
    ((hτ_pow _).symm ▸ (Real.exp_add _ _).symm ▸ Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one ((p / 10) * L / K)).le hγ0,
        show p * γ / (10 * K) * L = γ * ((p / 10) * L / K) by ring]) :
      Real.exp (-(γ * (k : ℝ))) ≤ Real.exp 1 * τ ^ (p * γ / (10 * K))).trans
      (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.rpow_nonneg hτ0.le _))
  have hinv : (k : ℝ) * (8 * α ^ (-(1 / 2 : ℝ))) ^ k * τ ^ p ≤ τ ^ (p * γ / (10 * K)) :=
    ((hτ_pow p ▸ hτ_pow (p / 2) ▸ ((mul_le_mul_of_nonneg_right (mossel_growth_le_exp hα0 hα k)
      (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr (by
        linarith [(le_div_iff₀ hKpos).mp (Nat.floor_le (a := p / 10 * L / K) (by positivity))]))) :
      _ ≤ τ ^ (p / 2)).trans (Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1
      ((div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by nlinarith)))
  exact ⟨Nat.floor_mono (div_le_div_of_nonneg_right (by nlinarith) hKpos.le),
    by linarith [mul_le_mul_of_nonneg_left h1 hCt, mul_le_mul_of_nonneg_left hinv hCi]⟩
private theorem abs_sub_le_truncation_opt {α γ τ p C_half C_inv A B Ak Bk : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 10) (hCh : 0 ≤ C_half) (hCi : 0 ≤ C_inv)
    {k : ℕ} (hk : k = ⌊(p / 10) * Real.log (1 / τ) / Real.log (1 / α)⌋₊)
    (hA : |A - Ak| ≤ C_half * (1 - γ) ^ k) (hB : |B - Bk| ≤ C_half * (1 - γ) ^ k)
    (hinv : k ≤ ⌊Real.log (1 / τ) / Real.log (1 / α)⌋₊ →
      |Ak - Bk| ≤ C_inv * (k : ℝ) * (8 * α ^ (-(1 / 2 : ℝ))) ^ k * τ ^ p) :
    |A - B| ≤ (6 * C_half + C_inv) * τ ^ (p * γ / (10 * Real.log (1 / α))) := by
  subst hk
  have h := truncation_opt_rpow hα0 hα hγ0 hγ1 hτ0 hτ1 hp0 hp1 (by linarith : 0 ≤ 2 * C_half) hCi
  linarith [(abs_sub_le A Ak B).trans (add_le_add hA ((abs_sub_le Ak Bk B).trans
    (add_le_add (hinv h.1) (abs_sub_comm B Bk ▸ hB)))), h.2]
private theorem rpow_split_mossel {α V τ r : ℝ} {d : ℕ} (hα0 : 0 < α) (hα : α ≤ 1 / 2)
    (hV0 : 0 ≤ V) (hτ0 : 0 ≤ τ) (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ) :
    ((k : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) * V * (8 * α ^ (-(1 / 2 : ℝ))) ^ k * √τ / 3) ^ r ≤
      ((d : ℝ) ^ ((3 : ℝ) / 2) * V / 3) ^ r *
        ((k : ℝ) * (8 * α ^ (-(1 / 2 : ℝ))) ^ k * τ ^ (r / 2)) := by
  rw [show (k : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) * V * (8 * α ^ (-(1 / 2 : ℝ))) ^ k * √τ / 3 =
      ((d : ℝ) ^ ((3 : ℝ) / 2) * V / 3) * ((k : ℝ) * (8 * α ^ (-(1 / 2 : ℝ))) ^ k * √τ) by ring,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
      (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hτ0,
    show (1 / 2 : ℝ) * r = r / 2 by ring]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hτ0 _)) (by
    positivity)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.zero_rpow hr0.ne']
  · have h1 : (1 : ℝ) ≤ α ^ (-(1 / 2 : ℝ)) := (Real.rpow_neg hα0.le _).symm ▸
      (one_le_inv₀ (by positivity)).mpr (Real.rpow_le_one hα0.le (by linarith) (by norm_num))
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hk) (one_le_pow₀ (by linarith))) hr1).trans_eq (Real.rpow_one _)
private theorem expect_comp_eq_integral_evalVecPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, MeasurableSpace (Ω i)]
    [∀ i, DiscreteMeasurableSpace (Ω i)] (P : ∀ i, FiniteProbSpace (Ω i))
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (F : (∀ i, Ω i) → Fin d → ℝ) :
    (prodDist P).expect (fun x => f (F x)) = ∫ x, f (evalEns (fun i => (E i).toMeasureEnsemble)
      (fun σ r => fourierCoeff E (fun x => F x r) σ) x)
      ∂Measure.pi fun i => (P i).dist.toPMF.toMeasure :=
  (integral_measurePi_toMeasure P _).symm ▸ congrArg (prodDist P).expect (funext fun _ =>
    congrArg f (funext fun _ => (evalVecPoly_fourierCoeff E F _ _).symm))
section HypercontractiveMaster
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)] {d : ℕ}
variable {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)] {ν : ∀ i, Measure (Ω' i)}
variable [∀ i, IsProbabilityMeasure (ν i)] (P : ∀ i, FiniteProbSpace (Ω i))
variable (E : ∀ i, OrthonormalBasisEnsemble (P i)) (G : ∀ i, MeasureEnsemble (Ω' i) (ν i))
variable (hdimG : ∀ i, (G i).dim = (E i).dim) {α γ τ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2)
variable (hmin : ∀ i, α ≤ (P i).minAtom) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
variable (hhypG : ∀ i, (G i).IsHypercontractive 2 3 ((1 / 2 : ℝ) * α ^ (1 / 6 : ℝ)))
variable (F : (∀ i, Ω i) → Fin d → ℝ)
variable (hinf : ∀ i, vecLowDegInfluence (fun j => (P j).dist)
  ⌊Real.log (1 / τ) / Real.log (1 / α)⌋₊ i F ≤ τ)
include hdimG hα0 hα hmin hγ0 hγ1 hτ0 hτ1 hhypG hinf
section GeneralVar
variable {V : ℝ} (hvar : vecVariance (fun i => (P i).dist) F ≤ V)
include hvar
private theorem truncation_invariance_of_mollify [∀ i, MeasurableSpace (Ω i)]
    [∀ i, DiscreteMeasurableSpace (Ω i)] {a : ℕ} (ha : a = 1 ∨ a = 2) {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) {C C_half : ℝ} (hC : 0 ≤ C) (hCh : 0 ≤ C_half)
    (hmol : ∀ h : ℝ, 0 < h → (∀ z, |mollify h f z - f z| ≤ C * h ^ a) ∧
      (∀ z r₁ r₂ r₃, |iteratedFDeriv ℝ 3 (mollify h f) z
        ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ bumpConst ^ 3 * C / h ^ (3 - a)))
    (htr : let c := fun σ r => fourierCoeff E (F · r) σ
      let k := ⌊((a : ℝ) / 6 / 10) * Real.log (1 / τ) / Real.log (1 / α)⌋₊
      let E' := fun i => (E i).toMeasureEnsemble
      let G' := fun i => (G i).castDim (hdimG i)
      let μP := Measure.pi fun i => (P i).dist.toPMF.toMeasure
      |∫ x, f (evalEns E' c x) ∂μP - ∫ x, f (evalEns E' (truncPoly c k) x) ∂μP| ≤
        C_half * (1 - γ) ^ k ∧ |∫ y, f (evalEns G' c y) ∂Measure.pi ν -
        ∫ y, f (evalEns G' (truncPoly c k) y) ∂Measure.pi ν| ≤ C_half * (1 - γ) ^ k ∧
      Integrable (fun x => f (evalEns E' (truncPoly c k) x)) μP ∧
      Integrable (fun y => f (evalEns G' (truncPoly c k) y)) (Measure.pi ν)) :
    |(prodDist P).expect (fun x => f (F x)) -
      ∫ y, f (evalVecPoly (fun σ r => fourierCoeff E (fun x => F x r) σ)
        (fun i j => ((G i).castDim (hdimG i)).basis j (y i))) ∂Measure.pi ν| ≤
      (6 * C_half + (2 + bumpConst ^ 3) * C * ((d : ℝ) ^ ((3 : ℝ) / 2) * V / 3) ^ ((a : ℝ) / 3)) *
        τ ^ (((a : ℝ) / 6) * γ / (10 * Real.log (1 / α))) := by
  have hV0 := (vecVariance_nonneg (fun i => (P i).dist) F).trans hvar
  have hbc : 0 ≤ bumpConst := zero_le_one.trans one_le_bumpConst
  obtain ⟨hη0, hηw, _, _⟩ := mossel_eta_bounds hα0 hα
  set k := ⌊((a : ℝ) / 6 / 10) * Real.log (1 / τ) / Real.log (1 / α)⌋₊
  rw [expect_comp_eq_integral_evalVecPoly P E f F]
  refine abs_sub_le_truncation_opt hα0 hα hγ0 hγ1 hτ0 hτ1 (by rcases ha with rfl | rfl <;>
    norm_num) (by rcases ha with rfl | rfl <;> norm_num) hCh (by positivity) rfl htr.1 htr.2.1
    fun hk => (mollify_opt ha hC (B := bumpConst ^ 3) (M := (k : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) * V *
      (1 / 2 * α ^ (1 / 6 : ℝ)) ^ (-((3 * k : ℕ) : ℝ)) * √τ / 3) (by positivity) fun h hh => by
        obtain ⟨hcl, hB⟩ := hmol h hh
        have he := (abs_sub_comm _ _).trans_le (abs_integral_mollify_sub_le
          (fun i => (E i).toMeasureEnsemble) _ hf hh hcl htr.2.2.1)
        have hg := abs_integral_mollify_sub_le (fun i => (G i).castDim (hdimG i)) _ hf hh hcl
          htr.2.2.2
        have hi := abs_integral_evalVecPoly_sub_le_of_vecPolyInf_le
          (fun i => (E i).toMeasureEnsemble) G (fun _ => rfl) hdimG hη0
          (fun i => (E i).isHypercontractive_toMeasureEnsemble (by norm_num) hα0 (hmin i) hηw)
          hhypG (fun _ r h => truncPoly_eq_zero_of_lt _ r h) ((vecPolyVar_truncPoly_le _ k).trans
            (vecPolyVar_fourierCoeff E F ▸ hvar)) (fun i => (vecPolyInf_truncPoly _ _ _).trans_le
              ((vecPolyLowDegInf_fourierCoeff E k F i).trans_le ((sum_le_sum fun r _ =>
                lowDegInfluence_mono (fun j => (P j).dist) hk i (F · r)).trans (hinf i))))
          ((contDiff_mollify hh hf).of_le (by simp)) hB
        exact ((abs_sub_le _ _ _).trans (add_le_add he ((abs_sub_le _ _ _).trans
          (add_le_add hi hg)))).trans_eq (by ring)).trans <| by
    rw [half_rpow_sixth_neg_three_mul hα0 k]
    exact (mul_le_mul_of_nonneg_left ((show ((a : ℝ) / 3) / 2 = (a : ℝ) / 6 by ring) ▸
      rpow_split_mossel (d := d) hα0 hα hV0 hτ0.le (by rcases ha with rfl | rfl <;> norm_num)
        (by rcases ha with rfl | rfl <;> norm_num) k) (by positivity)).trans_eq (by ring)
variable (htail : ∀ k : ℕ, vecPolyTailVar (fun σ r => fourierCoeff E (fun x => F x r) σ) k ≤
  V * (1 - γ) ^ (2 * k))
include htail
/-- Degree-free vector invariance for `distSqConvex K` on block-independent hypercontractive
`MeasureEnsemble`s under `Measure.pi` (allowing within-block dependence; background context:
[Mossel2010], Theorem 4.2). -/
theorem truncation_invariance_distSqConvex {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) {R : ℝ}
    (hKR : K ⊆ Metric.closedBall 0 R) :
    |(prodDist P).expect (fun x => distSqConvex K (F x)) -
      ∫ y, distSqConvex K (evalVecPoly (fun σ r => fourierCoeff E (fun x => F x r) σ)
        (fun i j => ((G i).castDim (hdimG i)).basis j (y i))) ∂Measure.pi ν| ≤
      (12 * R * √V + 6 * V + (2 + bumpConst ^ 3) * (d : ℝ) *
        ((d : ℝ) ^ ((3 : ℝ) / 2) * V / 3) ^ ((2 : ℝ) / 3)) * τ ^ (γ / (30 * Real.log (1 / α))) := by
  let _ : ∀ i, MeasurableSpace (Ω i) := fun _ => ⊤
  have _ : ∀ i, DiscreteMeasurableSpace (Ω i) := fun _ => ⟨fun _ => trivial⟩
  let E' := fun i => (E i).toMeasureEnsemble
  let G' := fun i => (G i).castDim (hdimG i)
  have hV0 := (vecVariance_nonneg (fun i => (P i).dist) F).trans hvar
  have hR := radius_nonneg hKne hKR
  exact (truncation_invariance_of_mollify P E G hdimG hα0 hα hmin hγ0 hγ1 hτ0 hτ1 hhypG F hinf
    hvar (a := 2) (Or.inr rfl) continuous_distSqConvex (C := (d : ℝ)) (C_half := 2 * R * √V + V)
    (Nat.cast_nonneg d) (by positivity) (fun _ hh => by
      simpa only [show 3 - 2 = 1 by rfl, pow_one] using
        mollify_bounds_of_distSqConvex hKne hKcl hKconv hh)
    ⟨abs_integral_distSqConvex_sub_truncPoly E' _ _ hKne hKcl hKconv hKR hγ0 hγ1 (htail _),
      abs_integral_distSqConvex_sub_truncPoly G' _ _ hKne hKcl hKconv hKR hγ0 hγ1 (htail _),
      integrable_distSqConvex_evalVecPoly E' _ hKne hKR,
      integrable_distSqConvex_evalVecPoly G' _ hKne hKR⟩).trans_eq (by
    norm_num
    exact congrArg₂ (· * ·) (by ring) (congrArg (τ ^ ·) (by ring)))
/-- Degree-free vector invariance for Lipschitz `f` on block-independent hypercontractive
`MeasureEnsemble`s under `Measure.pi` (allowing within-block dependence; background context:
[Mossel2010], Theorem 4.2 for `cubeProd`). -/
theorem truncation_invariance_lipschitz {f : (Fin d → ℝ) → ℝ} {L L₂ : ℝ} (hL : 0 ≤ L)
    (hL₂ : 0 ≤ L₂) (hf_pi : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    (hf_euc : ∀ x y, |f x - f y| ≤ L₂ * √(∑ r : Fin d, (x r - y r) ^ 2)) :
    |(prodDist P).expect (fun x => f (F x)) -
      ∫ y, f (evalVecPoly (fun σ r => fourierCoeff E (fun x => F x r) σ)
        (fun i j => ((G i).castDim (hdimG i)).basis j (y i))) ∂Measure.pi ν| ≤
      (6 * L₂ * √V + (2 + bumpConst ^ 3) * L * ((d : ℝ) ^ ((3 : ℝ) / 2) * V / 3) ^ ((1 : ℝ) / 3)) *
        τ ^ (γ / (60 * Real.log (1 / α))) := by
  let _ : ∀ i, MeasurableSpace (Ω i) := fun _ => ⊤
  have _ : ∀ i, DiscreteMeasurableSpace (Ω i) := fun _ => ⟨fun _ => trivial⟩
  let E' := fun i => (E i).toMeasureEnsemble
  let G' := fun i => (G i).castDim (hdimG i)
  have hfc := continuous_of_pi_lipschitz hL hf_pi
  exact (truncation_invariance_of_mollify P E G hdimG hα0 hα hmin hγ0 hγ1 hτ0 hτ1 hhypG F hinf
    hvar (a := 1) (Or.inl rfl) hfc (C := L) (C_half := L₂ * √V) hL (by positivity)
    (fun _ hh => by simpa only [pow_one, show 3 - 1 = 2 by rfl] using
      mollify_bounds_of_lipschitz hh hL hf_pi)
    ⟨abs_integral_lipschitz_sub_truncPoly E' _ _ hL₂ hf_euc hγ1 (htail _),
      abs_integral_lipschitz_sub_truncPoly G' _ _ hL₂ hf_euc hγ1 (htail _),
      integrable_euclid_lipschitz_evalVecPoly E' _ hfc hL₂ hf_euc,
      integrable_euclid_lipschitz_evalVecPoly G' _ hfc hL₂ hf_euc⟩).trans_eq (by
    norm_num
    exact congrArg₂ (· * ·) (by ring) (congrArg (τ ^ ·) (by ring)))
end GeneralVar
section UnitVar
variable (hvar : vecVariance (fun i => (P i).dist) F ≤ 1)
variable (htail : ∀ k : ℕ, vecPolyTailVar (fun σ r => fourierCoeff E (fun x => F x r) σ) k ≤
  (1 - γ) ^ (2 * k))
include hvar htail
/-- Degree-free truncation invariance for `cubeDistSq` (`ζ`) on block-independent hypercontractive
`MeasureEnsemble`s under `Measure.pi` (allowing within-block dependence; background context:
[Mossel2010], Theorem 4.2, arXiv:math/0703683v6, p. 22). -/
theorem mossel_truncation_invariance_cubeDistSq :
    |(prodDist P).expect (fun x => cubeDistSq (F x)) -
      ∫ y, cubeDistSq (evalVecPoly (fun σ r => fourierCoeff E (fun x => F x r) σ)
        (fun i j => ((G i).castDim (hdimG i)).basis j (y i))) ∂Measure.pi ν| ≤
      (12 * √(d : ℝ) + 6 + (2 + bumpConst ^ 3) * (d : ℝ) *
        ((d : ℝ) ^ ((3 : ℝ) / 2) / 3) ^ ((2 : ℝ) / 3)) * τ ^ (γ / (30 * Real.log (1 / α))) := by
  obtain ⟨hne, hcl, hcv, hbd⟩ := unitCube_props d
  rw [show cubeDistSq (d := d) = distSqConvex (unitCube d) from funext fun x =>
    (distSqConvex_unitCube x).symm]
  simpa only [Real.sqrt_one, mul_one] using truncation_invariance_distSqConvex P E G hdimG
    hα0 hα hmin hγ0 hγ1 hτ0 hτ1 hhypG F hinf hvar (fun k => by simpa using htail k) hne hcl hcv hbd
/-- Degree-free truncation invariance for `cubeProd` (`χ`) on block-independent hypercontractive
`MeasureEnsemble`s under `Measure.pi` (allowing within-block dependence; background context:
[Mossel2010], Theorem 4.2, arXiv:math/0703683v6, p. 22). -/
theorem mossel_truncation_invariance_cubeProd :
    |(prodDist P).expect (fun x => cubeProd (F x)) -
      ∫ y, cubeProd (evalVecPoly (fun σ r => fourierCoeff E (fun x => F x r) σ)
        (fun i j => ((G i).castDim (hdimG i)).basis j (y i))) ∂Measure.pi ν| ≤
      (6 * √(d : ℝ) + (2 + bumpConst ^ 3) * (d : ℝ) *
        ((d : ℝ) ^ ((3 : ℝ) / 2) / 3) ^ ((1 : ℝ) / 3)) * τ ^ (γ / (60 * Real.log (1 / α))) := by
  simpa only [Real.sqrt_one, mul_one] using truncation_invariance_lipschitz P E G hdimG hα0 hα hmin
    hγ0 hγ1 hτ0 hτ1 hhypG F hinf hvar (fun k => by simpa using htail k) (Nat.cast_nonneg d)
    (Real.sqrt_nonneg d) abs_cubeProd_sub_cubeProd_le_pi abs_cubeProd_sub_cubeProd_le_euclid
end UnitVar
end HypercontractiveMaster

/-! ### 5. Correlated Gaussian families: [Mossel2010] Cor 4.3 & [Raghavendra2009Thesis] Thm 3.2 -/

section CorrelatedRaghavendra
section NoiseShift
variable {Ω Ω' : Type*} [Fintype Ω] [MeasurableSpace Ω'] {P : FiniteProbSpace Ω}
variable {ν : Measure Ω'} (M : MatchingGaussianFamily P ν) (ρ : ℝ)
private theorem noiseShift_hasGaussianLaw :
    HasGaussianLaw (fun z r => ρ * M.gauss r z + (1 - ρ) * P.dist.expect (M.vars r)) ν :=
  have : IsGaussian (ν.map fun z r => ρ * M.gauss r z) :=
    (M.hasGaussianLaw.fun_smul ρ).isGaussian_map
  have : IsGaussian (ν.map fun z => (fun r => ρ * M.gauss r z) + fun r => (1 - ρ) *
      P.dist.expect (M.vars r)) := (Measure.map_map (measurable_add_const _) (measurable_pi_iff.mpr
        fun r => (M.measurable_gauss r).const_mul ρ)).symm ▸ inferInstance
  IsGaussian.hasGaussianLaw (measurable_pi_iff.mpr fun r =>
    ((M.measurable_gauss r).const_mul ρ).add_const _).aemeasurable
private theorem noiseShift_expect_mul_eq (r s : Fin M.size) :
    ∫ z, (ρ * M.gauss r z + (1 - ρ) * P.dist.expect (M.vars r)) *
      (ρ * M.gauss s z + (1 - ρ) * P.dist.expect (M.vars s)) ∂ν =
      P.dist.expect fun ω => (ρ * M.vars r ω + (1 - ρ) * P.dist.expect (M.vars r)) *
        (ρ * M.vars s ω + (1 - ρ) * P.dist.expect (M.vars s)) := by
  have := M.hasGaussianLaw.isProbabilityMeasure
  let cr := (1 - ρ) * P.dist.expect (M.vars r)
  let cs := (1 - ρ) * P.dist.expect (M.vars s)
  have hl t := (M.hasGaussianLaw.eval t).memLp_two
  have h1 : Integrable (fun z => ρ ^ 2 * (M.gauss r z * M.gauss s z)) ν :=
    ((hl r).integrable_mul (hl s)).const_mul (ρ ^ 2)
  have h2 := ((hl r).integrable one_le_two).const_mul (ρ * cs)
  have h3 := ((hl s).integrable one_le_two).const_mul (ρ * cr)
  rw [show (fun z => (ρ * M.gauss r z + cr) * (ρ * M.gauss s z + cs)) = fun z =>
        (ρ ^ 2 * (M.gauss r z * M.gauss s z) + ρ * cs * M.gauss r z) +
          (ρ * cr * M.gauss s z + cr * cs) from funext fun _ => by ring,
    integral_add (f := fun z => ρ ^ 2 * (M.gauss r z * M.gauss s z) + ρ * cs * M.gauss r z)
      (g := fun z => ρ * cr * M.gauss s z + cr * cs) (h1.add h2) (h3.add (integrable_const _)),
    integral_add h1 h2, integral_add h3 (integrable_const _), show (fun ω => (ρ * M.vars r ω + cr) *
      (ρ * M.vars s ω + cs)) = fun ω => ρ ^ 2 * (M.vars r ω * M.vars s ω) +
      ρ * cs * M.vars r ω + ρ * cr * M.vars s ω + cr * cs from funext fun _ => by ring]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, M.expect_mul_eq r s,
    M.expect_eq, FinDist.expect_add, FinDist.expect_const_mul, FinDist.expect_const]
  ring
private noncomputable def MatchingGaussianFamily.noiseShift : MatchingGaussianFamily P ν where
  size := M.size
  vars s ω := ρ * M.vars s ω + (1 - ρ) * P.dist.expect (M.vars s)
  gauss s z := ρ * M.gauss s z + (1 - ρ) * P.dist.expect (M.vars s)
  measurable_gauss s := ((M.measurable_gauss s).const_mul ρ).add_const _
  hasGaussianLaw := noiseShift_hasGaussianLaw M ρ
  expect_eq s := by
    have := M.hasGaussianLaw.isProbabilityMeasure
    simp [integral_add (((M.hasGaussianLaw.eval s).memLp_two.integrable one_le_two).const_mul ρ)
      (integrable_const _), integral_const_mul, M.expect_eq s, FinDist.expect_add,
      FinDist.expect_const_mul, FinDist.expect_const]
  expect_mul_eq := noiseShift_expect_mul_eq M ρ
end NoiseShift
section EvalFamily
open MatchingGaussianFamily
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)] {d : ℕ}
variable {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)] {P : ∀ i, FiniteProbSpace (Ω i)}
variable {ν : ∀ i, Measure (Ω' i)} (M : ∀ i, MatchingGaussianFamily (P i) (ν i))
variable (Q : (∀ i, Fin ((M i).size + 1)) → Fin d → ℝ)
/-- Evaluate multilinear polynomial `Q` on the discrete variables `{1} ∪ M.vars`. -/
def evalFamilyVars (x : ∀ i, Ω i) : Fin d → ℝ :=
  evalVecPoly Q fun i t => Fin.cases (fun _ => 1) (M i).vars t (x i)
theorem evalFamilyVars_eq (x : ∀ i, Ω i) : evalFamilyVars M Q x =
    evalVecPoly Q fun i t => Fin.cases (fun _ => 1) (M i).vars t (x i) := by rw [evalFamilyVars]
/-- Evaluate multilinear polynomial `Q` on the matching Gaussian family `{1} ∪ M.gauss`. -/
def evalFamilyGauss (y : ∀ i, Ω' i) : Fin d → ℝ :=
  evalVecPoly Q fun i t => Fin.cases (fun _ => 1) (M i).gauss t (y i)
theorem evalFamilyGauss_eq (y : ∀ i, Ω' i) : evalFamilyGauss M Q y =
    evalVecPoly Q fun i t => Fin.cases (fun _ => 1) (M i).gauss t (y i) := by rw [evalFamilyGauss]
/-- Evaluate `Q` on the `ρ`-shifted Gaussian family `{1} ∪ (ρ M.gauss + (1 - ρ) E[M.vars])`. -/
def evalFamilyGaussShift (ρ : ℝ) (y : ∀ i, Ω' i) : Fin d → ℝ :=
  evalVecPoly Q fun i t => Fin.cases (fun _ => 1)
    (fun s z => ρ * (M i).gauss s z + (1 - ρ) * (P i).dist.expect ((M i).vars s)) t (y i)
theorem evalFamilyGaussShift_eq (ρ : ℝ) (y : ∀ i, Ω' i) : evalFamilyGaussShift M Q ρ y =
    evalVecPoly Q (fun i t => Fin.cases (fun _ => 1) (fun s z => ρ * (M i).gauss s z +
      (1 - ρ) * (P i).dist.expect ((M i).vars s)) t (y i)) := by rw [evalFamilyGaussShift]
/-- Affine noise-shift identity relating `evalFamilyVars M Q` and `vecNoiseOp` (background context:
[Raghavendra2009Thesis], Proposition 3.0.11). -/
theorem evalVecPoly_noiseShift_eq_vecNoiseOp (ρ : ℝ) (x : ∀ i, Ω i) (r : Fin d) :
    evalVecPoly Q (fun i t => Fin.cases (fun _ => 1)
        (fun s ω => ρ * (M i).vars s ω + (1 - ρ) * (P i).dist.expect ((M i).vars s)) t (x i)) r =
      vecNoiseOp (fun i => (P i).dist) ρ (evalFamilyVars M Q) x r := by
  let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
  let sh i s ω := ρ * (M i).vars s ω + (1 - ρ) * (P i).dist.expect ((M i).vars s)
  let F_sh (y : ∀ i, Ω i) := evalVecPoly Q fun i t => Fin.cases (fun _ => 1) (sh i) t (y i)
  change F_sh x r = _
  rw [← evalVecPoly_fourierCoeff E F_sh x r,
    ← evalVecPoly_fourierCoeff E (vecNoiseOp (fun i => (P i).dist) ρ (evalFamilyVars M Q)) x r]
  refine sum_congr rfl fun τ _ => congrArg (· * ∏ i, (E i).basis (τ i) (x i)) ?_
  have hL : fourierCoeff E (fun y => F_sh y r) τ = ∑ σ : ∀ i, Fin ((M i).size + 1), Q σ r *
      ∏ i, (P i).dist.expect fun ω => Fin.cases (fun _ => 1) (sh i) (σ i) ω * (E i).basis (τ i) ω :=
    fourierCoeff_evalVecPoly_vars E (fun i => ofMatchingGaussian (P i) (sh i)) Q r τ
  dsimp only
  rw [hL, show (fun y => vecNoiseOp (fun i => (P i).dist) ρ (evalFamilyVars M Q) y r) =
      noiseOp (fun i => (P i).dist) ρ (fun z =>
      evalVecPoly Q (fun i t => Fin.cases (fun _ => 1) (M i).vars t (z i)) r) from
        funext fun _ => by simp [vecNoiseOp, evalFamilyVars_eq],
    fourierCoeff_noiseOp, fourierCoeff_evalVecPoly_vars E M Q r τ, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have hfac (i : ι) : (P i).dist.expect (fun ω => Fin.cases (fun _ => 1) (sh i) (σ i) ω *
      (E i).basis (τ i) ω) = (if τ i = 0 then 1 else ρ) * (P i).dist.expect fun ω =>
        Fin.cases (fun _ => 1) (M i).vars (σ i) ω * (E i).basis (τ i) ω := by
    cases σ i using Fin.cases with
    | zero => by_cases hτ : τ i = 0 <;> simp [hτ, (E i).expect_basis_of_ne_zero]
    | succ s =>
      by_cases hτ : τ i = 0
      · simp only [Fin.cases_succ, sh, hτ, ↓reduceIte, show (E i).basis 0 = fun _ => 1 from
          funext (E i).basis_zero, mul_one, FinDist.expect_add, FinDist.expect_const_mul,
          (P i).dist.expect_const]
        ring
      · simp only [Fin.cases_succ, sh, hτ, ↓reduceIte, add_mul, mul_assoc, FinDist.expect_add,
          FinDist.expect_const_mul, (E i).expect_basis_of_ne_zero hτ, mul_zero, add_zero]
  simp_rw [hfac, prod_mul_distrib]
  rw [show (∏ i : ι, if τ i = 0 then (1 : ℝ) else ρ) = ρ ^ multiDeg τ from
    (prod_filter_mul_prod_filter_not univ (fun i => τ i ≠ 0) _).symm.trans <|
      (congrArg₂ (· * ·) (prod_congr rfl fun _ hi => ite_eq_right (mem_filter.mp hi).2)
        (prod_eq_one fun _ hi => ite_eq_left (not_not.mp (mem_filter.mp hi).2))).trans
        ((mul_one _).trans (prod_const _))]
  ring
private theorem integral_comp_evalVecPoly_noiseShift (ρ : ℝ) {φ : (Fin d → ℝ) → ℝ}
    (hφ : Continuous φ) :
    let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
    ∫ y, φ (evalFamilyGaussShift M Q ρ y) ∂Measure.pi ν =
      ∫ y, φ (evalVecPoly (fun σ r => fourierCoeff E
          (fun x => vecNoiseOp (fun i => (P i).dist) ρ (evalFamilyVars M Q) x r) σ)
        (fun i j => (E i).toMatchingGaussianEnsemble.basis j (y i)))
        ∂Measure.pi fun i => stdGaussian (EuclideanSpace ℝ (Ω i)) :=
  let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
  (congrArg (fun f => ∫ y, φ (f y) ∂Measure.pi ν) (funext (evalFamilyGaussShift_eq M Q ρ))).trans <|
    (integral_comp_evalVecPoly_eq E (fun i => (M i).noiseShift ρ) Q hφ).trans
      (congrArg (fun f => ∫ y, φ (evalVecPoly (fun σ r => fourierCoeff E (fun x => f x r) σ)
        (fun i j => (E i).toMatchingGaussianEnsemble.basis j (y i)))
        ∂Measure.pi fun i => stdGaussian (EuclideanSpace ℝ (Ω i)))
        (funext fun _ => funext fun _ => evalVecPoly_noiseShift_eq_vecNoiseOp M Q ρ _ _))
section MosselCor
variable {α γ τ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) (hmin : ∀ i, α ≤ (P i).minAtom)
variable (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
variable (hvar : vecVariance (fun i => (P i).dist) (evalFamilyVars M Q) ≤ 1)
variable (hinf : ∀ i, vecLowDegInfluence (fun j => (P j).dist)
  ⌊Real.log (1 / τ) / Real.log (1 / α)⌋₊ i (evalFamilyVars M Q) ≤ τ)
variable (htail : ∀ k : ℕ, vecPolyTailVar (fun σ r => fourierCoeff
  (fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i))
  (fun x => evalFamilyVars M Q x r) σ) k ≤ (1 - γ) ^ (2 * k))
include hα0 hα hmin hγ0 hγ1 hτ0 hτ1 hvar hinf htail
/-- Degree-free correlated matching-Gaussian invariance for `cubeDistSq` (`ζ`) (background context:
[Mossel2010], Corollary 4.3, arXiv:math/0703683v6, p. 23). -/
theorem mossel_correlated_invariance_cubeDistSq :
    |(prodDist P).expect (fun x => cubeDistSq (evalFamilyVars M Q x)) -
      ∫ y, cubeDistSq (evalFamilyGauss M Q y) ∂Measure.pi ν| ≤
      (12 * √(d : ℝ) + 6 + (2 + bumpConst ^ 3) * (d : ℝ) *
        ((d : ℝ) ^ ((3 : ℝ) / 2) / 3) ^ ((2 : ℝ) / 3)) * τ ^ (γ / (30 * Real.log (1 / α))) :=
  let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
  (congrArg (fun f => ∫ y, cubeDistSq (f y) ∂Measure.pi ν) (funext (evalFamilyGauss_eq M Q))
    |>.trans (integral_comp_evalVecPoly_eq E M Q ((funext fun x => (distSqConvex_unitCube x).symm)
      ▸ continuous_distSqConvex))).symm ▸ mossel_truncation_invariance_cubeDistSq P E
    (fun i => (E i).toMatchingGaussianEnsemble) (fun _ => rfl) hα0 hα hmin hγ0 hγ1 hτ0 hτ1
    (fun i => (E i).isHypercontractive_toMatchingGaussianEnsemble (by norm_num)
      (mossel_eta_bounds hα0 hα).2.2.1) _ hinf hvar htail
/-- Degree-free correlated matching-Gaussian invariance for `cubeProd` (`χ`) (background context:
[Mossel2010], Corollary 4.3, arXiv:math/0703683v6, p. 23). -/
theorem mossel_correlated_invariance_cubeProd :
    |(prodDist P).expect (fun x => cubeProd (evalFamilyVars M Q x)) -
      ∫ y, cubeProd (evalFamilyGauss M Q y) ∂Measure.pi ν| ≤
      (6 * √(d : ℝ) + (2 + bumpConst ^ 3) * (d : ℝ) *
        ((d : ℝ) ^ ((3 : ℝ) / 2) / 3) ^ ((1 : ℝ) / 3)) * τ ^ (γ / (60 * Real.log (1 / α))) :=
  let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
  (congrArg (fun f => ∫ y, cubeProd (f y) ∂Measure.pi ν) (funext (evalFamilyGauss_eq M Q))
    |>.trans (integral_comp_evalVecPoly_eq E M Q (continuous_of_pi_lipschitz (Nat.cast_nonneg d)
      abs_cubeProd_sub_cubeProd_le_pi))).symm ▸ mossel_truncation_invariance_cubeProd P E
    (fun i => (E i).toMatchingGaussianEnsemble) (fun _ => rfl) hα0 hα hmin hγ0 hγ1 hτ0 hτ1
    (fun i => (E i).isHypercontractive_toMatchingGaussianEnsemble (by norm_num)
      (mossel_eta_bounds hα0 hα).2.2.1) _ hinf hvar htail
end MosselCor
private theorem raghavendra_noise_prep {ε V : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hvar : vecVariance (fun i => (P i).dist) (evalFamilyVars M Q) ≤ V) :
    let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
    vecVariance (fun i => (P i).dist)
        (vecNoiseOp (fun i => (P i).dist) (1 - ε) (evalFamilyVars M Q)) ≤ V ∧
    ∀ k : ℕ, vecPolyTailVar (fun σ r => fourierCoeff E
      (fun x => vecNoiseOp (fun i => (P i).dist) (1 - ε) (evalFamilyVars M Q) x r) σ) k ≤
      V * (1 - ε) ^ (2 * k) :=
  let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
  have hnoise : (fun σ r => fourierCoeff E
      (vecNoiseOp (fun i => (P i).dist) (1 - ε) (evalFamilyVars M Q) · r) σ) =
      noisePoly (fun σ r => fourierCoeff E (evalFamilyVars M Q · r) σ) (1 - ε) :=
    funext fun _ => funext fun _ => (noisePoly_fourierCoeff E (1 - ε) (evalFamilyVars M Q) _ _).symm
  ⟨(vecPolyVar_fourierCoeff E _ ▸ hnoise ▸ vecPolyVar_noisePoly_le _ (abs_le.mpr
      ⟨by linarith, by linarith⟩)).trans (vecPolyVar_fourierCoeff E _ ▸ hvar),
    fun k => hnoise ▸ (vecPolyTailVar_noisePoly_le _ (by linarith) (by linarith) k).trans
      ((mul_le_mul (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega))
        (vecPolyVar_fourierCoeff E _ ▸ hvar) (vecPolyVar_nonneg _) (by positivity)).trans_eq
        (mul_comm _ _))⟩
private theorem lipschitz_of_iteratedFDeriv_one_le {ψ : (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ 3 ψ) {C₀ : ℝ} (hC0 : 0 ≤ C₀)
    (h1 : ∀ z r, |iteratedFDeriv ℝ 1 ψ z ![Pi.single r 1]| ≤ C₀) (x y : Fin d → ℝ) :
    |ψ x - ψ y| ≤ C₀ * √(d : ℝ) * √(∑ r : Fin d, (x r - y r) ^ 2) := by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := ψ ∘ fun s : ℝ => y + s • (x - y))
    (s := Set.Icc (0 : ℝ) 1) (C := C₀ * ∑ r : Fin d, |x r - y r|)
    (fun s _ => ((hψ.of_le (by decide)).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))).differentiable one_ne_zero s)
    (fun s _ => by
      rw [Real.norm_eq_abs, (((hψ.of_le (by decide)).differentiable one_ne_zero _).hasFDerivAt
        |>.comp_hasDerivAt s ((((hasDerivAt_id' s).smul_const (x - y)).const_add y).congr_deriv
          (one_smul ℝ _))).deriv, show x - y = ∑ r : Fin d, (x r - y r) • Pi.single r (1 : ℝ) from
            funext fun _ => by simp [Pi.single_apply], map_sum, mul_sum]
      simp_rw [map_smul, smul_eq_mul]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => by
        rw [abs_mul, mul_comm C₀]
        exact mul_le_mul_of_nonneg_left (by
          simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] using h1 _ r) (abs_nonneg _)))
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [Function.comp_apply, one_smul, add_sub_cancel, zero_smul, add_zero, sub_zero,
    Real.norm_eq_abs, abs_one, mul_one] at hmvt
  exact hmvt.trans ((mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_sum_sq (x - y)) hC0).trans_eq
    (mul_assoc ..).symm)
section RaghavendraBase
variable {α ε τ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) (hmin : ∀ i, α ≤ (P i).minAtom)
variable (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
variable (hinf : ∀ i, vecInfluence (fun j => (P j).dist) i
  (vecNoiseOp (fun j => (P j).dist) (1 - ε) (evalFamilyVars M Q)) ≤ τ)
include hα0 hα hmin hε0 hε1 hτ0 hτ1 hinf
section RaghavendraVar
variable {V : ℝ} (hvar : vecVariance (fun i => (P i).dist) (evalFamilyVars M Q) ≤ V)
include hvar
/-- Degree-free `C^3` invariance under `T_{1 - ε}` noise smoothing on correlated matching Gaussian
families (background context: [Raghavendra2009Thesis], Theorem 3.2 Part 1, p. 44). -/
theorem raghavendra_invariance_contDiff {C₀ : ℝ} {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (h1 : ∀ z r, |iteratedFDeriv ℝ 1 ψ z ![Pi.single r 1]| ≤ C₀) (h3 : ∀ z r₁ r₂ r₃,
      |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ C₀) :
    |(prodDist P).expect
        (fun x => ψ (vecNoiseOp (fun i => (P i).dist) (1 - ε) (evalFamilyVars M Q) x)) -
      ∫ y, ψ (evalFamilyGaussShift M Q (1 - ε) y) ∂Measure.pi ν| ≤
      (6 * C₀ * √(d : ℝ) * √V + C₀ / 3 * (d : ℝ) ^ ((3 : ℝ) / 2) * V) *
        τ ^ (ε / (20 * Real.log (1 / α))) := by
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => (M i).hasGaussianLaw.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 (u : Fin 0 → ℝ) : u = 0 := Subsingleton.elim u 0
    simp [h0 (vecNoiseOp _ _ _ _), h0 (evalFamilyGaussShift _ _ _ _), FinDist.expect_const]
  have hC0 := (abs_nonneg _).trans (h1 0 ⟨0, hd⟩)
  have hV0 := (vecVariance_nonneg (fun i => (P i).dist) _).trans hvar
  let _ : ∀ i, MeasurableSpace (Ω i) := fun _ => ⊤
  have _ : ∀ i, DiscreteMeasurableSpace (Ω i) := fun _ => ⟨fun _ => trivial⟩
  let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
  let E' := fun i => (E i).toMeasureEnsemble
  let G' := fun i => (E i).toMatchingGaussianEnsemble
  obtain ⟨hvarH, htail⟩ := raghavendra_noise_prep M Q hε0 hε1 hvar
  obtain ⟨hη0, hηw, hηg, _⟩ := mossel_eta_bounds hα0 hα
  have hlip := lipschitz_of_iteratedFDeriv_one_le hψ hC0 h1
  rw [integral_comp_evalVecPoly_noiseShift M Q (1 - ε) hψ.continuous,
    expect_comp_eq_integral_evalVecPoly P E ψ _]
  set k := ⌊(1 / 2 / 10 : ℝ) * Real.log (1 / τ) / Real.log (1 / α)⌋₊
  refine (abs_sub_le_truncation_opt hα0 hα hε0 hε1 hτ0 hτ1 (p := 1 / 2) (by norm_num)
    (by norm_num) (C_half := C₀ * √(d : ℝ) * √V) (C_inv := C₀ / 3 * (d : ℝ) ^ ((3 : ℝ) / 2) * V)
    (by positivity) (by positivity) rfl
    (abs_integral_lipschitz_sub_truncPoly E' k _ (by positivity) hlip hε1 (htail k))
    (abs_integral_lipschitz_sub_truncPoly G' k _ (by positivity) hlip hε1 (htail k))
    fun _ => (half_rpow_sixth_neg_three_mul hα0 k ▸ Real.sqrt_eq_rpow τ ▸
      abs_integral_evalVecPoly_sub_le_of_vecPolyInf_le E' G' (fun _ => rfl) (fun _ => rfl) hη0
        (fun i => (E i).isHypercontractive_toMeasureEnsemble (by norm_num) hα0 (hmin i) hηw)
        (fun i => (E i).isHypercontractive_toMatchingGaussianEnsemble (by norm_num) hηg)
        (fun _ r h => truncPoly_eq_zero_of_lt _ r h) ((vecPolyVar_truncPoly_le _ k).trans
          (vecPolyVar_fourierCoeff E _ ▸ hvarH)) (fun i => (vecPolyInf_truncPoly _ _ _).trans_le
          ((vecPolyLowDegInf_le_vecPolyInf _ k i).trans (vecPolyInf_fourierCoeff E _ i ▸ hinf i)))
        hψ h3).trans_eq (by ring)).trans_eq
    (congrArg₂ (· * ·) (by ring) (congrArg (τ ^ ·) (by ring)))
/-- Degree-free convex squared-distance invariance under `T_{1 - ε}` noise smoothing on correlated
matching Gaussian families (background context: [Raghavendra2009Thesis], Theorem 3.2 Part 2). -/
theorem raghavendra_invariance_distSqConvex {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) {R : ℝ}
    (hKR : K ⊆ Metric.closedBall 0 R) :
    |(prodDist P).expect
        (fun x => distSqConvex K (vecNoiseOp (fun i => (P i).dist) (1 - ε) (evalFamilyVars M Q) x))
      - ∫ y, distSqConvex K (evalFamilyGaussShift M Q (1 - ε) y) ∂Measure.pi ν| ≤
      (12 * R * √V + 6 * V + (2 + bumpConst ^ 3) * (d : ℝ) *
        ((d : ℝ) ^ ((3 : ℝ) / 2) * V / 3) ^ ((2 : ℝ) / 3)) * τ ^ (ε / (30 * Real.log (1 / α))) :=
  let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
  let ⟨hvarH, htail⟩ := raghavendra_noise_prep M Q hε0 hε1 hvar
  (integral_comp_evalVecPoly_noiseShift M Q (1 - ε) (continuous_distSqConvex (K := K))).symm ▸
    truncation_invariance_distSqConvex P E (fun i => (E i).toMatchingGaussianEnsemble)
      (fun _ => rfl) hα0 hα hmin hε0 hε1 hτ0 hτ1 (fun i =>
        (E i).isHypercontractive_toMatchingGaussianEnsemble (by norm_num)
          (mossel_eta_bounds hα0 hα).2.2.1) _ (fun i => (sum_le_sum fun _ _ =>
        lowDegInfluence_le_influence (fun j => (P j).dist) _ i _).trans (hinf i))
      hvarH htail hKne hKcl hKconv hKR
/-- Probability-simplex specialization (`simplexDistSq`) of `raghavendra_invariance_distSqConvex`
(background context: [Raghavendra2009Thesis], Theorem 3.2 Part 2). -/
theorem raghavendra_invariance_simplexDistSq (hd : 0 < d) :
    |(prodDist P).expect
        (fun x => simplexDistSq (vecNoiseOp (fun i => (P i).dist) (1 - ε) (evalFamilyVars M Q) x))
      - ∫ y, simplexDistSq (evalFamilyGaussShift M Q (1 - ε) y) ∂Measure.pi ν| ≤
      (12 * √V + 6 * V + (2 + bumpConst ^ 3) * (d : ℝ) *
        ((d : ℝ) ^ ((3 : ℝ) / 2) * V / 3) ^ ((2 : ℝ) / 3)) * τ ^ (ε / (30 * Real.log (1 / α))) := by
  obtain ⟨hne, hcl, hcv, hbd⟩ := probSimplex_props hd
  simpa only [simplexDistSq_eq, mul_one] using raghavendra_invariance_distSqConvex M Q hα0 hα
    hmin hε0 hε1 hτ0 hτ1 hinf hvar hne hcl hcv hbd
end RaghavendraVar
/-- Unit-cube specialization (`cubeDistSq`) of `raghavendra_invariance_distSqConvex` at unit
variance (background context: [Raghavendra2009Thesis], Theorem 3.2 Part 2, p. 44). -/
theorem raghavendra_invariance_cubeDistSq
    (hvar : vecVariance (fun i => (P i).dist) (evalFamilyVars M Q) ≤ 1) :
    |(prodDist P).expect
        (fun x => cubeDistSq (vecNoiseOp (fun i => (P i).dist) (1 - ε) (evalFamilyVars M Q) x)) -
      ∫ y, cubeDistSq (evalFamilyGaussShift M Q (1 - ε) y) ∂Measure.pi ν| ≤
      (12 * √(d : ℝ) + 6 + (2 + bumpConst ^ 3) * (d : ℝ) *
        ((d : ℝ) ^ ((3 : ℝ) / 2) / 3) ^ ((2 : ℝ) / 3)) * τ ^ (ε / (30 * Real.log (1 / α))) := by
  obtain ⟨hne, hcl, hcv, hbd⟩ := unitCube_props d
  rw [show cubeDistSq (d := d) = distSqConvex (unitCube d) from funext fun x =>
    (distSqConvex_unitCube x).symm]
  simpa only [Real.sqrt_one, mul_one] using raghavendra_invariance_distSqConvex M Q hα0 hα
    hmin hε0 hε1 hτ0 hτ1 hinf hvar hne hcl hcv hbd
end RaghavendraBase
end EvalFamily
end CorrelatedRaghavendra
end DegreeFreeInvariance

/-! ### 6. Concrete non-vacuity and boundary witnesses -/

section Witnesses
/-- Boundary witness: `distSqConvex (unitCube 2) ![-1, 2] = 2`, matching `cubeDistSq`. -/
private example : distSqConvex (unitCube 2) ![-1, 2] = 2 := by
  simp only [distSqConvex_unitCube, cubeDistSq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, clamp01_eq]
  norm_num
/-- Non-vacuity witness for `raghavendra_invariance_simplexDistSq` (`p = 1 / 3, d = 2`). -/
private example : let P : Fin 1 → FiniteProbSpace Bool :=
      fun _ => FiniteProbSpace.bernoulli (1 / 3 : ℝ) (by norm_num) (by norm_num)
    let M : ∀ i, MatchingGaussianFamily (P i) (stdGaussian (EuclideanSpace ℝ Bool)) := fun i =>
      MatchingGaussianFamily.ofMatchingGaussian (P i) fun _ : Fin 1 => fun b => if b then 1 else 0
    let Q : (∀ i : Fin 1, Fin ((M i).size + 1)) → Fin 2 → ℝ := 0
    |(prodDist P).expect (fun x =>
        simplexDistSq (vecNoiseOp (fun i => (P i).dist) (1 - 1 / 4) (evalFamilyVars M Q) x))
      - ∫ y, simplexDistSq (evalFamilyGaussShift M Q (1 - 1 / 4) y) ∂Measure.pi
          fun _ : Fin 1 => stdGaussian (EuclideanSpace ℝ Bool)| ≤
      (12 * √(1 : ℝ) + 6 * 1 + (2 + bumpConst ^ 3) * (2 : ℝ) *
        ((2 : ℝ) ^ ((3 : ℝ) / 2) * 1 / 3) ^ ((2 : ℝ) / 3)) *
        (1 / 2 : ℝ) ^ ((1 / 4 : ℝ) / (30 * Real.log (1 / (1 / 3 : ℝ)))) := by
  intro P M Q
  have hQ0 : evalFamilyVars M Q = 0 :=
    funext fun _ => funext fun _ => by simp [evalFamilyVars_eq, Q, evalVecPoly, evalPoly]
  simpa only [Nat.cast_ofNat] using raghavendra_invariance_simplexDistSq M Q (α := 1 / 3)
    (ε := 1 / 4) (V := 1) (τ := 1 / 2) (by norm_num) (by norm_num)
    (fun _ => (FiniteProbSpace.bernoulli_minAtom _ _).symm ▸ by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => hQ0 ▸ by
      simp [vecInfluence, vecNoiseOp, noiseOp_const, influence, FinDist.variance_const,
        FinDist.expect_const])
    (hQ0 ▸ by simp [vecVariance, FinDist.variance_const]) (by decide : 0 < 2)
end Witnesses
end Cslib.Probability.ProductSpace
