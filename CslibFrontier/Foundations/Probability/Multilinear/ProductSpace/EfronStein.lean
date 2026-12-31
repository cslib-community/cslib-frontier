/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.FinDist
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Domain Product-Space Fourier Analysis and Efron-Stein Decomposition

Finite-domain product-space Fourier analysis, Gram-Schmidt orthonormal basis ensembles, Efron-Stein
orthogonal decomposition, the Bonami-Beckner noise operator, and scalar/vector coordinate
influences, following [EfronStein1981], [MosselODonnellOleszkiewicz2010] (Section 3),
[ODonnell2014] (Chapter 8), Mossel (2010, arXiv:math/0703683v6, Sections 2-3), and Raghavendra
(2009 PhD Thesis, Chapter 3).

## Main definitions

* `Cslib.Probability.ProductSpace.FiniteProbSpace`: finite probability space with strictly
  positive atom lower bound `minAtom`, plus `uniform`, `bernoulli`, and `toMeasure`.
* `Cslib.Probability.ProductSpace.OrthonormalBasisEnsemble`: orthonormal basis `{χ_0 = 1, ...}`
  of `L²(Ω, P)` and canonical Gram-Schmidt construction `OrthonormalBasisEnsemble.ofGramSchmidt`.
* `Cslib.Probability.ProductSpace.prodDist`, `prodBasis`, `fourierCoeff`, `evalPoly`,
  `evalVecPoly`: product distribution, tensor basis, Fourier coefficients, and multilinear
  polynomial evaluation.
* `Cslib.Probability.ProductSpace.variance`, `condExpect`, `efronStein`, `noiseOp`: variance,
  conditional expectation, Efron-Stein decomposition, and Bonami-Beckner noise operator.
* `Cslib.Probability.ProductSpace.influence`, `lowDegInfluence`, `vecVariance`, `vecInfluence`,
  `vecLowDegInfluence`, `vecNoiseOp`: scalar and vector coordinate/low-degree influences and noise
  smoothing.

## Main results

* `Cslib.Probability.ProductSpace.OrthonormalBasisEnsemble.ofGramSchmidt`: existence of a
  Gram-Schmidt orthonormal basis ensemble for every `FiniteProbSpace`.
* `Cslib.Probability.ProductSpace.expect_prodBasis_mul`, `sum_fourierCoeff_mul_prodBasis`,
  `plancherel`, `parseval`, `variance_eq_sum_fourierCoeff_sq`: orthonormality, Fourier inversion,
  Plancherel, Parseval, and variance decomposition.
* `Cslib.Probability.ProductSpace.sum_efronStein`, `condExpect_eq_sum_efronStein`,
  `condExpect_efronStein_of_not_subset`, `efronStein_unique`, `efronStein_eq_sum_fourierCoeff`,
  `expect_efronStein_mul_of_ne`, `variance_eq_sum_efronStein`: Efron-Stein decomposition.
* `Cslib.Probability.ProductSpace.noiseOp_eq_resampling`, `noiseOp_noiseOp`,
  `expect_mul_noiseOp_comm`: resampling Markov equivalence, semigroup law, and self-adjointness.
* `Cslib.Probability.ProductSpace.influence_eq_sum_efronStein`, `influence_eq_sum_fourierCoeff`,
  `sum_lowDegInfluence_le`, `sum_influence_noiseOp_le_exp`, `sum_influence_noiseOp_le`,
  `influence_expect_le`, `sum_vecInfluence_vecNoiseOp_le`, `vecInfluence_expect_le`,
  `vecVariance_le_one_of_mem_simplex`: influence formulas, smoothed influence bounds, convexity,
  and probability-simplex variance bound.

## References

* [B. Efron and C. Stein, *The Jackknife Estimate of Variance*][EfronStein1981]
* [E. Mossel, R. O'Donnell, and K. Oleszkiewicz, *Noise stability of functions with low
  influences: Invariance and optimality*][MosselODonnellOleszkiewicz2010], Section 3
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Chapter 8
* E. Mossel, *Gaussian Bounds for Noise Correlation of Functions*, GAFA 19:1713-1756 (2010),
  arXiv:math/0703683v6, Sections 2-3
* P. Raghavendra, *Approximating NP-hard Problems: Efficient Algorithms and their Limits*,
  PhD Thesis, Univ. of Washington (2009), Chapter 3 (Lemma 3.0.2, Proposition 3.0.13)
-/

public section

open Finset MeasureTheory InnerProductSpace
open scoped BigOperators RealInnerProductSpace

namespace Cslib.Probability.ProductSpace

/-! ### 1. Finite probability spaces and variance -/

/-- A finite probability space `(Ω, dist)` whose every atom carries strictly positive mass at
least `minAtom > 0` [MosselODonnellOleszkiewicz2010, Section 3.3]; [ODonnell2014, Chapter 8].
Note that `minAtom` is a chosen positive lower bound rather than necessarily `inf_ω dist.pmf ω`,
so two `FiniteProbSpace` values sharing `dist` may differ in `minAtom`. -/
structure FiniteProbSpace (Ω : Type*) [Fintype Ω] where
  /-- Underlying finite probability distribution on `Ω`. -/
  dist : FinDist ℝ Ω
  /-- Strictly positive lower bound on every atom's probability mass. -/
  minAtom : ℝ
  /-- The minimum atom parameter is strictly positive. -/
  minAtom_pos : 0 < minAtom
  /-- Every atom has probability mass at least `minAtom`. -/
  minAtom_le : ∀ ω, minAtom ≤ dist.pmf ω

namespace FiniteProbSpace

variable {Ω : Type*} [Fintype Ω]

/-- Every atom of a `FiniteProbSpace` has strictly positive probability mass. -/
theorem pmf_pos (P : FiniteProbSpace Ω) (ω : Ω) : 0 < P.dist.pmf ω :=
  P.minAtom_pos.trans_le (P.minAtom_le ω)

scoped grind_pattern pmf_pos => P.dist.pmf ω
scoped grind_pattern minAtom_pos => self.minAtom
scoped grind_pattern minAtom_le => self.dist.pmf ω

/-- The underlying finite type of a `FiniteProbSpace` is nonempty. -/
theorem nonempty (P : FiniteProbSpace Ω) : Nonempty Ω := P.dist.nonempty

/-- The minimum atom parameter is at most `1`. -/
theorem minAtom_le_one (P : FiniteProbSpace Ω) : P.minAtom ≤ 1 := by
  obtain ⟨ω⟩ := P.nonempty
  exact (P.minAtom_le ω).trans (P.dist.pmf_le_one ω)

/-- On a space with at least two outcomes, `minAtom ≤ 1 / 2`. -/
theorem minAtom_le_half (P : FiniteProbSpace Ω) (h : 2 ≤ Fintype.card Ω) :
    P.minAtom ≤ 1 / 2 := by
  have hsum : (Fintype.card Ω : ℝ) * P.minAtom ≤ 1 := by
    calc (Fintype.card Ω : ℝ) * P.minAtom
        = ∑ _ : Ω, P.minAtom := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ ω : Ω, P.dist.pmf ω := sum_le_sum fun ω _ => P.minAtom_le ω
      _ = 1 := P.dist.sum_eq_one
  have h2 : (2 : ℝ) ≤ Fintype.card Ω := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr h
  nlinarith [P.minAtom_pos]

/-- The uniform `FiniteProbSpace` on any nonempty finite type `Ω`. -/
noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FiniteProbSpace Ω where
  dist := FinDist.uniform ℝ Ω
  minAtom := (Fintype.card Ω : ℝ)⁻¹
  minAtom_pos := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  minAtom_le ω := by rw [FinDist.uniform_pmf]

@[simp, scoped grind =]
theorem uniform_dist (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    (uniform Ω).dist = FinDist.uniform ℝ Ω := by rw [uniform]

@[simp, scoped grind =]
theorem uniform_minAtom (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    (uniform Ω).minAtom = (Fintype.card Ω : ℝ)⁻¹ := by rw [uniform]

/-- The `p`-biased two-point `FiniteProbSpace` on `Bool` (`true` has mass `p`) for `0 < p < 1`. -/
noncomputable def bernoulli (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : FiniteProbSpace Bool where
  dist :=
    { pmf := fun b => if b then p else 1 - p
      nonneg := fun b => by cases b <;> simp <;> linarith
      sum_eq_one := by simp }
  minAtom := min p (1 - p)
  minAtom_pos := lt_min hp0 (by linarith)
  minAtom_le := fun b => by
    cases b
    · exact min_le_right p (1 - p)
    · exact min_le_left p (1 - p)

@[simp, scoped grind =]
theorem bernoulli_pmf_true {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (bernoulli p hp0 hp1).dist.pmf true = p := by simp [bernoulli]

@[simp, scoped grind =]
theorem bernoulli_pmf_false {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (bernoulli p hp0 hp1).dist.pmf false = 1 - p := by simp [bernoulli]

@[simp, scoped grind =]
theorem bernoulli_minAtom {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (bernoulli p hp0 hp1).minAtom = min p (1 - p) := by rw [bernoulli]

/-- The discrete Mathlib probability measure associated to a `FiniteProbSpace`. -/
@[expose] noncomputable def toMeasure [MeasurableSpace Ω] (P : FiniteProbSpace Ω) : Measure Ω :=
  P.dist.toPMF.toMeasure

instance isProbabilityMeasure_toMeasure [MeasurableSpace Ω] (P : FiniteProbSpace Ω) :
    IsProbabilityMeasure P.toMeasure :=
  PMF.toMeasure.isProbabilityMeasure P.dist.toPMF

/-- Integration against `P.toMeasure` coincides with `P.dist.expect`. -/
theorem integral_toMeasure [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : FiniteProbSpace Ω) (f : Ω → ℝ) :
    ∫ ω, f ω ∂P.toMeasure = P.dist.expect f := by
  rw [integral_fintype .of_finite, FinDist.expect]
  refine sum_congr rfl fun ω _ => ?_
  rw [toMeasure, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
    P.dist.toPMF_apply_toReal, smul_eq_mul]

end FiniteProbSpace

/-- Variance `E_D[(f - E_D[f])²]` of a real-valued function under a finite distribution `D`. -/
@[expose] noncomputable def variance {Ω : Type*} [Fintype Ω] (D : FinDist ℝ Ω) (f : Ω → ℝ) : ℝ :=
  D.expect fun ω => (f ω - D.expect f) ^ 2

/-- Variance is nonnegative. -/
theorem variance_nonneg {Ω : Type*} [Fintype Ω] (D : FinDist ℝ Ω) (f : Ω → ℝ) :
    0 ≤ variance D f :=
  D.expect_nonneg fun _ => sq_nonneg _

scoped grind_pattern variance_nonneg => variance D f

@[simp]
theorem variance_const {Ω : Type*} [Fintype Ω] (D : FinDist ℝ Ω) (c : ℝ) :
    variance D (fun _ => c) = 0 := by
  simp [variance, D.expect_const]

/-- Variance equals `E[f²] - E[f]²`. -/
@[scoped grind =]
theorem variance_eq_expect_sq_sub_sq {Ω : Type*} [Fintype Ω] (D : FinDist ℝ Ω) (f : Ω → ℝ) :
    variance D f = D.expect (fun ω => f ω ^ 2) - D.expect f ^ 2 := by
  have h : (fun ω => (f ω - D.expect f) ^ 2) =
      fun ω => f ω ^ 2 - 2 * D.expect f * f ω + D.expect f ^ 2 :=
    funext fun _ => by ring
  rw [variance, h, D.expect_add, D.expect_sub, D.expect_const_mul, D.expect_const]
  ring

/-- Cauchy-Schwarz / Jensen inequality for a finite distribution: `E_D[f]² ≤ E_D[f²]`. -/
theorem sq_expect_le_expect_sq {Ω : Type*} [Fintype Ω] (D : FinDist ℝ Ω) (f : Ω → ℝ) :
    D.expect f ^ 2 ≤ D.expect (fun ω => f ω ^ 2) := by
  linarith [variance_nonneg D f, variance_eq_expect_sq_sub_sq D f]

/-! ### 2. Orthonormal basis ensembles and Gram-Schmidt existence -/

/-- An orthonormal basis ensemble `{χ_0 = 1, χ_1, ..., χ_dim}` of `L²(Ω, P)`
[MosselODonnellOleszkiewicz2010, Definition 3.1]; [ODonnell2014, Definition 8.7]. -/
structure OrthonormalBasisEnsemble {Ω : Type*} [Fintype Ω] (P : FiniteProbSpace Ω) where
  /-- Number of non-constant basis functions (`dim + 1 = Fintype.card Ω`). -/
  dim : ℕ
  /-- The basis size matches the cardinality of `Ω`. -/
  card_eq : Fintype.card Ω = dim + 1
  /-- The orthonormal basis functions `χ_0, ..., χ_dim : Ω → ℝ`. -/
  basis : Fin (dim + 1) → Ω → ℝ
  /-- The zeroth basis function is identically `1`. -/
  basis_zero : ∀ ω, basis 0 ω = 1
  /-- Orthonormality under `P`: `E_P[χ_j * χ_k] = δ_{j, k}`. -/
  orthonormal : ∀ j k, P.dist.expect (fun ω => basis j ω * basis k ω) = if j = k then 1 else 0

namespace OrthonormalBasisEnsemble

variable {Ω : Type*} [Fintype Ω] {P : FiniteProbSpace Ω}

@[simp]
theorem expect_basis_sq (E : OrthonormalBasisEnsemble P) (j : Fin (E.dim + 1)) :
    P.dist.expect (fun ω => E.basis j ω ^ 2) = 1 := by
  simpa [sq] using E.orthonormal j j

@[simp, scoped grind =]
theorem expect_basis_of_ne_zero (E : OrthonormalBasisEnsemble P) {j : Fin (E.dim + 1)}
    (hj : j ≠ 0) : P.dist.expect (E.basis j) = 0 := by
  simpa [E.basis_zero, hj] using E.orthonormal j 0

/-- Isometric embedding of `L²(Ω, P)` into `EuclideanSpace ℝ Ω` via `f ↦ (√(P ω) * f ω)`. -/
private noncomputable def toWeightedVec (P : FiniteProbSpace Ω) (f : Ω → ℝ) :
    EuclideanSpace ℝ Ω :=
  WithLp.toLp 2 fun ω => √(P.dist.pmf ω) * f ω

private theorem inner_toWeightedVec (P : FiniteProbSpace Ω) (f g : Ω → ℝ) :
    ⟪toWeightedVec P f, toWeightedVec P g⟫ = P.dist.expect (fun ω => f ω * g ω) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, FinDist.expect]
  refine sum_congr rfl fun ω _ => ?_
  simp only [toWeightedVec, star_trivial, WithLp.ofLp_toLp]
  have hsq : √(P.dist.pmf ω) * √(P.dist.pmf ω) = P.dist.pmf ω :=
    Real.mul_self_sqrt (P.dist.nonneg ω)
  calc √(P.dist.pmf ω) * g ω * (√(P.dist.pmf ω) * f ω)
      = (√(P.dist.pmf ω) * √(P.dist.pmf ω)) * (f ω * g ω) := by ring
    _ = P.dist.pmf ω * (f ω * g ω) := by rw [hsq]

/-- Point-indicator identity for an `OrthonormalBasisEnsemble`:
`∑ j, χ_j(x) * χ_j(y) = 1_{x = y} / P(y)`. -/
theorem sum_basis_mul_basis [DecidableEq Ω] (E : OrthonormalBasisEnsemble P) (x y : Ω) :
    ∑ j : Fin (E.dim + 1), E.basis j x * E.basis j y =
      if x = y then (P.dist.pmf y)⁻¹ else 0 := by
  let v : Fin (E.dim + 1) → EuclideanSpace ℝ Ω := fun j => toWeightedVec P (E.basis j)
  have hv : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun j k => by
    rw [inner_toWeightedVec, E.orthonormal]
  let b := basisOfOrthonormalOfCardEqFinrank hv
    (by rw [Fintype.card_fin, finrank_euclideanSpace, E.card_eq])
  have hb : ∀ j, b j = v j := fun j => congrFun (coe_basisOfOrthonormalOfCardEqFinrank hv _) j
  let u : EuclideanSpace ℝ Ω := EuclideanSpace.single y 1
  have hsum := b.sum_repr u
  have hcoeff (k : Fin (E.dim + 1)) : b.repr u k = ⟪v k, u⟫ := by
    have h1 : ⟪v k, u⟫ = ⟪v k, ∑ j, b.repr u j • v j⟫ := by
      simpa [hb] using congrArg (inner ℝ (v k)) hsum.symm
    rw [h1, inner_sum, sum_eq_single k]
    · rw [real_inner_smul_right, orthonormal_iff_ite.mp hv k k, ite_eq_left rfl, mul_one]
    · exact fun j _ hjk => by
        rw [real_inner_smul_right, orthonormal_iff_ite.mp hv k j, ite_eq_right (Ne.symm hjk),
          mul_zero]
    · exact fun h => absurd (mem_univ k) h
  have hpt : (∑ j, ⟪v j, u⟫ • v j).ofLp x = u.ofLp x := by
    simpa [hcoeff, hb] using congrFun (congrArg WithLp.ofLp hsum) x
  have hfactor :
      √(P.dist.pmf x) * √(P.dist.pmf y) * (∑ j, E.basis j x * E.basis j y) =
        if x = y then 1 else 0 := by
    rw [mul_sum]
    calc ∑ j, √(P.dist.pmf x) * √(P.dist.pmf y) * (E.basis j x * E.basis j y)
        = ∑ j, ⟪v j, u⟫ * (√(P.dist.pmf x) * E.basis j x) :=
          sum_congr rfl fun j _ => by
            simp only [v, u, toWeightedVec, EuclideanSpace.inner_single_right, starRingEnd_apply,
              star_trivial]
            ring
      _ = u.ofLp x := by
          simpa [v, toWeightedVec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
            smul_eq_mul] using hpt
      _ = if x = y then 1 else 0 := by simp [u, EuclideanSpace.single, PiLp.single_apply]
  have hpx := Real.sqrt_pos.mpr (P.pmf_pos x)
  have hpy := Real.sqrt_pos.mpr (P.pmf_pos y)
  split_ifs with hxy
  · subst hxy
    simp only [↓reduceIte, Real.mul_self_sqrt (P.dist.nonneg x)] at hfactor
    exact eq_inv_of_mul_eq_one_right hfactor
  · simp only [hxy, ↓reduceIte] at hfactor
    exact (mul_eq_zero.mp hfactor).resolve_left (mul_ne_zero hpx.ne' hpy.ne')

/-- Seed family for Gram-Schmidt orthogonalization in `EuclideanSpace ℝ Ω`. -/
private noncomputable def gsSeed [DecidableEq Ω] (P : FiniteProbSpace Ω) {m : ℕ}
    (e : Fin (m + 1) ≃ Ω) : Fin (m + 1) → EuclideanSpace ℝ Ω := fun j =>
  if j = 0 then toWeightedVec P (fun _ => 1)
  else WithLp.toLp 2 fun ω => if ω = e j then √(P.dist.pmf ω) else 0

private theorem linearIndependent_gsSeed [DecidableEq Ω] (P : FiniteProbSpace Ω) {m : ℕ}
    (e : Fin (m + 1) ≃ Ω) : LinearIndependent ℝ (gsSeed P e) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoord (ω : Ω) : ∑ j : Fin (m + 1), c j * gsSeed P e j ω = 0 := by
    simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, smul_eq_mul] using
      congrFun (congrArg WithLp.ofLp hc) ω
  have hc0 : c 0 = 0 := by
    have h0 := hcoord (e 0)
    rw [sum_eq_single 0] at h0
    · simp only [gsSeed, ↓reduceIte, toWeightedVec, WithLp.ofLp_toLp, mul_one] at h0
      exact (mul_eq_zero.mp h0).resolve_right (Real.sqrt_pos.mpr (P.pmf_pos (e 0))).ne'
    · exact fun j _ hj => by simp [gsSeed, hj, hj.symm]
    · exact fun h => absurd (mem_univ 0) h
  intro k
  by_cases hk : k = 0
  · exact hk ▸ hc0
  · have hk_eq := hcoord (e k)
    rw [sum_eq_single k] at hk_eq
    · simp only [gsSeed, hk, ↓reduceIte, WithLp.ofLp_toLp] at hk_eq
      exact (mul_eq_zero.mp hk_eq).resolve_right (Real.sqrt_pos.mpr (P.pmf_pos (e k))).ne'
    · intro j _ hj
      by_cases hj0 : j = 0
      · simp [hj0, hc0]
      · simp [gsSeed, hj0, hj.symm]
    · exact fun h => absurd (mem_univ k) h

/-- Canonical Gram-Schmidt orthonormal basis ensemble `{χ_0 = 1, χ_1, ..., χ_{q-1}}` of
`L²(Ω, P)` for every `FiniteProbSpace Ω` [MosselODonnellOleszkiewicz2010, Section 3.1]. -/
noncomputable def ofGramSchmidt (P : FiniteProbSpace Ω) : OrthonormalBasisEnsemble P :=
  letI := Classical.decEq Ω
  let m : ℕ := Fintype.card Ω - 1
  have hcard : Fintype.card Ω = m + 1 :=
    (Nat.sub_add_cancel (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr P.nonempty))).symm
  let e : Fin (m + 1) ≃ Ω := (Fintype.equivFinOfCardEq hcard).symm
  let g : Fin (m + 1) → EuclideanSpace ℝ Ω := gramSchmidtNormed ℝ (gsSeed P e)
  { dim := m
    card_eq := hcard
    basis := fun j ω => g j ω / √(P.dist.pmf ω)
    basis_zero := fun ω => by
      have hnorm : ‖gsSeed P e 0‖ = 1 := by
        rw [norm_eq_sqrt_real_inner]
        have h1 : ⟪gsSeed P e 0, gsSeed P e 0⟫ = 1 := by
          simp only [gsSeed, ↓reduceIte, inner_toWeightedVec, mul_one, P.dist.expect_const]
        rw [h1, Real.sqrt_one]
      have hgs0 : gramSchmidt ℝ (gsSeed P e) 0 = gsSeed P e 0 := gramSchmidt_bot ℝ (gsSeed P e)
      have hg0 : g 0 = gsSeed P e 0 := by simp [g, gramSchmidtNormed, hgs0, hnorm]
      rw [hg0]
      simp only [gsSeed, ↓reduceIte, toWeightedVec, WithLp.ofLp_toLp, mul_one]
      exact div_self (Real.sqrt_pos.mpr (P.pmf_pos ω)).ne'
    orthonormal := fun j k => by
      have horth := orthonormal_iff_ite.mp
        (gramSchmidtNormed_orthonormal (𝕜 := ℝ) (linearIndependent_gsSeed P e)) j k
      rw [← horth, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, FinDist.expect]
      refine sum_congr rfl fun ω _ => ?_
      have hpos : √(P.dist.pmf ω) ≠ 0 := (Real.sqrt_pos.mpr (P.pmf_pos ω)).ne'
      have hsq : √(P.dist.pmf ω) ^ 2 = P.dist.pmf ω := Real.sq_sqrt (P.dist.nonneg ω)
      simp only [star_trivial]
      field_simp [hpos]
      rw [hsq]
      ring }

@[simp, scoped grind =]
theorem ofGramSchmidt_dim (P : FiniteProbSpace Ω) :
    (ofGramSchmidt P).dim = Fintype.card Ω - 1 := by rw [ofGramSchmidt]

end OrthonormalBasisEnsemble

/-! ### 3. Powerset combinatorial helpers -/

section PowersetHelpers

private theorem sum_powerset_pow_card {α : Type*} (A : Finset α) (w : ℝ) :
    ∑ U ∈ A.powerset, w ^ U.card = (1 + w) ^ A.card := by
  rw [Finset.sum_powerset_apply_card (f := fun k => w ^ k), add_comm 1 w, add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul, one_pow, mul_one, mul_comm]

private theorem sum_powerset_ite_subset_neg_one {α : Type*} [DecidableEq α]
    {A S : Finset α} (hAS : A ⊆ S) :
    (∑ T ∈ S.powerset, if A ⊆ T then (-1 : ℝ) ^ (S \ T).card else 0) =
      if A = S then 1 else 0 := by
  have hbij : (∑ T ∈ S.powerset, if A ⊆ T then (-1 : ℝ) ^ (S \ T).card else 0) =
      ∑ U ∈ (S \ A).powerset, (-1 : ℝ) ^ U.card := by
    rw [← sum_filter]
    refine sum_nbij' (fun T => S \ T) (fun U => S \ U)
      (fun _ hT => mem_powerset.mpr (sdiff_subset_sdiff Subset.rfl (mem_filter.mp hT).2))
      (fun U hU => mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, fun i hi =>
        mem_sdiff.mpr ⟨hAS hi, fun hiU => (mem_sdiff.mp (mem_powerset.mp hU hiU)).2 hi⟩⟩)
      (fun _ hT => _root_.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hT).1))
      (fun _ hU => _root_.sdiff_sdiff_eq_self ((mem_powerset.mp hU).trans sdiff_subset))
      fun _ _ => rfl
  rw [hbij, sum_powerset_pow_card, add_neg_cancel]
  by_cases heq : A = S
  · simp [heq]
  · have hne : (S \ A).card ≠ 0 := by
      rw [card_ne_zero, ← ne_empty_iff_nonempty]
      intro hemp
      exact heq (subset_antisymm hAS (sdiff_eq_empty_iff_subset.mp hemp))
    simp [heq, zero_pow hne]

end PowersetHelpers

/-! ### 4. Product spaces, multi-indices, and multilinear polynomials -/

section ProductBasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- Independent product distribution `∏ i, (P i).dist` on `∀ i, Ω i`. -/
@[expose] noncomputable def prodDist (P : ∀ i, FiniteProbSpace (Ω i)) : FinDist ℝ (∀ i, Ω i) :=
  FinDist.pi fun i => (P i).dist

@[simp, scoped grind =]
theorem prodDist_pmf (P : ∀ i, FiniteProbSpace (Ω i)) (x : ∀ i, Ω i) :
    (prodDist P).pmf x = ∏ i, (P i).dist.pmf (x i) := by
  rw [prodDist, FinDist.pi_pmf]

/-- Every outcome in the product space has strictly positive probability mass. -/
theorem prodDist_pmf_pos (P : ∀ i, FiniteProbSpace (Ω i)) (x : ∀ i, Ω i) :
    0 < (prodDist P).pmf x := by
  rw [prodDist_pmf]
  exact prod_pos fun i _ => (P i).pmf_pos (x i)

/-- The product measure associated to `prodDist P` equals `Measure.pi` of coordinate measures. -/
theorem prodDist_toPMF_toMeasure [∀ i, MeasurableSpace (Ω i)] [∀ i, DiscreteMeasurableSpace (Ω i)]
    (P : ∀ i, FiniteProbSpace (Ω i)) :
    (prodDist P).toPMF.toMeasure = Measure.pi fun i => (P i).toMeasure := by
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
  exact prod_congr rfl fun i _ => by rw [FiniteProbSpace.toMeasure, PMF.toMeasure_apply_fintype]

omit [DecidableEq ι] in
/-- The support `{i | σ i ≠ 0}` of a multi-index `σ : ∀ i, Fin (m i + 1)`. -/
@[expose] def multiSupport {m : ι → ℕ} (σ : ∀ i, Fin (m i + 1)) : Finset ι :=
  univ.filter fun i => σ i ≠ 0

omit [DecidableEq ι] in
@[simp, scoped grind =]
theorem mem_multiSupport {m : ι → ℕ} {σ : ∀ i, Fin (m i + 1)} {i : ι} :
    i ∈ multiSupport σ ↔ σ i ≠ 0 := by simp [multiSupport]

omit [DecidableEq ι] in
/-- The degree `|σ| = #{i | σ i ≠ 0}` of a multi-index [MosselODonnellOleszkiewicz2010,
Definition 3.4]. -/
@[expose] def multiDeg {m : ι → ℕ} (σ : ∀ i, Fin (m i + 1)) : ℕ :=
  (multiSupport σ).card

omit [DecidableEq ι] in
@[simp, scoped grind =]
theorem multiSupport_zero {m : ι → ℕ} : multiSupport (0 : ∀ i, Fin (m i + 1)) = ∅ := by
  ext i
  simp

omit [DecidableEq ι] in
@[simp, scoped grind =]
theorem multiDeg_zero {m : ι → ℕ} : multiDeg (0 : ∀ i, Fin (m i + 1)) = 0 := by simp [multiDeg]

omit [DecidableEq ι] in
@[simp, scoped grind =]
theorem multiSupport_eq_empty_iff {m : ι → ℕ} {σ : ∀ i, Fin (m i + 1)} :
    multiSupport σ = ∅ ↔ σ = 0 := by simp [Finset.ext_iff, funext_iff]

omit [DecidableEq ι] in
@[simp, scoped grind =]
theorem multiDeg_eq_zero_iff {m : ι → ℕ} {σ : ∀ i, Fin (m i + 1)} :
    multiDeg σ = 0 ↔ σ = 0 := by
  rw [multiDeg, card_eq_zero, multiSupport_eq_empty_iff]

omit [DecidableEq ι] in
/-- Product orthonormal basis character `χ_σ(x) = ∏ i, (E i).basis (σ i) (x i)`. -/
@[expose] noncomputable def prodBasis {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (σ : ∀ i, Fin ((E i).dim + 1))
    (x : ∀ i, Ω i) : ℝ :=
  ∏ i, (E i).basis (σ i) (x i)

omit [DecidableEq ι] in
@[simp, scoped grind =]
theorem prodBasis_zero {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (x : ∀ i, Ω i) : prodBasis E 0 x = 1 := by
  simp [prodBasis, fun i => (E i).basis_zero (x i)]

/-- Orthonormality of the product basis `prodBasis E` under `prodDist P`. -/
theorem expect_prodBasis_mul {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (σ τ : ∀ i, Fin ((E i).dim + 1)) :
    (prodDist P).expect (fun x => prodBasis E σ x * prodBasis E τ x) =
      if σ = τ then 1 else 0 := by
  have hmul : (fun x : ∀ i, Ω i => prodBasis E σ x * prodBasis E τ x) =
      fun x => ∏ i, ((E i).basis (σ i) (x i) * (E i).basis (τ i) (x i)) :=
    funext fun _ => prod_mul_distrib.symm
  rw [hmul, prodDist, FinDist.expect_pi_prod (fun i => (P i).dist)
    (fun i a => (E i).basis (σ i) a * (E i).basis (τ i) a)]
  simp_rw [fun i => (E i).orthonormal (σ i) (τ i)]
  by_cases h : σ = τ
  · subst h
    simp
  · rw [ite_eq_right h]
    have ⟨i₀, hi₀⟩ : ∃ i, σ i ≠ τ i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact prod_eq_zero (mem_univ i₀) (ite_eq_right hi₀)

/-- Fourier coefficient `f̂(σ) = E_P[f * χ_σ]` with respect to the product orthonormal basis `E`. -/
@[expose] noncomputable def fourierCoeff {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f : (∀ i, Ω i) → ℝ)
    (σ : ∀ i, Fin ((E i).dim + 1)) : ℝ :=
  (prodDist P).expect fun x => f x * prodBasis E σ x

@[simp, scoped grind =]
theorem fourierCoeff_zero {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f : (∀ i, Ω i) → ℝ) :
    fourierCoeff E f 0 = (prodDist P).expect f := by simp [fourierCoeff]

@[simp]
theorem fourierCoeff_add {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f g : (∀ i, Ω i) → ℝ)
    (σ : ∀ i, Fin ((E i).dim + 1)) :
    fourierCoeff E (fun x => f x + g x) σ = fourierCoeff E f σ + fourierCoeff E g σ := by
  simp [fourierCoeff, add_mul, FinDist.expect_add]

@[simp]
theorem fourierCoeff_const_mul {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (c : ℝ) (f : (∀ i, Ω i) → ℝ)
    (σ : ∀ i, Fin ((E i).dim + 1)) :
    fourierCoeff E (fun x => c * f x) σ = c * fourierCoeff E f σ := by
  simp [fourierCoeff, mul_assoc, FinDist.expect_const_mul]

theorem fourierCoeff_sum {κ : Type*} {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (s : Finset κ) (f : κ → (∀ i, Ω i) → ℝ)
    (σ : ∀ i, Fin ((E i).dim + 1)) :
    fourierCoeff E (fun x => ∑ k ∈ s, f k x) σ = ∑ k ∈ s, fourierCoeff E (f k) σ := by
  simp only [fourierCoeff, sum_mul, FinDist.expect_sum]

@[simp, scoped grind =]
theorem fourierCoeff_prodBasis {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (σ τ : ∀ i, Fin ((E i).dim + 1)) :
    fourierCoeff E (prodBasis E σ) τ = if σ = τ then 1 else 0 :=
  expect_prodBasis_mul E σ τ

/-- Fourier inversion on a finite product space: `∑ σ, f̂(σ) * χ_σ(x) = f x`. -/
theorem sum_fourierCoeff_mul_prodBasis {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    ∑ σ, fourierCoeff E f σ * prodBasis E σ x = f x := by
  classical
  have hpoint (y : ∀ i, Ω i) :
      ∑ σ : ∀ i, Fin ((E i).dim + 1), prodBasis E σ x * prodBasis E σ y =
        if x = y then ((prodDist P).pmf y)⁻¹ else 0 := by
    have hprod :
        ∑ σ : ∀ i, Fin ((E i).dim + 1), prodBasis E σ x * prodBasis E σ y =
          ∏ i, ∑ j : Fin ((E i).dim + 1), (E i).basis j (x i) * (E i).basis j (y i) := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun _ _ => by rw [prodBasis, prodBasis, ← prod_mul_distrib]
    rw [hprod]
    simp_rw [fun i => (E i).sum_basis_mul_basis (x i) (y i)]
    by_cases hxy : x = y
    · subst hxy
      simp [prodDist_pmf, prod_inv_distrib]
    · rw [ite_eq_right hxy]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
      exact prod_eq_zero (mem_univ i₀) (ite_eq_right hi₀)
  simp only [fourierCoeff, FinDist.expect, sum_mul]
  rw [sum_comm]
  have hrew : ∀ y, ∑ σ, (prodDist P).pmf y * (f y * prodBasis E σ y) * prodBasis E σ x =
      (prodDist P).pmf y * f y * (if x = y then ((prodDist P).pmf y)⁻¹ else 0) := fun y => by
    rw [← hpoint y, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl fun y _ => hrew y, sum_eq_single x]
  · simp only [↓reduceIte]
    rw [mul_comm ((prodDist P).pmf x) (f x), mul_assoc,
      mul_inv_cancel₀ (prodDist_pmf_pos P x).ne', mul_one]
  · exact fun y _ hyx => by simp [Ne.symm hyx]
  · exact fun h => absurd (mem_univ x) h

/-- Plancherel's identity on a finite product space: `E[f * g] = ∑ σ, f̂(σ) * ĝ(σ)`. -/
theorem plancherel {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f g : (∀ i, Ω i) → ℝ) :
    (prodDist P).expect (fun x => f x * g x) =
      ∑ σ, fourierCoeff E f σ * fourierCoeff E g σ := by
  have hfg : (prodDist P).expect (fun x => f x * g x) =
      (prodDist P).expect (fun x => ∑ σ, fourierCoeff E f σ * (prodBasis E σ x * g x)) :=
    (prodDist P).expect_congr fun x => by
      rw [← sum_fourierCoeff_mul_prodBasis E f x, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
  rw [hfg, FinDist.expect_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [FinDist.expect_const_mul, fourierCoeff]
  exact congrArg _ ((prodDist P).expect_congr fun _ => mul_comm _ _)

/-- Parseval's identity on a finite product space: `E[f²] = ∑ σ, f̂(σ)²`. -/
theorem parseval {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f : (∀ i, Ω i) → ℝ) :
    (prodDist P).expect (fun x => f x ^ 2) = ∑ σ, fourierCoeff E f σ ^ 2 := by
  simpa [sq] using plancherel E f f

/-- Variance decomposition in a product orthonormal basis: `Var[f] = ∑_{σ ≠ 0} f̂(σ)²`. -/
theorem variance_eq_sum_fourierCoeff_sq {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f : (∀ i, Ω i) → ℝ) :
    variance (prodDist P) f = ∑ σ with σ ≠ 0, fourierCoeff E f σ ^ 2 := by
  rw [variance_eq_expect_sq_sub_sq, parseval E f, ← fourierCoeff_zero E f]
  have hsplit := Finset.add_sum_erase (univ : Finset (∀ i, Fin ((E i).dim + 1)))
    (fun σ => fourierCoeff E f σ ^ 2) (mem_univ 0)
  have hfilt : (univ.filter fun σ : ∀ i, Fin ((E i).dim + 1) => σ ≠ 0) = univ.erase 0 :=
    Finset.ext fun _ => by simp
  rw [hfilt]
  linarith

/-- Evaluation of a formal multilinear polynomial `coeff` on an ensemble realization
`z : ∀ i, Fin (m i + 1) → ℝ` [MosselODonnellOleszkiewicz2010, Definition 3.4]. -/
@[expose] def evalPoly {m : ι → ℕ} (coeff : (∀ i, Fin (m i + 1)) → ℝ)
    (z : ∀ i, Fin (m i + 1) → ℝ) : ℝ :=
  ∑ σ, coeff σ * ∏ i, z i (σ i)

/-- Evaluation of a `d`-dimensional vector-valued multilinear polynomial on an ensemble
realization `z` (Mossel 2010, Definition 3.9). -/
@[expose] def evalVecPoly {m : ι → ℕ} {d : ℕ} (coeff : (∀ i, Fin (m i + 1)) → Fin d → ℝ)
    (z : ∀ i, Fin (m i + 1) → ℝ) (r : Fin d) : ℝ :=
  evalPoly (fun σ => coeff σ r) z

@[simp]
theorem evalPoly_fourierCoeff {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    evalPoly (fourierCoeff E f) (fun i j => (E i).basis j (x i)) = f x :=
  sum_fourierCoeff_mul_prodBasis E f x

@[simp]
theorem evalVecPoly_fourierCoeff {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) {d : ℕ} (F : (∀ i, Ω i) → Fin d → ℝ)
    (x : ∀ i, Ω i) (r : Fin d) :
    evalVecPoly (fun σ r' => fourierCoeff E (fun y => F y r') σ)
      (fun i j => (E i).basis j (x i)) r = F x r :=
  sum_fourierCoeff_mul_prodBasis E (fun y => F y r) x

/-! ### 5. Conditional expectation and the Efron-Stein decomposition -/

/-- Conditional expectation `E[f(X) | X_S = x_S]` on a finite product space, obtained by
resampling all coordinates outside `S` independently from `P`. -/
@[expose] noncomputable def condExpect (P : ∀ i, FiniteProbSpace (Ω i)) (S : Finset ι)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) : ℝ :=
  (prodDist P).expect fun y => f fun i => if i ∈ S then x i else y i

@[simp, scoped grind =]
theorem condExpect_univ (P : ∀ i, FiniteProbSpace (Ω i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect P univ f x = f x := by simp [condExpect, FinDist.expect_const]

@[simp, scoped grind =]
theorem condExpect_empty (P : ∀ i, FiniteProbSpace (Ω i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect P ∅ f x = (prodDist P).expect f := by simp [condExpect]

/-- `condExpect P S f` depends only on the coordinates in `S`. -/
theorem condExpect_eq_of_eq_on (P : ∀ i, FiniteProbSpace (Ω i)) (S : Finset ι)
    (f : (∀ i, Ω i) → ℝ) {x x' : ∀ i, Ω i} (h : ∀ i ∈ S, x i = x' i) :
    condExpect P S f x = condExpect P S f x' :=
  (prodDist P).expect_congr fun _ => congrArg f (funext fun i => by
    by_cases hi : i ∈ S
    · simp [hi, h i hi]
    · simp [hi])

@[simp]
theorem condExpect_add (P : ∀ i, FiniteProbSpace (Ω i)) (S : Finset ι)
    (f g : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect P S (fun y => f y + g y) x = condExpect P S f x + condExpect P S g x :=
  (prodDist P).expect_add _ _

@[simp]
theorem condExpect_const_mul (P : ∀ i, FiniteProbSpace (Ω i)) (S : Finset ι)
    (c : ℝ) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect P S (fun y => c * f y) x = c * condExpect P S f x :=
  (prodDist P).expect_const_mul c _

theorem condExpect_sum {κ : Type*} (P : ∀ i, FiniteProbSpace (Ω i)) (S : Finset ι)
    (s : Finset κ) (f : κ → (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect P S (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, condExpect P S (f k) x :=
  (prodDist P).expect_sum s _

/-- Conditional expectation of a product basis character projects onto characters
supported on `S`. -/
@[simp, scoped grind =]
theorem condExpect_prodBasis {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (S : Finset ι)
    (σ : ∀ i, Fin ((E i).dim + 1)) (x : ∀ i, Ω i) :
    condExpect P S (prodBasis E σ) x =
      if multiSupport σ ⊆ S then prodBasis E σ x else 0 := by
  have hpi : (fun y : ∀ i, Ω i => prodBasis E σ fun i => if i ∈ S then x i else y i) =
      fun y => ∏ i, (if i ∈ S then (E i).basis (σ i) (x i) else (E i).basis (σ i) (y i)) :=
    funext fun _ => prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi]
  rw [condExpect, hpi, prodDist, FinDist.expect_pi_prod (fun i => (P i).dist)
    (fun i a => if i ∈ S then (E i).basis (σ i) (x i) else (E i).basis (σ i) a)]
  have hfac (i : ι) :
      (P i).dist.expect (fun a => if i ∈ S then (E i).basis (σ i) (x i) else (E i).basis (σ i) a) =
        if i ∈ S then (E i).basis (σ i) (x i) else if σ i = 0 then 1 else 0 := by
    by_cases hi : i ∈ S
    · simp [hi, FinDist.expect_const]
    · by_cases hσ : σ i = 0
      · simp [hi, hσ, (E i).basis_zero, FinDist.expect_const]
      · simp [hi, hσ, (E i).expect_basis_of_ne_zero hσ]
  simp_rw [hfac]
  by_cases hsub : multiSupport σ ⊆ S
  · rw [ite_eq_left hsub, prodBasis]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi]
    · have hσ0 : σ i = 0 := by
        by_contra hne
        exact hi (hsub (mem_multiSupport.mpr hne))
      simp [hi, hσ0, (E i).basis_zero]
  · rw [ite_eq_right hsub]
    rw [subset_iff] at hsub
    push Not at hsub
    obtain ⟨i₀, hi₀, hi₀S⟩ := hsub
    exact prod_eq_zero (mem_univ i₀) (by simp [hi₀S, mem_multiSupport.mp hi₀])

/-- Tower property for conditional expectations on product spaces:
`E[E[f | X_T] | X_S] = E[f | X_{S ∩ T}]`. -/
@[simp, scoped grind =]
theorem condExpect_condExpect (P : ∀ i, FiniteProbSpace (Ω i)) (S T : Finset ι)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect P S (condExpect P T f) x = condExpect P (S ∩ T) f x := by
  let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
  have hf : f = fun y => ∑ σ, fourierCoeff E f σ * prodBasis E σ y :=
    funext fun y => (sum_fourierCoeff_mul_prodBasis E f y).symm
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  have hinner : condExpect P T (fun y => ∑ σ, fourierCoeff E f σ * prodBasis E σ y) =
      fun y => ∑ σ, fourierCoeff E f σ * condExpect P T (prodBasis E σ) y :=
    funext fun y => by
      rw [condExpect_sum]
      exact sum_congr rfl fun σ _ => condExpect_const_mul P T _ _ y
  rw [hinner, condExpect_sum, condExpect_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [condExpect_const_mul, condExpect_const_mul, condExpect_prodBasis]
  by_cases hT : multiSupport σ ⊆ T
  · have hfn : condExpect P T (prodBasis E σ) = prodBasis E σ :=
      funext fun y => by rw [condExpect_prodBasis, ite_eq_left hT]
    rw [hfn, condExpect_prodBasis]
    simp [subset_inter_iff, hT]
  · have hST : ¬ multiSupport σ ⊆ S ∩ T := fun h => hT (h.trans inter_subset_right)
    have hfn : condExpect P T (prodBasis E σ) = fun _ => 0 :=
      funext fun y => by rw [condExpect_prodBasis, ite_eq_right hT]
    rw [hfn, ite_eq_right hST]
    simp [condExpect, FinDist.expect_const]

/-- Conditioning on all coordinates except `i` averages over coordinate `i` alone. -/
theorem condExpect_erase (P : ∀ i, FiniteProbSpace (Ω i)) (i : ι)
    (f : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) :
    condExpect P (univ.erase i) f x =
      (P i).dist.expect fun a => f (Function.update x i a) := by
  have hfun : (fun y : ∀ j, Ω j => f fun j => if j ∈ univ.erase i then x j else y j) =
      fun y => (fun a => f (Function.update x i a)) (y i) :=
    funext fun y => congrArg f (funext fun j => by
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj])
  rw [condExpect, hfun, prodDist, FinDist.expect_pi_eval (fun j => (P j).dist) i
    (fun a => f (Function.update x i a))]

/-- The **Efron-Stein component** `f^{=S}` of `f` on a finite product space
[EfronStein1981]; [ODonnell2014, Section 8.3]; Mossel (2010, Definition 2.10). -/
@[expose] noncomputable def efronStein (P : ∀ i, FiniteProbSpace (Ω i)) (S : Finset ι)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S \ T).card * condExpect P T f x

@[simp, scoped grind =]
theorem efronStein_empty (P : ∀ i, FiniteProbSpace (Ω i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    efronStein P ∅ f x = (prodDist P).expect f := by simp [efronStein]

@[simp]
theorem efronStein_add (P : ∀ i, FiniteProbSpace (Ω i)) (S : Finset ι)
    (f g : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    efronStein P S (fun y => f y + g y) x = efronStein P S f x + efronStein P S g x := by
  simp only [efronStein, condExpect_add, mul_add, sum_add_distrib]

@[simp]
theorem efronStein_const_mul (P : ∀ i, FiniteProbSpace (Ω i)) (S : Finset ι)
    (c : ℝ) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    efronStein P S (fun y => c * f y) x = c * efronStein P S f x := by
  simp only [efronStein, condExpect_const_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem efronStein_sum {κ : Type*} (P : ∀ i, FiniteProbSpace (Ω i)) (S : Finset ι)
    (s : Finset κ) (f : κ → (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    efronStein P S (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, efronStein P S (f k) x := by
  simp only [efronStein, condExpect_sum, mul_sum]
  exact sum_comm

/-- Efron-Stein projection of a product basis character isolates characters of exact support `S`. -/
@[simp, scoped grind =]
theorem efronStein_prodBasis {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (S : Finset ι)
    (σ : ∀ i, Fin ((E i).dim + 1)) (x : ∀ i, Ω i) :
    efronStein P S (prodBasis E σ) x =
      if multiSupport σ = S then prodBasis E σ x else 0 := by
  rw [efronStein]
  simp_rw [condExpect_prodBasis E]
  by_cases hsub : multiSupport σ ⊆ S
  · have hrew : ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S \ T).card *
        (if multiSupport σ ⊆ T then prodBasis E σ x else 0) =
        prodBasis E σ x * ∑ T ∈ S.powerset,
          (if multiSupport σ ⊆ T then (-1 : ℝ) ^ (S \ T).card else 0) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hrew, sum_powerset_ite_subset_neg_one hsub]
    split_ifs <;> ring
  · rw [ite_eq_right (fun h => hsub h.le)]
    refine sum_eq_zero fun T hT => ?_
    have hnot : ¬ multiSupport σ ⊆ T := fun h => hsub (h.trans (mem_powerset.mp hT))
    simp [hnot]

/-- Basis expansion of Efron-Stein components: `f^{=S}` is the sum of Fourier terms whose
multi-index support equals `S`. -/
theorem efronStein_eq_sum_fourierCoeff {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (S : Finset ι) (f : (∀ i, Ω i) → ℝ)
    (x : ∀ i, Ω i) :
    efronStein P S f x =
      ∑ σ with multiSupport σ = S, fourierCoeff E f σ * prodBasis E σ x := by
  have hf : f = fun y => ∑ σ, fourierCoeff E f σ * prodBasis E σ y :=
    funext fun y => (sum_fourierCoeff_mul_prodBasis E f y).symm
  conv_lhs => rw [hf]
  simp_rw [efronStein_sum, efronStein_const_mul, efronStein_prodBasis, mul_ite, mul_zero,
    sum_filter]

/-- The Efron-Stein components sum back to `f` (Mossel 2010, Definition 2.10). -/
theorem sum_efronStein (P : ∀ i, FiniteProbSpace (Ω i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    ∑ S : Finset ι, efronStein P S f x = f x := by
  let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
  simp_rw [efronStein_eq_sum_fourierCoeff E]
  rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
  exact sum_fourierCoeff_mul_prodBasis E f x

/-- The Efron-Stein component `efronStein P S f` depends only on coordinates in `S`. -/
theorem efronStein_eq_of_eq_on (P : ∀ i, FiniteProbSpace (Ω i)) (S : Finset ι)
    (f : (∀ i, Ω i) → ℝ) {x x' : ∀ i, Ω i} (h : ∀ i ∈ S, x i = x' i) :
    efronStein P S f x = efronStein P S f x' :=
  sum_congr rfl fun T hT => by
    rw [condExpect_eq_of_eq_on P T f fun i hi => h i (mem_powerset.mp hT hi)]

/-- Zero conditional expectation property of Efron-Stein components:
`E[f^{=S} | X_T] = 0` whenever `¬ S ⊆ T` (Mossel 2010, Definition 2.10). -/
theorem condExpect_efronStein_of_not_subset (P : ∀ i, FiniteProbSpace (Ω i))
    {S T : Finset ι} (hST : ¬ S ⊆ T) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect P T (efronStein P S f) x = 0 := by
  let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
  have h1 : efronStein P S f = fun y =>
      ∑ σ with multiSupport σ = S, fourierCoeff E f σ * prodBasis E σ y :=
    funext fun y => efronStein_eq_sum_fourierCoeff E S f y
  rw [h1, condExpect_sum]
  refine sum_eq_zero fun σ hσ => ?_
  rw [condExpect_const_mul, condExpect_prodBasis, (mem_filter.mp hσ).2, ite_eq_right hST, mul_zero]

private theorem condExpect_eq_sum_of_dep_cond (P : ∀ i, FiniteProbSpace (Ω i))
    {f : (∀ i, Ω i) → ℝ} {g : Finset ι → (∀ i, Ω i) → ℝ}
    (hsum : ∀ x, ∑ S : Finset ι, g S x = f x)
    (hdep : ∀ S x x', (∀ i ∈ S, x i = x' i) → g S x = g S x')
    (hcond : ∀ S, ∀ i ∈ S, ∀ x, condExpect P (univ.erase i) (g S) x = 0)
    (T : Finset ι) (x : ∀ i, Ω i) :
    condExpect P T f x = ∑ A ∈ T.powerset, g A x := by
  have hf : f = fun y => ∑ A, g A y := funext fun y => (hsum y).symm
  rw [hf, condExpect_sum]
  have hfilt : T.powerset = univ.filter (fun A : Finset ι => A ⊆ T) := Finset.ext fun _ => by simp
  rw [hfilt, sum_filter]
  refine sum_congr rfl fun A _ => ?_
  by_cases hAT : A ⊆ T
  · rw [ite_eq_left hAT, condExpect]
    have hc : (fun y : ∀ i, Ω i => g A fun i => if i ∈ T then x i else y i) = fun _ => g A x :=
      funext fun _ => hdep A _ x fun i hi => by simp [hAT hi]
    rw [hc, FinDist.expect_const]
  · rw [ite_eq_right hAT]
    obtain ⟨i, hiA, hiT⟩ := Finset.not_subset.mp hAT
    have hinter : T ∩ univ.erase i = T :=
      Finset.inter_eq_left.mpr (Finset.subset_erase.mpr ⟨subset_univ T, hiT⟩)
    rw [← hinter, ← condExpect_condExpect,
      show condExpect P (univ.erase i) (g A) = fun _ => 0 from funext (hcond A i hiA),
      condExpect, FinDist.expect_const]

/-- Conditional expectation `E[f | X_T]` sums the Efron-Stein components supported inside `T`. -/
theorem condExpect_eq_sum_efronStein (P : ∀ i, FiniteProbSpace (Ω i)) (T : Finset ι)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect P T f x = ∑ S ∈ T.powerset, efronStein P S f x :=
  condExpect_eq_sum_of_dep_cond P (sum_efronStein P f)
    (fun S _ _ h => efronStein_eq_of_eq_on P S f h)
    (fun _ _ hi => condExpect_efronStein_of_not_subset P (fun h => (mem_erase.mp (h hi)).1 rfl) f)
    T x

/-- Uniqueness of the Efron-Stein decomposition (Mossel 2010, Definition 2.10;
[ODonnell2014, Theorem 8.35]). -/
theorem efronStein_unique (P : ∀ i, FiniteProbSpace (Ω i))
    {f : (∀ i, Ω i) → ℝ} {g : Finset ι → (∀ i, Ω i) → ℝ}
    (hsum : ∀ x, ∑ S : Finset ι, g S x = f x)
    (hdep : ∀ S x x', (∀ i ∈ S, x i = x' i) → g S x = g S x')
    (hcond : ∀ S, ∀ i ∈ S, ∀ x, condExpect P (univ.erase i) (g S) x = 0) :
    ∀ S x, g S x = efronStein P S f x := fun S x => by
  rw [efronStein]
  simp_rw [condExpect_eq_sum_of_dep_cond P hsum hdep hcond, mul_sum]
  have h1 (T : Finset ι) (hT : T ∈ S.powerset) :
      ∑ A ∈ T.powerset, (-1 : ℝ) ^ (S \ T).card * g A x =
        ∑ A ∈ S.powerset, if A ⊆ T then (-1 : ℝ) ^ (S \ T).card * g A x else 0 := by
    rw [← sum_filter]
    refine sum_congr (Finset.ext fun A => ?_) fun _ _ => rfl
    simp only [mem_powerset, mem_filter]
    exact ⟨fun hAT => ⟨hAT.trans (mem_powerset.mp hT), hAT⟩, fun h => h.2⟩
  rw [sum_congr rfl h1, sum_comm]
  have h2 (A : Finset ι) (hA : A ∈ S.powerset) :
      (∑ T ∈ S.powerset, if A ⊆ T then (-1 : ℝ) ^ (S \ T).card * g A x else 0) =
        if A = S then g S x else 0 := by
    have hpull : (∑ T ∈ S.powerset, if A ⊆ T then (-1 : ℝ) ^ (S \ T).card * g A x else 0) =
        g A x * ∑ T ∈ S.powerset, if A ⊆ T then (-1 : ℝ) ^ (S \ T).card else 0 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hpull, sum_powerset_ite_subset_neg_one (mem_powerset.mp hA)]
    split_ifs with hAS <;> simp [hAS]
  rw [sum_congr rfl h2, sum_eq_single S (fun _ _ hAS => by simp [hAS])
    (fun h => absurd (mem_powerset.mpr Subset.rfl) h)]
  simp

/-- Orthogonality of distinct Efron-Stein components. -/
theorem expect_efronStein_mul_of_ne (P : ∀ i, FiniteProbSpace (Ω i))
    {S T : Finset ι} (hST : S ≠ T) (f g : (∀ i, Ω i) → ℝ) :
    (prodDist P).expect (fun x => efronStein P S f x * efronStein P T g x) = 0 := by
  let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
  simp_rw [efronStein_eq_sum_fourierCoeff E, sum_mul, mul_sum, FinDist.expect_sum]
  refine sum_eq_zero fun σ hσ => sum_eq_zero fun τ hτ => ?_
  have hne : σ ≠ τ := fun heq =>
    hST ((mem_filter.mp hσ).2.symm.trans (heq ▸ (mem_filter.mp hτ).2))
  have hrew : (fun x => fourierCoeff E f σ * prodBasis E σ x *
      (fourierCoeff E g τ * prodBasis E τ x)) =
      fun x => (fourierCoeff E f σ * fourierCoeff E g τ) *
        (prodBasis E σ x * prodBasis E τ x) :=
    funext fun _ => by ring
  rw [hrew, FinDist.expect_const_mul, expect_prodBasis_mul E σ τ, ite_eq_right hne, mul_zero]

/-- Squared `L²` norm of an Efron-Stein component in any orthonormal basis ensemble. -/
theorem expect_efronStein_sq_eq_sum_fourierCoeff {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (S : Finset ι) (f : (∀ i, Ω i) → ℝ) :
    (prodDist P).expect (fun x => efronStein P S f x ^ 2) =
      ∑ σ with multiSupport σ = S, fourierCoeff E f σ ^ 2 := by
  have hcoeff (τ : ∀ i, Fin ((E i).dim + 1)) :
      fourierCoeff E (efronStein P S f) τ =
        if multiSupport τ = S then fourierCoeff E f τ else 0 := by
    have h1 : efronStein P S f = fun y =>
        ∑ σ with multiSupport σ = S, fourierCoeff E f σ * prodBasis E σ y :=
      funext fun y => efronStein_eq_sum_fourierCoeff E S f y
    rw [h1, fourierCoeff_sum]
    simp_rw [fourierCoeff_const_mul, fourierCoeff_prodBasis, mul_ite, mul_one, mul_zero]
    by_cases hτ : multiSupport τ = S
    · rw [ite_eq_left hτ, sum_eq_single τ]
      · simp
      · exact fun σ _ hστ => by simp [hστ]
      · exact fun hnot => absurd (mem_filter.mpr ⟨mem_univ τ, hτ⟩) hnot
    · rw [ite_eq_right hτ]
      refine sum_eq_zero fun σ hσ => ?_
      have hne : σ ≠ τ := fun heq => hτ (heq ▸ (mem_filter.mp hσ).2)
      simp [hne]
  rw [parseval E (efronStein P S f), sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  rw [hcoeff]
  split_ifs <;> simp

/-- Plancherel identity in Efron-Stein form: `E[f * g] = ∑ S, E[f^{=S} * g^{=S}]`. -/
theorem expect_mul_eq_sum_efronStein (P : ∀ i, FiniteProbSpace (Ω i)) (f g : (∀ i, Ω i) → ℝ) :
    (prodDist P).expect (fun x => f x * g x) =
      ∑ S : Finset ι, (prodDist P).expect (fun x => efronStein P S f x * efronStein P S g x) := by
  have hfg : (prodDist P).expect (fun x => f x * g x) =
      (prodDist P).expect (fun x => ∑ S, ∑ T, efronStein P S f x * efronStein P T g x) :=
    (prodDist P).expect_congr fun x => by
      rw [← sum_efronStein P f x, ← sum_efronStein P g x, sum_mul]
      exact sum_congr rfl fun _ _ => mul_sum _ _ _
  rw [hfg, FinDist.expect_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [FinDist.expect_sum, sum_eq_single S]
  · exact fun T _ hTS => expect_efronStein_mul_of_ne P hTS.symm f g
  · exact fun h => absurd (mem_univ S) h

/-- Parseval identity in Efron-Stein form: `E[f²] = ∑ S, E[(f^{=S})²]`. -/
theorem expect_sq_eq_sum_efronStein (P : ∀ i, FiniteProbSpace (Ω i)) (f : (∀ i, Ω i) → ℝ) :
    (prodDist P).expect (fun x => f x ^ 2) =
      ∑ S : Finset ι, (prodDist P).expect (fun x => efronStein P S f x ^ 2) := by
  simpa [sq] using expect_mul_eq_sum_efronStein P f f

/-- Variance decomposition in Efron-Stein form: `Var[f] = ∑_{S ≠ ∅} E[(f^{=S})²]`. -/
theorem variance_eq_sum_efronStein (P : ∀ i, FiniteProbSpace (Ω i)) (f : (∀ i, Ω i) → ℝ) :
    variance (prodDist P) f =
      ∑ S with S ≠ ∅, (prodDist P).expect (fun x => efronStein P S f x ^ 2) := by
  rw [variance_eq_expect_sq_sub_sq, expect_sq_eq_sum_efronStein]
  have h0 : (prodDist P).expect (fun x => efronStein P ∅ f x ^ 2) = (prodDist P).expect f ^ 2 := by
    simp [FinDist.expect_const]
  have hsplit := Finset.add_sum_erase (univ : Finset (Finset ι))
    (fun S => (prodDist P).expect (fun x => efronStein P S f x ^ 2)) (mem_univ ∅)
  rw [show (univ.filter fun S : Finset ι => S ≠ ∅) = univ.erase ∅ from Finset.ext fun _ => by simp]
  linarith

/-! ### 6. Bonami-Beckner noise operator on finite product spaces -/

/-- The **Bonami-Beckner noise operator** `T_ρ f = ∑ S, ρ ^ |S| * f^{=S}` on a finite product
space [MosselODonnellOleszkiewicz2010, Section 3.1]; [ODonnell2014, Definition 8.27];
Mossel (2010, Example 2.5). -/
@[expose] noncomputable def noiseOp (P : ∀ i, FiniteProbSpace (Ω i)) (ρ : ℝ)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) : ℝ :=
  ∑ S : Finset ι, ρ ^ S.card * efronStein P S f x

@[simp, scoped grind =]
theorem noiseOp_one (P : ∀ i, FiniteProbSpace (Ω i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    noiseOp P 1 f x = f x := by simp [noiseOp, sum_efronStein]

@[simp, scoped grind =]
theorem noiseOp_zero (P : ∀ i, FiniteProbSpace (Ω i)) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    noiseOp P 0 f x = (prodDist P).expect f := by
  rw [noiseOp, sum_eq_single ∅
    (fun _ _ hS => by simp [zero_pow (card_ne_zero.mpr (ne_empty_iff_nonempty.mp hS))])
    (fun h => absurd (mem_univ ∅) h)]
  simp

@[simp]
theorem noiseOp_add (P : ∀ i, FiniteProbSpace (Ω i)) (ρ : ℝ)
    (f g : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    noiseOp P ρ (fun y => f y + g y) x = noiseOp P ρ f x + noiseOp P ρ g x := by
  simp only [noiseOp, efronStein_add, mul_add, sum_add_distrib]

@[simp]
theorem noiseOp_const_mul (P : ∀ i, FiniteProbSpace (Ω i)) (ρ c : ℝ)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    noiseOp P ρ (fun y => c * f y) x = c * noiseOp P ρ f x := by
  simp only [noiseOp, efronStein_const_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- `T_ρ` scales each Efron-Stein component `f^{=S}` by `ρ ^ |S|`. -/
@[simp, scoped grind =]
theorem efronStein_noiseOp (P : ∀ i, FiniteProbSpace (Ω i)) (ρ : ℝ) (S : Finset ι)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    efronStein P S (noiseOp P ρ f) x = ρ ^ S.card * efronStein P S f x :=
  (efronStein_unique P (g := fun T y => ρ ^ T.card * efronStein P T f y)
    (fun _ => rfl)
    (fun T _ _ h => by rw [efronStein_eq_of_eq_on P T f h])
    (fun _ _ hi _ => by
      rw [condExpect_const_mul,
        condExpect_efronStein_of_not_subset P (fun h => (mem_erase.mp (h hi)).1 rfl), mul_zero])
    S x).symm

/-- `T_ρ` scales each Fourier coefficient `f̂(σ)` by `ρ ^ |σ|`. -/
@[simp, scoped grind =]
theorem fourierCoeff_noiseOp {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (ρ : ℝ) (f : (∀ i, Ω i) → ℝ)
    (σ : ∀ i, Fin ((E i).dim + 1)) :
    fourierCoeff E (noiseOp P ρ f) σ = ρ ^ multiDeg σ * fourierCoeff E f σ := by
  have hexp : noiseOp P ρ f = fun x =>
      ∑ τ, (ρ ^ multiDeg τ * fourierCoeff E f τ) * prodBasis E τ x := funext fun x => by
    simp_rw [noiseOp, efronStein_eq_sum_fourierCoeff E, mul_sum]
    rw [← sum_fiberwise_of_maps_to (g := multiSupport) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun S _ => sum_congr rfl fun τ hτ => ?_
    rw [multiDeg, (mem_filter.mp hτ).2]
    ring
  rw [hexp, fourierCoeff_sum]
  simp_rw [fourierCoeff_const_mul, fourierCoeff_prodBasis, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single σ (fun _ _ hτσ => by simp [hτσ]) (fun h => absurd (mem_univ σ) h)]
  simp

/-- Semigroup property of `noiseOp`: `T_ρ (T_σ f) = T_{ρ * σ} f`. -/
@[simp, scoped grind =]
theorem noiseOp_noiseOp (P : ∀ i, FiniteProbSpace (Ω i)) (ρ σ : ℝ)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    noiseOp P ρ (noiseOp P σ f) x = noiseOp P (ρ * σ) f x := by
  simp only [noiseOp, efronStein_noiseOp, mul_pow]
  exact sum_congr rfl fun _ _ => by ring

@[simp]
theorem noiseOp_const (P : ∀ i, FiniteProbSpace (Ω i)) (ρ c : ℝ) (x : ∀ i, Ω i) :
    noiseOp P ρ (fun _ => c) x = c := by
  rw [show (fun _ : ∀ i, Ω i => c) = noiseOp P 0 (fun _ => c) from
    funext fun _ => by simp [FinDist.expect_const],
    noiseOp_noiseOp, mul_zero, noiseOp_zero, FinDist.expect_const]

@[simp, scoped grind =]
theorem expect_noiseOp (P : ∀ i, FiniteProbSpace (Ω i)) (ρ : ℝ) (f : (∀ i, Ω i) → ℝ) :
    (prodDist P).expect (noiseOp P ρ f) = (prodDist P).expect f := by
  have h := efronStein_noiseOp P ρ ∅ f (fun i => Classical.choice (P i).nonempty)
  simpa only [efronStein_empty, card_empty, pow_zero, one_mul] using h

/-- Self-adjointness of `noiseOp`: `E[f * T_ρ g] = E[T_ρ f * g]`. -/
theorem expect_mul_noiseOp_comm (P : ∀ i, FiniteProbSpace (Ω i)) (ρ : ℝ)
    (f g : (∀ i, Ω i) → ℝ) :
    (prodDist P).expect (fun x => f x * noiseOp P ρ g x) =
      (prodDist P).expect (fun x => noiseOp P ρ f x * g x) := by
  rw [expect_mul_eq_sum_efronStein, expect_mul_eq_sum_efronStein]
  refine sum_congr rfl fun S _ => ?_
  simp_rw [efronStein_noiseOp]
  exact (prodDist P).expect_congr fun _ => by ring

/-- Equivalence between the spectral noise operator and the coordinate-resampling Markov operator
(Mossel 2010, Examples 2.2 and 2.5; Raghavendra 2009 Thesis, Definition 3.4.3):
`T_ρ f(x) = ∑_T ρ^|T| (1 - ρ)^|Tᶜ| E[f | X_T = x_T]`. -/
theorem noiseOp_eq_resampling (P : ∀ i, FiniteProbSpace (Ω i)) (ρ : ℝ)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    noiseOp P ρ f x =
      ∑ T : Finset ι, ρ ^ T.card * (1 - ρ) ^ (univ \ T).card * condExpect P T f x := by
  simp only [noiseOp, efronStein, mul_sum]
  rw [sum_congr rfl fun S _ => by
    rw [show S.powerset = univ.filter (· ⊆ S) from Finset.ext fun _ => by simp, sum_filter],
    sum_comm]
  refine sum_congr rfl fun T _ => ?_
  have hinner :
      (∑ S : Finset ι, if T ⊆ S then
          ρ ^ S.card * ((-1 : ℝ) ^ (S \ T).card * condExpect P T f x) else 0) =
        ρ ^ T.card * (∑ U ∈ (univ \ T).powerset, (-ρ) ^ U.card) * condExpect P T f x := by
    rw [mul_sum, sum_mul, ← sum_filter]
    refine sum_nbij' (fun S => S \ T) (fun U => T ∪ U)
      (fun S _ => mem_powerset.mpr (sdiff_subset_sdiff (subset_univ S) Subset.rfl))
      (fun U _ => mem_filter.mpr ⟨mem_univ _, subset_union_left⟩)
      (fun S hS => union_sdiff_of_subset (mem_filter.mp hS).2)
      (fun U hU =>
        union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right (mem_powerset.mp hU)))
      fun S hS => ?_
    have hcard : S.card = T.card + (S \ T).card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right,
        union_sdiff_of_subset (mem_filter.mp hS).2]
    rw [hcard, pow_add, neg_eq_neg_one_mul, mul_pow]
    ring
  rw [hinner, sum_powerset_pow_card, show (1 : ℝ) + -ρ = 1 - ρ by ring]

/-- Positivity of `noiseOp` for `0 ≤ ρ ≤ 1`. -/
theorem noiseOp_nonneg (P : ∀ i, FiniteProbSpace (Ω i)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (∀ i, Ω i) → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ∀ i, Ω i) :
    0 ≤ noiseOp P ρ f x := by
  rw [noiseOp_eq_resampling]
  exact sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (pow_nonneg hρ0 _)
    (pow_nonneg (by linarith) _)) ((prodDist P).expect_nonneg fun _ => hf _)

/-- Pointwise triangle inequality `|T_ρ f(x)| ≤ T_ρ |f|(x)` for `0 ≤ ρ ≤ 1`. -/
theorem abs_noiseOp_le (P : ∀ i, FiniteProbSpace (Ω i)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    |noiseOp P ρ f x| ≤ noiseOp P ρ (fun y => |f y|) x := by
  have hpos : 0 ≤ noiseOp P ρ (fun y => |f y| + (-1) * f y) x :=
    noiseOp_nonneg P hρ0 hρ1 (fun y => by linarith [le_abs_self (f y)]) x
  have hneg : 0 ≤ noiseOp P ρ (fun y => |f y| + f y) x :=
    noiseOp_nonneg P hρ0 hρ1 (fun y => by linarith [neg_le_abs (f y)]) x
  rw [noiseOp_add, noiseOp_const_mul] at hpos
  rw [noiseOp_add] at hneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 7. Coordinate influences, low-degree influences, and convexity -/

/-- The **influence** `Inf_i(f) = E_{x_{-i}}[Var_{x_i}[f(x)]]` of coordinate `i` on `f`
[MosselODonnellOleszkiewicz2010, Section 3.1]; [ODonnell2014, Definition 8.22, Proposition 8.24];
Mossel (2010, Eq. (1)); Raghavendra (2009 Thesis, Definition 3.4.4). -/
@[expose] noncomputable def influence (P : ∀ i, FiniteProbSpace (Ω i)) (i : ι)
    (f : (∀ j, Ω j) → ℝ) : ℝ :=
  (prodDist P).expect fun x => variance (P i).dist fun a => f (Function.update x i a)

theorem influence_nonneg (P : ∀ i, FiniteProbSpace (Ω i)) (i : ι) (f : (∀ j, Ω j) → ℝ) :
    0 ≤ influence P i f :=
  (prodDist P).expect_nonneg fun _ => variance_nonneg _ _

scoped grind_pattern influence_nonneg => influence P i f

/-- Efron-Stein formula for coordinate influence: `Inf_i(f) = ∑_{S ∋ i} E[(f^{=S})²]`
[ODonnell2014, Proposition 8.23, Proposition 8.36]. -/
theorem influence_eq_sum_efronStein (P : ∀ i, FiniteProbSpace (Ω i)) (i : ι)
    (f : (∀ j, Ω j) → ℝ) :
    influence P i f =
      ∑ S with i ∈ S, (prodDist P).expect fun x => efronStein P S f x ^ 2 := by
  have hexpect_erase (g : (∀ j, Ω j) → ℝ) :
      (prodDist P).expect (condExpect P (univ.erase i) g) = (prodDist P).expect g := by
    simpa only [condExpect_empty, empty_inter] using
      condExpect_condExpect P ∅ (univ.erase i) g (fun j => Classical.choice (P j).nonempty)
  have hvar : influence P i f = (prodDist P).expect (fun x => f x ^ 2) -
      (prodDist P).expect (fun x => condExpect P (univ.erase i) f x ^ 2) := by
    rw [← hexpect_erase (fun y => f y ^ 2), ← FinDist.expect_sub, influence]
    exact (prodDist P).expect_congr fun _ => by
      rw [variance_eq_expect_sq_sub_sq, condExpect_erase, condExpect_erase]
  have hpow : (univ.erase i).powerset = univ.filter (fun S : Finset ι => i ∉ S) :=
    Finset.ext fun _ => by simp [subset_iff]
  have hsq_ce : (prodDist P).expect (fun x => condExpect P (univ.erase i) f x ^ 2) =
      ∑ S with i ∉ S, (prodDist P).expect fun x => efronStein P S f x ^ 2 := by
    simp_rw [condExpect_eq_sum_efronStein, hpow, sq, sum_mul, mul_sum, FinDist.expect_sum]
    exact sum_congr rfl fun S hS =>
      sum_eq_single S (fun _ _ hTS => expect_efronStein_mul_of_ne P hTS.symm f f) (absurd hS)
  rw [hvar, expect_sq_eq_sum_efronStein, hsq_ce,
    ← sum_filter_add_sum_filter_not univ (fun S : Finset ι => i ∈ S)]
  ring

/-- Fourier formula for coordinate influence: `Inf_i(f) = ∑_{σ_i ≠ 0} f̂(σ)²`
[MosselODonnellOleszkiewicz2010, Proposition 3.5]. -/
theorem influence_eq_sum_fourierCoeff {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (i : ι) (f : (∀ j, Ω j) → ℝ) :
    influence P i f = ∑ σ with σ i ≠ 0, fourierCoeff E f σ ^ 2 := by
  rw [influence_eq_sum_efronStein]
  simp_rw [expect_efronStein_sq_eq_sum_fourierCoeff E]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun σ : ∀ j, Fin ((E j).dim + 1) => σ i ≠ 0)
    (t := univ.filter fun S : Finset ι => i ∈ S) (g := multiSupport)
    (fun σ hσ => mem_filter.mpr ⟨mem_univ _, mem_multiSupport.mpr (mem_filter.mp hσ).2⟩)]
  refine sum_congr rfl fun S hS => sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨mem_multiSupport.mp (h ▸ (mem_filter.mp hS).2), h⟩, fun h => h.2⟩

/-- Coordinate influence is bounded above by total variance. -/
theorem influence_le_variance (P : ∀ i, FiniteProbSpace (Ω i)) (i : ι) (f : (∀ j, Ω j) → ℝ) :
    influence P i f ≤ variance (prodDist P) f := by
  rw [influence_eq_sum_efronStein, variance_eq_sum_efronStein]
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hS => mem_filter.mpr ⟨mem_univ _, ne_empty_iff_nonempty.mpr ⟨i, (mem_filter.mp hS).2⟩⟩)
    fun _ _ _ => (prodDist P).expect_nonneg fun _ => sq_nonneg _

scoped grind_pattern influence_le_variance => influence P i f

/-- The **degree-`k` low-degree influence** `Inf_i^{≤ k}(f) = ∑_{i ∈ S, |S| ≤ k} E[(f^{=S})²]`
[MosselODonnellOleszkiewicz2010, Definition 3.7]. -/
@[expose] noncomputable def lowDegInfluence (P : ∀ i, FiniteProbSpace (Ω i)) (k : ℕ) (i : ι)
    (f : (∀ j, Ω j) → ℝ) : ℝ :=
  ∑ S with i ∈ S ∧ S.card ≤ k, (prodDist P).expect fun x => efronStein P S f x ^ 2

theorem lowDegInfluence_nonneg (P : ∀ i, FiniteProbSpace (Ω i)) (k : ℕ) (i : ι)
    (f : (∀ j, Ω j) → ℝ) : 0 ≤ lowDegInfluence P k i f :=
  sum_nonneg fun _ _ => (prodDist P).expect_nonneg fun _ => sq_nonneg _

scoped grind_pattern lowDegInfluence_nonneg => lowDegInfluence P k i f

/-- Fourier formula for low-degree influence: `Inf_i^{≤ k}(f) = ∑_{σ_i ≠ 0, |σ| ≤ k} f̂(σ)²`. -/
theorem lowDegInfluence_eq_sum_fourierCoeff {P : ∀ i, FiniteProbSpace (Ω i)}
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (k : ℕ) (i : ι) (f : (∀ j, Ω j) → ℝ) :
    lowDegInfluence P k i f =
      ∑ σ with σ i ≠ 0 ∧ multiDeg σ ≤ k, fourierCoeff E f σ ^ 2 := by
  rw [lowDegInfluence]
  simp_rw [expect_efronStein_sq_eq_sum_fourierCoeff E]
  rw [← sum_fiberwise_of_maps_to
    (s := univ.filter fun σ : ∀ j, Fin ((E j).dim + 1) => σ i ≠ 0 ∧ multiDeg σ ≤ k)
    (t := univ.filter fun S : Finset ι => i ∈ S ∧ S.card ≤ k) (g := multiSupport)
    (fun σ hσ => mem_filter.mpr ⟨mem_univ _, mem_multiSupport.mpr (mem_filter.mp hσ).2.1,
      (mem_filter.mp hσ).2.2⟩)]
  refine sum_congr rfl fun S hS => sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [mem_filter, mem_univ, true_and]
  have hS' := (mem_filter.mp hS).2
  exact ⟨fun h => ⟨⟨mem_multiSupport.mp (h ▸ hS'.1),
    show (multiSupport σ).card ≤ k from h ▸ hS'.2⟩, h⟩, fun h => h.2⟩

/-- Monotonicity of low-degree influence in the degree cutoff `k`. -/
theorem lowDegInfluence_mono (P : ∀ i, FiniteProbSpace (Ω i)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (i : ι) (f : (∀ j, Ω j) → ℝ) :
    lowDegInfluence P k₁ i f ≤ lowDegInfluence P k₂ i f :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ hS => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2.1,
      (mem_filter.mp hS).2.2.trans hk⟩)
    fun _ _ _ => (prodDist P).expect_nonneg fun _ => sq_nonneg _

/-- Low-degree influence is at most full coordinate influence. -/
theorem lowDegInfluence_le_influence (P : ∀ i, FiniteProbSpace (Ω i)) (k : ℕ) (i : ι)
    (f : (∀ j, Ω j) → ℝ) : lowDegInfluence P k i f ≤ influence P i f := by
  rw [lowDegInfluence, influence_eq_sum_efronStein]
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hS => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2.1⟩)
    fun _ _ _ => (prodDist P).expect_nonneg fun _ => sq_nonneg _

scoped grind_pattern lowDegInfluence_le_influence => lowDegInfluence P k i f

/-- Noise smoothing shrinks coordinate influences whenever `|ρ| ≤ 1`. -/
theorem influence_noiseOp_le (P : ∀ i, FiniteProbSpace (Ω i)) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (i : ι) (f : (∀ j, Ω j) → ℝ) :
    influence P i (noiseOp P ρ f) ≤ influence P i f := by
  rw [influence_eq_sum_efronStein, influence_eq_sum_efronStein]
  refine sum_le_sum fun S _ => ?_
  simp_rw [efronStein_noiseOp, mul_pow, FinDist.expect_const_mul]
  have hsq : ρ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hρ]
  have hpow : (ρ ^ S.card) ^ 2 ≤ 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_one₀ (sq_nonneg ρ) hsq
  exact mul_le_of_le_one_left ((prodDist P).expect_nonneg fun _ => sq_nonneg _) hpow

/-- Sum of low-degree influences is at most `k * Var[f]`
[MosselODonnellOleszkiewicz2010, Proposition 3.8]. -/
theorem sum_lowDegInfluence_le (P : ∀ i, FiniteProbSpace (Ω i)) (k : ℕ) (f : (∀ j, Ω j) → ℝ) :
    ∑ i, lowDegInfluence P k i f ≤ (k : ℝ) * variance (prodDist P) f := by
  simp only [lowDegInfluence, sum_filter]
  rw [sum_comm, variance_eq_sum_efronStein, mul_sum, sum_filter]
  refine sum_le_sum fun S _ => ?_
  have hnn := (prodDist P).expect_nonneg fun x => sq_nonneg (efronStein P S f x)
  by_cases hSk : S.card ≤ k
  · simp only [hSk, and_true, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
      nsmul_eq_mul]
    split_ifs with hS0
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSk) hnn
    · simp [not_not.mp hS0]
  · simp only [hSk, and_false, ↓reduceIte, sum_const_zero]
    split_ifs <;> positivity

/-- Elementary calculus bound `m * (1 - ε)^(2m) ≤ 1 / (2 * e * ε)` for `0 < ε ≤ 1`. -/
private theorem nat_mul_one_sub_pow_two_mul_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) :
    (m : ℝ) * (1 - ε) ^ (2 * m) ≤ 1 / (2 * Real.exp 1 * ε) := by
  have hle1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have hpow : (1 - ε) ^ (2 * m) ≤ Real.exp (-(2 * (m : ℝ) * ε)) := by
    have h1 := pow_le_pow_left₀ (by linarith) hle1 (2 * m)
    rw [← Real.exp_natCast_mul] at h1
    have heq : ((2 * m : ℕ) : ℝ) * (-ε) = -(2 * (m : ℝ) * ε) := by
      push_cast
      ring
    simpa [heq] using h1
  have hle2 : 2 * (m : ℝ) * ε ≤ Real.exp (2 * (m : ℝ) * ε - 1) := by
    linarith [Real.add_one_le_exp (2 * (m : ℝ) * ε - 1)]
  have hprod : 2 * (m : ℝ) * ε * Real.exp (-(2 * (m : ℝ) * ε)) ≤ (Real.exp 1)⁻¹ := by
    have h2 := mul_le_mul_of_nonneg_right hle2 (Real.exp_pos (-(2 * (m : ℝ) * ε))).le
    rwa [← Real.exp_add, show 2 * (m : ℝ) * ε - 1 + -(2 * (m : ℝ) * ε) = -1 by ring,
      Real.exp_neg 1] at h2
  have hbound := (mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 2 * m * ε)).trans hprod
  rw [le_div_iff₀ (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left hbound (Real.exp_pos 1).le
  rw [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at h3
  linarith

/-- Sum of smoothed influences with the `1 / (2 * e * ε)` bound
(Raghavendra 2009 Thesis, Lemma 3.0.2). -/
theorem sum_influence_noiseOp_le_exp (P : ∀ i, FiniteProbSpace (Ω i)) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (f : (∀ j, Ω j) → ℝ) :
    ∑ i, influence P i (noiseOp P (1 - ε) f) ≤
      variance (prodDist P) f / (2 * Real.exp 1 * ε) := by
  simp only [influence_eq_sum_efronStein, efronStein_noiseOp, mul_pow, FinDist.expect_const_mul,
    sum_filter]
  rw [sum_comm, variance_eq_sum_efronStein, sum_div, sum_filter]
  refine sum_le_sum fun S _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, ← pow_mul,
    mul_comm S.card 2, ← mul_assoc]
  by_cases hS : S = ∅
  · simp [hS]
  · rw [ite_eq_left hS, div_eq_mul_inv]
    have hnn := (prodDist P).expect_nonneg fun x => sq_nonneg (efronStein P S f x)
    have hc := nat_mul_one_sub_pow_two_mul_le hε0 hε1 S.card
    rw [one_div] at hc
    exact (mul_le_mul_of_nonneg_right hc hnn).trans_eq (mul_comm _ _)

/-- Sum-of-smoothed-influences bound: `∑ i, Inf_i(T_{1-ε} f) ≤ Var[f] / (2 * ε)`
for `0 < ε ≤ 1` (Raghavendra 2009 Thesis, Lemma 3.0.2). -/
theorem sum_influence_noiseOp_le (P : ∀ i, FiniteProbSpace (Ω i)) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (f : (∀ j, Ω j) → ℝ) :
    ∑ i, influence P i (noiseOp P (1 - ε) f) ≤ variance (prodDist P) f / (2 * ε) := by
  refine (sum_influence_noiseOp_le_exp P hε0 hε1 f).trans ?_
  exact div_le_div_of_nonneg_left (variance_nonneg (prodDist P) f) (by positivity)
    (by nlinarith [Real.one_le_exp zero_le_one])

/-- **Convexity of influences** (Raghavendra 2009 Thesis, Proposition 3.0.13): for any finite
distribution `D` over functions `F : κ → (∀ j, Ω j) → ℝ`, the influence of the expectation is
at most the expected influence. -/
theorem influence_expect_le {κ : Type*} [Fintype κ] (P : ∀ i, FiniteProbSpace (Ω i))
    (D : FinDist ℝ κ) (i : ι) (F : κ → (∀ j, Ω j) → ℝ) :
    influence P i (fun x => D.expect fun t => F t x) ≤
      D.expect fun t => influence P i (F t) := by
  simp only [influence_eq_sum_efronStein]
  rw [FinDist.expect_sum]
  refine sum_le_sum fun S _ => ?_
  have hefron (x : ∀ j, Ω j) :
      efronStein P S (fun y => D.expect fun t => F t y) x =
        D.expect fun t => efronStein P S (F t) x := by
    simp only [FinDist.expect, efronStein_sum, efronStein_const_mul]
  have hcomm : D.expect (fun t => (prodDist P).expect fun x => efronStein P S (F t) x ^ 2) =
      (prodDist P).expect fun x => D.expect fun t => efronStein P S (F t) x ^ 2 := by
    simp only [FinDist.expect, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [hefron, hcomm]
  exact (prodDist P).expect_mono fun x => sq_expect_le_expect_sq D (fun t => efronStein P S (F t) x)

/-! ### 8. Vector-valued variance, influences, and noise smoothing -/

/-- Total variance `∑ r, Var[F_r]` of a vector-valued function `F : (∀ i, Ω i) → Fin d → ℝ`
(Mossel 2010, Definition 3.10; Raghavendra 2009 Thesis, Section 3.4.5). -/
@[expose] noncomputable def vecVariance (P : ∀ i, FiniteProbSpace (Ω i)) {d : ℕ}
    (F : (∀ i, Ω i) → Fin d → ℝ) : ℝ :=
  ∑ r : Fin d, variance (prodDist P) fun x => F x r

/-- Coordinate influence `Inf_i(F) = ∑ r, Inf_i(F_r)` of a vector-valued function
(Mossel 2010, Definition 3.1; Raghavendra 2009 Thesis, Section 3.4.5). -/
@[expose] noncomputable def vecInfluence (P : ∀ i, FiniteProbSpace (Ω i)) (i : ι) {d : ℕ}
    (F : (∀ j, Ω j) → Fin d → ℝ) : ℝ :=
  ∑ r : Fin d, influence P i fun x => F x r

/-- Low-degree coordinate influence `Inf_i^{≤ k}(F) = ∑ r, Inf_i^{≤ k}(F_r)`. -/
@[expose] noncomputable def vecLowDegInfluence (P : ∀ i, FiniteProbSpace (Ω i)) (k : ℕ) (i : ι)
    {d : ℕ} (F : (∀ j, Ω j) → Fin d → ℝ) : ℝ :=
  ∑ r : Fin d, lowDegInfluence P k i fun x => F x r

/-- Coordinatewise Bonami-Beckner noise operator on vector-valued functions. -/
@[expose] noncomputable def vecNoiseOp (P : ∀ i, FiniteProbSpace (Ω i)) (ρ : ℝ) {d : ℕ}
    (F : (∀ j, Ω j) → Fin d → ℝ) (x : ∀ j, Ω j) (r : Fin d) : ℝ :=
  noiseOp P ρ (fun y => F y r) x

theorem vecVariance_nonneg (P : ∀ i, FiniteProbSpace (Ω i)) {d : ℕ}
    (F : (∀ i, Ω i) → Fin d → ℝ) : 0 ≤ vecVariance P F :=
  sum_nonneg fun _ _ => variance_nonneg _ _

scoped grind_pattern vecVariance_nonneg => vecVariance P F

theorem vecInfluence_nonneg (P : ∀ i, FiniteProbSpace (Ω i)) (i : ι) {d : ℕ}
    (F : (∀ j, Ω j) → Fin d → ℝ) : 0 ≤ vecInfluence P i F :=
  sum_nonneg fun _ _ => influence_nonneg _ _ _

scoped grind_pattern vecInfluence_nonneg => vecInfluence P i F

/-- Sum of low-degree vector influences is at most `k * vecVariance P F`. -/
theorem sum_vecLowDegInfluence_le (P : ∀ i, FiniteProbSpace (Ω i)) (k : ℕ) {d : ℕ}
    (F : (∀ j, Ω j) → Fin d → ℝ) :
    ∑ i, vecLowDegInfluence P k i F ≤ (k : ℝ) * vecVariance P F := by
  simp only [vecLowDegInfluence, vecVariance, mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun r _ => sum_lowDegInfluence_le P k fun x => F x r

/-- Sum of smoothed vector influences is at most `vecVariance P F / (2 * ε)` for `0 < ε ≤ 1`. -/
theorem sum_vecInfluence_vecNoiseOp_le (P : ∀ i, FiniteProbSpace (Ω i)) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {d : ℕ} (F : (∀ j, Ω j) → Fin d → ℝ) :
    ∑ i, vecInfluence P i (vecNoiseOp P (1 - ε) F) ≤ vecVariance P F / (2 * ε) := by
  simp only [vecInfluence, vecNoiseOp, vecVariance, sum_div]
  rw [sum_comm]
  exact sum_le_sum fun r _ => sum_influence_noiseOp_le P hε0 hε1 fun x => F x r

/-- Convexity of vector-valued influences (Raghavendra 2009 Thesis, Proposition 3.0.13). -/
theorem vecInfluence_expect_le {κ : Type*} [Fintype κ] (P : ∀ i, FiniteProbSpace (Ω i))
    (D : FinDist ℝ κ) (i : ι) {d : ℕ} (F : κ → (∀ j, Ω j) → Fin d → ℝ) :
    vecInfluence P i (fun x r => D.expect fun t => F t x r) ≤
      D.expect fun t => vecInfluence P i (F t) := by
  simp only [vecInfluence]
  rw [FinDist.expect_sum]
  exact sum_le_sum fun r _ => influence_expect_le P D i fun t x => F t x r

/-- A function taking values in the probability simplex `Δ_d` has total vector variance at most `1`
(sharpening Raghavendra 2009 Thesis, Proposition 3.0.14). -/
theorem vecVariance_le_one_of_mem_simplex (P : ∀ i, FiniteProbSpace (Ω i)) {d : ℕ}
    {F : (∀ j, Ω j) → Fin d → ℝ}
    (hnn : ∀ x r, 0 ≤ F x r) (hsum : ∀ x, ∑ r : Fin d, F x r = 1) :
    vecVariance P F ≤ 1 := by
  have hle (x : ∀ j, Ω j) (r : Fin d) : F x r ≤ 1 :=
    (single_le_sum (fun s _ => hnn x s) (mem_univ r)).trans_eq (hsum x)
  calc vecVariance P F
      ≤ ∑ r : Fin d, (prodDist P).expect fun x => F x r ^ 2 :=
        sum_le_sum fun r _ => by
          rw [variance_eq_expect_sq_sub_sq]
          linarith [sq_nonneg ((prodDist P).expect fun x => F x r)]
    _ ≤ ∑ r : Fin d, (prodDist P).expect fun x => F x r :=
        sum_le_sum fun r _ => (prodDist P).expect_mono fun x => by
          nlinarith [hnn x r, hle x r]
    _ = (prodDist P).expect (fun x => ∑ r : Fin d, F x r) := (FinDist.expect_sum _ _ _).symm
    _ = 1 := by simp [hsum, FinDist.expect_const]

end ProductBasis

end Cslib.Probability.ProductSpace
