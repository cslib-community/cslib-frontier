/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.ProductBerryEsseen
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Whitening a sum of independent random vectors

For a positive definite covariance matrix `S`, applying `S^(-1/2)` to the summands
normalizes the sum of their second moments in each direction. The inverse map
`S^(1/2)` sends a standard Gaussian to the comparison law and pulls convex events
back to convex events.

This gives the comparison in [O'Donnell, Exercise 5.33, Theorem 5.38][ODonnell2014]
when the whitened sum has independent coordinates in some orthonormal basis.
The summands need not have independent coordinates. A general whitened sum has
uncorrelated coordinates, which alone does not imply independence.
For intervals of a single linear projection, including halfspaces, the bound
needs no assumption on dependence among the coordinates.

## Main results

* `sum_integral_sq_inner_inv_sqrt` computes the normalized directional second moment.
* `berryEsseen_sum_of_iIndepFun_whitened` bounds the error on any measurable convex
  event by 60 times the sum of the whitened third absolute moments.
* `berryEsseen_sum_mem_slab` gives the same bound for slabs in any direction
  without the product-law assumption.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Cslib.ForMathlib.Probability

variable {ι κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MeasurableSpace Ω] {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
  {S : Matrix ι ι ℝ}

private theorem sqrt_inv_sqrt_apply (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
      (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ x) = x := by
  have hu : IsUnit (CFC.sqrt S) := (CFC.isUnit_sqrt_iff S hS.posSemidef.nonneg).mpr hS.isUnit
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), map_one]
  rfl

/-- If the sum of directional second moments is given by the quadratic form of
`S`, whitening turns that form into the squared Euclidean norm. No independence
or centering is required for this identity. -/
theorem sum_integral_sq_inner_inv_sqrt (hS : S.PosDef)
    (hcov : ∀ t : EuclideanSpace ℝ ι, ∑ j, ∫ ω, ⟪t, X j ω⟫ ^ 2 ∂P = t ⬝ᵥ S *ᵥ t)
    (t : EuclideanSpace ℝ ι) :
    ∑ j, ∫ ω, ⟪t, toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (X j ω)⟫ ^ 2 ∂P = ‖t‖ ^ 2 := by
  let A := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let W := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹
  have ha : IsSelfAdjoint A := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  have hw (x) : A (W x) = x := sqrt_inv_sqrt_apply hS x
  have hs (x) : ⟪t, W x⟫ = ⟪W t, x⟫ := by
    have h := ContinuousLinearMap.adjoint_inner_left A (W x) (W t)
    rwa [ha.adjoint_eq, hw, hw] at h
  change ∑ j, ∫ ω, ⟪t, W (X j ω)⟫ ^ 2 ∂P = _
  simp_rw [hs]
  rw [hcov, ← inner_toEuclideanCLM, ← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, map_mul]
  change ⟪W t, A (A (W t))⟫ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, ha.adjoint_eq, hw, real_inner_self_eq_norm_sq]

private theorem directional_second_moments (hind : iIndepFun X P)
    (hL2 : ∀ j, MemLp (X j) 2 P) (hmean : ∀ j, ∫ ω, X j ω ∂P = 0)
    (hcov : ∀ i k, cov[fun ω => (∑ j, X j ω) i, fun ω => (∑ j, X j ω) k; P] = S i k)
    (hS : IsUnit S) :
    S.PosDef ∧ ∀ t : EuclideanSpace ℝ ι, ∑ j, ∫ ω, ⟪t, X j ω⟫ ^ 2 ∂P = t ⬝ᵥ S *ᵥ t := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let Z (i : ι) (ω : Ω) := (∑ j, X j ω) i
  have hz (i) : MemLp (Z i) 2 P :=
    (memLp_finsetSum univ fun j _ => hL2 j).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i)
  have he : Matrix.of (fun i k => cov[Z i, Z k; P]) = S := Matrix.ext hcov
  have hpos := posSemidef_covariance hz
  rw [he] at hpos
  refine ⟨hpos.posDef_iff_isUnit.mpr hS, fun t => ?_⟩
  let Y (j : κ) (ω : Ω) := ⟪t, X j ω⟫
  have hy (j) : MemLp (Y j) 2 P := (hL2 j).const_inner _
  have hi : iIndepFun Y P := hind.comp (fun _ x => ⟪t, x⟫) (fun _ => by fun_prop)
  have hv := IndepFun.variance_sum (μ := P) (s := univ) (fun j _ => hy j)
    (fun j _ k _ hjk => hi.indepFun hjk)
  have hs : (∑ j, Y j) = fun ω => ∑ i, t i * Z i ω := by
    funext ω
    rw [Finset.sum_apply]
    change ∑ j, ⟪t, X j ω⟫ = _
    rw [← inner_sum, real_inner_comm, PiLp.inner_apply]
    simp [Z]
  rw [hs, variance_fun_sum_mul hz, he] at hv
  rw [hv]
  refine sum_congr rfl fun j _ => (variance_of_integral_eq_zero (hy j).aemeasurable ?_).symm
  change ∫ ω, ⟪t, X j ω⟫ ∂P = 0
  rw [integral_inner ((hL2 j).integrable one_le_two), hmean, inner_zero_right]

private theorem comparison_of_whitened_sections {δ : Type*} {u : δ → EuclideanSpace ℝ ι}
    (hu : Orthonormal ℝ u) (hind : iIndepFun X P)
    (hL3 : ∀ j, MemLp (X j) 3 P) (hmean : ∀ j, ∫ ω, X j ω ∂P = 0)
    (hcov : ∀ i k, cov[fun ω => (∑ j, X j ω) i, fun ω => (∑ j, X j ω) k; P] = S i k)
    (hS : IsUnit S)
    (hi : iIndepFun (fun i ω =>
      ⟪u i, toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (∑ j, X j ω)⟫) P)
    {U : Set (EuclideanSpace ℝ ι)} (hU : MeasurableSet U)
    {V : Set (δ → ℝ)} (hc : Convex ℝ V) (hV : MeasurableSet V)
    (hsec : ∀ x, toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x ∈ U ↔ (fun i => ⟪u i, x⟫) ∈ V) :
    |P.real {ω | ∑ j, X j ω ∈ U} - (multivariateGaussian 0 S).real U| ≤
      60 * ∑ j, ∫ ω, ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (X j ω)‖ ^ 3 ∂P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  obtain ⟨hp, hv⟩ := directional_second_moments hind
    (fun j => (hL3 j).mono_exponent (by norm_num)) hmean hcov hS
  let A := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let W := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹
  let Y (j : κ) (ω : Ω) := W (X j ω)
  have hy : iIndepFun Y P := hind.comp (fun _ => W) (fun _ => W.continuous.measurable)
  have hsum : iIndepFun (fun i ω => ⟪u i, ∑ j, Y j ω⟫) P := by
    simpa only [map_sum] using hi
  have hm (i j) : ∫ ω, ⟪u i, Y j ω⟫ ∂P = 0 := by
    have hj := (hL3 j).integrable (by norm_num)
    rw [integral_inner (W.integrable_comp hj), W.integral_comp_comm hj, hmean, map_zero,
      inner_zero_right]
  have hvar (i) : ∑ j, ∫ ω, ⟪u i, Y j ω⟫ ^ 2 ∂P = 1 := by
    simpa only [hu.norm_eq_one, one_pow] using sum_integral_sq_inner_inv_sqrt hp hv (u i)
  have h := berryEsseen_sum_inner_of_iIndepFun hu hy hsum
    (fun j => (hL3 j).continuousLinearMap_comp W) hm hvar hc hV
  have hw (x) : A (W x) = x := sqrt_inv_sqrt_apply hp x
  have eq : multivariateGaussian 0 S = (stdGaussian (EuclideanSpace ℝ ι)).map A := by
    simp [multivariateGaussian, A]
  rw [eq, map_measureReal_apply A.continuous.measurable hU]
  change ∀ x, A x ∈ U ↔ _ at hsec
  simpa only [← hsec, Y, ← map_sum, hw, Set.preimage] using h

/-- **Gaussian comparison after whitening**. For a sum of independent centered
vectors of invertible total covariance `S`, assume the whitened sum has mutually
independent coordinates in some orthonormal basis. On every measurable convex
set the error is at most 60 times the sum of the third absolute moments after
whitening. This is the product case of [O'Donnell, Theorem 5.38][ODonnell2014]. -/
theorem berryEsseen_sum_of_iIndepFun_whitened (hind : iIndepFun X P)
    (hL3 : ∀ j, MemLp (X j) 3 P) (hmean : ∀ j, ∫ ω, X j ω ∂P = 0)
    (hcov : ∀ i k, cov[fun ω => (∑ j, X j ω) i, fun ω => (∑ j, X j ω) k; P] = S i k)
    (hS : IsUnit S) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (hi : iIndepFun (fun i ω =>
      ⟪b i, toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (∑ j, X j ω)⟫) P)
    {U : Set (EuclideanSpace ℝ ι)} (hc : Convex ℝ U) (hU : MeasurableSet U) :
    |P.real {ω | ∑ j, X j ω ∈ U} - (multivariateGaussian 0 S).real U| ≤
      60 * ∑ j, ∫ ω, ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (X j ω)‖ ^ 3 ∂P := by
  let A := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let L := A.toLinearMap.comp b.toBasis.equivFun.symm.toLinearMap
  refine comparison_of_whitened_sections b.orthonormal hind hL3 hmean hcov hS hi hU
    (hc.linear_preimage L) (hU.preimage L.continuous_of_finiteDimensional.measurable) ?_
  intro x
  have he : b.toBasis.equivFun.symm (fun i => ⟪b i, x⟫) = x := by
    apply b.toBasis.equivFun.injective
    ext i
    simp [b.repr_apply_apply]
  change A x ∈ U ↔ A (b.toBasis.equivFun.symm _) ∈ U
  rw [he]

/-- **Slabs in arbitrary directions**. For independent centered vectors with
invertible total covariance, every interval test of a linear projection admits
the same whitened third-moment bound, without independence across coordinates.
The interval may be unbounded, a singleton or empty. -/
theorem berryEsseen_sum_mem_slab (hind : iIndepFun X P)
    (hL3 : ∀ j, MemLp (X j) 3 P) (hmean : ∀ j, ∫ ω, X j ω ∂P = 0)
    (hcov : ∀ i k, cov[fun ω => (∑ j, X j ω) i, fun ω => (∑ j, X j ω) k; P] = S i k)
    (hS : IsUnit S) (t : EuclideanSpace ℝ ι) {I : Set ℝ} (hI : I.OrdConnected) :
    |P.real {ω | ⟪t, ∑ j, X j ω⟫ ∈ I} -
      (multivariateGaussian 0 S).real {x | ⟪t, x⟫ ∈ I}| ≤
      60 * ∑ j, ∫ ω, ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (X j ω)‖ ^ 3 ∂P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let A := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have ha : IsSelfAdjoint A := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  by_cases ht : t = 0
  · have hn : 0 ≤ ∑ j, ∫ ω, ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (X j ω)‖ ^ 3 ∂P :=
      sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
    by_cases h : (0 : ℝ) ∈ I <;> simp [ht, h, hn]
  have hAt : A t ≠ 0 := by
    intro h
    have hp := (directional_second_moments hind (fun j => (hL3 j).mono_exponent (by norm_num))
      hmean hcov hS).1
    have hinj : Function.Injective A.toLinearMap := LinearMap.injective_iff_surjective.mpr
      fun x => ⟨_, sqrt_inv_sqrt_apply hp x⟩
    exact ht (hinj (h.trans (map_zero A).symm))
  let u : Unit → EuclideanSpace ℝ ι := fun _ => NormedSpace.normalize (A t)
  have hu : Orthonormal ℝ u := orthonormal_subsingleton_iff.mpr fun _ =>
    NormedSpace.norm_normalize hAt
  let L := ‖A t‖ • (LinearMap.proj () : (Unit → ℝ) →ₗ[ℝ] ℝ)
  refine comparison_of_whitened_sections hu hind hL3 hmean hcov hS iIndepFun.of_subsingleton
    (hI.measurableSet.preimage (show Measurable fun x => ⟪t, x⟫ by fun_prop))
    ((convex_iff_ordConnected.mpr hI).linear_preimage L)
    (hI.measurableSet.preimage L.continuous_of_finiteDimensional.measurable) ?_
  intro x
  change ⟪t, A x⟫ ∈ I ↔ ‖A t‖ * ⟪NormedSpace.normalize (A t), x⟫ ∈ I
  rw [← real_inner_smul_left, NormedSpace.norm_smul_normalize,
    ← ContinuousLinearMap.adjoint_inner_left, ha.adjoint_eq]

end Cslib.ForMathlib.Probability
