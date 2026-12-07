/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth-max `L²` Gaussian Poincaré inequality and `ℓ₂²` matching-cover lower bound

This module proves:

1. **Bounded-gradient Gaussian Poincaré inequality** (exact constant `1`, `Var f ≤ L ^ 2`;
   `integral_sub_mean_sq_le_of_hasFDerivAt_stdGaussian`): for every `C¹` function
   `f : EuclideanSpace ℝ ι → ℝ` with continuous gradient bounded in Euclidean norm by `L ≥ 0`,
   `Var(f) ≤ L ^ 2` under `stdGaussian`. The proof differentiates the smooth
   rotational interpolation `θ ↦ E[f(g) f(cos θ • g + sin θ • h)]` on `[0, π / 2]` and applies
   `ProbabilityTheory.integral_sub_mul_gaussianReal` coordinatewise via `PiUpdate`.
2. **Smooth-max `L²` Gaussian Poincaré inequality** (`integral_sub_mean_sq_sup'_inner_le`):
   applying (1) to the `C^∞` log-sum-exp smoothing of `F z := S.sup' hS (fun w => ⟪v w, z⟫)` yields
   `Var(F) ≤ L ^ 2` when `∀ w ∈ S, ‖v w‖ ≤ L`. This complements the `L¹` Maurey–Pisier bound
   (constant `π / 2`) [Pisier1986], giving the `L²` variance
   control needed for the `η ^ (3 / 2)` exponent in Core Lemma 1.
3. **Gaussian finite-maximum expectation bound** (`integral_sup'_inner_stdGaussian_le`):
   `E[max_{w ∈ S} ⟪v w, z⟫] ≤ √(2 R log |S|)` when `∀ w ∈ S, ‖v w‖ ^ 2 ≤ R`.
4. **Core Lemma 1 — `ℓ₂²` Gaussian-width matching-cover lower bound**
   (`gaussian_matching_cover_sq_dist_ge`, `gaussian_matching_cover_sq_dist_ge_rpow`, and
   `card_ge_exp_of_gaussian_matching_cover`): statement attributed to Arora–Rao–Vazirani
   [AroraRaoVazirani2009] and Lee [Lee2005], proved via the elementary smooth-max `L²` Poincaré +
   Cauchy–Schwarz + MGF argument (no Borell–TIS, Rademacher differentiation, or chaining trees).
5. **Certified rational standard-Gaussian tail/window bounds** (`phiBarOne_gt`,
   `centralGaussProb_ge_taylor`, `sqrt_two_div_pi_gt`), orthogonal pair-window probability
   (`stdGaussian_pair_window_ge`), and finite real symmetric PSD Gram factorization
   (`exists_inner_eq_of_posSemidef`).

## Main definitions

* `Cslib.GaussianMatchingCover.IsVertexDisjointMatching`: predicate for a vertex-disjoint
  ordered matching `M : Finset (V × V)`.
* `Cslib.GaussianMatchingCover.matchedVertices`: the `2 * M.card` endpoints of `M`.
* `Cslib.GaussianMatchingCover.phiBarOne`: upper standard Gaussian tail `P[Z ≥ 1]`.
* `Cslib.GaussianMatchingCover.centralGaussProb`: centered probability `P[|Z| ≤ t]`.

## Main results

* `Cslib.GaussianMatchingCover.integral_sub_mean_sq_le_of_hasFDerivAt_stdGaussian`
* `Cslib.GaussianMatchingCover.integral_sub_mean_sq_sup'_inner_le`
* `Cslib.GaussianMatchingCover.integral_sup'_inner_stdGaussian_le`
* `Cslib.GaussianMatchingCover.gaussian_matching_cover_sq_dist_ge`
* `Cslib.GaussianMatchingCover.card_ge_exp_of_gaussian_matching_cover`
* `Cslib.GaussianMatchingCover.phiBarOne_gt`, `centralGaussProb_ge_taylor`,
  `stdGaussian_pair_window_ge`
* `Cslib.GaussianMatchingCover.exists_inner_eq_of_posSemidef`

## References

* [S. Arora, S. Rao, and U. V. Vazirani, *Expander flows, geometric embeddings and graph
  partitioning*][AroraRaoVazirani2009], JACM 56(2), Article 5, 2009 (preliminary STOC 2004).
* [J. R. Lee, *On distance scales, embeddings, and efficient relaxations of the cut
  cone*][Lee2005], SODA 2005, pp. 92–101.
* [G. Pisier, *Probabilistic methods in the geometry of Banach spaces*][Pisier1986], Lecture Notes
  in Mathematics 1206, Springer, 1986, pp. 167–241.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Cslib.GaussianMatchingCover

/-! ### 1. Vertex-disjoint ordered matchings -/

/-- A finite set `M` of ordered pairs `(i, j) : V × V` is a vertex-disjoint matching if every pair
has distinct endpoints and distinct pairs share no endpoint in either coordinate. -/
@[expose] def IsVertexDisjointMatching {V : Type*} (M : Finset (V × V)) : Prop :=
  (∀ p ∈ M, p.1 ≠ p.2) ∧
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- The finite set of all vertices matched in either coordinate of `M`. -/
@[expose] def matchedVertices {V : Type*} [DecidableEq V] (M : Finset (V × V)) : Finset V :=
  M.biUnion fun p => {p.1, p.2}

theorem mem_matchedVertices_iff {V : Type*} [DecidableEq V] {M : Finset (V × V)} {v : V} :
    v ∈ matchedVertices M ↔ ∃ p ∈ M, v = p.1 ∨ v = p.2 := by
  simp only [matchedVertices, mem_biUnion, mem_insert, mem_singleton]

private theorem pairwiseDisjoint_pair {V : Type*} [DecidableEq V] {M : Finset (V × V)}
    (hM : IsVertexDisjointMatching M) :
    (M : Set (V × V)).PairwiseDisjoint fun p => ({p.1, p.2} : Finset V) := by
  intro p hp q hq hpq
  obtain ⟨h11, h12, h21, h22⟩ := hM.2 p hp q hq hpq
  exact Finset.disjoint_left.2 fun v hvp hvq => by
    simp only [mem_insert, mem_singleton] at hvp hvq
    rcases hvp with rfl | rfl <;> rcases hvq with h | h
    · exact h11 h
    · exact h12 h
    · exact h21 h
    · exact h22 h

theorem sum_matchedVertices {V : Type*} [DecidableEq V] {M : Finset (V × V)}
    (hM : IsVertexDisjointMatching M) (f : V → ℝ) :
    ∑ v ∈ matchedVertices M, f v = ∑ p ∈ M, (f p.1 + f p.2) := by
  rw [matchedVertices, sum_biUnion (pairwiseDisjoint_pair hM)]
  exact sum_congr rfl fun p hp => sum_pair (hM.1 p hp)

theorem card_matchedVertices {V : Type*} [DecidableEq V] {M : Finset (V × V)}
    (hM : IsVertexDisjointMatching M) :
    (matchedVertices M).card = 2 * M.card := by
  rw [matchedVertices, card_biUnion (pairwiseDisjoint_pair hM)]
  calc ∑ p ∈ M, ({p.1, p.2} : Finset V).card
      = ∑ _p ∈ M, 2 := sum_congr rfl fun p hp => card_pair (hM.1 p hp)
    _ = 2 * M.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-! ### 2. Rotational invariance, moments, and coordinatewise Stein identity -/

private theorem integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])]

private theorem norm_linComb_le {ι : Type*} [Fintype ι] {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (u v : EuclideanSpace ℝ ι) :
    ‖a • u + b • v‖ ≤ ‖u‖ + ‖v‖ :=
  (norm_add_le _ _).trans <| by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (by nlinarith [norm_nonneg u]) (by nlinarith [norm_nonneg v])

private theorem measurePreserving_neg_stdGaussian (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun g : EuclideanSpace ℝ ι => -g)
      (stdGaussian (EuclideanSpace ℝ ι)) (stdGaussian (EuclideanSpace ℝ ι)) :=
  ⟨continuous_neg.measurable, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩

private def rotSumEquiv (ι : Type*) [Fintype ι] (θ : ℝ) :
    EuclideanSpace ℝ (ι ⊕ ι) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun x := WithLp.toLp 2 fun k => match k with
    | .inl i => Real.cos θ * x (.inl i) + Real.sin θ * x (.inr i)
    | .inr i => -Real.sin θ * x (.inl i) + Real.cos θ * x (.inr i)
  map_add' x y := by ext k; cases k <;> simp only [WithLp.ofLp_add, Pi.add_apply] <;> ring
  map_smul' c x := by
    ext k; cases k <;> simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> ring
  invFun x := WithLp.toLp 2 fun k => match k with
    | .inl i => Real.cos θ * x (.inl i) - Real.sin θ * x (.inr i)
    | .inr i => Real.sin θ * x (.inl i) + Real.cos θ * x (.inr i)
  left_inv x := by
    ext k; cases k with
    | inl i => linear_combination x (.inl i) * Real.cos_sq_add_sin_sq θ
    | inr i => linear_combination x (.inr i) * Real.cos_sq_add_sin_sq θ
  right_inv x := by
    ext k; cases k with
    | inl i => linear_combination x (.inl i) * Real.cos_sq_add_sin_sq θ
    | inr i => linear_combination x (.inr i) * Real.cos_sq_add_sin_sq θ
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type]
    congr 1; rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (Real.cos θ * x (.inl i) + Real.sin θ * x (.inr i)) ^ 2 +
        (-Real.sin θ * x (.inl i) + Real.cos θ * x (.inr i)) ^ 2 =
      x (.inl i) ^ 2 + x (.inr i) ^ 2
    linear_combination (x (.inl i) ^ 2 + x (.inr i) ^ 2) * Real.cos_sq_add_sin_sq θ

private theorem measurePreserving_sumToProd_stdGaussian (ι : Type*) [Fintype ι] :
    MeasurePreserving
      (fun x : EuclideanSpace ℝ (ι ⊕ ι) =>
        (WithLp.toLp 2 fun i => x (.inl i), WithLp.toLp 2 fun i => x (.inr i)))
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι)))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := by
  have h1 := measurePreserving_toLp_pi_gaussianReal (ι ⊕ ι)
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι => gaussianReal 0 1)
  have h3 := (measurePreserving_toLp_pi_gaussianReal ι).prod
    (measurePreserving_toLp_pi_gaussianReal ι)
  have hm : Measurable (fun x : EuclideanSpace ℝ (ι ⊕ ι) =>
      (WithLp.toLp 2 fun i => x (.inl i), WithLp.toLp 2 fun i => x (.inr i))) :=
    (((PiLp.continuous_toLp 2 fun _ : ι => ℝ).comp
      (continuous_pi fun i => (EuclideanSpace.proj (Sum.inl i)).continuous)).prodMk
      ((PiLp.continuous_toLp 2 fun _ : ι => ℝ).comp
        (continuous_pi fun i => (EuclideanSpace.proj (Sum.inr i)).continuous))).measurable
  refine ⟨hm, ?_⟩
  rw [← h1.map_eq, Measure.map_map hm h1.measurable]
  exact (h3.comp h2).map_eq

private theorem measurePreserving_rotProd_stdGaussian (ι : Type*) [Fintype ι] (θ : ℝ) :
    MeasurePreserving
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        (Real.cos θ • p.1 + Real.sin θ • p.2, (-Real.sin θ) • p.1 + Real.cos θ • p.2))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := by
  have hrm : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      (Real.cos θ • p.1 + Real.sin θ • p.2, (-Real.sin θ) • p.1 + Real.cos θ • p.2)) :=
    (by fun_prop : Continuous _).measurable
  have htp := measurePreserving_sumToProd_stdGaussian ι
  have hiso : MeasurePreserving (rotSumEquiv ι θ)
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) :=
    ⟨(rotSumEquiv ι θ).continuous.measurable, stdGaussian_map (rotSumEquiv ι θ)⟩
  refine ⟨hrm, ?_⟩
  conv_lhs => rw [← htp.map_eq]
  rw [Measure.map_map hrm htp.measurable]
  exact (htp.comp hiso).map_eq

private theorem linear_growth_of_hasFDerivAt {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x)
    (hbd : ∀ x, ‖grad x‖ ≤ L) (x : EuclideanSpace ℝ ι) :
    |f x| ≤ |f 0| + L * ‖x‖ := by
  have hlip : ‖f x - f 0‖ ≤ L * ‖x - 0‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => (hf y).differentiableAt)
      (fun y _ => by rw [(hf y).fderiv, innerSL_apply_norm]; exact hbd y)
      convex_univ (Set.mem_univ 0) (Set.mem_univ x)
  rw [sub_zero, Real.norm_eq_abs] at hlip
  have htri : |f x| ≤ |f 0| + |f x - f 0| := by
    simpa only [add_sub_cancel] using abs_add_le (f 0) (f x - f 0)
  linarith only [hlip, htri]

private theorem integrable_norm_sq_stdGaussian (ι : Type*) [Fintype ι] :
    Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).integrable_norm_pow
    (by decide)

private theorem integrable_norm_stdGaussian (ι : Type*) [Fintype ι] :
    Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖) (stdGaussian (EuclideanSpace ℝ ι)) :=
  (memLp_one_iff_integrable.1
    ((IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).mono_exponent
      (by norm_num))).norm

private theorem integrable_of_linear_growth {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) {A B : ℝ}
    (hbd : ∀ x, |g x| ≤ A + B * ‖x‖) :
    Integrable g (stdGaussian (EuclideanSpace ℝ ι)) :=
  ((integrable_const A).add ((integrable_norm_stdGaussian ι).const_mul B)).mono'
    hg.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbd x)

private theorem integrable_sq_of_linear_growth {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) {A B : ℝ}
    (hbd : ∀ x, |g x| ≤ A + B * ‖x‖) :
    Integrable (fun x => g x ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) := by
  refine ((integrable_const (2 * A ^ 2)).add
    ((integrable_norm_sq_stdGaussian ι).const_mul (2 * B ^ 2))).mono'
    (hg.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (g x)]
  change |g x| ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 * ‖x‖ ^ 2
  have hx := hbd x
  have h1 : |g x| ^ 2 ≤ (A + B * ‖x‖) ^ 2 := by nlinarith only [hx, abs_nonneg (g x)]
  nlinarith only [h1, sq_nonneg (A - B * ‖x‖)]

private theorem abs_apply_le_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (i : ι) :
    |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- Coordinatewise Gaussian Stein identity on `EuclideanSpace ℝ ι`, using `PiUpdate` and
`ProbabilityTheory.integral_sub_mul_gaussianReal`. -/
private theorem integral_coord_mul_stdGaussian {ι : Type*} [Fintype ι]
    {h : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {M : ℝ}
    (_hM : 0 ≤ M)
    (hh : ∀ x, HasFDerivAt h (innerSL ℝ (grad x)) x)
    (hgrad_cont : Continuous grad)
    (hbd : ∀ x, ‖grad x‖ ≤ M) (i : ι) :
    ∫ x, x i * h x ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ x, grad x i ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  have hh_cont : Continuous h := continuous_iff_continuousAt.2 fun x => (hh x).continuousAt
  have hmp := measurePreserving_toLp_pi_gaussianReal ι
  have h1 : Integrable h (stdGaussian (EuclideanSpace ℝ ι)) :=
    integrable_of_linear_growth hh_cont (linear_growth_of_hasFDerivAt hh hbd)
  have h2 : Integrable (fun x : EuclideanSpace ℝ ι => x i * h x)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    ((integrable_const (|h 0| ^ 2)).add
      ((integrable_norm_sq_stdGaussian ι).const_mul (M + 1))).mono'
      ((EuclideanSpace.proj i).continuous.mul hh_cont).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        change |x i| * |h x| ≤ |h 0| ^ 2 + (M + 1) * ‖x‖ ^ 2
        have hx := mul_le_mul (abs_apply_le_norm x i) (linear_growth_of_hasFDerivAt hh hbd x)
          (abs_nonneg _) (norm_nonneg _)
        nlinarith only [hx, sq_nonneg (‖x‖ - |h 0|)])
  have h3 : Integrable (fun x : EuclideanSpace ℝ ι => grad x i)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    (integrable_const M).mono'
      ((EuclideanSpace.proj i).continuous.comp hgrad_cont).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (abs_apply_le_norm _ i).trans (hbd x))
  rw [← integral_comp_mp hmp h2.aestronglyMeasurable,
    ← integral_comp_mp hmp h3.aestronglyMeasurable]
  have hp1 : Integrable (fun w : ι → ℝ => h (WithLp.toLp 2 w))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := hmp.integrable_comp_of_integrable h1
  have hp2 : Integrable (fun w : ι → ℝ => w i * h (WithLp.toLp 2 w))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := hmp.integrable_comp_of_integrable h2
  have hp3 : Integrable (fun w : ι → ℝ => grad (WithLp.toLp 2 w) i)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := hmp.integrable_comp_of_integrable h3
  rw [← integral_integral_update _ hp2 i, ← integral_integral_update _ hp3 i]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_update _ hp1 i, ae_integrable_update _ hp2 i,
    ae_integrable_update _ hp3 i] with w hw1 hw2 hw3
  have hd : ∀ t : ℝ, HasDerivAt (fun s => h (WithLp.toLp 2 (Function.update w i s)))
      (grad (WithLp.toLp 2 (Function.update w i t)) i) t := fun t => by
    have hupd : ∀ s : ℝ, WithLp.toLp 2 (Function.update w i s) =
        WithLp.toLp 2 (Function.update w i 0) + s • EuclideanSpace.single i (1 : ℝ) := fun s => by
      ext j
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, Function.update_apply]
      split_ifs <;> ring
    have hld : HasDerivAt (fun s => WithLp.toLp 2 (Function.update w i s))
        (EuclideanSpace.single i (1 : ℝ)) t := by
      have ha : HasDerivAt
          (fun s : ℝ => WithLp.toLp 2 (Function.update w i 0) +
            s • EuclideanSpace.single i (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) t :=
        ((hasDerivAt_id t).smul_const _).const_add _
      rw [one_smul] at ha
      exact ha.congr_of_eventuallyEq (Filter.Eventually.of_forall hupd)
    have hcomp := (hh (WithLp.toLp 2 (Function.update w i t))).comp_hasDerivAt t hld
    refine hcomp.congr_deriv ?_
    simp only [innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have hw2' : Integrable (fun t => (t - 0) * h (WithLp.toLp 2 (Function.update w i t)))
      (gaussianReal 0 1) := by
    simpa only [sub_zero, Function.update_self] using hw2
  have hst := integral_sub_mul_gaussianReal (μ := 0) (v := 1) hd hw1 hw2' hw3
  simpa only [sub_zero, NNReal.coe_one, one_mul, Function.update_self] using hst

/-! ### 3. Multivariate `C¹` and smooth-max `L²` Gaussian Poincaré inequality -/

private theorem poincare_stein_coord_eq {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L θ : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x)
    (hgrad_cont : Continuous grad) (hbd : ∀ x, ‖grad x‖ ≤ L)
    (i : ι)
    (hterm_int : Integrable
      (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        grad q.1 i * (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2)))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))))
    (hgterm_int : Integrable
      (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        grad q.1 i * grad (Real.cos θ • q.1 - Real.sin θ • q.2) i)
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))) :
    ∫ q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      grad q.1 i * (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2))
      ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) =
    -Real.sin θ * ∫ q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      grad q.1 i * grad (Real.cos θ • q.1 - Real.sin θ • q.2) i
      ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := by
  rw [integral_prod _ hterm_int, integral_prod _ hgterm_int, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [integral_const_mul, integral_const_mul]
  have hhz : ∀ w : EuclideanSpace ℝ ι,
      HasFDerivAt (fun u => f (Real.cos θ • z - Real.sin θ • u))
        (innerSL ℝ ((-Real.sin θ) • grad (Real.cos θ • z - Real.sin θ • w))) w := fun w => by
    have ha : HasFDerivAt (fun u : EuclideanSpace ℝ ι => Real.cos θ • z - Real.sin θ • u)
        ((-Real.sin θ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) w := by
      have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ ι => Real.sin θ • u)
          (Real.sin θ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) w :=
        (hasFDerivAt_id (𝕜 := ℝ) w).const_smul (Real.sin θ)
      have h2 := h1.const_sub (Real.cos θ • z)
      rwa [← neg_smul] at h2
    refine ((hf (Real.cos θ • z - Real.sin θ • w)).comp w ha).congr_fderiv ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_left,
      real_inner_smul_right]
  have hgz_bd : ∀ w : EuclideanSpace ℝ ι,
      ‖(-Real.sin θ) • grad (Real.cos θ • z - Real.sin θ • w)‖ ≤ L := fun w => by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    simpa only [one_mul] using
      mul_le_mul (Real.abs_sin_le_one θ) (hbd _) (norm_nonneg _) zero_le_one
  have hgz_c : Continuous (fun w : EuclideanSpace ℝ ι =>
      (-Real.sin θ) • grad (Real.cos θ • z - Real.sin θ • w)) := by fun_prop
  rw [integral_coord_mul_stdGaussian hL hhz hgz_c hgz_bd i]
  have hpull : (fun w : EuclideanSpace ℝ ι =>
      ((-Real.sin θ) • grad (Real.cos θ • z - Real.sin θ • w)) i) =
      fun w => -Real.sin θ * grad (Real.cos θ • z - Real.sin θ • w) i := rfl
  rw [hpull, integral_const_mul]
  ring

private theorem poincare_deriv_ge {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x)
    (hgrad_cont : Continuous grad) (hbd : ∀ x, ‖grad x‖ ≤ L)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    -L ^ 2 * Real.sin θ ≤
      ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        f p.1 * ⟪grad (Real.cos θ • p.1 + Real.sin θ • p.2),
          (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := by
  classical
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hlin := linear_growth_of_hasFDerivAt hf hbd
  have hsub_c : Continuous (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      Real.cos θ • q.1 - Real.sin θ • q.2) := by fun_prop
  have hrot_eq :
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        f p.1 * ⟪grad (Real.cos θ • p.1 + Real.sin θ • p.2),
          (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫) =
      fun p => f (Real.cos θ • (Real.cos θ • p.1 + Real.sin θ • p.2) -
        Real.sin θ • ((-Real.sin θ) • p.1 + Real.cos θ • p.2)) *
        ⟪grad (Real.cos θ • p.1 + Real.sin θ • p.2),
          (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫ := funext fun p => by
    congr 2
    ext i
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination -p.1 i * Real.cos_sq_add_sin_sq θ
  rw [hrot_eq, integral_comp_mp (g := fun q => f (Real.cos θ • q.1 - Real.sin θ • q.2) *
      ⟪grad q.1, q.2⟫) (measurePreserving_rotProd_stdGaussian ι θ)
    ((hf_cont.comp hsub_c).mul ((hgrad_cont.comp continuous_fst).inner
      continuous_snd)).aestronglyMeasurable]
  have hterm_int : ∀ i : ι, Integrable
      (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        grad q.1 i * (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2)))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := fun i =>
    (((integrable_norm_stdGaussian ι).comp_snd _).const_mul (L * |f 0|)).add
      ((((integrable_norm_sq_stdGaussian ι).comp_fst _).add
        (((integrable_norm_sq_stdGaussian ι).comp_snd _).const_mul 2)).const_mul (L ^ 2))
      |>.mono' (((EuclideanSpace.proj i).continuous.comp (hgrad_cont.comp continuous_fst)).mul
        (((EuclideanSpace.proj i).continuous.comp continuous_snd).mul
          (hf_cont.comp hsub_c))).aestronglyMeasurable (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        change |grad q.1 i| * (|q.2 i| * |f (Real.cos θ • q.1 - Real.sin θ • q.2)|) ≤
          L * |f 0| * ‖q.2‖ + L ^ 2 * (‖q.1‖ ^ 2 + 2 * ‖q.2‖ ^ 2)
        have hns : ‖Real.cos θ • q.1 - Real.sin θ • q.2‖ ≤ ‖q.1‖ + ‖q.2‖ := by
          rw [sub_eq_add_neg, ← neg_smul]
          exact norm_linComb_le (Real.abs_cos_le_one θ)
            (abs_neg (Real.sin θ) ▸ Real.abs_sin_le_one θ) q.1 q.2
        have hfb : |f (Real.cos θ • q.1 - Real.sin θ • q.2)| ≤ |f 0| + L * (‖q.1‖ + ‖q.2‖) :=
          (hlin _).trans (by nlinarith only [hns, hL])
        have h2 := mul_le_mul ((abs_apply_le_norm (grad q.1) i).trans (hbd q.1))
          (mul_le_mul (abs_apply_le_norm q.2 i) hfb (abs_nonneg _) (norm_nonneg _))
          (by positivity) hL
        nlinarith only [h2, sq_nonneg (‖q.1‖ - ‖q.2‖), sq_nonneg L])
  have hgterm_int : ∀ i : ι, Integrable
      (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        grad q.1 i * grad (Real.cos θ • q.1 - Real.sin θ • q.2) i)
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := fun i =>
    (integrable_const (L ^ 2)).mono'
      (((EuclideanSpace.proj i).continuous.comp (hgrad_cont.comp continuous_fst)).mul
        ((EuclideanSpace.proj i).continuous.comp (hgrad_cont.comp hsub_c))).aestronglyMeasurable
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul ((abs_apply_le_norm _ i).trans (hbd _))
          ((abs_apply_le_norm _ i).trans (hbd _)) (abs_nonneg _) hL)
  have hsum_eq :
      (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        f (Real.cos θ • q.1 - Real.sin θ • q.2) * ⟪grad q.1, q.2⟫) =
      fun q => ∑ i : ι, grad q.1 i * (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2)) :=
    funext fun q => by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  rw [hsum_eq, integral_finsetSum univ fun i _ => hterm_int i]
  have hrewrite :
      ∑ i : ι, ∫ q, grad q.1 i * (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2))
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) =
      -Real.sin θ * ∫ q, ⟪grad q.1, grad (Real.cos θ • q.1 - Real.sin θ • q.2)⟫
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := by
    have hin : (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        ⟪grad q.1, grad (Real.cos θ • q.1 - Real.sin θ • q.2)⟫) =
        fun q => ∑ i : ι, grad q.1 i * grad (Real.cos θ • q.1 - Real.sin θ • q.2) i :=
      funext fun q => by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [hin, integral_finsetSum univ fun i _ => hgterm_int i, mul_sum]
    exact sum_congr rfl fun i _ =>
      poincare_stein_coord_eq hL hf hgrad_cont hbd i (hterm_int i) (hgterm_int i)
  rw [hrewrite]
  have hsin_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (half_le_self Real.pi_nonneg))
  have hinner_bd : ∀ q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      |⟪grad q.1, grad (Real.cos θ • q.1 - Real.sin θ • q.2)⟫| ≤ L ^ 2 := fun q => by
    rw [sq]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hbd _) (hbd _) (norm_nonneg _) hL)
  have hin_le : ∫ q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      ⟪grad q.1, grad (Real.cos θ • q.1 - Real.sin θ • q.2)⟫
      ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) ≤ L ^ 2 :=
    (integral_mono
      ((integrable_const (L ^ 2)).mono'
        ((hgrad_cont.comp continuous_fst).inner (hgrad_cont.comp hsub_c)).aestronglyMeasurable
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hinner_bd q))
      (integrable_const _) fun q => (abs_le.1 (hinner_bd q)).2).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  nlinarith only [hsin_nn, hin_le]

private theorem hasDerivAt_rotGaussian_corr {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x)
    (hgrad_cont : Continuous grad) (hbd : ∀ x, ‖grad x‖ ≤ L) :
    (∀ θ : ℝ, Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      f p.1 * f (Real.cos θ • p.1 + Real.sin θ • p.2))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))) ∧
    (∀ θ : ℝ, HasDerivAt
      (fun t => ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        f p.1 * f (Real.cos t • p.1 + Real.sin t • p.2)
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))))
      (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        f p.1 * ⟪grad (Real.cos θ • p.1 + Real.sin θ • p.2),
          (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))) θ) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hlin := linear_growth_of_hasFDerivAt hf hbd
  have hadd_c : ∀ θ : ℝ, Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      Real.cos θ • p.1 + Real.sin θ • p.2) := fun _ => by fun_prop
  have hrot'_c : ∀ θ : ℝ, Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      (-Real.sin θ) • p.1 + Real.cos θ • p.2) := fun _ => by fun_prop
  have hF_int : ∀ θ : ℝ, Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      f p.1 * f (Real.cos θ • p.1 + Real.sin θ • p.2))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := fun θ =>
    ((integrable_const (|f 0| ^ 2)).add
      (((((integrable_norm_stdGaussian ι).comp_fst _).add
        ((integrable_norm_stdGaussian ι).comp_snd _)).const_mul (2 * |f 0| * L)).add
        (((((integrable_norm_sq_stdGaussian ι).comp_fst _).const_mul 2).add
          ((integrable_norm_sq_stdGaussian ι).comp_snd _)).const_mul (L ^ 2)))).mono'
      ((hf_cont.comp continuous_fst).mul (hf_cont.comp (hadd_c θ))).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        change |f p.1| * |f (Real.cos θ • p.1 + Real.sin θ • p.2)| ≤
          |f 0| ^ 2 + (2 * |f 0| * L * (‖p.1‖ + ‖p.2‖) + L ^ 2 * (2 * ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
        have hc := norm_linComb_le (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) p.1 p.2
        have h2 : |f (Real.cos θ • p.1 + Real.sin θ • p.2)| ≤ |f 0| + L * (‖p.1‖ + ‖p.2‖) :=
          (hlin _).trans (by nlinarith only [hc, hL])
        have h3 := mul_le_mul (hlin p.1) h2 (abs_nonneg _) (by positivity)
        have hpos2 : 0 ≤ |f 0| * L * ‖p.2‖ := by positivity
        nlinarith only [h3, hpos2, sq_nonneg (‖p.1‖ - ‖p.2‖), sq_nonneg L])
  refine ⟨hF_int, fun θ => ?_⟩
  have hdom : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      |f 0| * L * (‖p.1‖ + ‖p.2‖) + L ^ 2 * (2 * ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) :=
    ((((integrable_norm_stdGaussian ι).comp_fst _).add
      ((integrable_norm_stdGaussian ι).comp_snd _)).const_mul (|f 0| * L)).add
      (((((integrable_norm_sq_stdGaussian ι).comp_fst _).const_mul 2).add
        ((integrable_norm_sq_stdGaussian ι).comp_snd _)).const_mul (L ^ 2))
  have hF'_cont : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      f p.1 * ⟪grad (Real.cos θ • p.1 + Real.sin θ • p.2),
        (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫) :=
    (hf_cont.comp continuous_fst).mul ((hgrad_cont.comp (hadd_c θ)).inner (hrot'_c θ))
  have hF'_bd : ∀ (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (t : ℝ),
      ‖f p.1 * ⟪grad (Real.cos t • p.1 + Real.sin t • p.2),
        (-Real.sin t) • p.1 + Real.cos t • p.2⟫‖ ≤
      |f 0| * L * (‖p.1‖ + ‖p.2‖) + L ^ 2 * (2 * ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := fun p t => by
    rw [Real.norm_eq_abs, abs_mul]
    have hc := norm_linComb_le (by rw [abs_neg]; exact Real.abs_sin_le_one t)
      (Real.abs_cos_le_one t) p.1 p.2
    have hin : |⟪grad (Real.cos t • p.1 + Real.sin t • p.2),
        (-Real.sin t) • p.1 + Real.cos t • p.2⟫| ≤ L * (‖p.1‖ + ‖p.2‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hbd _) hc (norm_nonneg _) hL)
    have hp := mul_le_mul (hlin p.1) hin (abs_nonneg _) (by positivity)
    nlinarith only [hp, sq_nonneg (‖p.1‖ - ‖p.2‖), sq_nonneg L]
  have hpt : ∀ (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (t : ℝ),
      HasDerivAt (fun s => f p.1 * f (Real.cos s • p.1 + Real.sin s • p.2))
        (f p.1 * ⟪grad (Real.cos t • p.1 + Real.sin t • p.2),
          (-Real.sin t) • p.1 + Real.cos t • p.2⟫) t := fun p t => by
    have hg : HasDerivAt (fun s : ℝ => Real.cos s • p.1 + Real.sin s • p.2)
        ((-Real.sin t) • p.1 + Real.cos t • p.2) t :=
      ((Real.hasDerivAt_cos t).smul_const p.1).add ((Real.hasDerivAt_sin t).smul_const p.2)
    have hc := ((hf (Real.cos t • p.1 + Real.sin t • p.2)).comp_hasDerivAt t hg).const_mul (f p.1)
    exact hc.congr_deriv (by simp only [innerSL_apply_apply])
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds θ zero_lt_one)
    (Filter.Eventually.of_forall fun t => (hF_int t).aestronglyMeasurable) (hF_int θ)
    hF'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ => hF'_bd p t) hdom
    (ae_of_all _ fun p t _ => hpt p t)).2

/-- **Bounded-gradient Gaussian Poincaré inequality** (exact constant `1`, `Var f ≤ L ^ 2`): if
`f : EuclideanSpace ℝ ι → ℝ` has continuous gradient `grad` satisfying `‖grad x‖ ≤ L` everywhere,
then `∫ x, (f x - E[f]) ^ 2 ∂stdGaussian ≤ L ^ 2`. -/
theorem integral_sub_mean_sq_le_of_hasFDerivAt_stdGaussian {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x)
    (hgrad_cont : Continuous grad) (hbd : ∀ x, ‖grad x‖ ≤ L) :
    ∫ x, (f x - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ ι) ≤ L ^ 2 := by
  classical
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hlin := linear_growth_of_hasFDerivAt hf hbd
  have hf_int := integrable_of_linear_growth hf_cont hlin
  have hf2_int := integrable_sq_of_linear_growth hf_cont hlin
  obtain ⟨hF_int, hphi_d⟩ := hasDerivAt_rotGaussian_corr hL hf hgrad_cont hbd
  let F : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun θ p => f p.1 * f (Real.cos θ • p.1 + Real.sin θ • p.2)
  let ψ : ℝ → ℝ := fun θ =>
    (∫ p, F θ p ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))) -
      L ^ 2 * Real.cos θ
  have hψ_d : ∀ θ, HasDerivAt ψ
      ((∫ p, f p.1 * ⟪grad (Real.cos θ • p.1 + Real.sin θ • p.2),
        (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))) +
        L ^ 2 * Real.sin θ) θ := fun θ => by
    convert (hphi_d θ).sub ((Real.hasDerivAt_cos θ).const_mul (L ^ 2)) using 1
    ring
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := div_nonneg Real.pi_nonneg zero_le_two
  have hineq := monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
    (fun θ _ => (hψ_d θ).continuousAt.continuousWithinAt)
    (fun θ _ => (hψ_d θ).differentiableAt.differentiableWithinAt)
    (fun θ hθ => by
      rw [(hψ_d θ).deriv]
      linarith only [poincare_deriv_ge hL hf hgrad_cont hbd (interior_subset hθ)])
    (Set.left_mem_Icc.2 hpi2) (Set.right_mem_Icc.2 hpi2) hpi2
  simp only [ψ, Real.cos_zero, mul_one, Real.cos_pi_div_two, mul_zero, sub_zero] at hineq
  have hphi0 : ∫ p, F 0 p ∂((stdGaussian (EuclideanSpace ℝ ι)).prod
      (stdGaussian (EuclideanSpace ℝ ι))) = ∫ x, f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
    have : F 0 = fun p => f p.1 ^ 2 := funext fun p => by
      simp only [F, Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero, sq]
    rw [this, integral_prod _ (by rw [← this]; exact hF_int 0)]
    simp only [integral_const, probReal_univ, one_smul]
  have hphipi2 : ∫ p, F (Real.pi / 2) p ∂((stdGaussian (EuclideanSpace ℝ ι)).prod
      (stdGaussian (EuclideanSpace ℝ ι))) = (∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 := by
    have : F (Real.pi / 2) = fun p => f p.1 * f p.2 := funext fun p => by
      simp only [F, Real.cos_pi_div_two, zero_smul, Real.sin_pi_div_two, one_smul, zero_add]
    rw [this, integral_prod_mul, sq]
  set m := ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)
  have hvar : ∫ x, (f x - m) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      (∫ x, f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) - m ^ 2 := by
    have : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - (2 * m) * f x + m ^ 2 :=
      funext fun _ => by ring
    have hsub_i : Integrable (fun x => f x ^ 2 - (2 * m) * f x)
        (stdGaussian (EuclideanSpace ℝ ι)) := hf2_int.sub (hf_int.const_mul (2 * m))
    rw [this, integral_add hsub_i (integrable_const (m ^ 2)),
      integral_sub hf2_int (hf_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    ring
  rw [hvar]
  linarith only [hineq, hphi0, hphipi2]

private theorem continuous_sup'_inner {α ι : Type*} [Fintype ι]
    {S : Finset α} (hS : S.Nonempty) (v : α → EuclideanSpace ℝ ι) :
    Continuous (fun z : EuclideanSpace ℝ ι => S.sup' hS (fun w => ⟪v w, z⟫)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [sup'_singleton] using (continuous_const.inner continuous_id :
      Continuous fun z : EuclideanSpace ℝ ι => ⟪v a, z⟫)
  | cons a s ha hs ih =>
    have : (fun z : EuclideanSpace ℝ ι => (s.cons a ha).sup' (cons_nonempty ha)
        (fun w => ⟪v w, z⟫)) = fun z => max ⟪v a, z⟫ (s.sup' hs (fun w => ⟪v w, z⟫)) :=
      funext fun z => sup'_cons hs _
    rw [this]; exact (continuous_const.inner continuous_id).max ih

private theorem sup'_inner_abs_le {α ι : Type*} [Fintype ι]
    {S : Finset α} (hS : S.Nonempty) (v : α → EuclideanSpace ℝ ι) {L : ℝ}
    (hv : ∀ w ∈ S, ‖v w‖ ≤ L) (z : EuclideanSpace ℝ ι) :
    |S.sup' hS (fun w => ⟪v w, z⟫)| ≤ L * ‖z‖ := by
  obtain ⟨w, hw, hmax⟩ := exists_mem_eq_sup' hS (fun w => ⟪v w, z⟫)
  rw [hmax]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hv w hw) (norm_nonneg z))

private theorem logSumExp_hasFDerivAt_and_bound {α ι : Type*} [Fintype ι]
    {S : Finset α} (hS : S.Nonempty) (v : α → EuclideanSpace ℝ ι) {L β : ℝ}
    (hv : ∀ w ∈ S, ‖v w‖ ≤ L) (hβ : 0 < β) :
    let Z : EuclideanSpace ℝ ι → ℝ := fun x => ∑ w ∈ S, Real.exp (β * ⟪v w, x⟫)
    let f : EuclideanSpace ℝ ι → ℝ := fun x => β⁻¹ * Real.log (Z x)
    let grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      fun x => ∑ w ∈ S, (Real.exp (β * ⟪v w, x⟫) / Z x) • v w
    (∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧ Continuous grad ∧ (∀ x, ‖grad x‖ ≤ L) ∧
      ∀ z, 0 ≤ f z - S.sup' hS (fun w => ⟪v w, z⟫) ∧
        f z - S.sup' hS (fun w => ⟪v w, z⟫) ≤ Real.log S.card / β := by
  intro Z f grad
  have hZ_pos : ∀ x, 0 < Z x := fun x => sum_pos (fun _ _ => Real.exp_pos _) hS
  have hf_d : ∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x := fun x => by
    have hterm : ∀ w ∈ S, HasFDerivAt (fun y : EuclideanSpace ℝ ι => Real.exp (β * ⟪v w, y⟫))
        ((Real.exp (β * ⟪v w, x⟫) * β) • innerSL ℝ (v w)) x := fun w _ => by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι => β * ⟪v w, y⟫)
          (β • innerSL ℝ (v w)) x := (innerSL ℝ (v w)).hasFDerivAt.const_mul β
      have h2 := h1.exp
      rwa [smul_smul] at h2
    convert ((HasFDerivAt.fun_sum hterm).log (hZ_pos x).ne').const_mul β⁻¹ using 1
    ext u
    simp only [grad, FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply,
      Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, sum_inner, real_inner_smul_left, mul_sum]
    exact sum_congr rfl fun w _ => by
      dsimp only [Z]
      field_simp [hβ.ne', (hZ_pos x).ne']
  have hZ_cont : Continuous Z := continuous_finsetSum S fun _ _ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id))
  have hgrad_cont : Continuous grad := continuous_finsetSum S fun _ _ =>
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.inner continuous_id))).div hZ_cont
      fun x => (hZ_pos x).ne').smul continuous_const
  have hgrad_bd : ∀ x, ‖grad x‖ ≤ L := fun x =>
    calc ‖grad x‖ ≤ ∑ w ∈ S, ‖(Real.exp (β * ⟪v w, x⟫) / Z x) • v w‖ := norm_sum_le _ _
      _ ≤ ∑ w ∈ S, (Real.exp (β * ⟪v w, x⟫) / Z x) * L := sum_le_sum fun w hw => by
          have hp : 0 < Real.exp (β * ⟪v w, x⟫) / Z x := div_pos (Real.exp_pos _) (hZ_pos x)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
          exact mul_le_mul_of_nonneg_left (hv w hw) hp.le
      _ = L := by rw [← sum_mul, ← sum_div, div_self (hZ_pos x).ne', one_mul]
  refine ⟨hf_d, hgrad_cont, hgrad_bd, fun z => ?_⟩
  obtain ⟨w₀, hw₀, hmax⟩ := exists_mem_eq_sup' hS (fun w => ⟪v w, z⟫)
  have hlo : S.sup' hS (fun w => ⟪v w, z⟫) ≤ f z := by
    have h1 := Real.log_le_log (Real.exp_pos _)
      (single_le_sum (f := fun w => Real.exp (β * ⟪v w, z⟫))
        (fun _ _ => (Real.exp_pos _).le) hw₀)
    rw [Real.log_exp] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hβ).le
    rw [inv_mul_cancel_left₀ hβ.ne'] at h2
    exact hmax.trans_le h2
  have hhi : f z - S.sup' hS (fun w => ⟪v w, z⟫) ≤ Real.log S.card / β := by
    set Fz := S.sup' hS (fun w => ⟪v w, z⟫)
    have hle : Z z ≤ (S.card : ℝ) * Real.exp (β * Fz) :=
      calc Z z ≤ ∑ _w ∈ S, Real.exp (β * Fz) := sum_le_sum fun w hw =>
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_sup' (fun w => ⟪v w, z⟫) hw) hβ.le)
        _ = (S.card : ℝ) * Real.exp (β * Fz) := by rw [sum_const, nsmul_eq_mul]
    have h2 := Real.log_le_log (hZ_pos z) hle
    rw [Real.log_mul (Nat.cast_pos.2 hS.card_pos).ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hβ).le
    rw [mul_add, inv_mul_cancel_left₀ hβ.ne'] at h3
    dsimp only [f]
    rw [div_eq_inv_mul]
    linarith only [h3]
  exact ⟨sub_nonneg.2 hlo, hhi⟩

private theorem variance_le_of_uniform_approx {ι : Type*} [Fintype ι]
    {F f : EuclideanSpace ℝ ι → ℝ} {L e : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e)
    (hFc : Continuous F) (hFlin : ∀ z, |F z| ≤ 0 + L * ‖z‖)
    (hfc : Continuous f) (hflin : ∀ z, |f z| ≤ |f 0| + L * ‖z‖)
    (hvar_f : ∫ z, (f z - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ ι) ≤ L ^ 2)
    (hbr : ∀ z, 0 ≤ f z - F z ∧ f z - F z ≤ e) :
    ∫ z, (F z - ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ ι) ≤ (L + e) ^ 2 := by
  set m := ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ ι)
  set mβ := ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)
  have hF_int := integrable_of_linear_growth hFc hFlin
  have hf_sub : Integrable (fun z => f z - mβ) (stdGaussian (EuclideanSpace ℝ ι)) :=
    (integrable_of_linear_growth hfc hflin).sub (integrable_const _)
  have hf_sub2 : Integrable (fun z => (f z - mβ) ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) :=
    integrable_sq_of_linear_growth (A := |f 0| + |mβ|) (B := L)
      (hfc.sub continuous_const) fun z => by
      linarith only [hflin z, abs_sub (f z) mβ]
  have hF_sub2 : ∀ c : ℝ,
      Integrable (fun z => (F z - c) ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) := fun c =>
    integrable_sq_of_linear_growth (A := |c|) (B := L) (hFc.sub continuous_const) fun z => by
      linarith only [hFlin z, abs_sub (F z) c]
  have hmin : ∫ z, (F z - m) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      ∫ z, (F z - mβ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
    have hexp : (fun z => (F z - mβ) ^ 2) =
        fun z => (F z - m) ^ 2 + (2 * (m - mβ)) * (F z - m) + (m - mβ) ^ 2 :=
      funext fun _ => by ring
    have h0 : ∫ z, (F z - m) ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
      rw [integral_sub hF_int (integrable_const m), integral_const, probReal_univ, one_smul,
        sub_self]
    have hlin_m : Integrable (fun z => (2 * (m - mβ)) * (F z - m))
        (stdGaussian (EuclideanSpace ℝ ι)) := (hF_int.sub (integrable_const m)).const_mul _
    rw [hexp, integral_add (f := fun z => (F z - m) ^ 2 + (2 * (m - mβ)) * (F z - m))
        ((hF_sub2 m).add hlin_m) (integrable_const ((m - mβ) ^ 2)),
      integral_add (hF_sub2 m) hlin_m, integral_const_mul, h0, mul_zero,
      add_zero, integral_const, probReal_univ, one_smul]
    nlinarith only [sq_nonneg (m - mβ)]
  have habs : ∫ z, |f z - mβ| ∂stdGaussian (EuclideanSpace ℝ ι) ≤ L := by
    have hj := (convexOn_pow 2).map_integral_le (μ := stdGaussian (EuclideanSpace ℝ ι))
      (continuous_pow 2).continuousOn isClosed_Ici
      (ae_of_all _ fun z => abs_nonneg (f z - mβ)) hf_sub.norm
      (by simpa only [Function.comp_def, sq_abs] using hf_sub2)
    have hsq : (∫ z, |f z - mβ| ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 ≤
        ∫ z, (f z - mβ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
      simpa only [Function.comp_def, sq_abs] using hj
    have hnn : 0 ≤ ∫ z, |f z - mβ| ∂stdGaussian (EuclideanSpace ℝ ι) :=
      integral_nonneg fun z => abs_nonneg (f z - mβ)
    nlinarith only [hsq, hvar_f, hL, hnn]
  have hmul_abs : Integrable (fun z => (2 * e) * |f z - mβ|)
      (stdGaussian (EuclideanSpace ℝ ι)) := hf_sub.abs.const_mul (2 * e)
  calc ∫ z, (F z - m) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)
      ≤ ∫ z, (F z - mβ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := hmin
    _ ≤ ∫ z, ((f z - mβ) ^ 2 + (2 * e) * |f z - mβ| + e ^ 2)
          ∂stdGaussian (EuclideanSpace ℝ ι) :=
        integral_mono (hF_sub2 mβ)
          ((hf_sub2.add hmul_abs).add (integrable_const (e ^ 2))) fun z => by
          obtain ⟨h0, h1⟩ := hbr z
          have hd : F z - mβ = (f z - mβ) - (f z - F z) := by ring
          rw [hd]
          nlinarith only [h0, h1, neg_abs_le (f z - mβ), le_abs_self (f z - mβ)]
    _ = (∫ z, (f z - mβ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) +
          (2 * e) * (∫ z, |f z - mβ| ∂stdGaussian (EuclideanSpace ℝ ι)) + e ^ 2 := by
        rw [integral_add (f := fun z => (f z - mβ) ^ 2 + (2 * e) * |f z - mβ|)
            (hf_sub2.add hmul_abs) (integrable_const (e ^ 2)),
          integral_add hf_sub2 hmul_abs, integral_const_mul, integral_const,
          probReal_univ, one_smul]
    _ ≤ (L + e) ^ 2 := by nlinarith only [hvar_f, habs, he]

/-- **Smooth-max `L²` Gaussian Poincaré inequality:** for any nonempty finite set `S` and vectors
`v : α → EuclideanSpace ℝ ι` with `∀ w ∈ S, ‖v w‖ ≤ L` (`0 ≤ L`), the finite linear maximum
`F z := S.sup' hS (fun w => ⟪v w, z⟫)` satisfies `Var(F) ≤ L ^ 2` under `stdGaussian`. -/
theorem integral_sub_mean_sq_sup'_inner_le {α ι : Type*} [Fintype ι]
    {S : Finset α} (hS : S.Nonempty) (v : α → EuclideanSpace ℝ ι) {L : ℝ} (hL : 0 ≤ L)
    (hv : ∀ w ∈ S, ‖v w‖ ≤ L) :
    ∫ z, (S.sup' hS (fun w => ⟪v w, z⟫) -
        ∫ y, S.sup' hS (fun w => ⟪v w, y⟫) ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ ι) ≤ L ^ 2 := by
  let F : EuclideanSpace ℝ ι → ℝ := fun z => S.sup' hS (fun w => ⟪v w, z⟫)
  set m : ℝ := ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ ι)
  have hF_lin : ∀ z, |F z| ≤ 0 + L * ‖z‖ := fun z => by
    rw [zero_add]
    exact sup'_inner_abs_le hS v hv z
  have hbeta : ∀ β : ℝ, 0 < β →
      ∫ z, (F z - m) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤ (L + Real.log S.card / β) ^ 2 := by
    intro β hβ
    obtain ⟨hf_d, hgrad_cont, hgrad_bd, hbr⟩ := logSumExp_hasFDerivAt_and_bound hS v hv hβ
    exact variance_le_of_uniform_approx hL (div_nonneg (Real.log_natCast_nonneg S.card) hβ.le)
      (continuous_sup'_inner hS v) hF_lin
      (continuous_iff_continuousAt.2 fun x => (hf_d x).continuousAt)
      (linear_growth_of_hasFDerivAt hf_d hgrad_bd)
      (integral_sub_mean_sq_le_of_hasFDerivAt_stdGaussian hL hf_d hgrad_cont hgrad_bd) hbr
  by_contra hlt
  push Not at hlt
  set d := (∫ z, (F z - m) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) - L ^ 2
  have hd : 0 < d := sub_pos.2 hlt
  set c := Real.log S.card
  have hc : 0 ≤ c := Real.log_natCast_nonneg S.card
  set β : ℝ := (2 * L + 2) * (c + 1) / d + (c + 1)
  have hβ : 0 < β := by positivity
  have he1 : c / β < 1 := (div_lt_one hβ).2 <| by
    have hpos : 0 < (2 * L + 2) * (c + 1) / d := by positivity
    linarith only [hpos]
  have he2 : c / β * (2 * L + 1) < d := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hβ]
    have hdb : d * β = (2 * L + 2) * (c + 1) + d * (c + 1) := by
      dsimp only [β]
      rw [mul_add, mul_div_cancel₀ _ hd.ne']
    have hpos : 0 < d * (c + 1) := by positivity
    nlinarith only [hdb, hpos, hL, hc]
  nlinarith only [hbeta β hβ, he1, he2, div_nonneg hc hβ.le]

/-! ### 4. Gaussian finite-maximum expectation upper bound -/

/-- **Gaussian maximum expectation bound:** for any nonempty finite set `S` and vectors
`v : α → EuclideanSpace ℝ ι` with `∀ w ∈ S, ‖v w‖ ^ 2 ≤ R` (`0 ≤ R`),
`E[max_{w ∈ S} ⟪v w, z⟫] ≤ √(2 * R * log |S|)`. -/
theorem integral_sup'_inner_stdGaussian_le {α ι : Type*} [Fintype ι]
    {S : Finset α} (hS : S.Nonempty) (v : α → EuclideanSpace ℝ ι) {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ w ∈ S, ‖v w‖ ^ 2 ≤ R) :
    ∫ z, S.sup' hS (fun w => ⟪v w, z⟫) ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      Real.sqrt (2 * R * Real.log S.card) := by
  have hL : ∀ w ∈ S, ‖v w‖ ≤ Real.sqrt R := fun w hw => by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hv w hw)
  have hF_int : Integrable (fun z : EuclideanSpace ℝ ι => S.sup' hS (fun w => ⟪v w, z⟫))
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    integrable_of_linear_growth (continuous_sup'_inner hS v) fun z => by
      rw [zero_add]; exact sup'_inner_abs_le hS v hL z
  rcases hR.eq_or_lt with rfl | hRpos
  · have h0 : (fun z : EuclideanSpace ℝ ι => S.sup' hS (fun w => ⟪v w, z⟫)) = fun _ => 0 :=
      funext fun z => abs_nonpos_iff.1 (by
        simpa only [Real.sqrt_zero, zero_mul] using sup'_inner_abs_le hS v hL z)
    rw [h0, integral_zero, mul_zero, zero_mul, Real.sqrt_zero]
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hS.card_pos) with hcard1 | hcard2
    · obtain ⟨w₀, rfl⟩ := card_eq_one.1 hcard1.symm
      have hint0 : ∫ z, ⟪v w₀, z⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
        have h1 := integral_map (μ := stdGaussian (EuclideanSpace ℝ ι))
          (φ := fun z : EuclideanSpace ℝ ι => ⟪v w₀, z⟫)
          (f := fun t : ℝ => t)
          (continuous_const.inner continuous_id).aemeasurable
          continuous_id.aestronglyMeasurable
        rw [stdGaussian_map_inner (v w₀), integral_id_gaussianReal] at h1
        exact h1.symm
      simpa only [sup'_singleton, hint0] using Real.sqrt_nonneg _
    · have hlog_pos : 0 < Real.log S.card := Real.log_pos (by exact_mod_cast hcard2)
      set t : ℝ := Real.sqrt (2 * Real.log S.card / R)
      have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
      have hexp_int : ∀ w : α,
          Integrable (fun z : EuclideanSpace ℝ ι => Real.exp (t * ⟪v w, z⟫))
            (stdGaussian (EuclideanSpace ℝ ι)) := fun w => by
        have hm : AEMeasurable (fun z : EuclideanSpace ℝ ι => ⟪v w, z⟫)
            (stdGaussian (EuclideanSpace ℝ ι)) :=
          (continuous_const.inner continuous_id).aemeasurable
        have hc : Continuous fun r : ℝ => Real.exp (t * r) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        have hcomp : Integrable ((fun r : ℝ => Real.exp (t * r)) ∘ fun z => ⟪v w, z⟫)
            (stdGaussian (EuclideanSpace ℝ ι)) :=
          (integrable_map_measure hc.aestronglyMeasurable hm).1
            (by rw [stdGaussian_map_inner]; exact integrable_exp_mul_gaussianReal t)
        exact hcomp
      have hexp_val : ∀ w : α,
          ∫ z, Real.exp (t * ⟪v w, z⟫) ∂stdGaussian (EuclideanSpace ℝ ι) =
            Real.exp (‖v w‖ ^ 2 * t ^ 2 / 2) := fun w => by
        have hlaw : HasLaw (fun z : EuclideanSpace ℝ ι => ⟪v w, z⟫)
            (gaussianReal 0 (‖v w‖₊ ^ 2)) (stdGaussian (EuclideanSpace ℝ ι)) :=
          ⟨(continuous_const.inner continuous_id).aemeasurable, stdGaussian_map_inner (v w)⟩
        simpa only [mgf, zero_mul, zero_add, NNReal.coe_pow, coe_nnNorm] using
          mgf_gaussianReal hlaw t
      have hle_sum : ∀ z : EuclideanSpace ℝ ι,
          Real.exp (t * S.sup' hS (fun w => ⟪v w, z⟫)) ≤ ∑ w ∈ S, Real.exp (t * ⟪v w, z⟫) :=
        fun z => by
          obtain ⟨w₀, hw₀, hmax⟩ := exists_mem_eq_sup' hS (fun w => ⟪v w, z⟫)
          rw [hmax]
          exact single_le_sum (f := fun w => Real.exp (t * ⟪v w, z⟫))
            (fun _ _ => (Real.exp_pos _).le) hw₀
      have hexpF : Integrable
          (fun z : EuclideanSpace ℝ ι => Real.exp (t * S.sup' hS (fun w => ⟪v w, z⟫)))
          (stdGaussian (EuclideanSpace ℝ ι)) :=
        (integrable_finsetSum S fun w _ => hexp_int w).mono'
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_sup'_inner hS v))).aestronglyMeasurable
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hle_sum z)
      have hj := convexOn_exp.map_integral_le (μ := stdGaussian (EuclideanSpace ℝ ι))
        Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ => Set.mem_univ _) (hF_int.const_mul t) hexpF
      simp only [integral_const_mul] at hj
      have hup : ∫ z, Real.exp (t * S.sup' hS (fun w => ⟪v w, z⟫))
          ∂stdGaussian (EuclideanSpace ℝ ι) ≤ (S.card : ℝ) * Real.exp (R * t ^ 2 / 2) :=
        calc _ ≤ ∫ z, ∑ w ∈ S, Real.exp (t * ⟪v w, z⟫) ∂stdGaussian (EuclideanSpace ℝ ι) :=
              integral_mono hexpF (integrable_finsetSum S fun w _ => hexp_int w) hle_sum
          _ = ∑ w ∈ S, ∫ z, Real.exp (t * ⟪v w, z⟫) ∂stdGaussian (EuclideanSpace ℝ ι) :=
              integral_finsetSum S fun w _ => hexp_int w
          _ ≤ ∑ _w ∈ S, Real.exp (R * t ^ 2 / 2) := sum_le_sum fun w hw => by
              rw [hexp_val w]
              exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hv w hw) (sq_nonneg t)) zero_le_two)
          _ = (S.card : ℝ) * Real.exp (R * t ^ 2 / 2) := by rw [sum_const, nsmul_eq_mul]
      have hlog := Real.log_le_log (Real.exp_pos _) (hj.trans hup)
      rw [Real.log_exp, Real.log_mul (Nat.cast_pos.2 hS.card_pos).ne' (Real.exp_pos _).ne',
        Real.log_exp] at hlog
      have htsq : t ^ 2 = 2 * Real.log S.card / R := Real.sq_sqrt (by positivity)
      have h2l : Real.log S.card + R * t ^ 2 / 2 = 2 * Real.log S.card := by
        rw [htsq]; field_simp [hRpos.ne']; ring
      rw [h2l] at hlog
      refine ((le_div_iff₀' ht_pos).2 hlog).trans_eq ?_
      have hsq : (2 * Real.log S.card / t) ^ 2 = 2 * R * Real.log S.card := by
        rw [div_pow, htsq]; field_simp [hRpos.ne', hlog_pos.ne']
      rw [← hsq, Real.sqrt_sq (by positivity)]

/-! ### 5. Core Lemma 1: `ℓ₂²` Gaussian-width matching-cover lower bound -/

/-- Cauchy–Schwarz step bounding `∑ v, E[1_{v ∈ V_M(z)} |f_{v,r}(sgn z) - g_r(v)|]`. -/
private theorem sum_ind_abs_sub_le {V ι : Type*} [Fintype V] [Fintype ι]
    {E_set : V → Set (EuclideanSpace ℝ ι)} (hEm : ∀ v, MeasurableSet (E_set v))
    {f : V → EuclideanSpace ℝ ι → ℝ} (hf_c : ∀ v, Continuous (f v))
    {R : ℝ} (_hR : 0 ≤ R) (hflin : ∀ v z, |f v z| ≤ R * ‖z‖)
    {varB mass : ℝ} (hmass : 0 < mass)
    (hmass_eq : ∑ v : V, ∫ z, Set.indicator (E_set v) (fun _ => (1 : ℝ)) z
      ∂stdGaussian (EuclideanSpace ℝ ι) = mass)
    (hvar : ∀ v : V, ∫ z, (f v z - ∫ y, f v y ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ ι) ≤ varB)
    {sgn : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hsgn : MeasurePreserving sgn (stdGaussian (EuclideanSpace ℝ ι))
      (stdGaussian (EuclideanSpace ℝ ι))) :
    ∑ v : V, ∫ z, Set.indicator (E_set v) (fun _ => (1 : ℝ)) z *
        |f v (sgn z) - ∫ y, f v y ∂stdGaussian (EuclideanSpace ℝ ι)|
        ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      Real.sqrt (mass * ((Fintype.card V : ℝ) * varB)) := by
  let g : V → ℝ := fun v => ∫ y, f v y ∂stdGaussian (EuclideanSpace ℝ ι)
  let ind : V → EuclideanSpace ℝ ι → ℝ := fun v => Set.indicator (E_set v) fun _ => (1 : ℝ)
  have hind_int : ∀ v, Integrable (ind v) (stdGaussian (EuclideanSpace ℝ ι)) :=
    fun v => (integrable_const 1).indicator (hEm v)
  have hf_int : ∀ v, Integrable (f v) (stdGaussian (EuclideanSpace ℝ ι)) := fun v =>
    integrable_of_linear_growth (hf_c v) fun z => by rw [zero_add]; exact hflin v z
  have hsq_int : ∀ v, Integrable (fun z => (f v (sgn z) - g v) ^ 2)
      (stdGaussian (EuclideanSpace ℝ ι)) := fun v =>
    hsgn.integrable_comp_of_integrable <|
      integrable_sq_of_linear_growth (A := |g v|) (B := R)
        ((hf_c v).sub continuous_const) fun z => by
        change |f v z - g v| ≤ |g v| + R * ‖z‖
        have h1 := hflin v z
        have h2 := abs_sub (f v z) (g v)
        linarith only [h1, h2]
  have hprod_int : ∀ v, Integrable (fun z => ind v z * |f v (sgn z) - g v|)
      (stdGaussian (EuclideanSpace ℝ ι)) := fun v =>
    ((hsgn.integrable_comp_of_integrable (hf_int v)).sub (integrable_const (g v))).abs.mono'
      ((measurable_const.indicator (hEm v)).mul
        (continuous_abs.measurable.comp
          (((hf_c v).measurable.comp hsgn.measurable).sub measurable_const))).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_abs]
        change |ind v z| * |f v (sgn z) - g v| ≤ |f v (sgn z) - g v|
        by_cases h : z ∈ E_set v
        · simp only [ind, Set.indicator_of_mem h, abs_one, one_mul, le_rfl]
        · simp only [ind, Set.indicator_of_notMem h, abs_zero, zero_mul, abs_nonneg])
  have hvar_sum : ∑ v : V, ∫ z, (f v (sgn z) - g v) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      (Fintype.card V : ℝ) * varB :=
    calc _ ≤ ∑ _v : V, varB := sum_le_sum fun v _ => by
            have hce : ∫ z, (f v (sgn z) - g v) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
                ∫ z, (f v z - g v) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) :=
              integral_comp_mp hsgn (g := fun z => (f v z - g v) ^ 2)
                (((hf_c v).sub continuous_const).pow 2).aestronglyMeasurable
            rw [hce]; exact hvar v
      _ = (Fintype.card V : ℝ) * varB := by rw [sum_const, card_univ, nsmul_eq_mul]
  set S := ∑ v : V, ∫ z, ind v z * |f v (sgn z) - g v| ∂stdGaussian (EuclideanSpace ℝ ι)
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * mass - 2 * t * S + (Fintype.card V : ℝ) * varB := fun t => by
    have hnn : 0 ≤ ∑ v : V, (t ^ 2 * ∫ z, ind v z ∂stdGaussian (EuclideanSpace ℝ ι) -
        2 * t * ∫ z, ind v z * |f v (sgn z) - g v| ∂stdGaussian (EuclideanSpace ℝ ι) +
        ∫ z, (f v (sgn z) - g v) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) :=
      sum_nonneg fun v _ => by
        have h0 : 0 ≤ ∫ z, (t * ind v z - |f v (sgn z) - g v|) ^ 2
            ∂stdGaussian (EuclideanSpace ℝ ι) := integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun z => (t * ind v z - |f v (sgn z) - g v|) ^ 2) =
            fun z => t ^ 2 * ind v z - (2 * t) * (ind v z * |f v (sgn z) - g v|) +
              (f v (sgn z) - g v) ^ 2 := funext fun z => by
          have hi2 : ind v z ^ 2 = ind v z := by
            by_cases h : z ∈ E_set v
            · simp only [ind, Set.indicator_of_mem h, one_pow]
            · simp only [ind, Set.indicator_of_notMem h, zero_pow (by decide : 2 ≠ 0)]
          linear_combination t ^ 2 * hi2 + sq_abs (f v (sgn z) - g v)
        have hsubi : Integrable
            (fun z => t ^ 2 * ind v z - (2 * t) * (ind v z * |f v (sgn z) - g v|))
            (stdGaussian (EuclideanSpace ℝ ι)) :=
          ((hind_int v).const_mul (t ^ 2)).sub ((hprod_int v).const_mul (2 * t))
        rw [hexp, integral_add hsubi (hsq_int v),
          integral_sub ((hind_int v).const_mul (t ^ 2)) ((hprod_int v).const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at h0
        exact h0
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hnn
    rw [hmass_eq] at hnn
    linarith only [hnn, hvar_sum]
  have hS2 : S ^ 2 ≤ mass * ((Fintype.card V : ℝ) * varB) := by
    have hm := mul_nonneg (hq (S / mass)) hmass.le
    have ha : (S / mass) ^ 2 * mass * mass - 2 * (S / mass) * S * mass = -S ^ 2 := by
      field_simp [hmass.ne']; ring
    nlinarith only [hm, ha]
  have hnn : 0 ≤ mass * ((Fintype.card V : ℝ) * varB) := le_trans (sq_nonneg S) hS2
  exact le_of_sq_le_sq (by rwa [Real.sq_sqrt hnn]) (Real.sqrt_nonneg _)

private theorem matchingCover_meas_and_sum {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (M : EuclideanSpace ℝ ι → Finset (V × V))
    (hdisj : ∀ z, IsVertexDisjointMatching (M z))
    (hmeas : ∀ p : V × V, MeasurableSet {z | p ∈ M z}) :
    Integrable (fun z => ((M z).card : ℝ)) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    (∀ v : V, MeasurableSet {z | v ∈ matchedVertices (M z)}) ∧
    ∑ v : V, ∫ z, Set.indicator {z | v ∈ matchedVertices (M z)} (fun _ => (1 : ℝ)) z
      ∂stdGaussian (EuclideanSpace ℝ ι) =
      2 * ∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  have hcard_int : Integrable (fun z => ((M z).card : ℝ)) (stdGaussian (EuclideanSpace ℝ ι)) := by
    have hcm : Measurable (fun z => ((M z).card : ℝ)) := by
      have : (fun z => ((M z).card : ℝ)) =
          fun z => ∑ p : V × V, Set.indicator {z | p ∈ M z} (fun _ => (1 : ℝ)) z :=
        funext fun z => by
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, sum_boole]
          exact congrArg (fun s : Finset (V × V) => (s.card : ℝ))
            (Finset.ext fun _ => by simp only [mem_filter, mem_univ, true_and])
      rw [this]
      exact Finset.measurable_sum univ fun p _ => measurable_const.indicator (hmeas p)
    exact (integrable_const (Fintype.card (V × V) : ℝ)).mono' hcm.aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast card_le_univ (M z))
  have hv_meas : ∀ v : V, MeasurableSet {z | v ∈ matchedVertices (M z)} := fun v => by
    have : {z | v ∈ matchedVertices (M z)} =
        ⋃ p ∈ univ.filter (fun p : V × V => v = p.1 ∨ v = p.2), {z | p ∈ M z} :=
      Set.ext fun z => by
        simp only [Set.mem_ofPred_eq, mem_matchedVertices_iff, Set.mem_iUnion, mem_filter,
          mem_univ, true_and, exists_prop]
        exact ⟨fun ⟨p, hp, h⟩ => ⟨p, h, hp⟩, fun ⟨p, h, hp⟩ => ⟨p, hp, h⟩⟩
    rw [this]
    exact Finset.measurableSet_biUnion _ fun p _ => hmeas p
  refine ⟨hcard_int, hv_meas, ?_⟩
  rw [← integral_finsetSum univ fun v _ => (integrable_const 1).indicator (hv_meas v)]
  have hpt : (fun z => ∑ v : V,
      Set.indicator {z | v ∈ matchedVertices (M z)} (fun _ => (1 : ℝ)) z) =
      fun z => 2 * ((M z).card : ℝ) := funext fun z => by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, sum_boole]
    have hf : (univ.filter fun v => v ∈ matchedVertices (M z)) = matchedVertices (M z) :=
      Finset.ext fun _ => by simp only [mem_filter, mem_univ, true_and]
    rw [hf, card_matchedVertices (hdisj z), Nat.cast_mul, Nat.cast_ofNat]
  rw [hpt, integral_const_mul]

private theorem matchingCover_ball_step_pointwise {V ι : Type*} [Fintype V] [Fintype ι]
    (y : V → EuclideanSpace ℝ ι)
    (htri : ∀ i j k : V, ‖y i - y k‖ ^ 2 ≤ ‖y i - y j‖ ^ 2 + ‖y j - y k‖ ^ 2)
    {σ Δ : ℝ} (hΔ : 0 < Δ)
    (M : EuclideanSpace ℝ ι → Finset (V × V))
    (hdisj : ∀ z, IsVertexDisjointMatching (M z))
    (hproj : ∀ z, ∀ p ∈ M z, σ ≤ ⟪y p.1 - y p.2, z⟫)
    (hdist : ∀ z, ∀ p ∈ M z, ‖y p.1 - y p.2‖ ^ 2 ≤ Δ)
    (r : ℕ) (g : V → ℝ) (z : EuclideanSpace ℝ ι) :
    letI := Classical.decEq V
    let B : V → ℕ → Finset V := fun v s =>
      univ.filter fun w => ‖y v - y w‖ ^ 2 ≤ (s : ℝ) * Δ
    have hB_ne : ∀ v s, (B v s).Nonempty := fun v s => ⟨v, by
      simp only [B, mem_filter, mem_univ, true_and, sub_self, norm_zero, sq, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg s) hΔ.le⟩
    let f : V → ℕ → EuclideanSpace ℝ ι → ℝ :=
      fun v s w => (B v s).sup' (hB_ne v s) fun u => ⟪y v - y u, w⟫
    let ind : V → EuclideanSpace ℝ ι → ℝ :=
      fun v => Set.indicator {w | v ∈ matchedVertices (M w)} fun _ => (1 : ℝ)
    2 * σ * ((M z).card : ℝ) -
      ∑ v : V, (ind v z * |f v r z - g v| + ind v z * |f v r (-z) - g v|) ≤
      ∑ v : V, ((f v (r + 1) z - f v r z) + (f v (r + 1) (-z) - f v r (-z))) := by
  classical
  intro B hB_ne f ind
  have hf_mono : ∀ v s w, 0 ≤ f v (s + 1) w - f v s w := fun v s w =>
    sub_nonneg.2 (sup'_mono _ (fun u hu => by
      simp only [B, mem_filter, mem_univ, true_and, Nat.cast_add, Nat.cast_one] at hu ⊢
      linarith only [hu, hΔ]) (hB_ne v s))
  have hf_step : ∀ w (i j : V), σ ≤ ⟪y i - y j, w⟫ → ‖y i - y j‖ ^ 2 ≤ Δ →
      σ + f j r w ≤ f i (r + 1) w := fun w i j hp hd => by
    obtain ⟨u, hu, hmax⟩ := exists_mem_eq_sup' (hB_ne j r) fun u => ⟪y j - y u, w⟫
    have hu' : u ∈ B i (r + 1) := by
      simp only [B, mem_filter, mem_univ, true_and, Nat.cast_add, Nat.cast_one] at hu ⊢
      linarith only [htri i j u, hd, hu]
    have hdec : ⟪y i - y u, w⟫ = ⟪y i - y j, w⟫ + ⟪y j - y u, w⟫ := by
      have : y i - y u = (y i - y j) + (y j - y u) := by abel
      rw [this, inner_add_left]
    have hle : ⟪y i - y u, w⟫ ≤ f i (r + 1) w := le_sup' (fun u => ⟪y i - y u, w⟫) hu'
    change σ + (B j r).sup' _ _ ≤ _
    rw [hmax]
    linarith only [hle, hdec, hp]
  let hterm : V → ℝ := fun v => (f v (r + 1) z - f v r z) + (f v (r + 1) (-z) - f v r (-z))
  have hsub : ∑ v ∈ matchedVertices (M z), hterm v ≤ ∑ v : V, hterm v :=
    sum_le_univ_sum_of_nonneg fun v => add_nonneg (hf_mono v r z) (hf_mono v r (-z))
  have herr : ∑ v : V, (ind v z * |f v r z - g v| + ind v z * |f v r (-z) - g v|) =
      ∑ v ∈ matchedVertices (M z), (|f v r z - g v| + |f v r (-z) - g v|) := by
    rw [← sum_filter_add_sum_filter_not univ (fun v => v ∈ matchedVertices (M z))]
    have h0 : ∑ v ∈ univ.filter (fun v => v ∉ matchedVertices (M z)),
        (ind v z * |f v r z - g v| + ind v z * |f v r (-z) - g v|) = 0 := sum_eq_zero fun v hv => by
      simp only [mem_filter, mem_univ, true_and] at hv
      have hnm : z ∉ {w | v ∈ matchedVertices (M w)} := hv
      simp only [ind, Set.indicator_of_notMem hnm, zero_mul, add_zero]
    have hf : univ.filter (fun v => v ∈ matchedVertices (M z)) = matchedVertices (M z) :=
      Finset.ext fun _ => by simp only [mem_filter, mem_univ, true_and]
    rw [h0, add_zero, hf]
    exact sum_congr rfl fun v hv => by
      have hm : z ∈ {w | v ∈ matchedVertices (M w)} := hv
      simp only [ind, Set.indicator_of_mem hm, one_mul]
  have hms := sum_le_sum fun p (hp : p ∈ M z) => show
      2 * σ - ((|f p.1 r z - g p.1| + |f p.1 r (-z) - g p.1|) +
        (|f p.2 r z - g p.2| + |f p.2 r (-z) - g p.2|)) ≤ hterm p.1 + hterm p.2 from by
    have s1 := hf_step z p.1 p.2 (hproj z p hp) (hdist z p hp)
    have hpn : σ ≤ ⟪y p.2 - y p.1, -z⟫ := by
      rw [inner_neg_right, ← inner_neg_left, neg_sub]
      exact hproj z p hp
    have hdn : ‖y p.2 - y p.1‖ ^ 2 ≤ Δ := by
      rw [norm_sub_rev]
      exact hdist z p hp
    have s2 := hf_step (-z) p.2 p.1 hpn hdn
    dsimp only [hterm]
    linarith only [s1, s2, hf_mono p.1 r (-z), hf_mono p.2 r z,
      neg_abs_le (f p.1 r z - g p.1), le_abs_self (f p.1 r z - g p.1),
      neg_abs_le (f p.1 r (-z) - g p.1), le_abs_self (f p.1 r (-z) - g p.1),
      neg_abs_le (f p.2 r z - g p.2), le_abs_self (f p.2 r z - g p.2),
      neg_abs_le (f p.2 r (-z) - g p.2), le_abs_self (f p.2 r (-z) - g p.2)]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← sum_matchedVertices (hdisj z) (fun v => |f v r z - g v| + |f v r (-z) - g v|),
    ← sum_matchedVertices (hdisj z) hterm, ← herr] at hms
  linarith only [hms, hsub]

private theorem matchingCover_G_step_ge {V ι : Type*} [Fintype V] [Fintype ι]
    (hn_pos : 0 < (Fintype.card V : ℝ))
    (y : V → EuclideanSpace ℝ ι)
    (htri : ∀ i j k : V, ‖y i - y k‖ ^ 2 ≤ ‖y i - y j‖ ^ 2 + ‖y j - y k‖ ^ 2)
    {σ Δ : ℝ} (hΔ : 0 < Δ)
    (M : EuclideanSpace ℝ ι → Finset (V × V))
    (hdisj : ∀ z, IsVertexDisjointMatching (M z))
    (hmeas : ∀ p : V × V, MeasurableSet {z | p ∈ M z})
    (hproj : ∀ z, ∀ p ∈ M z, σ ≤ ⟪y p.1 - y p.2, z⟫)
    (hdist : ∀ z, ∀ p ∈ M z, ‖y p.1 - y p.2‖ ^ 2 ≤ Δ)
    (hη'_pos : 0 < (∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι)) / Fintype.card V)
    (r : ℕ) :
    letI := Classical.decEq V
    let B : V → ℕ → Finset V := fun v s =>
      univ.filter fun w => ‖y v - y w‖ ^ 2 ≤ (s : ℝ) * Δ
    have hB_ne : ∀ v s, (B v s).Nonempty := fun v s => ⟨v, by
      simp only [B, mem_filter, mem_univ, true_and, sub_self, norm_zero, sq, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg s) hΔ.le⟩
    let G : ℕ → ℝ := fun s =>
      (∑ v : V, ∫ z, (B v s).sup' (hB_ne v s) (fun w => ⟪y v - y w, z⟫)
        ∂stdGaussian (EuclideanSpace ℝ ι)) / Fintype.card V
    let η' : ℝ := (∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι)) / Fintype.card V
    η' * σ - Real.sqrt (2 * η' * (r : ℝ) * Δ) ≤ G (r + 1) - G r := by
  classical
  intro B hB_ne G η'
  set n : ℝ := (Fintype.card V : ℝ)
  let f : V → ℕ → EuclideanSpace ℝ ι → ℝ :=
    fun v s z => (B v s).sup' (hB_ne v s) fun w => ⟪y v - y w, z⟫
  let g : V → ℕ → ℝ := fun v s => ∫ z, f v s z ∂stdGaussian (EuclideanSpace ℝ ι)
  have hneg_mp := measurePreserving_neg_stdGaussian ι
  have hf_c : ∀ v s, Continuous (f v s) := fun v s => continuous_sup'_inner (hB_ne v s) _
  have hf_bd : ∀ v s, ∀ w ∈ B v s, ‖y v - y w‖ ≤ Real.sqrt ((s : ℝ) * Δ) := fun v s w hw => by
    simp only [B, mem_filter, mem_univ, true_and] at hw
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hw
  have hf_int : ∀ v s, Integrable (f v s) (stdGaussian (EuclideanSpace ℝ ι)) := fun v s =>
    integrable_of_linear_growth (hf_c v s) fun z => by
      rw [zero_add]
      exact sup'_inner_abs_le (hB_ne v s) _ (hf_bd v s) z
  have hf_nint : ∀ v s, Integrable (fun z => f v s (-z)) (stdGaussian (EuclideanSpace ℝ ι)) :=
    fun v s => hneg_mp.integrable_comp_of_integrable (hf_int v s)
  obtain ⟨hcard_int, hv_meas, hind_sum0⟩ := matchingCover_meas_and_sum M hdisj hmeas
  have hc_eq : ∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι) = η' * n :=
    (div_mul_cancel₀ _ hn_pos.ne').symm
  have hind_sum : ∑ v : V, ∫ z, Set.indicator {z | v ∈ matchedVertices (M z)} (fun _ => (1 : ℝ)) z
      ∂stdGaussian (EuclideanSpace ℝ ι) = 2 * η' * n := by rw [hind_sum0, hc_eq, mul_assoc]
  let ind : V → EuclideanSpace ℝ ι → ℝ :=
    fun v => Set.indicator {z | v ∈ matchedVertices (M z)} fun _ => (1 : ℝ)
  let errP : V → EuclideanSpace ℝ ι → ℝ := fun v z => ind v z * |f v r z - g v r|
  let errN : V → EuclideanSpace ℝ ι → ℝ := fun v z => ind v z * |f v r (-z) - g v r|
  have herr_mk : ∀ (v : V) (h : EuclideanSpace ℝ ι → ℝ),
      Continuous h → Integrable h (stdGaussian (EuclideanSpace ℝ ι)) →
      Integrable (fun z => ind v z * |h z - g v r|) (stdGaussian (EuclideanSpace ℝ ι)) :=
    fun v h hc hi => by
      have hm := (measurable_const.indicator (hv_meas v)).mul
        (hc.sub continuous_const).abs.measurable
      exact (hi.sub (integrable_const (g v r))).abs.mono' hm.aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_abs]
          by_cases hm : z ∈ {w | v ∈ matchedVertices (M w)}
          · simp only [ind, Set.indicator_of_mem hm, abs_one, one_mul, le_rfl]
          · simp only [ind, Set.indicator_of_notMem hm, abs_zero, zero_mul, abs_nonneg])
  have herr_int : ∀ v : V,
      Integrable (errP v) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      Integrable (errN v) (stdGaussian (EuclideanSpace ℝ ι)) := fun v =>
    ⟨herr_mk v (f v r) (hf_c v r) (hf_int v r),
      herr_mk v (fun z => f v r (-z)) ((hf_c v r).comp continuous_neg) (hf_nint v r)⟩
  have herr_sum : ∀ v : V, Integrable (fun z => errP v z + errN v z)
      (stdGaussian (EuclideanSpace ℝ ι)) := fun v => (herr_int v).1.add (herr_int v).2
  have hrhs_v : ∀ v : V, Integrable (fun z => (f v (r + 1) z - f v r z) +
      (f v (r + 1) (-z) - f v r (-z))) (stdGaussian (EuclideanSpace ℝ ι)) := fun v =>
    ((hf_int v (r + 1)).sub (hf_int v r)).add ((hf_nint v (r + 1)).sub (hf_nint v r))
  have hLHS2 := integrable_finsetSum univ fun v _ => herr_sum v
  have hint := integral_mono (show Integrable (fun z => 2 * σ * ((M z).card : ℝ) -
      ∑ v : V, (errP v z + errN v z)) (stdGaussian (EuclideanSpace ℝ ι)) from
      (hcard_int.const_mul (2 * σ)).sub hLHS2) (integrable_finsetSum univ fun v _ => hrhs_v v)
    fun z => matchingCover_ball_step_pointwise y htri hΔ M hdisj hproj hdist r (fun v => g v r) z
  rw [integral_sub (hcard_int.const_mul (2 * σ)) hLHS2, integral_const_mul,
    integral_finsetSum univ fun v _ => herr_sum v,
    integral_finsetSum univ fun v _ => hrhs_v v] at hint
  have hvar_bd : ∀ v : V, ∫ z, (f v r z - g v r) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      (r : ℝ) * Δ := fun v => by
    simpa only [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg r) hΔ.le)] using
      integral_sub_mean_sq_sup'_inner_le (hB_ne v r) (fun w => y v - y w)
        (Real.sqrt_nonneg _) (hf_bd v r)
  have hcs : ∀ {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι},
      MeasurePreserving T (stdGaussian (EuclideanSpace ℝ ι)) (stdGaussian (EuclideanSpace ℝ ι)) →
      ∑ v : V, ∫ z, ind v z * |f v r (T z) - g v r| ∂stdGaussian (EuclideanSpace ℝ ι) ≤
        n * Real.sqrt (2 * η' * (r : ℝ) * Δ) := fun hT =>
    (sum_ind_abs_sub_le hv_meas (fun v => hf_c v r) (Real.sqrt_nonneg _)
      (fun v => sup'_inner_abs_le (hB_ne v r) _ (hf_bd v r))
      (mul_pos (mul_pos zero_lt_two hη'_pos) hn_pos) hind_sum hvar_bd hT).trans_eq (by
        rw [show 2 * η' * n * (n * ((r : ℝ) * Δ)) = n ^ 2 * (2 * η' * (r : ℝ) * Δ) by ring,
          Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn_pos.le])
  have hErr : ∑ v : V, ∫ z, (errP v z + errN v z) ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      2 * (n * Real.sqrt (2 * η' * (r : ℝ) * Δ)) := by
    rw [sum_congr rfl fun v _ => integral_add (herr_int v).1 (herr_int v).2, sum_add_distrib]
    dsimp only [errP, errN]
    linarith only [hcs (MeasurePreserving.id _), hcs hneg_mp]
  have hRHS_eq : ∑ v : V, ∫ z,
      ((f v (r + 1) z - f v r z) + (f v (r + 1) (-z) - f v r (-z)))
      ∂stdGaussian (EuclideanSpace ℝ ι) = 2 * n * (G (r + 1) - G r) := by
    have hv : ∀ v : V, ∫ z, ((f v (r + 1) z - f v r z) + (f v (r + 1) (-z) - f v r (-z)))
        ∂stdGaussian (EuclideanSpace ℝ ι) = 2 * (g v (r + 1) - g v r) := fun v => by
      rw [integral_add (f := fun z => f v (r + 1) z - f v r z)
          (g := fun z => f v (r + 1) (-z) - f v r (-z))
          ((hf_int v (r + 1)).sub (hf_int v r)) ((hf_nint v (r + 1)).sub (hf_nint v r)),
        integral_sub (hf_int v (r + 1)) (hf_int v r),
        integral_sub (hf_nint v (r + 1)) (hf_nint v r),
        integral_comp_mp hneg_mp (hf_c v (r + 1)).aestronglyMeasurable,
        integral_comp_mp hneg_mp (hf_c v r).aestronglyMeasurable]
      ring
    simp only [hv, ← mul_sum, sum_sub_distrib, G, g, f]
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
    change _ = 2 * (Fintype.card V : ℝ) * _
    field_simp [hn_ne]
  rw [hRHS_eq, hc_eq] at hint
  nlinarith only [hint, hErr, hn_pos]

/-- **Core Lemma 1 (`ℓ₂²` Gaussian-width matching-cover lower bound)**, after
[AroraRaoVazirani2009; Lee2005], proved via the smooth-max `L²` Gaussian Poincaré inequality,
Cauchy–Schwarz, and MGF maximum bound (no Borell–TIS, Rademacher differentiation, or chaining).

For any finite set `V` of cardinality `n ≥ 3`, points `y : V → EuclideanSpace ℝ ι` obeying the
`ℓ₂²` triangle inequality `‖y i - y k‖ ^ 2 ≤ ‖y i - y j‖ ^ 2 + ‖y j - y k‖ ^ 2`, parameters
`σ > 0`, `Δ > 0`, `η ∈ (0, 1 / 2]`, and Borel-measurable vertex-disjoint ordered matchings
`M : EuclideanSpace ℝ ι → Finset (V × V)` with every `(i, j) ∈ M z` satisfying
`σ ≤ ⟪y i - y j, z⟫` and `‖y i - y j‖ ^ 2 ≤ Δ`, and `η * n ≤ E[|M z|]`, we have
`η * √η * σ ^ 2 / (8 * √(2 * log n)) ≤ Δ`. -/
theorem gaussian_matching_cover_sq_dist_ge {V ι : Type*} [Fintype V] [Fintype ι]
    (hn : 3 ≤ Fintype.card V)
    (y : V → EuclideanSpace ℝ ι)
    (htri : ∀ i j k : V, ‖y i - y k‖ ^ 2 ≤ ‖y i - y j‖ ^ 2 + ‖y j - y k‖ ^ 2)
    {σ Δ η : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (M : EuclideanSpace ℝ ι → Finset (V × V))
    (hdisj : ∀ z, IsVertexDisjointMatching (M z))
    (hmeas : ∀ p : V × V, MeasurableSet {z | p ∈ M z})
    (hproj : ∀ z, ∀ p ∈ M z, σ ≤ ⟪y p.1 - y p.2, z⟫)
    (hdist : ∀ z, ∀ p ∈ M z, ‖y p.1 - y p.2‖ ^ 2 ≤ Δ)
    (hcard : η * (Fintype.card V : ℝ) ≤
      ∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι)) :
    η * Real.sqrt η * σ ^ 2 / (8 * Real.sqrt (2 * Real.log (Fintype.card V))) ≤ Δ := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  have hn3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  have hn_pos : 0 < n := by linarith only [hn3]
  have hlog_gt1 : 1 < Real.log n := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      ((Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le hn3)
  have hlog_pos : 0 < Real.log n := zero_lt_one.trans hlog_gt1
  by_cases htriv : η * σ ^ 2 / 16 < Δ
  · have hsq : Real.sqrt η * Real.sqrt 2 ≤ 1 := by
      rw [← Real.sqrt_mul hη0.le]
      exact (Real.sqrt_le_sqrt (by linarith only [hη1])).trans_eq Real.sqrt_one
    have h1 : η * Real.sqrt η / (8 * Real.sqrt 2) ≤ η / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hsq, Real.mul_self_sqrt zero_le_two, hη0, Real.sqrt_pos.2 zero_lt_two]
    calc η * Real.sqrt η * σ ^ 2 / (8 * Real.sqrt (2 * Real.log n))
        ≤ η * Real.sqrt η * σ ^ 2 / (8 * Real.sqrt 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by
            have hlog2 : (2 : ℝ) ≤ 2 * Real.log n := by linarith only [hlog_gt1]
            linarith only [Real.sqrt_le_sqrt hlog2])
      _ = (η * Real.sqrt η / (8 * Real.sqrt 2)) * σ ^ 2 := by ring
      _ ≤ (η / 16) * σ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg σ)
      _ ≤ Δ := by linarith only [htriv]
  · push Not at htriv
    let B : V → ℕ → Finset V := fun v r => univ.filter fun w => ‖y v - y w‖ ^ 2 ≤ (r : ℝ) * Δ
    have hB_ne : ∀ v r, (B v r).Nonempty := fun v r => ⟨v, by
      simp only [B, mem_filter, mem_univ, true_and, sub_self, norm_zero, sq, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg r) hΔ.le⟩
    let G : ℕ → ℝ := fun r =>
      (∑ v : V, ∫ z, (B v r).sup' (hB_ne v r) (fun w => ⟪y v - y w, z⟫)
        ∂stdGaussian (EuclideanSpace ℝ ι)) / n
    set η' : ℝ := (∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι)) / n
    have hη_le : η ≤ η' := (le_div_iff₀ hn_pos).2 hcard
    have hη'_pos : 0 < η' := hη0.trans_le hη_le
    have hG0 : G 0 = 0 := by
      have hg0 : ∀ v : V, ∫ z, (B v 0).sup' (hB_ne v 0) (fun w => ⟪y v - y w, z⟫)
          ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := fun v => by
        rw [show (fun z => (B v 0).sup' (hB_ne v 0) (fun w => ⟪y v - y w, z⟫)) = fun _ => 0 from
          funext fun z => abs_nonpos_iff.1 (by
            simpa only [zero_mul] using sup'_inner_abs_le (hB_ne v 0) (fun w => y v - y w)
              (L := 0) (fun w hw => by
                simp only [B, mem_filter, mem_univ, true_and, Nat.cast_zero, zero_mul] at hw
                exact (sq_eq_zero_iff.mp (le_antisymm hw (sq_nonneg _))).le) z), integral_zero]
      simp only [G, hg0, sum_const_zero, zero_div]
    let T : ℕ := Nat.floor (η * σ ^ 2 / (8 * Δ))
    have h8Δ : 0 < 8 * Δ := mul_pos (by norm_num) hΔ
    have hT_le : (T : ℝ) ≤ η * σ ^ 2 / (8 * Δ) :=
      Nat.floor_le (div_nonneg (mul_nonneg hη0.le (sq_nonneg σ)) h8Δ.le)
    have hT_ge : η * σ ^ 2 / (16 * Δ) ≤ (T : ℝ) := by
      have h2 : (2 : ℝ) ≤ η * σ ^ 2 / (8 * Δ) := (le_div_iff₀ h8Δ).2 (by linarith only [htriv])
      linarith only [Nat.sub_one_lt_floor (η * σ ^ 2 / (8 * Δ)), h2,
        show η * σ ^ 2 / (16 * Δ) = (η * σ ^ 2 / (8 * Δ)) / 2 by ring]
    have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT_ge
    have hGT_lo : (T : ℝ) * (η * σ / 2) ≤ G T := by
      have h8 : (T : ℝ) * (8 * Δ) ≤ η * σ ^ 2 := by
        simpa only [div_mul_cancel₀ _ h8Δ.ne'] using mul_le_mul_of_nonneg_right hT_le h8Δ.le
      have hs := sum_le_sum fun r (hr : r ∈ range T) => show η * σ / 2 ≤ G (r + 1) - G r from by
        have hrT : (r : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (mem_range.1 hr).le
        have hsq_le : Real.sqrt (2 * η' * (r : ℝ) * Δ) ≤ η' * σ / 2 :=
          Real.sqrt_le_iff.2 ⟨by positivity, by
            have h1 : 2 * (r : ℝ) * Δ ≤ η' * σ ^ 2 / 4 :=
              by nlinarith only [hrT, h8, hΔ, hη_le, sq_nonneg σ]
            nlinarith only [h1, hη'_pos]⟩
        have hstep := matchingCover_G_step_ge hn_pos y htri hΔ M hdisj hmeas hproj hdist hη'_pos r
        linarith only [hstep, hsq_le, show η * σ / 2 ≤ η' * σ / 2 by nlinarith only [hη_le, hσ]]
      rwa [sum_range_sub G T, hG0, sub_zero, sum_const, card_range, nsmul_eq_mul] at hs
    have hGT_hi : G T ≤ Real.sqrt (2 * ((T : ℝ) * Δ) * Real.log n) := by
      have hgv : ∀ v : V, ∫ z, (B v T).sup' (hB_ne v T) (fun w => ⟪y v - y w, z⟫)
          ∂stdGaussian (EuclideanSpace ℝ ι) ≤ Real.sqrt (2 * ((T : ℝ) * Δ) * Real.log n) :=
        fun v => (integral_sup'_inner_stdGaussian_le (hB_ne v T) (fun w => y v - y w)
          (by positivity) fun w hw => (mem_filter.mp hw).2).trans <|
          Real.sqrt_le_sqrt <| mul_le_mul_of_nonneg_left
            (Real.log_le_log (Nat.cast_pos.2 (hB_ne v T).card_pos) (Nat.cast_le.2 (card_le_univ _)))
            (by positivity)
      exact (div_le_div_of_nonneg_right (sum_le_sum fun v _ => hgv v) hn_pos.le).trans_eq
        (by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn_pos.ne'])
    have hsq : ((T : ℝ) * (η * σ / 2)) ^ 2 ≤ 2 * ((T : ℝ) * Δ) * Real.log n :=
      (Real.le_sqrt (by positivity) (by positivity)).1 (hGT_lo.trans hGT_hi)
    have hTub : (T : ℝ) * (η * σ) ^ 2 ≤ 8 * Δ * Real.log n := by nlinarith only [hsq, hT_pos]
    have hkey : η ^ 3 * σ ^ 4 ≤ 128 * Δ ^ 2 * Real.log n := by
      have h16 : (0 : ℝ) ≤ 16 * Δ := by positivity
      have h1 := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hT_ge (sq_nonneg _)).trans hTub) h16
      have h2 : (η * σ ^ 2 / (16 * Δ)) * (η * σ) ^ 2 * (16 * Δ) = η ^ 3 * σ ^ 4 := by
        field_simp [hΔ.ne']
      linarith only [h1, h2]
    rw [div_le_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    have hsq1 : (η * Real.sqrt η * σ ^ 2) ^ 2 = η ^ 3 * σ ^ 4 := by
      calc (η * Real.sqrt η * σ ^ 2) ^ 2 = η ^ 2 * (Real.sqrt η) ^ 2 * σ ^ 4 := by ring
        _ = η ^ 3 * σ ^ 4 := by rw [Real.sq_sqrt hη0.le]; ring
    have hsq2 : (Δ * (8 * Real.sqrt (2 * Real.log n))) ^ 2 = 128 * Δ ^ 2 * Real.log n := by
      calc (Δ * (8 * Real.sqrt (2 * Real.log n))) ^ 2
          = 64 * Δ ^ 2 * (Real.sqrt (2 * Real.log n)) ^ 2 := by ring
        _ = 128 * Δ ^ 2 * Real.log n := by rw [Real.sq_sqrt (by positivity)]; ring
    linarith only [hsq1, hsq2, hkey]

/-- `rpow` spelling of `gaussian_matching_cover_sq_dist_ge` with `η ^ ((3 : ℝ) / 2)`. -/
theorem gaussian_matching_cover_sq_dist_ge_rpow {V ι : Type*} [Fintype V] [Fintype ι]
    (hn : 3 ≤ Fintype.card V) (y : V → EuclideanSpace ℝ ι)
    (htri : ∀ i j k : V, ‖y i - y k‖ ^ 2 ≤ ‖y i - y j‖ ^ 2 + ‖y j - y k‖ ^ 2)
    {σ Δ η : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (M : EuclideanSpace ℝ ι → Finset (V × V))
    (hdisj : ∀ z, IsVertexDisjointMatching (M z))
    (hmeas : ∀ p : V × V, MeasurableSet {z | p ∈ M z})
    (hproj : ∀ z, ∀ p ∈ M z, σ ≤ ⟪y p.1 - y p.2, z⟫)
    (hdist : ∀ z, ∀ p ∈ M z, ‖y p.1 - y p.2‖ ^ 2 ≤ Δ)
    (hcard : η * (Fintype.card V : ℝ) ≤
      ∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι)) :
    η ^ ((3 : ℝ) / 2) * σ ^ 2 / (8 * Real.sqrt (2 * Real.log (Fintype.card V))) ≤ Δ := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hη0, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  exact gaussian_matching_cover_sq_dist_ge hn y htri hσ hΔ hη0 hη1 M hdisj hmeas hproj hdist hcard

/-- Equivalent exponential cardinality lower bound for Core Lemma 1:
`exp (η ^ 3 * σ ^ 4 / (128 * Δ ^ 2)) ≤ |V|`. -/
theorem card_ge_exp_of_gaussian_matching_cover {V ι : Type*} [Fintype V] [Fintype ι]
    (hn : 3 ≤ Fintype.card V) (y : V → EuclideanSpace ℝ ι)
    (htri : ∀ i j k : V, ‖y i - y k‖ ^ 2 ≤ ‖y i - y j‖ ^ 2 + ‖y j - y k‖ ^ 2)
    {σ Δ η : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (M : EuclideanSpace ℝ ι → Finset (V × V))
    (hdisj : ∀ z, IsVertexDisjointMatching (M z))
    (hmeas : ∀ p : V × V, MeasurableSet {z | p ∈ M z})
    (hproj : ∀ z, ∀ p ∈ M z, σ ≤ ⟪y p.1 - y p.2, z⟫)
    (hdist : ∀ z, ∀ p ∈ M z, ‖y p.1 - y p.2‖ ^ 2 ≤ Δ)
    (hcard : η * (Fintype.card V : ℝ) ≤
      ∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι)) :
    Real.exp (η ^ 3 * σ ^ 4 / (128 * Δ ^ 2)) ≤ (Fintype.card V : ℝ) := by
  have hbase :=
    gaussian_matching_cover_sq_dist_ge hn y htri hσ hΔ hη0 hη1 M hdisj hmeas hproj hdist hcard
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (by omega)
  have hlog_pos : 0 < Real.log (Fintype.card V) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card V))
  rw [div_le_iff₀ (by positivity)] at hbase
  have hsq := pow_le_pow_left₀ (by positivity) hbase 2
  rw [show (η * Real.sqrt η * σ ^ 2) ^ 2 = η ^ 3 * σ ^ 4 by
      linear_combination η ^ 2 * σ ^ 4 * Real.sq_sqrt hη0.le,
    show (Δ * (8 * Real.sqrt (2 * Real.log (Fintype.card V)))) ^ 2 =
      128 * Δ ^ 2 * Real.log (Fintype.card V) by
      linear_combination 64 * Δ ^ 2 *
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.log _)] at hsq
  exact (Real.exp_le_exp.2 ((div_le_iff₀' (by positivity)).2 hsq)).trans_eq (Real.exp_log hn_pos)

/-! ### 6. Certified rational standard-Gaussian bounds and orthogonal pair probability -/

/-- Upper standard Gaussian tail probability `Φ̄(1) = P_{Z ~ N(0,1)}[Z ≥ 1]`. -/
@[expose] def phiBarOne : ℝ := (gaussianReal 0 1).real (Set.Ici 1)

/-- Centered standard Gaussian window probability `P_{Z ~ N(0,1)}[|Z| ≤ t]`. -/
@[expose] def centralGaussProb (t : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Icc (-t) t)

private def expNegPartial (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (-u) ^ k / (Nat.factorial k : ℝ)

private theorem hasDerivAt_expNegPartial_succ (n : ℕ) (u : ℝ) :
    HasDerivAt (expNegPartial (n + 1)) (-expNegPartial n u) u := by
  have hsum : ∀ x, expNegPartial (n + 1) x =
      1 + ∑ k ∈ range (n + 1), (-x) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := fun x => by
    rw [expNegPartial, sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      add_comm]
  have hd : HasDerivAt (fun x =>
      1 + ∑ k ∈ range (n + 1), (-x) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
      (-expNegPartial n u) u := by
    rw [expNegPartial, ← sum_neg_distrib]
    refine (HasDerivAt.fun_sum fun k _ => ?_).const_add 1
    refine (((hasDerivAt_id u).neg.pow (k + 1)).div_const
      (Nat.factorial (k + 1) : ℝ)).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
    change ((k + 1 : ℕ) : ℝ) * (-u) ^ k * -1 / (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ)) =
      -((-u) ^ k / (Nat.factorial k : ℝ))
    field_simp [hfk, hk1]
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hsum)

private theorem expNegPartial_zero (n : ℕ) : expNegPartial n 0 = 1 := by
  rw [expNegPartial, sum_eq_single 0]
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  · intro k _ hk; simp only [neg_zero, zero_pow hk, zero_div]
  · intro h; exact absurd (mem_range.2 (Nat.succ_pos n)) h

private theorem exp_neg_alternating_bounds (n : ℕ) :
    ∀ u : ℝ, 0 ≤ u →
      (Even n → Real.exp (-u) ≤ expNegPartial n u) ∧
      (Odd n → expNegPartial n u ≤ Real.exp (-u)) := by
  induction n with
  | zero =>
    intro u hu
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    rw [expNegPartial, range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 hu)
  | succ n ih =>
    intro u hu
    constructor
    · intro hev
      have hodd : Odd n := Nat.not_even_iff_odd.1 (Nat.even_add_one.1 hev)
      have hgd : ∀ x, HasDerivAt (fun t => expNegPartial (n + 1) t - Real.exp (-t))
          (Real.exp (-x) - expNegPartial n x) x := fun x => by
        refine ((hasDerivAt_expNegPartial_succ n x).sub ((hasDerivAt_id x).neg.exp)).congr_deriv ?_
        change -expNegPartial n x - Real.exp (-x) * -1 = Real.exp (-x) - expNegPartial n x
        ring
      have h0 := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hgd x).continuousAt.continuousWithinAt)
        (fun x _ => (hgd x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hgd x).deriv]; exact sub_nonneg.2 ((ih x (interior_subset hx)).2 hodd))
        Set.self_mem_Ici hu hu
      change expNegPartial (n + 1) 0 - Real.exp (-0) ≤ expNegPartial (n + 1) u - Real.exp (-u) at h0
      rw [expNegPartial_zero, neg_zero, Real.exp_zero, sub_self] at h0
      linarith only [h0]
    · intro hodd
      have hev : Even n := Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 hodd)
      have hgd : ∀ x, HasDerivAt (fun t => Real.exp (-t) - expNegPartial (n + 1) t)
          (expNegPartial n x - Real.exp (-x)) x := fun x => by
        refine (((hasDerivAt_id x).neg.exp).sub (hasDerivAt_expNegPartial_succ n x)).congr_deriv ?_
        change Real.exp (-x) * -1 - -expNegPartial n x = expNegPartial n x - Real.exp (-x)
        ring
      have h0 := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hgd x).continuousAt.continuousWithinAt)
        (fun x _ => (hgd x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hgd x).deriv]; exact sub_nonneg.2 ((ih x (interior_subset hx)).1 hev))
        Set.self_mem_Ici hu hu
      change Real.exp (-0) - expNegPartial (n + 1) 0 ≤ Real.exp (-u) - expNegPartial (n + 1) u at h0
      rw [expNegPartial_zero, neg_zero, Real.exp_zero, sub_self] at h0
      linarith only [h0]

private theorem continuous_stdGaussianPDF : Continuous (gaussianPDFReal 0 1) := by
  have : gaussianPDFReal 0 1 =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := funext fun x => by
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  rw [this]; fun_prop

private theorem gaussianReal_real_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Icc a b) = ∫ x in a..b, gaussianPDFReal 0 1 x := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc a b),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun _ _ => gaussianPDFReal_nonneg _ _ _),
    MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

private theorem gaussianReal_real_Ici_zero :
    (gaussianReal 0 1).real (Set.Ici 0) = 1 / 2 := by
  have hneg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  have hsym : (gaussianReal 0 1).real (Set.Iic 0) = (gaussianReal 0 1).real (Set.Ici 0) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ici 0 = Set.Iic 0 :=
      Set.ext fun x => by
        change (0 : ℝ) ≤ -x ↔ x ≤ 0
        exact neg_nonneg
    rw [Measure.real, Measure.real]
    conv_rhs => rw [← hneg]
    rw [Measure.map_apply measurable_neg measurableSet_Ici, hpre]
  have hzero : (gaussianReal 0 1).real ({0} : Set ℝ) = 0 := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero {0},
      Measure.restrict_eq_zero.2 Real.volume_singleton, integral_zero_measure, ENNReal.ofReal_zero,
      ENNReal.toReal_zero]
  have hadd := measureReal_union_add_inter (μ := gaussianReal 0 1) (s := Set.Iic (0 : ℝ))
    (measurableSet_Ici (a := (0 : ℝ)))
  rw [Set.Iic_union_Ici, Set.Iic_inter_Ici, Set.Icc_self, probReal_univ, hzero, add_zero,
    hsym] at hadd
  linarith only [hadd]

private theorem gaussianReal_real_Ici_zero_eq_Ico_add_phiBarOne :
    (gaussianReal 0 1).real (Set.Ici 0) = (gaussianReal 0 1).real (Set.Ico 0 1) + phiBarOne := by
  have hdisj01 : Disjoint (Set.Ico (0 : ℝ) 1) (Set.Ici 1) :=
    Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h2 h1.2
  rw [phiBarOne, ← measureReal_union hdisj01 measurableSet_Ici,
    Set.Ico_union_Ici_eq_Ici zero_le_one]

private theorem continuous_expNegPartial_half_sq (n : ℕ) :
    Continuous (fun x : ℝ => expNegPartial n (x ^ 2 / 2)) := by
  unfold expNegPartial
  fun_prop

private theorem integral_expNegPartial_half_sq (n : ℕ) (t : ℝ) :
    ∫ x in (0 : ℝ)..t, expNegPartial n (x ^ 2 / 2) =
      ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * t ^ (2 * k + 1) /
        ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) * (2 * k + 1 : ℝ)) := by
  let F : ℝ → ℝ := fun x =>
    ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
      ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) * (2 * k + 1 : ℝ))
  have hFd : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (expNegPartial n (x ^ 2 / 2)) x := by
    intro x _
    rw [expNegPartial]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hd := (((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)).div_const
      ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) * (2 * k + 1 : ℝ)))
    refine hd.congr_deriv ?_
    have h2k : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have h2p : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hpow : (-(x ^ 2 / 2)) ^ k = (-1 : ℝ) ^ k * x ^ (2 * k) / (2 : ℝ) ^ k := by
      rw [show -(x ^ 2 / 2) = (-1 : ℝ) * x ^ 2 / 2 by ring, div_pow, mul_pow, ← pow_mul]
    rw [Nat.add_sub_cancel, hpow]
    push_cast
    field_simp [h2k, hfk, h2p]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
    ((continuous_expNegPartial_half_sq n).intervalIntegrable 0 t)]
  have hF0 : F 0 = 0 := sum_eq_zero fun k _ => by
    simp only [zero_pow (Nat.succ_ne_zero (2 * k)), mul_zero, zero_div]
  rw [hF0, sub_zero]

/-- Certified rational lower bound `Φ̄(1) > 158655 / 1000000`, proved via the 7-term alternating
Taylor upper bound on `∫_0^1 exp(-t²/2) dt` and `Real.pi_gt_d6`. -/
theorem phiBarOne_gt : (158655 : ℝ) / 1000000 < phiBarOne := by
  have hsplit := gaussianReal_real_Ici_zero_eq_Ico_add_phiBarOne
  have hIco : (gaussianReal 0 1).real (Set.Ico 0 1) ≤ ∫ x in (0 : ℝ)..1, gaussianPDFReal 0 1 x :=
    (measureReal_mono Set.Ico_subset_Icc_self).trans_eq
      (gaussianReal_real_Icc_eq_intervalIntegral zero_le_one)
  have hint_poly : ∫ x in (0 : ℝ)..1, expNegPartial 6 (x ^ 2 / 2) =
      1 - 1 / 6 + 1 / 40 - 1 / 336 + 1 / 3456 - 1 / 42240 + 1 / 599040 := by
    rw [integral_expNegPartial_half_sq 6 1]
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial]
    norm_num
  have hint_le : ∫ x in (0 : ℝ)..1, gaussianPDFReal 0 1 x ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (1 - 1 / 6 + 1 / 40 - 1 / 336 + 1 / 3456 - 1 / 42240 + 1 / 599040) := by
    rw [← hint_poly, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (continuous_stdGaussianPDF.intervalIntegrable 0 1)
      ((continuous_const.mul (continuous_expNegPartial_half_sq 6)).intervalIntegrable 0 1)
      fun x _ => ?_
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    rw [show -(x ^ 2) / 2 = -(x ^ 2 / 2) by ring]
    exact mul_le_mul_of_nonneg_left
      ((exp_neg_alternating_bounds 6 (x ^ 2 / 2) (by positivity)).1 (by decide)) (by positivity)
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ < (1000000 : ℝ) / 2506628 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    have hs : (2506628 : ℝ) / 1000000 < Real.sqrt (2 * Real.pi) :=
      (Real.lt_sqrt (by norm_num)).2 (by linarith only [Real.pi_gt_d6])
    simpa only [one_div, inv_div] using hs
  have hnum : (Real.sqrt (2 * Real.pi))⁻¹ *
      (1 - 1 / 6 + 1 / 40 - 1 / 336 + 1 / 3456 - 1 / 42240 + 1 / 599040) <
      1 / 2 - 158655 / 1000000 :=
    (mul_lt_mul_of_pos_right hinv (by norm_num)).trans (by norm_num)
  rw [gaussianReal_real_Ici_zero] at hsplit
  linarith only [hsplit, hIco, hint_le, hnum]

theorem phiBarOne_lt_half : phiBarOne < 1 / 2 := by
  have hsplit := gaussianReal_real_Ici_zero_eq_Ico_add_phiBarOne
  have hpos : (0 : ℝ) < (gaussianReal 0 1).real (Set.Ico 0 1) :=
    lt_of_lt_of_le (by
      rw [gaussianReal_real_Icc_eq_intervalIntegral (by norm_num)]
      exact intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1 / 2)
        continuous_stdGaussianPDF.continuousOn (fun x _ => gaussianPDFReal_nonneg 0 1 x)
        ⟨0, ⟨le_rfl, by norm_num⟩, by
          rw [gaussianPDFReal_def]
          positivity⟩)
      (measureReal_mono fun (_ : ℝ) (hx : _ ∈ Set.Icc (0 : ℝ) (1 / 2)) =>
        ⟨hx.1, by linarith only [hx.2]⟩)
  rw [gaussianReal_real_Ici_zero] at hsplit
  linarith only [hsplit, hpos]

theorem phiBarOne_pos : 0 < phiBarOne := lt_trans (by norm_num) phiBarOne_gt

theorem centralGaussProb_mono {s t : ℝ} (hst : s ≤ t) :
    centralGaussProb s ≤ centralGaussProb t :=
  measureReal_mono fun _ hx => ⟨by linarith only [hx.1, hst], hx.2.trans hst⟩

theorem centralGaussProb_le_one (t : ℝ) : centralGaussProb t ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- 4-term alternating Taylor lower bound on `P_{Z ~ N(0,1)}[|Z| ≤ t]` valid for all `t ≥ 0`:
`√(2 / π) * (t - t ^ 3 / 6 + t ^ 5 / 40 - t ^ 7 / 336) ≤ centralGaussProb t`. -/
theorem centralGaussProb_ge_taylor {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (2 / Real.pi) * (t - t ^ 3 / 6 + t ^ 5 / 40 - t ^ 7 / 336) ≤
      centralGaussProb t := by
  rw [centralGaussProb, gaussianReal_real_Icc_eq_intervalIntegral (by linarith only [ht])]
  have heven : ∫ x in (-t)..t, gaussianPDFReal 0 1 x =
      2 * ∫ x in (0 : ℝ)..t, gaussianPDFReal 0 1 x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_stdGaussianPDF.intervalIntegrable (-t) 0)
      (continuous_stdGaussianPDF.intervalIntegrable 0 t)]
    have hc := intervalIntegral.integral_comp_neg (f := gaussianPDFReal 0 1) (a := -t) (b := 0)
    rw [neg_zero, neg_neg, show (fun x => gaussianPDFReal 0 1 (-x)) = gaussianPDFReal 0 1 from
      funext fun x => by
        change (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
            Real.exp (-((-x - 0) ^ 2) / (2 * (1 : ℝ≥0))) =
          (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
            Real.exp (-((x - 0) ^ 2) / (2 * (1 : ℝ≥0)))
        rw [sub_zero, sub_zero, neg_sq]] at hc
    linarith only [hc]
  have hint_poly : ∫ x in (0 : ℝ)..t, expNegPartial 3 (x ^ 2 / 2) =
      t - t ^ 3 / 6 + t ^ 5 / 40 - t ^ 7 / 336 := by
    rw [integral_expNegPartial_half_sq 3 t]
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial]
    norm_num
    ring
  have hconst : 2 * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 / Real.pi) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two, mul_inv]
    have hs2p : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp [hs2p, hsp]
    have := Real.sq_sqrt zero_le_two
    linarith only [this]
  rw [heven, ← hconst, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [← hint_poly, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht
    ((continuous_const.mul (continuous_expNegPartial_half_sq 3)).intervalIntegrable 0 t)
    (continuous_stdGaussianPDF.intervalIntegrable 0 t) fun x _ => ?_
  rw [gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [show -(x ^ 2) / 2 = -(x ^ 2 / 2) by ring]
  exact mul_le_mul_of_nonneg_left
    ((exp_neg_alternating_bounds 3 (x ^ 2 / 2) (by positivity)).2 (by decide)) (by positivity)

/-- Certified rational constant `√(2 / π) > 797884 / 1000000`, proved from `Real.pi_lt_d6`. -/
theorem sqrt_two_div_pi_gt : (797884 : ℝ) / 1000000 < Real.sqrt (2 / Real.pi) :=
  (Real.lt_sqrt (by norm_num)).2 <| (lt_div_iff₀ Real.pi_pos).2 (by linarith only [Real.pi_lt_d6])

/-- **Orthogonal Gaussian pair-window lower bound** (shared by Theorem 1, Corollary 1a, and
Theorem 3): if `p, x : EuclideanSpace ℝ ι` satisfy `‖p‖ ^ 2 = ‖x‖ ^ 2`, `0 < σ₀`,
`16 * σ₀ ^ 2 ≤ ‖p - x‖ ^ 2`, `0 < sMax`, and `‖p‖ ^ 2 - ‖p - x‖ ^ 2 / 4 ≤ sMax ^ 2`, then
(including the degenerate `p = -x` case where `‖p + x‖ = 0`)
`phiBarOne * centralGaussProb (σ₀ / sMax) ≤`
`(stdGaussian E).real {z | σ₀ ≤ ⟪p, z⟫ ∧ ⟪x, z⟫ ≤ -σ₀}`. -/
theorem stdGaussian_pair_window_ge {ι : Type*} [Fintype ι]
    (p x : EuclideanSpace ℝ ι) {σ₀ sMax : ℝ}
    (heq : ‖p‖ ^ 2 = ‖x‖ ^ 2) (hσ₀ : 0 < σ₀) (hsep : 16 * σ₀ ^ 2 ≤ ‖p - x‖ ^ 2)
    (hsMax : 0 < sMax) (hsum : ‖p‖ ^ 2 - ‖p - x‖ ^ 2 / 4 ≤ sMax ^ 2) :
    phiBarOne * centralGaussProb (σ₀ / sMax) ≤
      (stdGaussian (EuclideanSpace ℝ ι)).real {z | σ₀ ≤ ⟪p, z⟫ ∧ ⟪x, z⟫ ≤ -σ₀} := by
  let u : EuclideanSpace ℝ ι := (1 / 2 : ℝ) • (p - x)
  let v : EuclideanSpace ℝ ι := (1 / 2 : ℝ) • (p + x)
  have horth : ⟪u, v⟫ = 0 := by
    simp only [u, v, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_comm x p]
    linarith only [heq]
  have hsub : {z | 2 * σ₀ ≤ ⟪u, z⟫} ∩ {z | ⟪v, z⟫ ∈ Set.Icc (-σ₀) σ₀} ⊆
      {z | σ₀ ≤ ⟪p, z⟫ ∧ ⟪x, z⟫ ≤ -σ₀} := fun z ⟨hu, hv⟩ => by
    have hp : p = v + u := by
      ext i
      simp only [u, v, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hx : x = v - u := by
      ext i
      simp only [u, v, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hu hv
    rw [Set.mem_ofPred_eq, hp, hx, inner_add_left, inner_sub_left]
    exact ⟨by linarith only [hu, hv.1], by linarith only [hu, hv.2]⟩
  have hscale : ∀ (w : EuclideanSpace ℝ ι) {s : Set ℝ} (hs : MeasurableSet s),
      (stdGaussian (EuclideanSpace ℝ ι)).real {z | ⟪w, z⟫ ∈ s} =
        (gaussianReal 0 1).real {t : ℝ | ‖w‖ * t ∈ s} := fun w {_s} hs => by
    have hmap : (stdGaussian (EuclideanSpace ℝ ι)).map (fun z => ⟪w, z⟫) =
        (gaussianReal 0 1).map (fun t => ‖w‖ * t) := by
      rw [stdGaussian_map_inner w, gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
    rw [Measure.real, Measure.real]
    have h1 := Measure.map_apply (μ := stdGaussian (EuclideanSpace ℝ ι))
      (f := fun z : EuclideanSpace ℝ ι => ⟪w, z⟫)
      (continuous_const.inner continuous_id).measurable hs
    have h2 := Measure.map_apply (μ := gaussianReal 0 1) (f := fun t : ℝ => ‖w‖ * t)
      (continuous_const.mul continuous_id).measurable hs
    exact congrArg ENNReal.toReal (by
      change (stdGaussian (EuclideanSpace ℝ ι)) ((fun z => ⟪w, z⟫) ⁻¹' _s) =
        (gaussianReal 0 1) ((fun t => ‖w‖ * t) ⁻¹' _s)
      rw [← h1, hmap, h2])
  have hu_ge : phiBarOne ≤ (stdGaussian (EuclideanSpace ℝ ι)).real {z | 2 * σ₀ ≤ ⟪u, z⟫} := by
    have hun : 2 * σ₀ ≤ ‖u‖ := by
      have : ‖u‖ ^ 2 = ‖p - x‖ ^ 2 / 4 := by
        simp only [u, norm_smul, Real.norm_eq_abs]
        norm_num
        ring
      nlinarith only [hsep, this, norm_nonneg u, hσ₀]
    rw [show {z | 2 * σ₀ ≤ ⟪u, z⟫} = {z | ⟪u, z⟫ ∈ Set.Ici (2 * σ₀)} from rfl,
      hscale u measurableSet_Ici, phiBarOne]
    exact measureReal_mono fun t ht => by
      simp only [Set.mem_Ici, Set.mem_ofPred_eq] at ht ⊢
      nlinarith only [ht, hun, hσ₀]
  have hv_ge : centralGaussProb (σ₀ / sMax) ≤
      (stdGaussian (EuclideanSpace ℝ ι)).real {z | ⟪v, z⟫ ∈ Set.Icc (-σ₀) σ₀} := by
    by_cases hv0 : ‖v‖ = 0
    · have : {z | ⟪v, z⟫ ∈ Set.Icc (-σ₀) σ₀} = Set.univ := Set.ext fun _ => by
        simp only [norm_eq_zero.1 hv0, inner_zero_left, Set.mem_ofPred_eq, Set.mem_Icc,
          Set.mem_univ, iff_true]
        exact ⟨by linarith only [hσ₀], hσ₀.le⟩
      rw [this, probReal_univ]
      exact centralGaussProb_le_one _
    · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      have hvn : ‖v‖ ≤ sMax := by
        have hpar : ‖p + x‖ ^ 2 + ‖p - x‖ ^ 2 = 2 * (‖p‖ ^ 2 + ‖x‖ ^ 2) := by
          linear_combination parallelogram_law_with_norm ℝ p x
        have : ‖v‖ ^ 2 = ‖p + x‖ ^ 2 / 4 := by
          simp only [v, norm_smul, Real.norm_eq_abs]
          norm_num
          ring
        nlinarith only [this, hpar, heq, hsum, norm_nonneg v, hsMax]
      rw [hscale v measurableSet_Icc]
      refine (centralGaussProb_mono
        (div_le_div_of_nonneg_left hσ₀.le hvpos hvn)).trans (measureReal_mono fun t ht => ?_)
      simp only [Set.mem_Icc, Set.mem_ofPred_eq] at ht ⊢
      refine ⟨(div_le_iff₀' hvpos).1 (by rw [neg_div]; exact ht.1),
        (le_div_iff₀' hvpos).1 ht.2⟩
  have hprod : (stdGaussian (EuclideanSpace ℝ ι)).real
      ({z | 2 * σ₀ ≤ ⟪u, z⟫} ∩ {z | ⟪v, z⟫ ∈ Set.Icc (-σ₀) σ₀}) =
      (stdGaussian (EuclideanSpace ℝ ι)).real {z | 2 * σ₀ ≤ ⟪u, z⟫} *
        (stdGaussian (EuclideanSpace ℝ ι)).real {z | ⟪v, z⟫ ∈ Set.Icc (-σ₀) σ₀} := by
    have hm := ProbabilityTheory.IndepFun.measure_inter_preimage_eq_mul
      (indepFun_inner_stdGaussian horth)
      (s := Set.Ici (2 * σ₀)) (t := Set.Icc (-σ₀) σ₀) measurableSet_Ici measurableSet_Icc
    rw [Measure.real, Measure.real, Measure.real]
    exact (congrArg ENNReal.toReal hm).trans (ENNReal.toReal_mul _ _)
  calc phiBarOne * centralGaussProb (σ₀ / sMax)
      ≤ _ := mul_le_mul hu_ge hv_ge measureReal_nonneg measureReal_nonneg
    _ = (stdGaussian (EuclideanSpace ℝ ι)).real
          ({z | 2 * σ₀ ≤ ⟪u, z⟫} ∩ {z | ⟪v, z⟫ ∈ Set.Icc (-σ₀) σ₀}) := hprod.symm
    _ ≤ _ := measureReal_mono hsub

/-! ### 7. Spectral factorization of finite real symmetric PSD Gram matrices -/

/-- **Finite real PSD Gram factorization:** every real symmetric matrix `G : Matrix V V ℝ` with
nonnegative quadratic form `∀ c, 0 ≤ c ⬝ᵥ (G *ᵥ c)` is the Gram matrix of a family of vectors
`y : V → EuclideanSpace ℝ V`, i.e., `⟪y i, y j⟫ = G i j` for all `i, j : V`. -/
theorem exists_inner_eq_of_posSemidef {V : Type*} [Fintype V]
    {G : Matrix V V ℝ} (hH : G.IsHermitian)
    (hpsd : ∀ c : V → ℝ, 0 ≤ dotProduct c (G *ᵥ c)) :
    ∃ y : V → EuclideanSpace ℝ V, ∀ i j : V, ⟪y i, y j⟫ = G i j := by
  classical
  let U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  have hlam_nn : ∀ k : V, 0 ≤ hH.eigenvalues k := fun k => by
    let v : V → ℝ := fun i => U i k
    have hq := hpsd v
    have hmul : G *ᵥ v = fun i => hH.eigenvalues k * v i := funext fun i => by
      simpa only [v, U, Matrix.IsHermitian.eigenvectorUnitary_apply, smul_eq_mul,
        Pi.smul_apply] using congr_fun (hH.mulVec_eigenvectorBasis k) i
    have hnorm : dotProduct v v = 1 := by
      simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply_eq,
        dotProduct, v, U] using
        congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.prop) k) k
    rw [hmul, show dotProduct v (fun i => hH.eigenvalues k * v i) =
      hH.eigenvalues k * dotProduct v v by
      simp only [dotProduct, mul_sum]; exact sum_congr rfl fun _ _ => by ring, hnorm, mul_one] at hq
    exact hq
  refine ⟨fun i => WithLp.toLp 2 fun k => Real.sqrt (hH.eigenvalues k) * U i k, fun i j => ?_⟩
  have hspec := congr_fun (congr_fun hH.spectral_theorem i) j
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.star_apply, star_trivial, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
    mem_univ, ↓reduceIte, mul_ite, mul_zero, sum_ite_eq'] at hspec
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [hspec]
  refine sum_congr rfl fun k _ => ?_
  change (Real.sqrt (hH.eigenvalues k) * U j k) * (Real.sqrt (hH.eigenvalues k) * U i k) =
    U i k * hH.eigenvalues k * U j k
  linear_combination U i k * U j k * Real.mul_self_sqrt (hlam_nn k)

end Cslib.GaussianMatchingCover
