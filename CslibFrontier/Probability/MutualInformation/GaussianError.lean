/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.GaussianMMSE
import CslibFrontier.Probability.MeanSquareEstimation.Posterior
import CslibFrontier.Probability.MutualInformation.GaussianPath
import CslibFrontier.Probability.MutualInformation.GaussianResidual
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Second derivative of mutual information in Gaussian noise

Center the posterior derivative at the current posterior mean and
control the resulting products by fourth powers of residuals. After
conditioning on the observation, a quadratic form in the centered input
integrates to the squared Frobenius norm of the posterior covariance.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma error_bound (x y m u : E) :
    ‖⟪x - m, u - m⟫ * ⟪y - u, x - u⟫‖ ≤
      8 * (‖y - x‖ ^ 4 + ‖y - u‖ ^ 4 + ‖y - m‖ ^ 4) := by
  let r := max ‖y - x‖ (max ‖y - u‖ ‖y - m‖)
  have hx : ‖y - x‖ ≤ r := le_max_left _ _
  have hu : ‖y - u‖ ≤ r := le_max_of_le_right (le_max_left _ _)
  have hm : ‖y - m‖ ≤ r := le_max_of_le_right (le_max_right _ _)
  have hr := (norm_nonneg _).trans hx
  have h (a b : E) (ha : ‖y - a‖ ≤ r) (hb : ‖y - b‖ ≤ r) : ‖a - b‖ ≤ 2 * r := by
    rw [norm_sub_rev] at ha
    linarith [norm_sub_le_norm_sub_add_norm_sub a y b]
  rw [norm_mul]
  calc
    _ ≤ (2 * r * (2 * r)) * (r * (2 * r)) := by
      refine mul_le_mul ((norm_inner_le_norm _ _).trans ?_)
        ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) (by positivity)
      · exact mul_le_mul (h x m hx hm) (h u m hu hm) (norm_nonneg _) (by positivity)
      exact mul_le_mul hu (h x u hx hu) (norm_nonneg _) hr
    _ = 8 * r ^ 4 := by ring
    _ ≤ _ := by
      unfold r
      rcases max_choice ‖y - x‖ (max ‖y - u‖ ‖y - m‖) with e | e <;> rw [e]
      · linarith [show 0 ≤ ‖y - u‖ ^ 4 by positivity, show 0 ≤ ‖y - m‖ ^ 4 by positivity]
      rcases max_choice ‖y - u‖ ‖y - m‖ with e | e <;> rw [e] <;>
        nlinarith [show 0 ≤ ‖y - x‖ ^ 4 by positivity, show 0 ≤ ‖y - u‖ ^ 4 by positivity,
          show 0 ≤ ‖y - m‖ ^ 4 by positivity]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {s : ℝ}

omit [BorelSpace E] in
/-- The fourth power of the distance to the mean is at most the fourth moment. -/
private lemma norm_sub_integral_pow_four_le (hi : MemLp id 4 μ) (y : E) :
    ‖y - ∫ x, x ∂μ‖ ^ 4 ≤ ∫ x, ‖y - x‖ ^ 4 ∂μ := by
  have h : MemLp (fun x => y - x) (↑(4 : ℕ)) μ := by
    norm_num
    exact (memLp_const _).sub hi
  have he : (∫ x, y - x ∂μ) = y - ∫ x, x ∂μ := by
    erw [integral_sub (integrable_const y) (hi.integrable (by norm_num)),
      integral_const, probReal_univ, one_smul]
    rfl
  rw [← he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 4).trans ?_
  exact (convexOn_pow 4).map_integral_le (by fun_prop) isClosed_Ici
    (Filter.Eventually.of_forall fun x => norm_nonneg _) (h.integrable (by norm_num)).norm
    h.integrable_norm_pow'

private lemma integrable_score (hi : MemLp id 4 μ) (x y m : E) :
    Integrable (fun u => ⟪y - u, x - u⟫ • (u - m)) μ := by
  have hx : MemLp (fun u => x - u) 4 μ := (memLp_const x).sub hi
  have hy : MemLp (fun u => y - u) 4 μ := (memLp_const y).sub hi
  have hm : MemLp (fun u => u - m) 2 μ :=
    (hi.sub (memLp_const m)).mono_exponent (by norm_num)
  have h : MemLp (fun u => ⟪y - u, x - u⟫) 2 μ := by
    have : ENNReal.HolderTriple 4 4 2 := by
      apply ENNReal.HolderTriple.of_toReal
      constructor <;> norm_num
    refine (hy.norm.mul hx.norm).of_le (by fun_prop) ?_
    filter_upwards with u
    simpa only [Pi.mul_apply, norm_mul, norm_norm] using
      norm_inner_le_norm (𝕜 := ℝ) (y - u) (x - u)
  exact memLp_one_iff_integrable.mp (h.smul hm)

/-- Squared error about the posterior mean, differentiated while keeping
the input and the independent noise fixed. -/
theorem hasDerivAt_gaussianPosterior_error (hi : Integrable id μ) (hs : 0 < s) (x v : E) :
    let y := x + s • v
    let R := gaussianPosterior μ s y
    let m := ∫ u, u ∂R
    HasDerivAt (fun t : ℝ => ‖x - ∫ u, u ∂gaussianPosterior μ t (x + t • v)‖ ^ 2)
      (-(4 * Real.pi / s ^ 3) *
        ∫ u, ⟪x - m, u - m⟫ * ⟪y - u, x - u⟫ ∂R) s := by
  intro y R m
  have he (t : ℝ) (ht : 0 < t) :
      (∫ u, u - m ∂gaussianPosterior μ t (x + t • v)) =
        (∫ u, u ∂gaussianPosterior μ t (x + t • v)) - m := by
    have h := (memLp_four_gaussianPosterior μ ht (x + t • v)).integrable (by norm_num)
    erw [integral_sub h (integrable_const m), integral_const, probReal_univ, one_smul]
    rfl
  have hd := hasDerivAt_gaussianPosterior_path
    (show Integrable (fun u => u - m) μ from hi.sub (integrable_const m)) hs x v
  dsimp only at hd
  rw [he s hs, show (∫ u, u ∂gaussianPosterior μ s (x + s • v)) = m from rfl,
    sub_self, smul_zero, sub_zero] at hd
  have ha := (hd.const_sub (x - m)).norm_sq
  rw [he s hs, show (∫ u, u ∂gaussianPosterior μ s (x + s • v)) = m from rfl,
    sub_self, sub_zero, inner_neg_right, real_inner_smul_right,
    ← integral_inner (𝕜 := ℝ) (integrable_score (memLp_four_gaussianPosterior μ hs y) x y m)] at ha
  simp only [real_inner_smul_right, mul_comm (⟪y - _, x - _⟫)] at ha
  convert ha.congr_of_eventuallyEq (f₁ := fun t : ℝ =>
    ‖x - ∫ u, u ∂gaussianPosterior μ t (x + t • v)‖ ^ 2) ?_ using 1
  · ring
  filter_upwards [lt_mem_nhds hs] with t ht
  simp only [he t ht, sub_sub_sub_cancel_right]

omit [BorelSpace E] in
/-- A fourth moment estimate for the posterior term in the error derivative. -/
theorem norm_integral_error_inner_le (hi : MemLp id 4 μ) (x y : E) :
    let m := ∫ u, u ∂μ
    ‖∫ u, ⟪x - m, u - m⟫ * ⟪y - u, x - u⟫ ∂μ‖ ≤
      8 * (‖y - x‖ ^ 4 + 2 * ∫ u, ‖y - u‖ ^ 4 ∂μ) := by
  intro m
  have h : Integrable (fun u => ‖y - u‖ ^ 4) μ := by
    apply MemLp.integrable_norm_pow'
    norm_num
    exact (memLp_const _).sub hi
  have hb := ((integrable_const (‖y - x‖ ^ 4)).add h).add (integrable_const (‖y - m‖ ^ 4))
  refine (norm_integral_le_of_norm_le (hb.const_mul 8)
    (Filter.Eventually.of_forall fun u => error_bound x y m u)).trans ?_
  erw [integral_const_mul, integral_add ((integrable_const _).add h) (integrable_const _),
    integral_add (integrable_const _) h, integral_const, integral_const, probReal_univ, one_smul,
    one_smul]
  linarith [norm_sub_integral_pow_four_le hi y]

open scoped Topology

private noncomputable def observation (s : ℝ) (p : E × E) :=
  p.1 + (s / Real.sqrt (2 * Real.pi)) • p.2

private noncomputable def errorSq (μ : Measure E) [IsProbabilityMeasure μ] (s : ℝ) (p : E × E) :=
  ‖p.2 - ∫ u, u ∂gaussianPosterior μ s p.1‖ ^ 2

private noncomputable def errorTerm (μ : Measure E) [IsProbabilityMeasure μ] (s : ℝ) (p : E × E) :=
  let m := ∫ u, u ∂gaussianPosterior μ s p.1
  ∫ u, ⟪p.2 - m, u - m⟫ * ⟪p.1 - u, p.2 - u⟫ ∂gaussianPosterior μ s p.1

private lemma mean_measurable (μ : Measure E) [IsProbabilityMeasure μ] (s : ℝ) :
    StronglyMeasurable (fun y => ∫ u, u ∂gaussianPosterior μ s y) :=
  (show StronglyMeasurable (@Prod.snd E E) by fun_prop).integral_kernel_prod_right'

private lemma errorSq_measurable (μ : Measure E) [IsProbabilityMeasure μ] (s : ℝ) :
    StronglyMeasurable (errorSq μ s) := by
  exact ((measurable_snd.sub
    ((mean_measurable μ s).measurable.comp measurable_fst)).norm.pow_const 2).stronglyMeasurable

private lemma errorTerm_measurable (μ : Measure E) [IsProbabilityMeasure μ] (s : ℝ) :
    StronglyMeasurable (errorTerm μ s) := by
  let m := fun y => ∫ u, u ∂gaussianPosterior μ s y
  have hm : Measurable m := (mean_measurable μ s).measurable
  have h : StronglyMeasurable (fun q : (E × E) × E =>
      ⟪q.1.2 - m q.1.1, q.2 - m q.1.1⟫ * ⟪q.1.1 - q.2, q.1.2 - q.2⟫) := by fun_prop
  exact h.integral_kernel_prod_right' (κ := (gaussianPosterior μ s).comap Prod.fst measurable_fst)

private lemma errorSq_integrable (μ : Measure E) [IsProbabilityMeasure μ] (hs : 0 < s) :
    Integrable (fun p => errorSq μ s (observation s p, p.1)) (μ.prod (stdGaussian E)) := by
  let Q := μ.prod (stdGaussian E)
  let σ := s / Real.sqrt (2 * Real.pi)
  have hz : MemLp Prod.snd (↑(4 : ℕ)) Q :=
    (IsGaussian.memLp_id (stdGaussian E) _ (by simp)).comp_measurePreserving measurePreserving_snd
  have h := (hz.const_smul σ).integrable_norm_pow'
  have hi := integrable_gaussianPosterior_residual_four μ hs
  refine (((integrable_const (2 : ℝ)).add (h.const_mul 2)).add (hi.const_mul 2)).mono' ?_ ?_
  · exact ((errorSq_measurable μ s).comp_measurable (by unfold observation; fun_prop :
      Measurable (fun p : E × E => (observation s p, p.1)))).aestronglyMeasurable
  filter_upwards with p
  let y := observation s p
  let R := gaussianPosterior μ s y
  let m := ∫ u, u ∂R
  have hb : ‖y - m‖ ^ 4 ≤ ∫ u, ‖y - u‖ ^ 4 ∂R :=
    norm_sub_integral_pow_four_le (memLp_four_gaussianPosterior μ hs y) y
  change ‖‖p.1 - m‖ ^ 2‖ ≤ 2 + 2 * ‖σ • p.2‖ ^ 4 + 2 * ∫ u, ‖y - u‖ ^ 4 ∂R
  rw [Real.norm_of_nonneg (sq_nonneg _), ← show y - p.1 = σ • p.2 from add_sub_cancel_left _ _,
    norm_sub_rev y p.1]
  nlinarith [norm_sub_le_norm_sub_add_norm_sub p.1 y m, norm_nonneg (p.1 - m),
    sq_nonneg (‖p.1 - y‖ - ‖y - m‖), sq_nonneg (‖p.1 - y‖ ^ 2 - 1 / 2),
    sq_nonneg (‖y - m‖ ^ 2 - 1 / 2)]

private lemma errorTerm_bound (μ : Measure E) [IsProbabilityMeasure μ]
    (hs : 0 < s) {t : ℝ} (ht : t ∈ Set.Ioo (s / 2) (2 * s)) (p : E × E) :
    let v := (Real.sqrt (2 * Real.pi))⁻¹ • p.2
    let b := (2 * s) ^ 4 * ‖v‖ ^ 4
    let y := observation (2 * s) p
    let a := ∫ u, ‖y - u‖ ^ 4 ∂gaussianPosterior μ (2 * s) y
    ‖-(4 * Real.pi / t ^ 3) * errorTerm μ t (observation t p, p.1)‖ ≤
      4 * Real.pi / (s / 2) ^ 3 * (8 * (b + 2 * (64 * a + 72 * b))) := by
  intro v b y a
  have ht0 : 0 < t := lt_trans (by positivity) ht.1
  have he (r : ℝ) : observation r p = p.1 + r • v := by
    unfold observation v
    rw [div_eq_mul_inv, mul_smul]
  have hb : ‖observation t p - p.1‖ ^ 4 ≤ b := by
    rw [he, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
    unfold b
    gcongr
    exact ht.2.le
  rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * Real.pi / t ^ 3)]
  refine mul_le_mul ?_ ((norm_integral_error_inner_le
    (memLp_four_gaussianPosterior μ ht0 (observation t p)) p.1 (observation t p)).trans ?_)
    (norm_nonneg _) (by positivity)
  · gcongr
    exact ht.1.le
  gcongr
  unfold a y
  rw [he, he]
  exact integral_gaussianPosterior_residual_four_le μ ht0 ht.2 p.1 v

private lemma error_deriv (hi : Integrable id μ) (hs : 0 < s) :
    let Q := μ.prod (stdGaussian E)
    let g := fun t p => (observation t p, p.1)
    let G := fun t p => -(4 * Real.pi / t ^ 3) * errorTerm μ t (g t p)
    Integrable (G s) Q ∧ HasDerivAt (fun t => ∫ p, errorSq μ t (g t p) ∂Q)
      (∫ p, G s p ∂Q) s := by
  intro Q g G
  have hg (t : ℝ) : Measurable (g t) := by unfold g observation; fun_prop
  have hz : MemLp Prod.snd (↑(4 : ℕ)) Q :=
    (IsGaussian.memLp_id (stdGaussian E) _ (by simp)).comp_measurePreserving measurePreserving_snd
  have hb := ((hz.const_smul (Real.sqrt (2 * Real.pi))⁻¹).integrable_norm_pow').const_mul
    ((2 * s) ^ 4)
  have ha := integrable_gaussianPosterior_residual_four μ (show 0 < 2 * s by positivity)
  have hB :=
    ((hb.add (((ha.const_mul 64).add (hb.const_mul 72)).const_mul 2)).const_mul 8).const_mul
      (4 * Real.pi / (s / 2) ^ 3)
  have hn : Set.Ioo (s / 2) (2 * s) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := G)
    (F := fun t p => errorSq μ t (g t p)) hn
    (Filter.Eventually.of_forall fun t =>
      ((errorSq_measurable μ t).comp_measurable (hg t)).aestronglyMeasurable)
    (errorSq_integrable μ hs) ?_ (Filter.Eventually.of_forall fun p _ ht =>
      errorTerm_bound μ hs ht p) hB ?_
  · exact (stronglyMeasurable_const.mul
      ((errorTerm_measurable μ s).comp_measurable (hg s))).aestronglyMeasurable
  filter_upwards with p t ht
  have ht0 : 0 < t := lt_trans (by positivity) ht.1
  simpa only [errorSq, G, errorTerm, g, observation, ← mul_smul, ← div_eq_mul_inv] using
    hasDerivAt_gaussianPosterior_error hi ht0 p.1 ((Real.sqrt (2 * Real.pi))⁻¹ • p.2)

private lemma quad_integral (hi : MemLp id 2 μ) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    let m := ∫ u, u ∂μ
    Integrable (fun x => covarianceBilin μ (x - m) (x - m)) μ ∧
      (∫ x, covarianceBilin μ (x - m) (x - m) ∂μ) =
        ∑ i, ∑ j, covarianceBilin μ (b i) (b j) ^ 2 := by
  intro m
  let C := covarianceBilin μ
  let f := fun i j x => ⟪b i, x - m⟫ * ⟪b j, x - m⟫ * C (b i) (b j)
  have hp (i : ι) : MemLp (fun x => ⟪b i, x - m⟫) 2 μ :=
    (hi.sub (memLp_const m)).const_inner (b i)
  have hf (i j : ι) : Integrable (f i j) μ :=
    ((hp i).integrable_mul (hp j)).mul_const _
  have he (x : E) : C (x - m) (x - m) = ∑ i, ∑ j, f i j x := by
    have expand (v : E) : C v (x - m) = ∑ i, ⟪b i, x - m⟫ * C v (b i) := by
      conv => lhs; arg 2; rw [← b.sum_repr' (x - m)]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [expand]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show C (x - m) (b i) = C (b i) (x - m) from covarianceBilin_comm _ _, expand,
      Finset.mul_sum]
    simp only [f, mul_assoc]
  change Integrable (fun x => C (x - m) (x - m)) μ ∧ (∫ x, C (x - m) (x - m) ∂μ) = _
  simp_rw [he]
  have hr (i : ι) : Integrable (fun x => ∑ j, f i j x) μ :=
    integrable_finsetSum _ fun j _ => hf i j
  refine ⟨integrable_finsetSum _ fun i _ => hr i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hr i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hf i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_mul_const, sq]
  exact congrArg (· * C (b i) (b j)) (covarianceBilin_apply hi (b i) (b j)).symm

private lemma error_average (hi : MemLp id 4 μ) (y : E) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    let m := ∫ u, u ∂μ
    (∫ x, ∫ u, ⟪x - m, u - m⟫ * ⟪y - u, x - u⟫ ∂μ ∂μ) =
      -(∑ i, ∑ j, covarianceBilin μ (b i) (b j) ^ 2) := by
  intro m
  have h₂ : MemLp id 2 μ := hi.mono_exponent (by norm_num)
  let V := ∫ u, ⟪y - u, m - u⟫ • (u - m) ∂μ
  have hj (x : E) :
      (∫ u, ⟪x - m, u - m⟫ * ⟪y - u, x - u⟫ ∂μ) =
        ⟪V, x - m⟫ - covarianceBilin μ (x - m) (x - m) := by
    let a := fun u => ⟪x - m, u - m⟫
    have ha : MemLp a 2 μ := (h₂.sub (memLp_const m)).const_inner (x - m)
    have hv := integrable_score hi m y m
    obtain ⟨hz, he⟩ := integral_inner_sub_mean h₂ (x - m)
    have h (u : E) : ⟪x - m, u - m⟫ * ⟪y - u, x - u⟫ =
        ⟪x - m, ⟪y - u, m - u⟫ • (u - m)⟫ +
          ⟪y - m, x - m⟫ * a u - a u * a u := by
      unfold a
      rw [real_inner_smul_right, show x - u = (x - m) + (m - u) by abel, inner_add_right,
        show ⟪y - u, x - m⟫ = ⟪y - m, x - m⟫ - ⟪x - m, u - m⟫ by
          rw [real_inner_comm (u - m) (x - m), ← inner_sub_left]; congr 1; abel]
      ring
    rw [funext h, real_inner_comm (x - m) V]
    erw [integral_sub ((hv.const_inner (𝕜 := ℝ) (x - m)).add
      (hz.const_mul ⟪y - m, x - m⟫)) (ha.integrable_mul ha),
      integral_add (hv.const_inner (𝕜 := ℝ) (x - m)) (hz.const_mul _),
      integral_const_mul, he, mul_zero, add_zero, integral_inner hv, covarianceBilin_apply h₂]
    rfl
  simp_rw [hj]
  obtain ⟨hv, hz⟩ := integral_inner_sub_mean h₂ V
  obtain ⟨hq, he⟩ := quad_integral h₂ b
  rw [integral_sub hv hq, hz, zero_sub, he]

private lemma error_width (hi : Integrable id μ) (hs : 0 < s) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    let W := Real.sqrt (2 * Real.pi)
    let C := fun y => covarianceBilin (gaussianPosterior μ s y)
    Integrable (fun y => ∑ i, ∑ j, C y (b i) (b j) ^ 2) (gaussianShift (s / W) ∘ₘ μ) ∧
    HasDerivAt (fun t : ℝ => ∫ y, ∫ x, errorSq μ t (y, x) ∂gaussianPosterior μ t y
      ∂(gaussianShift (t / W) ∘ₘ μ))
      (4 * Real.pi / s ^ 3 * ∫ y, ∑ i, ∑ j, C y (b i) (b j) ^ 2
        ∂(gaussianShift (s / W) ∘ₘ μ)) s := by
  intro W C
  obtain ⟨hg, hd⟩ := error_deriv hi hs
  have hne : -(4 * Real.pi / s ^ 3) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hint := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hne)
    (fun p : E × E => errorTerm μ s (observation s p, p.1))).mp hg
  obtain ⟨hint', he⟩ := integral_gaussianShift_posterior hs (errorTerm_measurable μ s) hint
  have ha (y : E) : (∫ x, errorTerm μ s (y, x) ∂gaussianPosterior μ s y) =
      -(∑ i, ∑ j, C y (b i) (b j) ^ 2) :=
    error_average (memLp_four_gaussianPosterior μ hs y) y b
  refine ⟨?_, ?_⟩
  · simp_rw [ha] at hint'
    simpa [W] using hint'.neg
  dsimp only [observation] at hd
  rw [integral_const_mul, he] at hd
  simp_rw [ha] at hd
  rw [integral_neg, neg_mul_neg] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with t ht
  exact (integral_gaussianShift_posterior ht (errorSq_measurable μ t)
    (errorSq_integrable μ ht)).2.symm

/-- The squared Frobenius norm of the posterior covariance has finite expectation
at every positive width. Only a first moment of the input is needed. -/
theorem integrable_gaussianPosterior_covariance_sq (hi : Integrable id μ) (hs : 0 < s)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    let C := fun y => covarianceBilin (gaussianPosterior μ s y)
    Integrable (fun y => ∑ i, ∑ j, C y (b i) (b j) ^ 2)
      (gaussianShift (s / Real.sqrt (2 * Real.pi)) ∘ₘ μ) :=
  (error_width hi hs b).1

/-- The I-MMSE second derivative, [PolyanskiyWu2025], CUP prepublication
2024-08-16, Theorem 3.14, equation (3.23), p. 59. For independent input
and standard Gaussian noise, the second derivative of information in nats
is minus half the expected squared Frobenius norm of the conditional
covariance, expanded in any orthonormal basis. As in (3.22), the posterior
uses the observation divided by the positive square root of the
signal-to-noise ratio. -/
theorem hasDerivAt_deriv_measureMutualInfo_sqrt_smul_add (hi : MemLp id 2 μ)
    {γ : ℝ} (hγ : 0 < γ) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    let s := Real.sqrt (2 * Real.pi) / Real.sqrt γ
    let C := fun y => covarianceBilin (gaussianPosterior μ s y)
    HasDerivAt (deriv (gaussianChannelInfo μ))
      (-(1 / 2) * ∫ y, ∑ i, ∑ j, C y (b i) (b j) ^ 2
        ∂(gaussianShift (Real.sqrt γ)⁻¹ ∘ₘ μ)) γ := by
  intro s C
  let W := Real.sqrt (2 * Real.pi)
  have hw : 0 < W := by unfold W; positivity
  have hs : 0 < s := div_pos hw (Real.sqrt_pos.mpr hγ)
  have he (t : ℝ) : W / Real.sqrt t / W = (Real.sqrt t)⁻¹ := by
    rw [div_right_comm, div_self hw.ne', one_div]
  have h := (error_width (hi.integrable (by norm_num)) hs b).2.const_mul (1 / 2)
  rw [← mul_assoc, show 1 / 2 * (4 * Real.pi / s ^ 3) = 2 * Real.pi / s ^ 3 by ring,
    show s / W = (Real.sqrt γ)⁻¹ from he γ] at h
  apply (hasDerivAt_gaussianWidth_comp hγ h).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hγ] with t ht
  rw [(hasDerivAt_measureMutualInfo_sqrt_smul_add hi ht).deriv]
  simp only [errorSq, show Real.sqrt (2 * Real.pi) = W from rfl, he]

end Cslib.Probability
