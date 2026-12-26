/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.Covariance
import CslibFrontier.Foundations.Analysis.InnerProductSpace.LeastSquares
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Mean squared error estimation

A random vector `Y` is estimated from an observed random vector `X`. The best estimate, in the sense
of the mean squared error, is the conditional expectation. The best estimate that is linear in `X`,
or affine in `X`, only depends on second moments.

## Main results

* `Cslib.Probability.eLpNorm_sub_condExp_le`: the conditional expectation has the least mean squared
  error among all functions of the observations.
* `Cslib.Probability.forall_linearError_le_iff_orthogonal`: the orthogonality principle.
* `Cslib.Probability.forall_linearError_le_iff`: the best linear estimates are the solutions of the
  normal equations.
* `Cslib.Probability.forall_affineError_le_iff`: the best affine estimates.
* `Cslib.Probability.condExp_ae_eq_affine`: for jointly Gaussian vectors the best affine estimate is
  the conditional expectation.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §4.2,
  Theorems 4.2.1 to 4.2.4, and Problem 4.4
-/

public section

open MeasureTheory ProbabilityTheory Matrix Cslib.ForMathlib.Matrix
open scoped InnerProductSpace

namespace Cslib.Probability

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### The conditional expectation -/

/-- **The conditional expectation is the best estimate.** No function `Z` of the observations, which
generate the σ-algebra `m`, has a smaller mean squared error than `μ[Y | m]`. -/
theorem eLpNorm_sub_condExp_le {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ m₀) {Y Z : Ω → E}
    (hY : MemLp Y 2 μ) (hZ : AEStronglyMeasurable[m] Z μ) :
    eLpNorm (Y - μ[Y | m]) 2 μ ≤ eLpNorm (Y - Z) 2 μ := by
  by_cases h : MemLp (Y - Z) 2 μ
  swap
  · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, not_lt, top_le_iff] at h
    exact h ▸ le_top
  have hZ2 : MemLp Z 2 μ := by simpa using hY.sub h
  have : Fact (m ≤ m₀) := ⟨hm⟩
  let K := lpMeas E ℝ m 2 μ
  have hz : hZ2.toLp Z ∈ K := mem_lpMeas_iff_aestronglyMeasurable.2 (hZ.congr hZ2.coeFn_toLp.symm)
  have hle : ‖hY.toLp Y - K.starProjection (hY.toLp Y)‖ ≤ ‖hY.toLp Y - hZ2.toLp Z‖ := by
    rw [K.starProjection_minimal]
    exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ (⟨_, hz⟩ : K)
  have e₁ : ⇑(hY.toLp Y - K.starProjection (hY.toLp Y)) =ᵐ[μ] Y - μ[Y | m] :=
    (Lp.coeFn_sub _ _).trans (hY.coeFn_toLp.sub (hY.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm))
  have e₂ : ⇑(hY.toLp Y - hZ2.toLp Z) =ᵐ[μ] Y - Z :=
    (Lp.coeFn_sub _ _).trans (hY.coeFn_toLp.sub hZ2.coeFn_toLp)
  rw [← eLpNorm_congr_ae e₁, ← eLpNorm_congr_ae e₂]
  rwa [Lp.norm_def, Lp.norm_def, ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _)
    (Lp.eLpNorm_ne_top _)] at hle

/-! ### Linear estimates -/

variable {K N : Type*} [Fintype N]

/-- The mean squared error of the linear estimate `A X` of the random vector `Y`. -/
@[expose] noncomputable def linearError [Fintype K] (μ : Measure Ω) (Y : K → Ω → ℝ) (X : N → Ω → ℝ)
    (A : Matrix K N ℝ) : ℝ :=
  ∫ ω, ∑ k, (Y k ω - ∑ n, A k n * X n ω) ^ 2 ∂μ

/-- The matrix of the second moments `E[Yₖ Xₙ]`. For `Y = X` it is the autocorrelation matrix. -/
@[expose] noncomputable def momentMatrix (μ : Measure Ω) (Y : K → Ω → ℝ)
    (X : N → Ω → ℝ) : Matrix K N ℝ :=
  of fun k n => ∫ ω, Y k ω * X n ω ∂μ

private theorem inner_toLp {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ ω, f ω * g ω ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h₁ h₂
  simp [h₁, h₂, mul_comm]

private theorem memLp_sub_sum {y : Ω → ℝ} {X : N → Ω → ℝ} (hy : MemLp y 2 μ)
    (hX : ∀ n, MemLp (X n) 2 μ) (a : N → ℝ) : MemLp (fun ω => y ω - ∑ n, a n * X n ω) 2 μ :=
  hy.sub (memLp_finsetSum _ fun n _ => (hX n).const_mul (a n))

private theorem toLp_sub_sum {y : Ω → ℝ} {X : N → Ω → ℝ} (hy : MemLp y 2 μ)
    (hX : ∀ n, MemLp (X n) 2 μ) (a : N → ℝ) :
    hy.toLp y - ∑ n, a n • (hX n).toLp (X n) = (memLp_sub_sum hy hX a).toLp _ := by
  refine Lp.ext ?_
  have h (n : N) : ⇑(a n • (hX n).toLp (X n)) =ᵐ[μ] fun ω => a n * X n ω := by
    filter_upwards [Lp.coeFn_smul (a n) ((hX n).toLp (X n)), (hX n).coeFn_toLp] with ω h₁ h₂
    simp [h₁, h₂]
  filter_upwards [Lp.coeFn_sub (hy.toLp y) (∑ n, a n • (hX n).toLp (X n)), hy.coeFn_toLp,
    Lp.coeFn_finsetSum Finset.univ fun n => a n • (hX n).toLp (X n), ae_all_iff.2 h,
    (memLp_sub_sum hy hX a).coeFn_toLp] with ω h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₅, Pi.sub_apply, h₂, h₃, Finset.sum_apply]
  simp only [h₄]

private theorem forall_integral_le_iff {y : Ω → ℝ} {X : N → Ω → ℝ} (hy : MemLp y 2 μ)
    (hX : ∀ n, MemLp (X n) 2 μ) (a : N → ℝ) :
    (∀ b : N → ℝ, ∫ ω, (y ω - ∑ n, a n * X n ω) ^ 2 ∂μ ≤ ∫ ω, (y ω - ∑ n, b n * X n ω) ^ 2 ∂μ) ↔
      ∀ n, ∫ ω, (y ω - ∑ i, a i * X i ω) * X n ω ∂μ = 0 := by
  have h (b : N → ℝ) : ∫ ω, (y ω - ∑ n, b n * X n ω) ^ 2 ∂μ =
      ‖hy.toLp y - ∑ n, b n • (hX n).toLp (X n)‖ ^ 2 := by
    rw [toLp_sub_sum, ← real_inner_self_eq_norm_sq, inner_toLp]
    simp only [sq]
  simp only [h, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [forall_norm_sub_sum_le_iff, gram_mulVec_eq_iff, toLp_sub_sum]
  simp only [inner_toLp, mul_comm (X _ _) (y _ - _)]

/-- **The orthogonality principle**: a linear estimate has the least mean squared error exactly if
every error is orthogonal to every observation. -/
theorem forall_linearError_le_iff_orthogonal [Fintype K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) (A : Matrix K N ℝ) :
    (∀ C, linearError μ Y X A ≤ linearError μ Y X C) ↔
      ∀ k n, ∫ ω, (Y k ω - ∑ i, A k i * X i ω) * X n ω ∂μ = 0 := by
  classical
  have h (C : Matrix K N ℝ) : linearError μ Y X C =
      ∑ k, ∫ ω, (Y k ω - ∑ n, C k n * X n ω) ^ 2 ∂μ :=
    integral_finsetSum _ fun k _ => (memLp_sub_sum (hY k) hX (C k)).integrable_sq
  simp only [h, ← forall_integral_le_iff (hY _) hX]
  constructor
  · intro hA k b
    have h₁ : ∑ j ∈ Finset.univ.erase k,
        ∫ ω, (Y j ω - ∑ n, A.updateRow k b j n * X n ω) ^ 2 ∂μ =
        ∑ j ∈ Finset.univ.erase k, ∫ ω, (Y j ω - ∑ n, A j n * X n ω) ^ 2 ∂μ :=
      Finset.sum_congr rfl fun j hj => by simp [updateRow_apply, Finset.ne_of_mem_erase hj]
    have h₂ := hA (A.updateRow k b)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _
      (Finset.mem_univ k), h₁] at h₂
    simpa only [updateRow_self] using le_of_add_le_add_right h₂
  · exact fun hA C => Finset.sum_le_sum fun k _ => hA k (C k)

/-- **The best linear estimates** are the solutions of the normal equations `A R_X = R_YX`. -/
theorem forall_linearError_le_iff [Fintype K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) (A : Matrix K N ℝ) :
    (∀ C, linearError μ Y X A ≤ linearError μ Y X C) ↔
      A * momentMatrix μ X X = momentMatrix μ Y X := by
  rw [forall_linearError_le_iff_orthogonal hY hX, ← Matrix.ext_iff]
  refine forall₂_congr fun k n => ?_
  have h (i : N) : Integrable (fun ω => A k i * X i ω * X n ω) μ :=
    ((hX i).const_mul (A k i)).integrable_mul (hX n)
  have e : ∫ ω, (Y k ω - ∑ i, A k i * X i ω) * X n ω ∂μ =
      ∫ ω, Y k ω * X n ω ∂μ - ∑ i, ∫ ω, A k i * X i ω * X n ω ∂μ := by
    simp only [sub_mul, Finset.sum_mul]
    exact (integral_sub ((hY k).integrable_mul (hX n))
      (integrable_finsetSum _ fun i _ => h i)).trans
      (congrArg _ (integral_finsetSum _ fun i _ => h i))
  rw [e, sub_eq_zero, eq_comm]
  simp [Matrix.mul_apply, momentMatrix, mul_assoc, integral_const_mul]

/-- A best linear estimate always exists, also if the autocorrelation matrix is singular. -/
theorem exists_forall_linearError_le [Fintype K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) :
    ∃ A, ∀ C, linearError μ Y X A ≤ linearError μ Y X C := by
  choose a ha using fun k => exists_gram_mulVec_eq (𝕜 := ℝ) (fun n => (hX n).toLp (X n))
    ((hY k).toLp (Y k))
  refine ⟨of a, (forall_linearError_le_iff_orthogonal hY hX _).2 fun k n => ?_⟩
  have h := gram_mulVec_eq_iff.1 (ha k) n
  rw [toLp_sub_sum, inner_toLp] at h
  simpa only [mul_comm (X n _), of_apply] using h

/-- If the autocorrelation matrix is invertible, `R_YX R_X⁻¹` is the only best linear estimate. -/
theorem forall_linearError_le_iff_eq [Fintype K] [DecidableEq N] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) (hR : IsUnit (momentMatrix μ X X).det)
    (A : Matrix K N ℝ) :
    (∀ C, linearError μ Y X A ≤ linearError μ Y X C) ↔
      A = momentMatrix μ Y X * (momentMatrix μ X X)⁻¹ := by
  rw [forall_linearError_le_iff hY hX]
  constructor
  · rintro h
    rw [← h, mul_nonsing_inv_cancel_right _ _ hR]
  · rintro rfl
    rw [nonsing_inv_mul_cancel_right _ _ hR]

/-! ### Affine estimates -/

/-- The mean squared error of the affine estimate `A X + b` of the random vector `Y`. -/
@[expose] noncomputable def affineError [Fintype K] (μ : Measure Ω) (Y : K → Ω → ℝ) (X : N → Ω → ℝ)
    (A : Matrix K N ℝ) (b : K → ℝ) : ℝ :=
  ∫ ω, ∑ k, (Y k ω - (∑ n, A k n * X n ω + b k)) ^ 2 ∂μ

/-- The matrix of the covariances of `Yₖ` and `Xₙ`. -/
@[expose] noncomputable def covarianceMatrix (μ : Measure Ω) (Y : K → Ω → ℝ)
    (X : N → Ω → ℝ) : Matrix K N ℝ :=
  of fun k n => cov[Y k, X n; μ]

/-- The normal equations for covariances say that the errors do not correlate with the
observations. -/
theorem mul_covarianceMatrix_eq_iff [IsFiniteMeasure μ] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) {A : Matrix K N ℝ} :
    A * covarianceMatrix μ X X = covarianceMatrix μ Y X ↔
      ∀ k n, cov[fun ω => Y k ω - ∑ i, A k i * X i ω, X n; μ] = 0 := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun k n => ?_
  have h (i : N) : MemLp (fun ω => A k i * X i ω) 2 μ := (hX i).const_mul (A k i)
  rw [covariance_fun_sub_left (hY k) (memLp_finsetSum _ fun i _ => h i) (hX n),
    covariance_fun_sum_left h (hX n), sub_eq_zero, eq_comm]
  simp [Matrix.mul_apply, covarianceMatrix, covariance_const_mul_left]

/-- **The best affine estimates** solve the normal equations for covariances, and their constant
makes the mean error zero. -/
theorem forall_affineError_le_iff [Fintype K] [IsProbabilityMeasure μ] {Y : K → Ω → ℝ}
    {X : N → Ω → ℝ} (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) (A : Matrix K N ℝ)
    (b : K → ℝ) :
    (∀ C d, affineError μ Y X A b ≤ affineError μ Y X C d) ↔
      A * covarianceMatrix μ X X = covarianceMatrix μ Y X ∧
        ∀ k, b k = ∫ ω, Y k ω ∂μ - ∑ n, A k n * ∫ ω, X n ω ∂μ := by
  let X' : Option N → Ω → ℝ := fun o => o.elim 1 X
  let ext (C : Matrix K N ℝ) (d : K → ℝ) : Matrix K (Option N) ℝ :=
    of fun k o => o.elim (d k) (C k)
  have hX' (o : Option N) : MemLp (X' o) 2 μ := by
    cases o
    · exact memLp_const 1
    · exact hX _
  have he (C : Matrix K N ℝ) (d : K → ℝ) :
      affineError μ Y X C d = linearError μ Y X' (ext C d) := by
    simp [affineError, linearError, ext, X', Fintype.sum_option, add_comm]
  have hall : (∀ C d, affineError μ Y X A b ≤ affineError μ Y X C d) ↔
      ∀ C, linearError μ Y X' (ext A b) ≤ linearError μ Y X' C := by
    simp only [he]
    refine ⟨fun h C => ?_, fun h C d => h _⟩
    have hC : C = ext (of fun k n => C k (some n)) fun k => C k none := by
      ext k o; cases o <;> rfl
    rw [hC]
    exact h _ _
  rw [hall, forall_linearError_le_iff_orthogonal hY hX', mul_covarianceMatrix_eq_iff hY hX,
    ← forall_and]
  refine forall_congr' fun k => ?_
  have hS : MemLp (fun ω => ∑ n, A k n * X n ω) 2 μ :=
    memLp_finsetSum _ fun n _ => (hX n).const_mul _
  set e : Ω → ℝ := fun ω => Y k ω - ∑ n, A k n * X n ω with hedef
  have he2 : MemLp e 2 μ := (hY k).sub hS
  have hint : ∫ ω, e ω ∂μ = ∫ ω, Y k ω ∂μ - ∑ n, A k n * ∫ ω, X n ω ∂μ := by
    rw [integral_sub ((hY k).integrable one_le_two) (hS.integrable one_le_two),
      integral_finsetSum _ fun n _ => ((hX n).integrable one_le_two).const_mul _]
    simp only [integral_const_mul]
  have h1 (ω : Ω) : Y k ω - ∑ o, ext A b k o * X' o ω = e ω - b k := by
    simp [ext, X', Fintype.sum_option, hedef]; ring
  have h2 : ∫ ω, (e ω - b k) * X' none ω ∂μ = ∫ ω, e ω ∂μ - b k := by
    simp [X', integral_sub (he2.integrable one_le_two) (integrable_const _)]
  have h3 (n : N) : ∫ ω, (e ω - b k) * X' (some n) ω ∂μ =
      cov[e, X n; μ] + (∫ ω, e ω ∂μ - b k) * ∫ ω, X n ω ∂μ := by
    have h : ∫ ω, (e ω - b k) * X n ω ∂μ = ∫ ω, e ω * X n ω ∂μ - b k * ∫ ω, X n ω ∂μ := by
      simp only [sub_mul]
      exact (integral_sub (he2.integrable_mul (hX n))
        (((hX n).integrable one_le_two).const_mul _)).trans (congrArg _ (integral_const_mul _ _))
    rw [covariance_eq_sub he2 (hX n)]
    simp only [X', Option.elim_some, h, Pi.mul_apply]
    ring
  simp only [h1, Option.forall, h2, h3, ← hint]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨fun n => by simpa [h] using h' n, by linarith⟩
  · rintro ⟨h, h'⟩
    exact ⟨by linarith, fun n => by simp [h, h']⟩

/-! ### Gaussian vectors -/

/-- **For jointly Gaussian vectors the best estimate is affine.** The conditional expectation given
`X` is the best affine estimate. -/
theorem condExp_ae_eq_affine [Finite K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, Measurable (Y k)) (hX : ∀ n, Measurable (X n))
    (hG : HasGaussianLaw (fun ω => (fun n => X n ω, fun k => Y k ω)) μ) {A : Matrix K N ℝ}
    (hA : A * covarianceMatrix μ X X = covarianceMatrix μ Y X) (k : K) :
    μ[Y k | MeasurableSpace.comap (fun ω n => X n ω) MeasurableSpace.pi] =ᵐ[μ] fun ω =>
      ∑ n, A k n * X n ω + (∫ ω, Y k ω ∂μ - ∑ n, A k n * ∫ ω, X n ω ∂μ) := by
  have := hG.isProbabilityMeasure
  have := Fintype.ofFinite K
  have hGX : HasGaussianLaw (fun ω n => X n ω) μ :=
    HasGaussianLaw.fst (X := fun ω n => X n ω) (Y := fun ω k => Y k ω) hG
  have hGY : HasGaussianLaw (fun ω k => Y k ω) μ :=
    HasGaussianLaw.snd (X := fun ω n => X n ω) (Y := fun ω k => Y k ω) hG
  have hX2 (n : N) : MemLp (X n) 2 μ := (hGX.eval n).memLp_two
  have hY2 (k : K) : MemLp (Y k) 2 μ := (hGY.eval k).memLp_two
  let e : K → Ω → ℝ := fun k ω => Y k ω - ∑ n, A k n * X n ω
  let L : ((N → ℝ) × (K → ℝ)) →L[ℝ] (N → ℝ) × (K → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.snd ℝ _ _ - (A.mulVecLin.toContinuousLinearMap ∘L
        ContinuousLinearMap.fst ℝ _ _))
  have hGe : HasGaussianLaw (fun ω => (fun n => X n ω, fun k => e k ω)) μ := hG.map_fun L
  have hind := hGe.indepFun_of_covariance_eval fun n k => by
    rw [covariance_comm]; exact (mul_covarianceMatrix_eq_iff hY2 hX2).1 hA k n
  have hXm : Measurable fun ω n => X n ω := Measurable.of_eval hX
  have hem (k : K) : Measurable (e k) :=
    (hY k).sub (Finset.measurable_sum _ fun n _ => (hX n).const_mul _)
  have hevm : Measurable fun ω k => e k ω := Measurable.of_eval hem
  have hS : MemLp (fun ω => ∑ n, A k n * X n ω) 2 μ :=
    memLp_finsetSum _ fun n _ => (hX2 n).const_mul _
  have he2 : MemLp (e k) 2 μ := (hY2 k).sub hS
  have h1 : μ[e k | MeasurableSpace.comap (fun ω n => X n ω) MeasurableSpace.pi] =ᵐ[μ]
      fun _ => ∫ ω, e k ω ∂μ :=
    condExp_indep_eq hevm.comap_le hXm.comap_le
      ((measurable_pi_apply k).comp
        (comap_measurable fun ω k => e k ω)).stronglyMeasurable hind.symm
  have h2 : μ[fun ω => ∑ n, A k n * X n ω |
      MeasurableSpace.comap (fun ω n => X n ω) MeasurableSpace.pi] =
      fun ω => ∑ n, A k n * X n ω :=
    condExp_of_stronglyMeasurable hXm.comap_le (Measurable.stronglyMeasurable
      (Finset.measurable_sum _ fun n _ =>
        ((measurable_pi_apply n).comp (comap_measurable fun ω n => X n ω)).const_mul _))
      (hS.integrable one_le_two)
  have hint : ∫ ω, e k ω ∂μ = ∫ ω, Y k ω ∂μ - ∑ n, A k n * ∫ ω, X n ω ∂μ := by
    rw [integral_sub ((hY2 k).integrable one_le_two) (hS.integrable one_le_two),
      integral_finsetSum _ fun n _ => ((hX2 n).integrable one_le_two).const_mul _]
    simp only [integral_const_mul]
  have hYk : Y k = (fun ω => ∑ n, A k n * X n ω) + e k := by
    funext ω; simp [e]
  rw [hYk]
  refine (condExp_add (hS.integrable one_le_two) (he2.integrable one_le_two) _).trans ?_
  rw [h2]
  filter_upwards [h1] with ω h
  rw [Pi.add_apply, h, hint, ← hYk]

end Cslib.Probability
