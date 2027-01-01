/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import CslibFrontier.Foundations.Probability.Gaussian.Correlated
public import CslibFrontier.Foundations.Probability.Gaussian.Quantile
public import CslibFrontier.Foundations.Probability.Gaussian.ThresholdCut
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.Probability.Moments.Variance
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Divergence.Gaussian
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.MutualInformation.Projection
import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Probability.Pinsker
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Raghavendra--Tan Gaussian Threshold Rounding and Cardinality Rebalancing

Formalizes Raghavendra and Tan (SODA 2012, arXiv:1110.1064v1, Section 5):
1. **Algorithm 5.3:** `orthComponent`, `normalizedOrth`, `thresholdRoundVec`/`thresholdRound`
   (with boundary `μ = ±1`), marginal bias preservation, antipodal symmetry, pairwise cut formula
   `quadrantCutProb`, RT12 Lemma 5.4 (`(√2 + 1) * √ε`), and positive-correlation SDP domination.
2. **Bivariate Gaussian KL & Lemma 5.5:** exact `-(1 / 2) * log (1 - ρ²)` mutual information/KL,
   Gaussian data-processing bound (`measureMutualInfo_jointRoundLaw_le_gaussian`),
   `3 * ζ^(1/3)` nats / `5 * ζ^(1/3)` bits mutual information bounds, Pinsker (`5 * ζ^(1/6)`) and
   HGR (`|⟪w₁, w₂⟫|`) covariance.
3. **Theorem 5.6 & Corollary 5.7:** exact expectation, covariance expansion, HGR/info-theoretic
   variance bounds for `weightedBalance`, and Chebyshev tails. Note that arXiv:1110.1064v1
   Corollary 5.7 (p. 14) prints an `α^(1/24)` exponent typo (which fails Chebyshev against Theorem
   5.6's `O(α^(1/12))` variance); `prob_abs_weightedBalance_sub_ge_le_rt12` proves the sound
   `≤ 5 * α^(1/36)` bound at deviation `α^(1/36)` alongside the sharper HGR `α^(1/3)` bound.
4. **Section 5.4 rebalancing:** unified `exists_exact_cardinality_rebalance` for `|S| ≥ m` and
   `|S| < m`, reusing `Cslib.WeightedCut.cutWeight`.

## Attribution

Clean-room formalization building read-only on merged `CslibFrontier` modules by Vincent Liew
(`Quantile`, `Correlated`, `Moments`), Samuel Schlesinger (`ThresholdCut`, `WeightedCut`,
`Multivariate`, `Real`, `Moments`, `Divergence`, `Entropy`, `MutualInformation`,
`MutualInformation.DataProcessing`, `Pinsker`, `PMF.ToMeasure`, `Product`, `FinsetCard`), Davide
Paglieri (`Real`), Renfei Zhou (`WeightedCut`), Matthew Doty (`Divergence.Gaussian`), Brandon Weeks
(`Divergence`, `MutualInformation.Measure`, `MutualInformation.Projection`), and Christian
Reitwiessner (`MutualInformation.DataProcessing`, `PMF.ToMeasure`).

## References

* P. Raghavendra and N. Tan, *Approximating CSPs with Global Cardinality Constraints Using SDP
  Hierarchies*, SODA 2012, pp. 373--387 (arXiv:1110.1064v1, Section 5).
* [CoverThomas2006]; [ODonnell2014], Chapter 11; [GoemansWilliamson1995].
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open Cslib.ForMathlib.ProbabilityTheory Cslib.Probability
open scoped NNReal ENNReal RealInnerProductSpace BigOperators

namespace Cslib.Algorithms.Optimization.SDP.Cardinality

/-! ### Orthogonal decomposition and `±1` signs -/

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Component of `u` orthogonal to anchor vector `I`: `u - ⟪u, I⟫ • I`. -/
def orthComponent (I u : E) : E := u - ⟪u, I⟫ • I
@[scoped grind =] theorem orthComponent_def (I u : E) : orthComponent I u = u - ⟪u, I⟫ • I := by
  rw [orthComponent]
@[simp, scoped grind =] theorem orthComponent_self {I : E} (hI : ‖I‖ = 1) :
    orthComponent I I = 0 := by
  rw [orthComponent_def, real_inner_self_eq_norm_sq, hI, one_pow, one_smul, sub_self]
@[simp, scoped grind =] theorem orthComponent_neg (I u : E) :
    orthComponent I (-u) = -orthComponent I u := by
  rw [orthComponent_def, orthComponent_def, inner_neg_left, neg_smul]; abel
@[simp, scoped grind =] theorem inner_orthComponent_right {I : E} (hI : ‖I‖ = 1) (u : E) :
    ⟪orthComponent I u, I⟫ = 0 := by
  rw [orthComponent_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hI]; ring
@[scoped grind =] theorem norm_orthComponent_sq {I u : E} (hI : ‖I‖ = 1) (hu : ‖u‖ = 1) :
    ‖orthComponent I u‖ ^ 2 = 1 - ⟪u, I⟫ ^ 2 := by
  rw [orthComponent_def, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, hu, hI]; ring
@[scoped grind =] theorem norm_orthComponent_eq_sqrt {I u : E} (hI : ‖I‖ = 1) (hu : ‖u‖ = 1) :
    ‖orthComponent I u‖ = √(1 - ⟪u, I⟫ ^ 2) := by
  rw [← sqrt_sq (norm_nonneg _), norm_orthComponent_sq hI hu]
@[scoped grind =] theorem inner_orthComponent_eq {I : E} (hI : ‖I‖ = 1) (u v : E) :
    ⟪orthComponent I u, orthComponent I v⟫ = ⟪u, v⟫ - ⟪u, I⟫ * ⟪v, I⟫ := by
  rw [orthComponent_def, orthComponent_def, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hI, real_inner_comm v I]; ring

/-- Unit-normalized orthogonal component `(‖orthComponent I u‖)⁻¹ • orthComponent I u`. -/
noncomputable def normalizedOrth (I u : E) : E := (‖orthComponent I u‖)⁻¹ • orthComponent I u
@[scoped grind =] theorem normalizedOrth_def (I u : E) :
    normalizedOrth I u = (‖orthComponent I u‖)⁻¹ • orthComponent I u := by rw [normalizedOrth]
@[simp, scoped grind =] theorem normalizedOrth_neg (I u : E) :
    normalizedOrth I (-u) = -normalizedOrth I u := by
  rw [normalizedOrth_def, normalizedOrth_def, orthComponent_neg, norm_neg, smul_neg]
theorem norm_normalizedOrth_of_ne {I u : E} (h : orthComponent I u ≠ 0) :
    ‖normalizedOrth I u‖ = 1 := by
  rw [normalizedOrth_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
@[simp] theorem norm_normalizedOrth_le_one (I u : E) : ‖normalizedOrth I u‖ ≤ 1 := by
  by_cases h : orthComponent I u = 0
  · simp [normalizedOrth_def, h]
  · exact (norm_normalizedOrth_of_ne h).le

theorem abs_inner_normalizedOrth_le_one (I u v : E) :
    |⟪normalizedOrth I u, normalizedOrth I v⟫| ≤ 1 :=
  (abs_real_inner_le_norm _ _).trans <| by
    nlinarith [norm_normalizedOrth_le_one I u, norm_normalizedOrth_le_one I v,
      norm_nonneg (normalizedOrth I u), norm_nonneg (normalizedOrth I v)]
theorem orthComponent_ne_zero_of_abs_inner_lt_one {I u : E} (hI : ‖I‖ = 1) (hu : ‖u‖ = 1)
    (h : |⟪u, I⟫| < 1) : orthComponent I u ≠ 0 := by
  intro h0
  have hsq := norm_orthComponent_sq hI hu
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith [(sq_lt_one_iff_abs_lt_one _).2 h]
theorem inner_orthComponent_eq_mul_inner_normalizedOrth (I u v : E) :
    ⟪orthComponent I u, orthComponent I v⟫ =
      ‖orthComponent I u‖ * ‖orthComponent I v‖ * ⟪normalizedOrth I u, normalizedOrth I v⟫ := by
  by_cases hu : orthComponent I u = 0; · simp [hu]
  by_cases hv : orthComponent I v = 0; · simp [hv]
  rw [normalizedOrth_def, normalizedOrth_def, real_inner_smul_left, real_inner_smul_right]
  field_simp [norm_ne_zero_iff.2 hu, norm_ne_zero_iff.2 hv]
theorem inner_eq_bias_mul_add_sqrt {I u v : E} (hI : ‖I‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪u, v⟫ = ⟪u, I⟫ * ⟪v, I⟫ +
      √(1 - ⟪u, I⟫ ^ 2) * √(1 - ⟪v, I⟫ ^ 2) * ⟪normalizedOrth I u, normalizedOrth I v⟫ := by
  have h := inner_orthComponent_eq hI u v
  rw [inner_orthComponent_eq_mul_inner_normalizedOrth, norm_orthComponent_eq_sqrt hI hu,
    norm_orthComponent_eq_sqrt hI hv] at h
  linarith

/-- `±1` encoding of a Boolean outcome: `true ↦ 1`, `false ↦ -1`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1
@[scoped grind =] theorem boolSign_def (b : Bool) :
    boolSign b = if b then 1 else -1 := by rw [boolSign]
@[simp, scoped grind =] theorem boolSign_true : boolSign true = 1 := by rw [boolSign_def]; rfl
@[simp, scoped grind =] theorem boolSign_false : boolSign false = -1 := by rw [boolSign_def]; rfl
@[simp, scoped grind =] theorem boolSign_sq (b : Bool) :
    boolSign b ^ 2 = 1 := by cases b <;> norm_num
@[simp, scoped grind =] theorem abs_boolSign (b : Bool) :
    |boolSign b| = 1 := by cases b <;> norm_num
@[simp, scoped grind =] theorem boolSign_not (b : Bool) :
    boolSign (!b) = -boolSign b := by cases b <;> norm_num

end Geometry

/-! ### Algorithm 5.3: Gaussian threshold rounding -/

section Algorithm53

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Raghavendra--Tan Algorithm 5.3** (single-vector Gaussian threshold rounding). -/
noncomputable def thresholdRoundVec (I u g : E) : Bool :=
  if 1 ≤ ⟪u, I⟫ then true
  else if ⟪u, I⟫ ≤ -1 then false
  else if ⟪normalizedOrth I u, g⟫ ≤ gaussianQuantile ((⟪u, I⟫ + 1) / 2) then true else false
@[scoped grind =] theorem thresholdRoundVec_def (I u g : E) :
    thresholdRoundVec I u g =
      if 1 ≤ ⟪u, I⟫ then true
      else if ⟪u, I⟫ ≤ -1 then false
      else if ⟪normalizedOrth I u, g⟫ ≤ gaussianQuantile ((⟪u, I⟫ + 1) / 2) then true
      else false := by rw [thresholdRoundVec]
@[simp, scoped grind =] theorem thresholdRoundVec_self {I : E} (hI : ‖I‖ = 1) (g : E) :
    thresholdRoundVec I I g = true := by simp [thresholdRoundVec_def, hI]
@[simp, scoped grind =] theorem thresholdRoundVec_neg_self {I : E} (hI : ‖I‖ = 1) (g : E) :
    thresholdRoundVec I (-I) g = false := by
  rw [thresholdRoundVec_def, inner_neg_left, real_inner_self_eq_norm_sq, hI, one_pow]
  norm_num

/-- **Raghavendra--Tan Algorithm 5.3** applied coordinatewise to an SDP family `v : V → E`. -/
noncomputable def thresholdRound {V : Type*} (I : E) (v : V → E) (g : E) (i : V) : Bool :=
  thresholdRoundVec I (v i) g
@[scoped grind =] theorem thresholdRound_def {V : Type*} (I : E) (v : V → E) (g : E) (i : V) :
    thresholdRound I v g i = thresholdRoundVec I (v i) g := by rw [thresholdRound]

variable [MeasurableSpace E] [BorelSpace E]

@[fun_prop] theorem measurable_thresholdRoundVec (I u : E) :
    Measurable (thresholdRoundVec I u) := by
  unfold thresholdRoundVec
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const.ite
      (measurableSet_le (by fun_prop : Measurable fun g : E => ⟪normalizedOrth I u, g⟫)
        measurable_const) measurable_const
@[fun_prop] theorem measurable_thresholdRound {V : Type*} (I : E) (v : V → E) :
    Measurable (thresholdRound I v) :=
  measurable_pi_iff.2 fun i => measurable_thresholdRoundVec I (v i)

variable [FiniteDimensional ℝ E]

/-- **Antipodal symmetry (vector negation)**: negating unit `u` flips `thresholdRoundVec I u g`
almost surely under `stdGaussian E`. -/
theorem thresholdRoundVec_neg_ae {I u : E} (hI : ‖I‖ = 1) (hu : ‖u‖ = 1) :
    ∀ᵐ g ∂stdGaussian E, thresholdRoundVec I (-u) g = !(thresholdRoundVec I u g) := by
  have habs : |⟪u, I⟫| ≤ 1 := by simpa [hu, hI] using abs_real_inner_le_norm u I
  rcases (abs_le.1 habs).2.eq_or_lt with h1 | hlt1
  · exact ae_of_all _ fun _ => by simp [thresholdRoundVec_def, h1]
  rcases (abs_le.1 habs).1.eq_or_lt with hm1 | hgt1
  · exact ae_of_all _ fun _ => by simp [thresholdRoundVec_def, ← hm1]
  have hmap := stdGaussian_map_inner_unit (norm_normalizedOrth_of_ne
    (orthComponent_ne_zero_of_abs_inner_lt_one hI hu (abs_lt.2 ⟨hgt1, hlt1⟩)))
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  set t := gaussianQuantile ((⟪u, I⟫ + 1) / 2)
  have htneg : gaussianQuantile ((-⟪u, I⟫ + 1) / 2) = -t := by
    rw [show (-⟪u, I⟫ + 1) / 2 = 1 - (⟪u, I⟫ + 1) / 2 by ring,
      gaussianQuantile_one_sub ⟨by linarith, by linarith⟩]
  filter_upwards [ae_of_ae_map (f := fun g => ⟪normalizedOrth I u, g⟫) (by fun_prop)
    (hmap.symm ▸ Measure.ae_ne (gaussianReal 0 1) t)] with g hg
  simp only [thresholdRoundVec_def, normalizedOrth_neg, inner_neg_left, htneg,
    not_le.2 hlt1, not_le.2 hgt1, show ¬(1 ≤ -⟪u, I⟫) by linarith,
    show ¬(-⟪u, I⟫ ≤ -1) by linarith, ↓reduceIte]
  by_cases hle : ⟪normalizedOrth I u, g⟫ ≤ t
  · simp [t, hle, not_le.2 (by linarith [lt_of_le_of_ne hle hg] : -t < -⟪normalizedOrth I u, g⟫)]
  · simp [t, hle, show -⟪normalizedOrth I u, g⟫ ≤ -t by linarith]

/-- **Marginal bias preservation (Boolean form)**:
`P[thresholdRoundVec I u g = true] = (⟪u, I⟫ + 1) / 2`. -/
theorem prob_thresholdRoundVec_true {I u : E} (hI : ‖I‖ = 1) (hu : ‖u‖ = 1) :
    (stdGaussian E).real {g | thresholdRoundVec I u g = true} = (⟪u, I⟫ + 1) / 2 := by
  have habs : |⟪u, I⟫| ≤ 1 := by simpa [hu, hI] using abs_real_inner_le_norm u I
  rcases (abs_le.1 habs).2.eq_or_lt with h1 | hlt1
  · simp only [thresholdRoundVec_def, h1, le_refl, ↓reduceIte, Set.ofPred_true, probReal_univ]
    norm_num
  rcases (abs_le.1 habs).1.eq_or_lt with hm1 | hgt1
  · rw [show {g : E | thresholdRoundVec I u g = true} = ∅ by
      ext g
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, thresholdRoundVec_def, ← hm1]
      norm_num, measureReal_empty]
    linarith
  have hmap := stdGaussian_map_inner_unit (norm_normalizedOrth_of_ne
    (orthComponent_ne_zero_of_abs_inner_lt_one hI hu (abs_lt.2 ⟨hgt1, hlt1⟩)))
  rw [show {g : E | thresholdRoundVec I u g = true} =
      (fun g => ⟪normalizedOrth I u, g⟫) ⁻¹' Iic (gaussianQuantile ((⟪u, I⟫ + 1) / 2)) by
      ext g; simp [thresholdRoundVec_def, not_le.2 hlt1, not_le.2 hgt1],
    ← map_measureReal_apply (by fun_prop : Measurable fun g : E => ⟪normalizedOrth I u, g⟫)
      measurableSet_Iic, hmap, ← cdf_eq_real, cdf_gaussianQuantile ⟨by linarith, by linarith⟩]

/-- **Marginal bias preservation (`±1` sign expectation)**:
`E[boolSign (thresholdRoundVec I u g)] = ⟪u, I⟫`. -/
theorem integral_boolSign_thresholdRoundVec {I u : E} (hI : ‖I‖ = 1) (hu : ‖u‖ = 1) :
    ∫ g, boolSign (thresholdRoundVec I u g) ∂stdGaussian E = ⟪u, I⟫ := by
  have hms : MeasurableSet {g : E | thresholdRoundVec I u g = true} :=
    (measurableSet_singleton true).preimage (measurable_thresholdRoundVec I u)
  rw [show (fun g => boolSign (thresholdRoundVec I u g)) =
      fun g => 2 * {g | thresholdRoundVec I u g = true}.indicator (1 : E → ℝ) g - 1 by
      funext g; cases h : thresholdRoundVec I u g <;> simp [boolSign_def, indicator, h]; norm_num,
    integral_sub (((integrable_const _).indicator hms).const_mul 2) (integrable_const _),
    integral_const_mul, integral_indicator_one hms, prob_thresholdRoundVec_true hI hu,
    integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring

/-- Product expectation of two rounded `±1` signs equals `1 - 2 * P[cut]`. -/
theorem integral_boolSign_mul_thresholdRoundVec_eq (I u v : E) :
    ∫ g, boolSign (thresholdRoundVec I u g) * boolSign (thresholdRoundVec I v g) ∂stdGaussian E =
      1 - 2 * (stdGaussian E).real {g | thresholdRoundVec I u g ≠ thresholdRoundVec I v g} := by
  have hms : MeasurableSet {g : E | thresholdRoundVec I u g ≠ thresholdRoundVec I v g} :=
    (measurableSet_diagonal (α := Bool)).compl.preimage
      ((measurable_thresholdRoundVec I u).prodMk (measurable_thresholdRoundVec I v))
  rw [show (fun g => boolSign (thresholdRoundVec I u g) * boolSign (thresholdRoundVec I v g)) =
      fun g => 1 - 2 * {g | thresholdRoundVec I u g ≠ thresholdRoundVec I v g}.indicator
        (1 : E → ℝ) g by
      funext g
      cases h1 : thresholdRoundVec I u g <;> cases h2 : thresholdRoundVec I v g <;>
        simp [boolSign_def, indicator, h1, h2] <;> norm_num,
    integral_sub (integrable_const _) (((integrable_const _).indicator hms).const_mul 2),
    integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
    integral_indicator_one hms]

private theorem prob_thresholdRoundVec_ne_of_abs_eq_one {I u v : E} (hI : ‖I‖ = 1) (hv : ‖v‖ = 1)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (hμ₁ : |⟪u, I⟫| = 1) :
    (stdGaussian E).real {g | thresholdRoundVec I u g ≠ thresholdRoundVec I v g} =
      quadrantCutProb ((⟪u, I⟫ + 1) / 2) ((⟪v, I⟫ + 1) / 2) ρ := by
  have hμ₂ : |⟪v, I⟫| ≤ 1 := by simpa [hv, hI] using abs_real_inner_le_norm v I
  have hp₂0 : 0 ≤ (⟪v, I⟫ + 1) / 2 := by linarith [(abs_le.1 hμ₂).1]
  have hp₂1 : (⟪v, I⟫ + 1) / 2 ≤ 1 := by linarith [(abs_le.1 hμ₂).2]
  rcases eq_or_eq_neg_of_abs_eq hμ₁ with h1 | hm1
  · have hmv : MeasurableSet {g : E | thresholdRoundVec I v g = true} :=
      (measurableSet_singleton true).preimage (measurable_thresholdRoundVec I v)
    rw [show (⟪u, I⟫ + 1) / 2 = 1 by linarith, quadrantCutProb_one_left hρ hp₂0 hp₂1,
      ← prob_thresholdRoundVec_true hI hv, ← probReal_compl_eq_one_sub hmv]
    congr 1; ext g; simp [thresholdRoundVec_def, h1]
  · rw [show (⟪u, I⟫ + 1) / 2 = 0 by linarith, quadrantCutProb_zero_left hρ hp₂0 hp₂1,
      ← prob_thresholdRoundVec_true hI hv]
    have huf : ∀ g, thresholdRoundVec I u g = false := fun g => by
      rw [thresholdRoundVec_def, hm1]; norm_num
    exact congrArg _ (Set.ext fun g => by
      simp only [Set.mem_ofPred_eq, huf]; cases thresholdRoundVec I v g <;> simp)

/-- **Pairwise cut probability formula**: for unit `I, u, v` and orthogonal correlation
`ρ ∈ [-1, 1]`, `P[thresholdRoundVec I u g ≠ thresholdRoundVec I v g] = quadrantCutProb p₁ p₂ ρ`. -/
theorem prob_thresholdRoundVec_ne_eq_quadrantCutProb {I u v : E} (hI : ‖I‖ = 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hcorr : ⟪orthComponent I u, orthComponent I v⟫ =
      ‖orthComponent I u‖ * ‖orthComponent I v‖ * ρ) :
    (stdGaussian E).real {g | thresholdRoundVec I u g ≠ thresholdRoundVec I v g} =
      quadrantCutProb ((⟪u, I⟫ + 1) / 2) ((⟪v, I⟫ + 1) / 2) ρ := by
  have hμ₁ : |⟪u, I⟫| ≤ 1 := by simpa [hu, hI] using abs_real_inner_le_norm u I
  have hμ₂ : |⟪v, I⟫| ≤ 1 := by simpa [hv, hI] using abs_real_inner_le_norm v I
  rcases hμ₁.eq_or_lt with heq1 | hlt1
  · exact prob_thresholdRoundVec_ne_of_abs_eq_one hI hv hρ heq1
  rcases hμ₂.eq_or_lt with heq2 | hlt2
  · rw [quadrantCutProb_comm hρ (by linarith [(abs_le.1 hμ₁).1]) (by linarith [(abs_le.1 hμ₁).2])
      (by linarith [(abs_le.1 hμ₂).1]) (by linarith [(abs_le.1 hμ₂).2]),
      ← prob_thresholdRoundVec_ne_of_abs_eq_one hI hu hρ heq2]
    congr 1; ext g; exact ne_comm
  have hne1 := orthComponent_ne_zero_of_abs_inner_lt_one hI hu hlt1
  have hne2 := orthComponent_ne_zero_of_abs_inner_lt_one hI hv hlt2
  have hρ_eq : ⟪normalizedOrth I u, normalizedOrth I v⟫ = ρ :=
    mul_left_cancel₀ (mul_ne_zero (norm_ne_zero_iff.2 hne1) (norm_ne_zero_iff.2 hne2))
      (hcorr ▸ inner_orthComponent_eq_mul_inner_normalizedOrth I u v).symm
  have hmap := hρ_eq ▸ stdGaussian_map_inner_prod_eq_correlatedGaussian
    (norm_normalizedOrth_of_ne hne1) (norm_normalizedOrth_of_ne hne2)
  set t₁ := gaussianQuantile ((⟪u, I⟫ + 1) / 2)
  set t₂ := gaussianQuantile ((⟪v, I⟫ + 1) / 2)
  have hms : MeasurableSet {p : ℝ × ℝ | (p.1 ≤ t₁) ≠ (p.2 ≤ t₂)} := by
    rw [show {p : ℝ × ℝ | (p.1 ≤ t₁) ≠ (p.2 ≤ t₂)} =
        (Iic t₁ ×ˢ (Iic t₂)ᶜ) ∪ ((Iic t₁)ᶜ ×ˢ Iic t₂) by
      ext p; simp only [Set.mem_ofPred_eq, mem_union, mem_prod, mem_Iic, mem_compl_iff]
      by_cases h1 : p.1 ≤ t₁ <;> by_cases h2 : p.2 ≤ t₂ <;> simp [h1, h2]]
    exact (measurableSet_Iic.prod measurableSet_Iic.compl).union
      (measurableSet_Iic.compl.prod measurableSet_Iic)
  have hset : {g : E | thresholdRoundVec I u g ≠ thresholdRoundVec I v g} =
      (fun g => (⟪normalizedOrth I u, g⟫, ⟪normalizedOrth I v, g⟫)) ⁻¹'
        {p : ℝ × ℝ | (p.1 ≤ t₁) ≠ (p.2 ≤ t₂)} := by
    ext g
    simp only [Set.mem_ofPred_eq, mem_preimage, thresholdRoundVec_def,
      not_le.2 (abs_lt.1 hlt1).2, not_le.2 (abs_lt.1 hlt1).1,
      not_le.2 (abs_lt.1 hlt2).2, not_le.2 (abs_lt.1 hlt2).1, ↓reduceIte, t₁, t₂]
    by_cases h1 : ⟪normalizedOrth I u, g⟫ ≤ t₁ <;> by_cases h2 : ⟪normalizedOrth I v, g⟫ ≤ t₂ <;>
      simp_all
  rw [hset, ← map_measureReal_apply
      (by fun_prop : Measurable fun g : E => (⟪normalizedOrth I u, g⟫, ⟪normalizedOrth I v, g⟫))
      hms, hmap, ← thresholdCutProb_def, ← quadrantCutProb_cdf_cdf,
    cdf_gaussianQuantile ⟨by linarith [(abs_lt.1 hlt1).1], by linarith [(abs_lt.1 hlt1).2]⟩,
    cdf_gaussianQuantile ⟨by linarith [(abs_lt.1 hlt2).1], by linarith [(abs_lt.1 hlt2).2]⟩]

/-- **Raghavendra--Tan Lemma 5.4**: if unit SDP vectors `u, v` satisfy `‖u - v‖² / 4 ≤ ε`, then
`P[thresholdRoundVec I u g ≠ thresholdRoundVec I v g] ≤ (√2 + 1) * √ε`. -/
theorem prob_thresholdRoundVec_ne_le_of_dist_le {I u v : E} (hI : ‖I‖ = 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {ε : ℝ} (hdist : ‖u - v‖ ^ 2 / 4 ≤ ε) :
    (stdGaussian E).real {g | thresholdRoundVec I u g ≠ thresholdRoundVec I v g} ≤
      (√2 + 1) * √ε := by
  have hρ := abs_inner_normalizedOrth_le_one I u v
  rw [prob_thresholdRoundVec_ne_eq_quadrantCutProb hI hu hv hρ
    (inner_orthComponent_eq_mul_inner_normalizedOrth I u v)]
  exact quadrantCutProb_le_of_bias_corr (by simpa [hu, hI] using abs_real_inner_le_norm u I)
    (by simpa [hv, hI] using abs_real_inner_le_norm v I) hρ
    (by rwa [← inner_eq_bias_mul_add_sqrt hI hu hv,
      ← show ‖u - v‖ ^ 2 / 4 = (1 - ⟪u, v⟫) / 2 by rw [norm_sub_sq_real, hu, hv]; ring])

/-- **Positive-correlation SDP domination**: when `0 ≤ ⟪orthComponent I u, orthComponent I v⟫`,
threshold rounding cuts `(u, v)` with probability at least `(1 - ⟪u, v⟫) / 2`. -/
theorem prob_thresholdRoundVec_ne_ge_sdp_of_nonneg {I u v : E} (hI : ‖I‖ = 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hpos : 0 ≤ ⟪orthComponent I u, orthComponent I v⟫) :
    (1 - ⟪u, v⟫) / 2 ≤
      (stdGaussian E).real {g | thresholdRoundVec I u g ≠ thresholdRoundVec I v g} := by
  set ρ := ⟪normalizedOrth I u, normalizedOrth I v⟫
  have hρ : |ρ| ≤ 1 := abs_inner_normalizedOrth_le_one I u v
  have hρ0 : 0 ≤ ρ := by
    by_cases hu0 : orthComponent I u = 0
    · simp [ρ, normalizedOrth_def, hu0]
    by_cases hv0 : orthComponent I v = 0
    · simp [ρ, normalizedOrth_def, hv0]
    exact nonneg_of_mul_nonneg_right (inner_orthComponent_eq_mul_inner_normalizedOrth I u v ▸ hpos)
      (mul_pos (norm_pos_iff.2 hu0) (norm_pos_iff.2 hv0))
  have hμ₁ : |⟪u, I⟫| ≤ 1 := by simpa [hu, hI] using abs_real_inner_le_norm u I
  have hμ₂ : |⟪v, I⟫| ≤ 1 := by simpa [hv, hI] using abs_real_inner_le_norm v I
  rw [prob_thresholdRoundVec_ne_eq_quadrantCutProb hI hu hv hρ
    (inner_orthComponent_eq_mul_inner_normalizedOrth I u v)]
  simpa only [show ∀ x : ℝ, 2 * ((x + 1) / 2) - 1 = x from fun x => by ring,
    inner_eq_bias_mul_add_sqrt hI hu hv, sub_add_eq_sub_sub] using
    quadrantCutProb_ge_sdp_of_nonneg (ρ := ρ) (p₁ := (⟪u, I⟫ + 1) / 2) (p₂ := (⟪v, I⟫ + 1) / 2)
      hρ0 (abs_le.1 hρ).2 (by linarith [(abs_le.1 hμ₁).1]) (by linarith [(abs_le.1 hμ₁).2])
      (by linarith [(abs_le.1 hμ₂).1]) (by linarith [(abs_le.1 hμ₂).2])

end Algorithm53

/-! ### Bivariate Gaussian mutual information and Raghavendra--Tan Lemma 5.5 -/

section Lemma55

/-- **Bivariate Gaussian mutual information**: for `|ρ| < 1`,
`measureMutualInfo (correlatedGaussian ρ) = ENNReal.ofReal (-(1 / 2) * log (1 - ρ²))`. -/
theorem measureMutualInfo_correlatedGaussian {ρ : ℝ} (hρ : |ρ| < 1) :
    measureMutualInfo (correlatedGaussian ρ) =
      ENNReal.ofReal (-(1 / 2) * Real.log (1 - ρ ^ 2)) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)
  set γ := gaussianReal 0 1
  let f : ℝ × ℝ → ℝ := fun p => ρ * p.1 + √(1 - ρ ^ 2) * p.2
  have hf : Measurable f := by unfold f; fun_prop
  let κ : Kernel ℝ ℝ := (Kernel.id ×ₖ Kernel.const ℝ γ).map f
  let : IsMarkovKernel κ := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ Kernel.const ℝ γ) hf
  have hκx (x : ℝ) : κ x = gaussianReal (ρ * x) (Real.toNNReal (1 - ρ ^ 2)) := by
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hf (by fun_prop),
      show f ∘ Prod.mk x = (ρ * x + ·) ∘ (√(1 - ρ ^ 2) * ·) by funext y; rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp [Real.coe_toNNReal _ h1ρ.le, sq_sqrt h1ρ.le]
  have hcomp : γ ⊗ₘ κ = correlatedGaussian ρ := by
    ext s hs
    rw [Measure.compProd_apply hs, correlatedGaussian_def,
      Measure.map_apply (measurable_fst.prodMk hf) hs,
      ← lintegral_indicator_one (hs.preimage (measurable_fst.prodMk hf)),
      lintegral_prod _ (measurable_one.indicator
        (hs.preimage (measurable_fst.prodMk hf))).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.map_apply hf (hs.preimage measurable_prodMk_left),
      ← lintegral_indicator_one ((hs.preimage measurable_prodMk_left).preimage hf),
      Measure.dirac_prod, lintegral_map (measurable_one.indicator
        ((hs.preimage measurable_prodMk_left).preimage hf)) (by fun_prop)]
    rfl
  rw [← hcomp, measureMutualInfo_compProd_eq_lintegral, show κ ∘ₘ γ = γ by
    rw [← Measure.snd_compProd, hcomp, Measure.snd, correlatedGaussian_map_snd hρ.le]]
  simp_rw [show ∀ x : ℝ, klDiv (κ x) γ =
      ENNReal.ofReal ((-Real.log (1 - ρ ^ 2) + ρ ^ 2 * (x ^ 2 - 1)) / 2) from fun x => by
    rw [hκx x]
    dsimp only [γ]
    rw [klDiv_gaussianReal _ _ (ne_of_gt (Real.toNNReal_pos.2 h1ρ)) one_ne_zero]
    congr 1
    simp only [NNReal.coe_one, Real.coe_toNNReal _ h1ρ.le, one_div, Real.log_inv, sub_zero, div_one]
    ring]
  have hsq : Integrable (fun x : ℝ => x ^ 2) γ :=
    integrable_of_abs_le_poly_gaussianReal 0 1 (by fun_prop) (C := 1) (k := 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg x)]; nlinarith [abs_nonneg x, sq_abs x]
  have hsub : Integrable (fun x : ℝ => ρ ^ 2 * (x ^ 2 - 1)) γ :=
    (hsq.sub (integrable_const 1)).const_mul _
  have hint : Integrable (fun x : ℝ => (-Real.log (1 - ρ ^ 2) + ρ ^ 2 * (x ^ 2 - 1)) / 2) γ :=
    ((integrable_const _).add hsub).div_const 2
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x => by
      dsimp only [Pi.zero_apply]
      nlinarith [Real.log_le_sub_one_of_pos h1ρ, sq_nonneg (ρ * x), mul_pow ρ x 2])]
  congr 1
  rw [integral_div, integral_add (integrable_const _) hsub, integral_const_mul,
    integral_sub hsq (integrable_const 1), integral_sq_gaussianReal, integral_const,
    integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul]
  ring

/-- **Bivariate Gaussian KL divergence**: for `|ρ| < 1`,
`klDiv (correlatedGaussian ρ) (γ.prod γ) = ENNReal.ofReal (-(1 / 2) * log (1 - ρ²))`. -/
theorem klDiv_correlatedGaussian_prod {ρ : ℝ} (hρ : |ρ| < 1) :
    klDiv (correlatedGaussian ρ) ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ENNReal.ofReal (-(1 / 2) * Real.log (1 - ρ ^ 2)) := by
  have h := measureMutualInfo_correlatedGaussian hρ
  rwa [measureMutualInfo, Measure.fst, correlatedGaussian_map_fst, Measure.snd,
    correlatedGaussian_map_snd hρ.le] at h

private theorem log_two_mul_entropy_bool_le (p : PMF Bool) :
    Real.log 2 * Cslib.Probability.PMF.entropy p ≤
      4 * √((p true).toReal * (1 - (p true).toReal)) := by
  have hfa : (p false).toReal = 1 - (p true).toReal := by
    rw [← Cslib.Probability.PMF.measureReal_toMeasure_singleton,
      show ({false} : Set Bool) = {true}ᶜ by ext b; cases b <;> simp,
      probReal_compl_eq_one_sub (measurableSet_singleton true),
      Cslib.Probability.PMF.measureReal_toMeasure_singleton]
  have hterm {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : -x * Real.log x ≤ 2 * √(x * (1 - x)) := by
    rcases hx0.eq_or_lt with rfl | hxpos
    · simp
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 (sqrt_pos.2 hxpos))
    rw [Real.log_inv, Real.log_sqrt hx0] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * x)
    have hinv : x * (√x)⁻¹ = √x := by
      rw [← div_eq_mul_inv, div_eq_iff (sqrt_pos.2 hxpos).ne', mul_self_sqrt hx0]
    nlinarith [hmul, hinv, sq_sqrt hx0, sq_sqrt (mul_nonneg hx0 (sub_nonneg.2 hx1)), sqrt_nonneg x,
      sqrt_nonneg (x * (1 - x)),
      mul_nonneg hx0 (show 0 ≤ √x - x by nlinarith [sq_sqrt hx0, sqrt_nonneg x])]
  rw [Cslib.Probability.PMF.entropy_eq_sum, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Fintype.sum_bool, hfa, Real.negMulLog, Real.negMulLog]
  have hb := hterm (show 0 ≤ 1 - (p true).toReal by linarith [ENNReal.toReal_nonneg (a := p false)])
    (by linarith [ENNReal.toReal_nonneg (a := p true)])
  rw [show (1 - (p true).toReal) * (1 - (1 - (p true).toReal)) =
    (p true).toReal * (1 - (p true).toReal) by ring] at hb
  linarith [hterm ENNReal.toReal_nonneg (by linarith [ENNReal.toReal_nonneg (a := p false)]), hb]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Joint law on `Bool × Bool` of Algorithm 5.3 rounded signs. -/
noncomputable def jointRoundLaw (I u v : E) : Measure (Bool × Bool) :=
  (stdGaussian E).map fun g => (thresholdRoundVec I u g, thresholdRoundVec I v g)
@[scoped grind =] theorem jointRoundLaw_def (I u v : E) :
    jointRoundLaw I u v =
      (stdGaussian E).map fun g => (thresholdRoundVec I u g, thresholdRoundVec I v g) := by
  rw [jointRoundLaw]

variable [BorelSpace E]

instance isProbabilityMeasure_jointRoundLaw (I u v : E) :
    IsProbabilityMeasure (jointRoundLaw I u v) :=
  (Measure.isProbabilityMeasure_map_iff
    ((measurable_thresholdRoundVec I u).prodMk (measurable_thresholdRoundVec I v)).aemeasurable).2
    inferInstance
@[simp] theorem fst_jointRoundLaw (I u v : E) :
    (jointRoundLaw I u v).fst = (stdGaussian E).map (thresholdRoundVec I u) := by
  rw [Measure.fst, jointRoundLaw_def, Measure.map_map measurable_fst
    ((measurable_thresholdRoundVec I u).prodMk (measurable_thresholdRoundVec I v))]
  rfl
@[simp] theorem snd_jointRoundLaw (I u v : E) :
    (jointRoundLaw I u v).snd = (stdGaussian E).map (thresholdRoundVec I v) := by
  rw [Measure.snd, jointRoundLaw_def, Measure.map_map measurable_snd
    ((measurable_thresholdRoundVec I u).prodMk (measurable_thresholdRoundVec I v))]
  rfl

/-- `PMF` representation of `jointRoundLaw I u v` on `Bool × Bool`. -/
noncomputable def jointRoundPMF (I u v : E) : PMF (Bool × Bool) :=
  ⟨fun b => jointRoundLaw I u v {b}, by
    have hsum : ∑ b : Bool × Bool, jointRoundLaw I u v {b} = 1 := by
      rw [← measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.2 hxy)
        (fun _ _ => measurableSet_singleton _),
        show (⋃ b ∈ Finset.univ, ({b} : Set (Bool × Bool))) = Set.univ by ext b; simp,
        measure_univ]
    exact hsum ▸ hasSum_fintype _⟩
@[simp, scoped grind =] theorem jointRoundPMF_apply (I u v : E) (b : Bool × Bool) :
    jointRoundPMF I u v b = jointRoundLaw I u v {b} := by rw [jointRoundPMF]; rfl
@[simp, scoped grind =] theorem toMeasure_jointRoundPMF (I u v : E) :
    (jointRoundPMF I u v).toMeasure = jointRoundLaw I u v :=
  Measure.ext_of_singleton fun b => by
    rw [Cslib.Probability.PMF.toMeasure_singleton, jointRoundPMF_apply]
private theorem measureMutualInfo_eq_ofReal_log_two_mul_pmf (P : PMF (Bool × Bool)) :
    measureMutualInfo P.toMeasure =
      ENNReal.ofReal (Real.log 2 * Cslib.Probability.PMF.mutualInfo P) := by
  have hmi : Cslib.Probability.PMF.mutualInfo P =
      Cslib.Probability.PMF.entropy (P.map Prod.fst) +
        Cslib.Probability.PMF.entropy (P.map Prod.snd) - Cslib.Probability.PMF.entropy P := by
    have hid : P.map (fun ab : Bool × Bool => (ab.1, ab.2)) = P := PMF.map_id P
    simpa only [hid] using Cslib.Probability.PMF.mutualInfo_map P Prod.fst Prod.snd
  have hne : klDiv P.toMeasure
      ((P.map Prod.fst).toMeasure.prod (P.map Prod.snd).toMeasure) ≠ ⊤ := by
    rw [← Cslib.Probability.PMF.toMeasure_bind_pair]
    exact Cslib.Probability.PMF.klDiv_toMeasure_ne_top_iff.2
      (Cslib.Probability.PMF.support_subset_bind_map_prodMk P)
  rw [measureMutualInfo, Measure.fst, PMF.toMeasure_map _ _ measurable_fst,
    Measure.snd, PMF.toMeasure_map _ _ measurable_snd, ← ENNReal.ofReal_toReal hne]
  congr 1
  rw [hmi, Cslib.Probability.PMF.entropy_map_fst_add_entropy_map_snd_sub_entropy P,
    mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
private theorem measureMutualInfo_jointRoundLaw_le_two_mul_norm {I u v : E} (hI : ‖I‖ = 1)
    (hu : ‖u‖ = 1) :
    measureMutualInfo (jointRoundLaw I u v) ≤ ENNReal.ofReal (2 * ‖orthComponent I u‖) := by
  rw [← toMeasure_jointRoundPMF, measureMutualInfo_eq_ofReal_log_two_mul_pmf]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle := (mul_le_mul_of_nonneg_left
    (Cslib.Probability.PMF.mutualInfo_le_entropy_map_fst (jointRoundPMF I u v))
    (Real.log_pos one_lt_two).le).trans (log_two_mul_entropy_bool_le _)
  have hp : (((jointRoundPMF I u v).map Prod.fst) true).toReal = (⟪u, I⟫ + 1) / 2 := by
    rw [← Cslib.Probability.PMF.measureReal_toMeasure_singleton,
      ← PMF.toMeasure_map _ _ measurable_fst, toMeasure_jointRoundPMF,
      show (jointRoundLaw I u v).map Prod.fst = (jointRoundLaw I u v).fst from rfl,
      fst_jointRoundLaw, map_measureReal_apply (measurable_thresholdRoundVec I u)
        (measurableSet_singleton true)]
    exact prob_thresholdRoundVec_true hI hu
  rw [hp, show (⟪u, I⟫ + 1) / 2 * (1 - (⟪u, I⟫ + 1) / 2) = (‖orthComponent I u‖ / 2) ^ 2 by
    rw [div_pow, norm_orthComponent_sq hI hu]; ring,
    sqrt_sq (div_nonneg (norm_nonneg _) zero_le_two)] at hle
  linarith

/-- **Gaussian data-processing bound for threshold rounding** (reusable parameter-free DPI bound):
for interior unit vectors `u, v` with orthogonal correlation `|ρ| < 1`,
`I(y_u; y_v) ≤ -(1 / 2) * log (1 - ρ²)` nats. -/
theorem measureMutualInfo_jointRoundLaw_le_gaussian {I u v : E} (hI : ‖I‖ = 1) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hμ₁ : |⟪u, I⟫| < 1) (hμ₂ : |⟪v, I⟫| < 1)
    (hρ : |⟪normalizedOrth I u, normalizedOrth I v⟫| < 1) :
    measureMutualInfo (jointRoundLaw I u v) ≤
      ENNReal.ofReal (-(1 / 2) * Real.log (1 - ⟪normalizedOrth I u, normalizedOrth I v⟫ ^ 2)) := by
  have hne1 := orthComponent_ne_zero_of_abs_inner_lt_one hI hu hμ₁
  have hne2 := orthComponent_ne_zero_of_abs_inner_lt_one hI hv hμ₂
  let f₁ (z : ℝ) : Bool := if z ≤ gaussianQuantile ((⟪u, I⟫ + 1) / 2) then true else false
  let f₂ (z : ℝ) : Bool := if z ≤ gaussianQuantile ((⟪v, I⟫ + 1) / 2) then true else false
  have hf₁ : Measurable f₁ := measurable_const.ite measurableSet_Iic measurable_const
  have hf₂ : Measurable f₂ := measurable_const.ite measurableSet_Iic measurable_const
  have hlaw : jointRoundLaw I u v =
      (correlatedGaussian ⟪normalizedOrth I u, normalizedOrth I v⟫).map (Prod.map f₁ f₂) := by
    rw [← stdGaussian_map_inner_prod_eq_correlatedGaussian (norm_normalizedOrth_of_ne hne1)
        (norm_normalizedOrth_of_ne hne2), Measure.map_map (hf₁.prodMap hf₂) (by fun_prop),
      jointRoundLaw_def]
    congr 1; funext g
    simp [Prod.map, f₁, f₂, thresholdRoundVec_def, not_le.2 (abs_lt.1 hμ₁).2,
      not_le.2 (abs_lt.1 hμ₁).1, not_le.2 (abs_lt.1 hμ₂).2, not_le.2 (abs_lt.1 hμ₂).1]
  rw [hlaw]
  exact (measureMutualInfo_map_le _ hf₁ hf₂).trans_eq (measureMutualInfo_correlatedGaussian hρ)

/-- **Raghavendra--Tan Lemma 5.5 (measure-theoretic mutual information in nats)**: for unit
`I, u, v` with `|⟪orthComponent I u, orthComponent I v⟫| ≤ ζ`, the mutual information of
`jointRoundLaw I u v` is at most `3 * ζ ^ (1 / 3)` nats. -/
theorem measureMutualInfo_jointRoundLaw_le {I u v : E} (hI : ‖I‖ = 1) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) {ζ : ℝ} (hinner : |⟪orthComponent I u, orthComponent I v⟫| ≤ ζ) :
    measureMutualInfo (jointRoundLaw I u v) ≤ ENNReal.ofReal (3 * ζ ^ ((1 : ℝ) / 3)) := by
  have hζ : 0 ≤ ζ := (abs_nonneg _).trans hinner
  set t := ζ ^ ((1 : ℝ) / 3)
  have ht0 : 0 ≤ t := Real.rpow_nonneg hζ _
  have ht3 : t ^ 3 = ζ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hζ]; norm_num
  by_cases ht : (2 : ℝ) / 3 ≤ t
  · exact (measureMutualInfo_jointRoundLaw_le_two_mul_norm hI hu).trans
      (ENNReal.ofReal_le_ofReal (by
        nlinarith [norm_orthComponent_sq hI hu, norm_nonneg (orthComponent I u)]))
  push Not at ht
  by_cases hwu : ‖orthComponent I u‖ ≤ t
  · exact (measureMutualInfo_jointRoundLaw_le_two_mul_norm hI hu).trans
      (ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg (orthComponent I u)]))
  by_cases hwv : ‖orthComponent I v‖ ≤ t
  · rw [show jointRoundLaw I u v = (jointRoundLaw I v u).map Prod.swap by
        rw [jointRoundLaw_def, jointRoundLaw_def, Measure.map_map measurable_swap (by fun_prop)]
        rfl, measureMutualInfo_swap]
    exact (measureMutualInfo_jointRoundLaw_le_two_mul_norm hI hv).trans
      (ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg (orthComponent I v)]))
  push Not at hwu hwv
  set ρ := ⟪normalizedOrth I u, normalizedOrth I v⟫
  have hρ_le : |ρ| ≤ t := by
    by_contra hlt
    have h1 := mul_lt_mul'' (mul_lt_mul'' hwu hwv ht0 ht0) (lt_of_not_ge hlt)
      (mul_nonneg ht0 ht0) ht0
    have habs : ‖orthComponent I u‖ * ‖orthComponent I v‖ * |ρ| ≤ t ^ 3 := by
      simpa [ht3, inner_orthComponent_eq_mul_inner_normalizedOrth, abs_mul] using hinner
    linarith [show t * t * t = t ^ 3 by ring]
  have hρ2 : ρ ^ 2 ≤ 4 / 9 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hρlt : |ρ| < 1 := (sq_lt_one_iff_abs_lt_one ρ).1 (by linarith)
  have hμlt {w : E} (hw : ‖w‖ = 1) (hgt : t < ‖orthComponent I w‖) : |⟪w, I⟫| < 1 :=
    (sq_lt_one_iff_abs_lt_one _).1 <| by
      linarith [norm_orthComponent_sq hI hw, sq_pos_of_pos (ht0.trans_lt hgt)]
  refine (measureMutualInfo_jointRoundLaw_le_gaussian hI hu hv (hμlt hu hwu) (hμlt hv hwv)
    hρlt).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : -Real.log (1 - ρ ^ 2) ≤ (1 - ρ ^ 2)⁻¹ - 1 := by
    simpa [Real.log_inv] using Real.log_le_sub_one_of_pos (inv_pos.2 (by linarith : 0 < 1 - ρ ^ 2))
  have hinv : (1 - ρ ^ 2)⁻¹ ≤ 1 + 3 * ρ ^ 2 :=
    (inv_le_iff_one_le_mul₀' (by linarith)).2 (by nlinarith [sq_nonneg ρ])
  nlinarith [mul_le_mul_of_nonneg_left hρ_le (abs_nonneg ρ),
    mul_le_mul_of_nonneg_right hρlt.le ht0, sq_abs ρ]

/-- **Raghavendra--Tan Lemma 5.5 (`PMF.mutualInfo` in bits)**:
`PMF.mutualInfo (jointRoundPMF I u v) ≤ 5 * ζ ^ (1 / 3)` bits. -/
theorem mutualInfo_jointRoundPMF_le {I u v : E} (hI : ‖I‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {ζ : ℝ} (hinner : |⟪orthComponent I u, orthComponent I v⟫| ≤ ζ) :
    Cslib.Probability.PMF.mutualInfo (jointRoundPMF I u v) ≤ 5 * ζ ^ ((1 : ℝ) / 3) := by
  have hζ : 0 ≤ ζ := (abs_nonneg _).trans hinner
  have h := measureMutualInfo_jointRoundLaw_le hI hu hv hinner
  rw [← toMeasure_jointRoundPMF, measureMutualInfo_eq_ofReal_log_two_mul_pmf,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  nlinarith [Real.log_two_gt_d9, Real.rpow_nonneg hζ ((1 : ℝ) / 3)]

/-- **Pinsker covariance bound (RT12 Lemma 5.5 corollary)**:
`|Cov(y₁, y₂)| ≤ 5 * ζ ^ (1 / 6)` for `|⟪orthComponent I u, orthComponent I v⟫| ≤ ζ`. -/
theorem abs_cov_boolSign_thresholdRoundVec_le_pinsker {I u v : E} (hI : ‖I‖ = 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {ζ : ℝ}
    (hinner : |⟪orthComponent I u, orthComponent I v⟫| ≤ ζ) :
    |∫ g, boolSign (thresholdRoundVec I u g) * boolSign (thresholdRoundVec I v g) ∂stdGaussian E -
        ⟪u, I⟫ * ⟪v, I⟫| ≤ 5 * ζ ^ ((1 : ℝ) / 6) := by
  have hζ : 0 ≤ ζ := (abs_nonneg _).trans hinner
  set P := jointRoundLaw I u v
  let s : Set (Bool × Bool) := ({true} ×ˢ {false}) ∪ ({false} ×ˢ {true})
  have hpinsker := abs_measureReal_sub_le_sqrt_of_klDiv_le
    (hs := MeasurableSet.of_discrete (s := s))
    (measureMutualInfo_jointRoundLaw_le hI hu hv hinner)
  have hPs : P.real s =
      (stdGaussian E).real {g | thresholdRoundVec I u g ≠ thresholdRoundVec I v g} := by
    rw [show P = jointRoundLaw I u v from rfl, jointRoundLaw_def, map_measureReal_apply
      ((measurable_thresholdRoundVec I u).prodMk (measurable_thresholdRoundVec I v))
      MeasurableSet.of_discrete]
    exact congrArg _ (Set.ext fun g => by
      cases h1 : thresholdRoundVec I u g <;> cases h2 : thresholdRoundVec I v g <;>
        simp [s, h1, h2])
  have hprod_s : (P.fst.prod P.snd).real s = (1 - ⟪u, I⟫ * ⟪v, I⟫) / 2 := by
    have hP1 : P.fst.real {true} = (⟪u, I⟫ + 1) / 2 := by
      rw [show P = jointRoundLaw I u v from rfl, fst_jointRoundLaw,
        map_measureReal_apply (measurable_thresholdRoundVec I u) (measurableSet_singleton true)]
      exact prob_thresholdRoundVec_true hI hu
    have hP2 : P.snd.real {true} = (⟪v, I⟫ + 1) / 2 := by
      rw [show P = jointRoundLaw I u v from rfl, snd_jointRoundLaw,
        map_measureReal_apply (measurable_thresholdRoundVec I v) (measurableSet_singleton true)]
      exact prob_thresholdRoundVec_true hI hv
    rw [show s = ({true} ×ˢ {false}) ∪ ({false} ×ˢ {true}) from rfl,
      measureReal_union (Set.disjoint_left.2 fun ⟨_, _⟩ h1 h2 => by simp_all)
        MeasurableSet.of_discrete,
      Measure.real_def, Measure.real_def, Measure.prod_prod, Measure.prod_prod,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
      ← Measure.real_def, ← Measure.real_def,
      show ({false} : Set Bool) = {true}ᶜ by ext b; cases b <;> simp,
      probReal_compl_eq_one_sub (measurableSet_singleton true),
      probReal_compl_eq_one_sub (measurableSet_singleton true), hP1, hP2]
    ring
  rw [integral_boolSign_mul_thresholdRoundVec_eq, ← hPs,
    show 1 - 2 * P.real s - ⟪u, I⟫ * ⟪v, I⟫ = -2 * (P.real s - (P.fst.prod P.snd).real s) by
      rw [hprod_s]; ring, abs_mul, abs_neg, abs_two]
  refine (mul_le_mul_of_nonneg_left hpinsker zero_le_two).trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), ← Real.rpow_natCast (ζ ^ _), ← Real.rpow_mul hζ,
    show (1 : ℝ) / 6 * (2 : ℕ) = 1 / 3 by norm_num]
  nlinarith [Real.rpow_nonneg hζ ((1 : ℝ) / 3)]

/-- **Sharper Gaussian HGR covariance bound**: directly from `abs_gaussianQuadrant_sub_mul_le`,
`|Cov(y₁, y₂)| ≤ |⟪orthComponent I u, orthComponent I v⟫|` (exponent `1`, vs `1 / 6` via
Pinsker). -/
theorem abs_cov_boolSign_thresholdRoundVec_le_hgr {I u v : E} (hI : ‖I‖ = 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |∫ g, boolSign (thresholdRoundVec I u g) * boolSign (thresholdRoundVec I v g) ∂stdGaussian E -
        ⟪u, I⟫ * ⟪v, I⟫| ≤ |⟪orthComponent I u, orthComponent I v⟫| := by
  have hμ₁ : |⟪u, I⟫| ≤ 1 := by simpa [hu, hI] using abs_real_inner_le_norm u I
  have hμ₂ : |⟪v, I⟫| ≤ 1 := by simpa [hv, hI] using abs_real_inner_le_norm v I
  set ρ := ⟪normalizedOrth I u, normalizedOrth I v⟫
  set p₁ := (⟪u, I⟫ + 1) / 2
  set p₂ := (⟪v, I⟫ + 1) / 2
  have hρ := abs_inner_normalizedOrth_le_one I u v
  have hcorr := inner_orthComponent_eq_mul_inner_normalizedOrth I u v
  have hp₁0 : 0 ≤ p₁ := by dsimp only [p₁]; linarith [(abs_le.1 hμ₁).1]
  have hp₁1 : p₁ ≤ 1 := by dsimp only [p₁]; linarith [(abs_le.1 hμ₁).2]
  have hp₂0 : 0 ≤ p₂ := by dsimp only [p₂]; linarith [(abs_le.1 hμ₂).1]
  have hp₂1 : p₂ ≤ 1 := by dsimp only [p₂]; linarith [(abs_le.1 hμ₂).2]
  rw [integral_boolSign_mul_thresholdRoundVec_eq,
    prob_thresholdRoundVec_ne_eq_quadrantCutProb hI hu hv hρ hcorr,
    quadrantCutProb_eq_sub_two_mul hρ hp₁0 hp₁1 hp₂0 hp₂1,
    show 1 - 2 * (p₁ + p₂ - 2 * gaussianQuadrant ρ p₁ p₂) - ⟪u, I⟫ * ⟪v, I⟫ =
      4 * (gaussianQuadrant ρ p₁ p₂ - p₁ * p₂) by dsimp only [p₁, p₂]; ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    show |⟪orthComponent I u, orthComponent I v⟫| =
        4 * (|ρ| * √(p₁ * (1 - p₁) * (p₂ * (1 - p₂)))) by
      have hsq : (1 - ⟪u, I⟫ ^ 2) * (1 - ⟪v, I⟫ ^ 2) =
          4 ^ 2 * (p₁ * (1 - p₁) * (p₂ * (1 - p₂))) := by dsimp only [p₁, p₂]; ring
      rw [hcorr, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
        norm_orthComponent_eq_sqrt hI hu, norm_orthComponent_eq_sqrt hI hv,
        ← sqrt_mul (by nlinarith [(abs_le.1 hμ₁).1, (abs_le.1 hμ₁).2]), hsq,
        sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
      ring]
  exact mul_le_mul_of_nonneg_left (abs_gaussianQuadrant_sub_mul_le hρ hp₁0 hp₁1 hp₂0 hp₂1)
    (by norm_num)

end Lemma55
/-! ### Raghavendra--Tan Theorem 5.6 and Corollary 5.7: global balance concentration -/
section BalanceConcentration
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted rounded balance `∑ i, W i * boolSign (thresholdRound I v g i)`. -/
noncomputable def weightedBalance (W : V → ℝ) (I : E) (v : V → E) (g : E) : ℝ :=
  ∑ i, W i * boolSign (thresholdRound I v g i)
@[scoped grind =] theorem weightedBalance_def (W : V → ℝ) (I : E) (v : V → E) (g : E) :
    weightedBalance W I v g = ∑ i, W i * boolSign (thresholdRound I v g i) := by
  rw [weightedBalance]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem memLp_weightedBalance (W : V → ℝ) (I : E) (v : V → E) :
    MemLp (weightedBalance W I v) 2 (stdGaussian E) := by
  refine MemLp.of_bound ?_ (∑ i, |W i|) (ae_of_all _ fun g => ?_)
  · rw [show weightedBalance W I v =
        fun g => ∑ i : V, W i * boolSign (thresholdRoundVec I (v i) g) by
      funext g; simp [weightedBalance_def, thresholdRound_def]]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
      (measurable_const.mul ((Measurable.of_discrete (f := boolSign)).comp
        (measurable_thresholdRoundVec I (v i)))).aestronglyMeasurable
  · rw [weightedBalance_def, Real.norm_eq_abs]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_boolSign, mul_one])

/-- Exact expected weighted balance under Algorithm 5.3:
`E[weightedBalance] = ∑ i, W i * ⟪v i, I⟫`. -/
theorem integral_weightedBalance (W : V → ℝ) {I : E} {v : V → E}
    (hI : ‖I‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    ∫ g, weightedBalance W I v g ∂stdGaussian E = ∑ i, W i * ⟪v i, I⟫ := by
  simp_rw [weightedBalance_def, thresholdRound_def]
  rw [integral_finsetSum Finset.univ
    (f := fun i g => W i * boolSign (thresholdRoundVec I (v i) g)) fun i _ =>
    (Integrable.of_bound ((Measurable.of_discrete (f := boolSign)).comp
      (measurable_thresholdRoundVec I (v i))).aestronglyMeasurable 1
      (ae_of_all _ fun g => by simp [abs_boolSign])).const_mul (W i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_boolSign_thresholdRoundVec hI (hv i)]

/-- Exact pairwise covariance expansion of `Var[weightedBalance W I v]`. -/
theorem variance_weightedBalance_eq_sum_cov (W : V → ℝ) {I : E} {v : V → E}
    (hI : ‖I‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    Var[weightedBalance W I v; stdGaussian E] =
      ∑ i, ∑ j, W i * W j *
        (∫ g, boolSign (thresholdRoundVec I (v i) g) * boolSign (thresholdRoundVec I (v j) g)
            ∂stdGaussian E - ⟪v i, I⟫ * ⟪v j, I⟫) := by
  let Y (i : V) (g : E) : ℝ := boolSign (thresholdRoundVec I (v i) g)
  let μ (i : V) : ℝ := ⟪v i, I⟫
  have hm (i : V) : Measurable (Y i) :=
    (Measurable.of_discrete (f := boolSign)).comp (measurable_thresholdRoundVec I (v i))
  have hi1 (i : V) : Integrable (Y i) (stdGaussian E) := Integrable.of_bound
    (hm i).aestronglyMeasurable 1 (ae_of_all _ fun g => by simp [Y])
  have hip (i j : V) : Integrable (fun g => Y i g * Y j g) (stdGaussian E) := Integrable.of_bound
    ((hm i).mul (hm j)).aestronglyMeasurable 1 (ae_of_all _ fun g => by simp [Y])
  have hpt (i j : V) : (fun g => (Y i g - μ i) * (Y j g - μ j)) =
      fun g => Y i g * Y j g - μ j * Y i g - μ i * Y j g + μ i * μ j := by funext g; ring
  have hsub1 (i j : V) : Integrable (fun g => Y i g * Y j g - μ j * Y i g) (stdGaussian E) :=
    (hip i j).sub ((hi1 i).const_mul _)
  have hsub2 (i j : V) : Integrable (fun g => Y i g * Y j g - μ j * Y i g - μ i * Y j g)
      (stdGaussian E) := (hsub1 i j).sub ((hi1 j).const_mul _)
  have hpair (i j : V) : Integrable (fun g => W i * W j * ((Y i g - μ i) * (Y j g - μ j)))
      (stdGaussian E) :=
    (show Integrable (fun g => (Y i g - μ i) * (Y j g - μ j)) (stdGaussian E) by
      rw [hpt]; exact (hsub2 i j).add (integrable_const _)).const_mul _
  rw [variance_eq_integral (memLp_weightedBalance W I v).aemeasurable,
    integral_weightedBalance W hI hv]
  simp_rw [show ∀ g : E, (weightedBalance W I v g - ∑ i, W i * ⟪v i, I⟫) ^ 2 =
      ∑ i, ∑ j, W i * W j * ((Y i g - μ i) * (Y j g - μ j)) by
    intro g
    rw [weightedBalance_def, ← Finset.sum_sub_distrib, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [Y, μ, thresholdRound_def]; ring]
  rw [integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hpair i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ fun j _ => hpair i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, hpt i j, integral_add (hsub2 i j) (integrable_const _),
    integral_sub (hsub1 i j) ((hi1 j).const_mul _),
    integral_sub (hip i j) ((hi1 i).const_mul _), integral_const_mul, integral_const_mul,
    integral_boolSign_thresholdRoundVec hI (hv i), integral_boolSign_thresholdRoundVec hI (hv j),
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- **Sharp HGR global balance variance bound (strengthened RT12 Theorem 5.6)**:
for nonnegative `W`, `Var[weightedBalance] ≤ ∑ i, ∑ j, W i * W j * |⟪w_i, w_j⟫|`. -/
theorem variance_weightedBalance_le_hgr {W : V → ℝ} (hW : ∀ i, 0 ≤ W i) {I : E} {v : V → E}
    (hI : ‖I‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    Var[weightedBalance W I v; stdGaussian E] ≤
      ∑ i, ∑ j, W i * W j * |⟪orthComponent I (v i), orthComponent I (v j)⟫| := by
  rw [variance_weightedBalance_eq_sum_cov W hI hv]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_cov_boolSign_thresholdRoundVec_le_hgr hI (hv i) (hv j)))
      (mul_nonneg (hW i) (hW j))

/-- **RT12 Theorem 5.6 (info-theoretic Pinsker + Jensen variance bound)**. -/
theorem variance_weightedBalance_le_info {W : V → ℝ} (hW : ∀ i, 0 ≤ W i) (hWsum : ∑ i, W i = 1)
    {I : E} {v : V → E} (hI : ‖I‖ = 1) (hv : ∀ i, ‖v i‖ = 1) {α : ℝ}
    (havg : ∑ i, ∑ j, W i * W j * |⟪orthComponent I (v i), orthComponent I (v j)⟫| ^ 2 ≤ α) :
    Var[weightedBalance W I v; stdGaussian E] ≤ 5 * α ^ ((1 : ℝ) / 12) := by
  rw [variance_weightedBalance_eq_sum_cov W hI hv]
  have hterm : ∑ i, ∑ j, W i * W j *
      (∫ g, boolSign (thresholdRoundVec I (v i) g) * boolSign (thresholdRoundVec I (v j) g)
          ∂stdGaussian E - ⟪v i, I⟫ * ⟪v j, I⟫) ≤
      5 * ∑ p : V × V, (W p.1 * W p.2) *
        (|⟪orthComponent I (v p.1), orthComponent I (v p.2)⟫| ^ 2) ^ ((1 : ℝ) / 12) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hp := (le_abs_self _).trans
      (abs_cov_boolSign_thresholdRoundVec_le_pinsker hI (hv i) (hv j) le_rfl)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
      show (2 : ℕ) * ((1 : ℝ) / 12) = 1 / 6 by norm_num]
    nlinarith [mul_nonneg (hW i) (hW j)]
  have hjensen := (Real.concaveOn_rpow (p := (1 : ℝ) / 12) (by norm_num) (by norm_num)).le_map_sum
    (t := Finset.univ) (w := fun p : V × V => W p.1 * W p.2)
    (p := fun p : V × V => |⟪orthComponent I (v p.1), orthComponent I (v p.2)⟫| ^ 2)
    (fun p _ => mul_nonneg (hW p.1) (hW p.2))
    (by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hWsum, mul_one, hWsum])
    (fun _ _ => sq_nonneg _)
  simp only [smul_eq_mul] at hjensen
  exact hterm.trans (mul_le_mul_of_nonneg_left
    (hjensen.trans (Real.rpow_le_rpow (Finset.sum_nonneg fun p _ =>
      mul_nonneg (mul_nonneg (hW p.1) (hW p.2)) (sq_nonneg _))
      (by rwa [Fintype.sum_prod_type]) (by norm_num))) (by norm_num))

/-- **General Chebyshev balance concentration**. -/
theorem prob_abs_weightedBalance_sub_ge_le (W : V → ℝ) {I : E} {v : V → E}
    (hI : ‖I‖ = 1) (hv : ∀ i, ‖v i‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussian E).real {g | δ ≤ |weightedBalance W I v g - ∑ i, W i * ⟪v i, I⟫|} ≤
      Var[weightedBalance W I v; stdGaussian E] / δ ^ 2 := by
  have hsub : {g : E | δ ≤ |weightedBalance W I v g - ∑ i, W i * ⟪v i, I⟫|} =
      {g : E | δ ^ 2 ≤ (weightedBalance W I v g - ∑ i, W i * ⟪v i, I⟫) ^ 2} := by
    ext g
    exact ⟨fun h => (pow_le_pow_left₀ hδ.le h 2).trans_eq (sq_abs _),
      fun h => le_of_sq_le_sq (h.trans_eq (sq_abs _).symm) (abs_nonneg _)⟩
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun g => sq_nonneg _)
    ((memLp_weightedBalance W I v).sub (memLp_const (∑ i, W i * ⟪v i, I⟫))).integrable_sq (δ ^ 2)
  have hvar : ∫ g, (weightedBalance W I v g - ∑ i, W i * ⟪v i, I⟫) ^ 2 ∂stdGaussian E =
      Var[weightedBalance W I v; stdGaussian E] := by
    rw [variance_eq_integral (memLp_weightedBalance W I v).aemeasurable,
      integral_weightedBalance W hI hv]
  simp only [Pi.sub_apply] at hmarkov
  rw [← hsub, hvar] at hmarkov
  exact (le_div_iff₀' (sq_pos_of_pos hδ)).2 hmarkov

/-- **Raghavendra--Tan Corollary 5.7** (info-theoretic tail bound at `δ = α ^ (1 / 36)`).

Note: `arXiv:1110.1064v1` Corollary 5.7 (p. 14) prints `O(α^(1/24))` with failure probability
`O(α^(1/24))`, which is a paper typo (`Var / δ² = O(α^(1/12)) / (α^(1/24))² = O(1)`). The
mathematically sound Chebyshev exponent from Theorem 5.6's `5 * α^(1/12)` variance is `α^(1/36)`. -/
theorem prob_abs_weightedBalance_sub_ge_le_rt12 {W : V → ℝ} (hW : ∀ i, 0 ≤ W i)
    (hWsum : ∑ i, W i = 1) {I : E} {v : V → E} (hI : ‖I‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    {α : ℝ} (hα : 0 < α)
    (havg : ∑ i, ∑ j, W i * W j * |⟪orthComponent I (v i), orthComponent I (v j)⟫| ^ 2 ≤ α) :
    (stdGaussian E).real
        {g | α ^ ((1 : ℝ) / 36) ≤ |weightedBalance W I v g - ∑ i, W i * ⟪v i, I⟫|} ≤
      5 * α ^ ((1 : ℝ) / 36) := by
  refine (prob_abs_weightedBalance_sub_ge_le W hI hv
    (Real.rpow_pos_of_pos hα ((1 : ℝ) / 36))).trans ((div_le_div_of_nonneg_right
      (variance_weightedBalance_le_info hW hWsum hI hv havg) (sq_nonneg _)).trans_eq ?_)
  rw [← Real.rpow_natCast (α ^ ((1 : ℝ) / 36)), ← Real.rpow_mul hα.le, mul_div_assoc,
    ← Real.rpow_sub hα]
  norm_num
/-- **Sharp HGR Chebyshev concentration** at deviation `δ = α ^ (1 / 3)`. -/
theorem prob_abs_weightedBalance_sub_ge_le_hgr {W : V → ℝ} (hW : ∀ i, 0 ≤ W i)
    {I : E} {v : V → E} (hI : ‖I‖ = 1) (hv : ∀ i, ‖v i‖ = 1) {α : ℝ} (hα : 0 < α)
    (havg : ∑ i, ∑ j, W i * W j * |⟪orthComponent I (v i), orthComponent I (v j)⟫| ≤ α) :
    (stdGaussian E).real
        {g | α ^ ((1 : ℝ) / 3) ≤ |weightedBalance W I v g - ∑ i, W i * ⟪v i, I⟫|} ≤
      α ^ ((1 : ℝ) / 3) := by
  refine (prob_abs_weightedBalance_sub_ge_le W hI hv
    (Real.rpow_pos_of_pos hα ((1 : ℝ) / 3))).trans ((div_le_div_of_nonneg_right
      ((variance_weightedBalance_le_hgr hW hI hv).trans havg) (sq_nonneg _)).trans_eq ?_)
  rw [← Real.rpow_natCast (α ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hα.le,
    div_eq_iff (Real.rpow_pos_of_pos hα _).ne', ← Real.rpow_add hα]
  norm_num

end BalanceConcentration
/-! ### Raghavendra--Tan Section 5.4: smallest-weighted-degree rebalancing -/
section Rebalancing
variable {V : Type*} [Fintype V]

/-- Weighted degree of vertex `u` under edge weight matrix `w`: `∑ v, w u v`. -/
def vertexWeightedDeg (w : V → V → ℝ) (u : V) : ℝ := ∑ v, w u v
@[scoped grind =] theorem vertexWeightedDeg_def (w : V → V → ℝ) (u : V) :
    vertexWeightedDeg w u = ∑ v, w u v := by rw [vertexWeightedDeg]
/-- Total ordered edge weight `∑ u, ∑ v, w u v`. -/
def totalEdgeWeight (w : V → V → ℝ) : ℝ := ∑ u, ∑ v, w u v
@[scoped grind =] theorem totalEdgeWeight_def (w : V → V → ℝ) :
    totalEdgeWeight w = ∑ u, ∑ v, w u v := by rw [totalEdgeWeight]
@[scoped grind =] theorem sum_vertexWeightedDeg (w : V → V → ℝ) :
    ∑ u, vertexWeightedDeg w u = totalEdgeWeight w := by
  simp_rw [vertexWeightedDeg_def, totalEdgeWeight_def]

variable [DecidableEq V]

/-- Normalized fraction of edge weight cut by `S`:
`2 * Cslib.WeightedCut.cutWeight w S / totalEdgeWeight w`. -/
noncomputable def cutFrac (w : V → V → ℝ) (S : Finset V) : ℝ :=
  2 * Cslib.WeightedCut.cutWeight w S / totalEdgeWeight w
@[scoped grind =] theorem cutFrac_def (w : V → V → ℝ) (S : Finset V) :
    cutFrac w S = 2 * Cslib.WeightedCut.cutWeight w S / totalEdgeWeight w := by rw [cutFrac]
@[simp, scoped grind =] theorem cutFrac_compl {w : V → V → ℝ} (hsym : ∀ u v, w u v = w v u)
    (S : Finset V) : cutFrac w Sᶜ = cutFrac w S := by
  rw [cutFrac_def, cutFrac_def, Finset.compl_eq_univ_sdiff,
    Cslib.WeightedCut.cutWeight_univ_sdiff_of_symm hsym]
theorem cutFrac_nonneg {w : V → V → ℝ} (hnn : ∀ u v, 0 ≤ w u v) (S : Finset V) :
    0 ≤ cutFrac w S :=
  div_nonneg (mul_nonneg zero_le_two
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hnn u v))
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hnn u v)

theorem cutFrac_le_one {w : V → V → ℝ} (hnn : ∀ u v, 0 ≤ w u v) (hsym : ∀ u v, w u v = w v u)
    (S : Finset V) : cutFrac w S ≤ 1 := by
  have htot : 0 ≤ totalEdgeWeight w :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hnn u v
  rcases htot.eq_or_lt with h0 | hpos
  · rw [cutFrac_def, ← h0, div_zero]; exact zero_le_one
  have hle (T : Finset V) : Cslib.WeightedCut.cutWeight w T ≤ ∑ u ∈ T, ∑ v, w u v :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_univ_sum_of_nonneg fun v => hnn u v
  refine (div_le_one hpos).2 (by
    rw [totalEdgeWeight_def]
    have hcompl : Cslib.WeightedCut.cutWeight w Sᶜ = Cslib.WeightedCut.cutWeight w S := by
      rw [Finset.compl_eq_univ_sdiff, Cslib.WeightedCut.cutWeight_univ_sdiff_of_symm hsym]
    linarith [hle S, hcompl ▸ hle Sᶜ,
      Finset.sum_add_sum_compl S (fun u => ∑ v, w u v)])

/-- Moving a single vertex `u ∈ S` out of `S` changes `Cslib.WeightedCut.cutWeight` by at most
`vertexWeightedDeg w u`. -/
theorem abs_cutWeight_erase_sub_le {w : V → V → ℝ} (hnn : ∀ u v, 0 ≤ w u v)
    (hsym : ∀ u v, w u v = w v u) {S : Finset V} {u : V} (hu : u ∈ S) :
    |Cslib.WeightedCut.cutWeight w (S.erase u) - Cslib.WeightedCut.cutWeight w S| ≤
      vertexWeightedDeg w u := by
  have hcut_erase : Cslib.WeightedCut.cutWeight w (S.erase u) =
      (∑ x ∈ S.erase u, ∑ v ∈ Sᶜ, w x v) + ∑ x ∈ S.erase u, w u x := by
    rw [Cslib.WeightedCut.cutWeight, ← Finset.compl_eq_univ_sdiff,
      show (S.erase u)ᶜ = insert u Sᶜ by ext v; by_cases hv : v = u <;> simp [hv, hu]]
    simp_rw [Finset.sum_insert (show u ∉ Sᶜ by simp [hu]), Finset.sum_add_distrib, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun x _ => hsym x u
  rw [hcut_erase, show Cslib.WeightedCut.cutWeight w S =
        (∑ x ∈ S.erase u, ∑ v ∈ Sᶜ, w x v) + ∑ v ∈ Sᶜ, w u v by
      rw [Cslib.WeightedCut.cutWeight, ← Finset.compl_eq_univ_sdiff,
        ← Finset.add_sum_erase _ _ hu, add_comm],
    add_sub_add_left_eq_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Finset.sum_nonneg fun x _ => hnn u x),
    abs_of_nonneg (Finset.sum_nonneg fun v _ => hnn u v),
    ← Finset.sum_union (Finset.disjoint_left.2 fun x hx => by
      simp only [Finset.mem_erase, Finset.mem_compl] at hx ⊢; exact not_not.2 hx.2),
    vertexWeightedDeg_def]
  exact Finset.sum_le_univ_sum_of_nonneg fun v => hnn u v

private theorem exists_exact_cardinality_rebalance_of_ge {w : V → V → ℝ}
    (hnn : ∀ u v, 0 ≤ w u v) (hsym : ∀ u v, w u v = w v u) (htot : 0 < totalEdgeWeight w)
    {m : ℕ} (hm : 0 < m) :
    ∀ k (S : Finset V), S.card = m + k →
      ∃ S' : Finset V, S'.card = m ∧ |cutFrac w S' - cutFrac w S| ≤ 2 * (k : ℝ) / m := by
  intro k
  induction k with
  | zero => intro S hcard; exact ⟨S, by simpa using hcard, by simp⟩
  | succ k ih =>
    intro S hcard
    obtain ⟨u, huS, humin⟩ :=
      Finset.exists_min_image S (vertexWeightedDeg w) (Finset.card_pos.1 (by omega))
    obtain ⟨S', hS'card, hS'diff⟩ :=
      ih (S.erase u) (by rw [Finset.card_erase_of_mem huS, hcard]; omega)
    have hdeg_le : (S.card : ℝ) * vertexWeightedDeg w u ≤ totalEdgeWeight w :=
      (by rw [Finset.sum_const, nsmul_eq_mul] :
          (S.card : ℝ) * vertexWeightedDeg w u = ∑ _x ∈ S, vertexWeightedDeg w u).trans_le
        ((Finset.sum_le_sum fun x hx => humin x hx).trans
          ((Finset.sum_le_univ_sum_of_nonneg fun x =>
            Finset.sum_nonneg fun y _ => hnn x y).trans_eq (sum_vertexWeightedDeg w)))
    have hstep : |cutFrac w (S.erase u) - cutFrac w S| ≤ 2 / (m : ℝ) := by
      rw [cutFrac_def, cutFrac_def, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos two_pos,
        abs_of_pos htot]
      have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_cutWeight_erase_sub_le hnn hsym huS) zero_le_two) htot.le
      have h2a : vertexWeightedDeg w u / totalEdgeWeight w ≤ 1 / (S.card : ℝ) :=
        (div_le_div_iff₀ htot (by exact_mod_cast (show 0 < S.card by omega))).2 (by linarith)
      have h2 : vertexWeightedDeg w u / totalEdgeWeight w ≤ 1 / (m : ℝ) :=
        h2a.trans (one_div_le_one_div_of_le (by exact_mod_cast hm)
          (by exact_mod_cast (show m ≤ S.card by omega)))
      linarith [h1, h2, mul_div_assoc (2 : ℝ) (vertexWeightedDeg w u) (totalEdgeWeight w),
        show 2 * (1 / (m : ℝ)) = 2 / (m : ℝ) by ring]
    refine ⟨S', hS'card, ?_⟩
    linarith [abs_sub_le (cutFrac w S') (cutFrac w (S.erase u)) (cutFrac w S),
      show 2 * ((k + 1 : ℕ) : ℝ) / m = 2 * (k : ℝ) / m + 2 / m by push_cast; ring]

/-- **Raghavendra--Tan Section 5.4 exact-cardinality rebalancing** (unified for `|S| ≥ m` and
`|S| < m`): removing smallest-weighted-degree vertices adjusts `S` to exact cardinality `m`
with cut-fraction distortion at most `2 * |(|S| - m)| / min m (|V| - m)`. -/
theorem exists_exact_cardinality_rebalance {w : V → V → ℝ} (hnn : ∀ u v, 0 ≤ w u v)
    (hsym : ∀ u v, w u v = w v u) (htot : 0 < totalEdgeWeight w)
    {m : ℕ} (hm0 : 0 < m) (hmV : m < Fintype.card V) (S : Finset V) :
    ∃ S' : Finset V, S'.card = m ∧
      |cutFrac w S' - cutFrac w S| ≤
        2 * |(S.card : ℝ) - m| / min (m : ℝ) (Fintype.card V - m) := by
  have hmin_pos : 0 < min (m : ℝ) ((Fintype.card V : ℝ) - m) :=
    lt_min (by exact_mod_cast hm0) (sub_pos.2 (by exact_mod_cast hmV))
  rcases le_total m S.card with hge | hle
  · obtain ⟨S', hS'card, hdiff⟩ := exists_exact_cardinality_rebalance_of_ge hnn hsym htot hm0
      (S.card - m) S (by omega)
    refine ⟨S', hS'card, hdiff.trans ?_⟩
    rw [show ((S.card - m : ℕ) : ℝ) = |(S.card : ℝ) - m| by
      rw [Nat.cast_sub hge, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hge))]]
    exact div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_left _ _)
  · have hcard_c : (Sᶜ).card = (Fintype.card V - m) + (m - S.card) := by finset_card
    obtain ⟨T, hTcard, hdiff⟩ := exists_exact_cardinality_rebalance_of_ge hnn hsym htot
      (by omega : 0 < Fintype.card V - m) (m - S.card) Sᶜ hcard_c
    refine ⟨Tᶜ, by finset_card, ?_⟩
    rw [cutFrac_compl hsym] at hdiff ⊢
    refine hdiff.trans ?_
    rw [show ((m - S.card : ℕ) : ℝ) = |(S.card : ℝ) - m| by
      rw [Nat.cast_sub hle, abs_of_nonpos (sub_nonpos.2 (by exact_mod_cast hle))]; ring,
      Nat.cast_sub hmV.le]
    exact div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_right _ _)

end Rebalancing

/-! ### Boundary and concrete witnesses -/

private example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : E} (hI : ‖I‖ = 1) (g : E) :
    thresholdRoundVec I I g = true ∧ thresholdRoundVec I (-I) g = false :=
  ⟨thresholdRoundVec_self hI g, thresholdRoundVec_neg_self hI g⟩

private example :
    let w : Fin 4 → Fin 4 → ℝ := fun i j => if i ≠ j then 1 else 0
    let S : Finset (Fin 4) := {0, 1, 2}
    ∃ S' : Finset (Fin 4), S'.card = 2 ∧ |cutFrac w S' - cutFrac w S| ≤ 1 := by
  intro w S
  obtain ⟨S', hcard, hdiff⟩ := exists_exact_cardinality_rebalance (w := w)
    (fun _ _ => by dsimp only [w]; split_ifs <;> norm_num)
    (fun _ _ => by simp [w, eq_comm])
    (by rw [totalEdgeWeight_def]; simp only [Fin.sum_univ_four, w]; norm_num)
    (m := 2) (by norm_num) (by decide) S
  exact ⟨S', hcard, hdiff.trans (by rw [show S.card = 3 by decide]; norm_num)⟩

end Cslib.Algorithms.Optimization.SDP.Cardinality
