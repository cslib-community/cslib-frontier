/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate (Mathlib, sharpness of Gaussian Lipschitz concentration constant)

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.LipschitzConcentration
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness of the Gaussian Lipschitz Concentration Constant

Companion to `CslibFrontier.Foundations.Probability.Gaussian.LipschitzConcentration`: shows that
the exponent `1 / 2` in Gaussian Lipschitz concentration for `stdGaussian E` is sharp.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.stdGaussian_lipschitz_tail_gt_exp_of_gt_half`: on any
  finite-dimensional real inner product space `E` with a unit vector `u`, the `1`-Lipschitz
  projection `F x = ⟪u, x⟫` has exact median `0` under `stdGaussian E`, yet for every `c > 1 / 2`,
  `C : ℝ`, and center `m : ℝ`, its two-sided tail strictly exceeds `C * exp(-c * t²)` for all
  sufficiently large `t`.
* `Cslib.ForMathlib.ProbabilityTheory.stdGaussian_lipschitz_two_sided_tail_le`: matching
  two-sided `c = 1 / 2` upper bound `≤ 2 * exp(-(1 / 2) * t²)` for every `1`-Lipschitz function
  `F : E → ℝ` and `0 ≤ t`, derived from `hasSubgaussianMGF_stdGaussian`.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace Cslib.ForMathlib.ProbabilityTheory

private theorem gaussianReal_std_median_zero :
    (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 ∧
      (gaussianReal 0 1).real (Set.Ici 0) = 1 / 2 := by
  have hsym : (gaussianReal 0 1).real (Set.Iic 0) = (gaussianReal 0 1).real (Set.Ici 0) := by
    simp only [Measure.real]
    congr 1
    conv_lhs => rw [← ProbabilityTheory.gaussianReal_zero_map_neg 1]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x
    simp
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hIci : (gaussianReal 0 1).real (Set.Ici 0) = (gaussianReal 0 1).real (Set.Ioi 0) := by
    have hu : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
      ext x
      simp [le_iff_eq_or_lt, eq_comm]
    rw [hu, measureReal_union (by simp) measurableSet_Ioi]
    simp [Measure.real]
  have hsum : (gaussianReal 0 1).real (Set.Iic 0) + (gaussianReal 0 1).real (Set.Ioi 0) = 1 := by
    rw [← measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Set.Iic_union_Ioi, probReal_univ]
  exact ⟨by linarith, by linarith⟩

private theorem gaussianReal_std_two_sided_tail_ge (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (√(2 * Real.pi))⁻¹ * Real.exp (-(t + |m| + 1) ^ 2 / 2) ≤
      (gaussianReal 0 1).real {z : ℝ | t < |z - m|} := by
  set u : ℝ := t + |m|
  have hu : 0 ≤ u := add_nonneg ht (abs_nonneg m)
  have hsub : Set.Ioo u (u + 1) ⊆ {z : ℝ | t < |z - m|} := fun z hz => by
    simp only [Set.mem_Ioo, Set.mem_ofPred_eq] at hz ⊢
    linarith [le_abs_self m, le_abs_self (z - m)]
  set c₀ : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-(u + 1) ^ 2 / 2)
  have hc₀_nn : 0 ≤ c₀ := by positivity
  have hle_enn : ENNReal.ofReal c₀ ≤ gaussianReal 0 1 (Set.Ioo u (u + 1)) := by
    rw [gaussianReal_apply 0 one_ne_zero]
    calc ENNReal.ofReal c₀
        = ∫⁻ _ in Set.Ioo u (u + 1), ENNReal.ofReal c₀ := by
          rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left,
            ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ z in Set.Ioo u (u + 1), gaussianPDF 0 1 z := by
          refine setLIntegral_mono' measurableSet_Ioo fun z hz => ?_
          rw [gaussianPDF]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, c₀]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hz0 : 0 < z := lt_of_le_of_lt hu hz.1
          nlinarith [hz.2]
  rw [← ENNReal.toReal_ofReal hc₀_nn]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hle_enn.trans (measure_mono hsub))

private theorem exists_exp_neg_mul_sq_lt_gaussianReal_tail {c : ℝ} (hc : 1 / 2 < c) (C m : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
      C * Real.exp (-c * t ^ 2) < (gaussianReal 0 1).real {z : ℝ | t < |z - m|} := by
  set a : ℝ := c - 1 / 2
  have ha : 0 < a := sub_pos.mpr hc
  set b : ℝ := |m| + 1
  set s2p : ℝ := √(2 * Real.pi)
  have hs2p : 0 < s2p := Real.sqrt_pos.mpr (by positivity)
  set M₀ : ℝ := max C 1 * s2p + 1
  refine ⟨max 1 (max (2 * b / a) ((b ^ 2 + 2 * M₀) / a)),
    lt_of_lt_of_le one_pos (le_max_left _ _), fun t ht => ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have htb : 2 * b ≤ t * a :=
    (div_le_iff₀ ha).mp (((le_max_left _ _).trans (le_max_right _ _)).trans ht)
  have htM : b ^ 2 + 2 * M₀ ≤ t * a :=
    (div_le_iff₀ ha).mp (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
  have hexp_ineq : M₀ - c * t ^ 2 ≤ -(t + b) ^ 2 / 2 := by
    have hca : c = a + 1 / 2 := by ring
    rw [hca]
    nlinarith [sq_nonneg (t - 1)]
  have hC_lt : C < s2p⁻¹ * Real.exp M₀ := by
    rw [inv_mul_eq_div, lt_div_iff₀ hs2p]
    linarith [mul_le_mul_of_nonneg_right (le_max_left C 1) hs2p.le, Real.add_one_le_exp M₀]
  refine (mul_lt_mul_of_pos_right hC_lt (Real.exp_pos _)).trans_le ?_
  rw [mul_assoc, ← Real.exp_add, show M₀ + -c * t ^ 2 = M₀ - c * t ^ 2 by ring]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ineq)
    (inv_nonneg.mpr hs2p.le)).trans ?_
  simpa only [s2p, b, add_assoc] using gaussianReal_std_two_sided_tail_ge m (by linarith)

/-- **Sharpness barrier for Gaussian Lipschitz concentration (`c > 1 / 2` fails):** on any
finite-dimensional real inner product space `E` with a unit vector `u`, the `1`-Lipschitz
projection `F x = ⟪u, x⟫` has exact median `0` under `stdGaussian E`, yet for every exponent
`c > 1 / 2`, every prefactor `C : ℝ`, and every center `m : ℝ`, the two-sided tail strictly exceeds
`C * exp(-c * t²)` for all sufficiently large `t`. -/
theorem stdGaussian_lipschitz_tail_gt_exp_of_gt_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) {c : ℝ} (hc : 1 / 2 < c) :
    let F : E → ℝ := fun x => ⟪u, x⟫
    LipschitzWith 1 F ∧
      (stdGaussian E).real {x : E | F x ≤ 0} = 1 / 2 ∧
      (stdGaussian E).real {x : E | 0 ≤ F x} = 1 / 2 ∧
      ∀ C m : ℝ, ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
        C * Real.exp (-c * t ^ 2) < (stdGaussian E).real {x : E | t < |F x - m|} := by
  intro F
  have hFm : Measurable F := (innerSL ℝ u).continuous.measurable
  have hFmap : (stdGaussian E).map F = gaussianReal 0 1 :=
    ProbabilityTheory.stdGaussian_map_inner_unit hu
  have hFlip : LipschitzWith 1 F := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← inner_sub_right]
    simpa [hu] using abs_real_inner_le_norm u (x - y)
  have hmed : (stdGaussian E).real {x : E | F x ≤ 0} = 1 / 2 ∧
      (stdGaussian E).real {x : E | 0 ≤ F x} = 1 / 2 := by
    obtain ⟨h1, h2⟩ := gaussianReal_std_median_zero
    constructor
    · rw [← h1, ← hFmap, Measure.real, Measure.real, Measure.map_apply hFm measurableSet_Iic]
      rfl
    · rw [← h2, ← hFmap, Measure.real, Measure.real, Measure.map_apply hFm measurableSet_Ici]
      rfl
  refine ⟨hFlip, hmed.1, hmed.2, fun C m => ?_⟩
  obtain ⟨T, hT, htail⟩ := exists_exp_neg_mul_sq_lt_gaussianReal_tail hc C m
  refine ⟨T, hT, fun t ht => ?_⟩
  have hsm : MeasurableSet {z : ℝ | t < |z - m|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  have hμ_eq : (stdGaussian E).real {x : E | t < |F x - m|} =
      (gaussianReal 0 1).real {z : ℝ | t < |z - m|} := by
    rw [← hFmap, Measure.real, Measure.real, Measure.map_apply hFm hsm]
    rfl
  rw [hμ_eq]
  exact htail t ht

/-- Sharp `c = 1 / 2` companion: every `1`-Lipschitz function `F : E → ℝ` on a finite-dimensional
real inner product space satisfies the two-sided Gaussian concentration bound
`(stdGaussian E).real {x | t ≤ |F x - 𝔼 F|} ≤ 2 * exp(-(1 / 2) * t²)` for all `0 ≤ t`. -/
theorem stdGaussian_lipschitz_two_sided_tail_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : E → ℝ} (hF : LipschitzWith 1 F) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {x : E | t ≤ |F x - ∫ y, F y ∂stdGaussian E|} ≤
      2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  set μ := stdGaussian E
  set X : E → ℝ := fun x => F x - ∫ y, F y ∂μ
  have hsg : HasSubgaussianMGF X 1 μ := by
    simpa only [one_pow] using
      Cslib.ForMathlib.ProbabilityTheory.hasSubgaussianMGF_stdGaussian hF
  have hpos := hsg.measure_ge_le ht
  have hneg := hsg.neg.measure_ge_le ht
  have hsub : {x : E | t ≤ |X x|} ⊆ {x : E | t ≤ X x} ∪ {x : E | t ≤ -X x} := fun x hx => by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    exact le_abs.mp hx
  refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans ?_
  refine (add_le_add hpos hneg).trans_eq ?_
  rw [← two_mul]
  congr 2
  simp only [NNReal.coe_one]
  ring

/-! ### Non-vacuity witness -/

private example :
    (stdGaussian ℝ).real {z : ℝ | 1 ≤ |z - ∫ y, y ∂stdGaussian ℝ|} ≤
        2 * Real.exp (-(1 / 2 : ℝ) * 1 ^ 2) ∧
      ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
        (1 : ℝ) * Real.exp (-(1 : ℝ) * t ^ 2) <
          (stdGaussian ℝ).real {z : ℝ | t < |⟪(1 : ℝ), z⟫ - 0|} :=
  ⟨stdGaussian_lipschitz_two_sided_tail_le (E := ℝ) LipschitzWith.id zero_le_one,
    (stdGaussian_lipschitz_tail_gt_exp_of_gt_half (E := ℝ) (u := (1 : ℝ)) (by simp)
      (c := 1) (by norm_num)).2.2.2 1 0⟩

end Cslib.ForMathlib.ProbabilityTheory
