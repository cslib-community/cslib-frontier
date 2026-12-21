/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Moments/SubGaussian.lean`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Exponential moments of sub-Gaussian variables and empirical means

Two facts about sub-Gaussian moment-generating functions (Mathlib's `HasSubgaussianMGF`).

* If `X` is sub-Gaussian with variance proxy `c` and `2 s c < 1`, then
  `𝔼 exp (s X²) ≤ 1 / √(1 - 2 s c)`. The proof writes `exp (s y²)` as the moment-generating
  function of a standard Gaussian `g` at `√(2 s) y`, exchanges the two expectations and bounds
  `𝔼 exp (√(2 s) g X)` by the sub-Gaussian estimate; the remaining factor is the Gaussian
  integral `𝔼 exp (s c g²) = 1 / √(1 - 2 s c)`.
* **Hoeffding's lemma for an empirical mean**: for `m > 0` independent samples from `D` and `f`
  with values in `[0, 1]`, `∫ f ∂D - (∑ i, f (S i)) / m` is sub-Gaussian with variance proxy
  `1 / (4 m)` under `Measure.pi` [Hoeffding1963].

Together, at `s = 2 (m - 1)`, they bound `𝔼 exp (2 (m - 1) Δ²)` by `√m` for the deviation `Δ`
of an empirical mean; this is the exponential-moment step of McAllester's PAC-Bayes bound, where
[ShalevShwartzBenDavid2014, Section 31.1 and Exercise 31.1] uses the weaker bound `m`.

## Main results

* `ProbabilityTheory.HasSubgaussianMGF.lintegral_exp_mul_sq_le`: the exponential moment of `s X²`.
* `ProbabilityTheory.HasSubgaussianMGF.variance_le`: variance of a `c`-sub-Gaussian variable is at
  most `c`.
* `ProbabilityTheory.HasSubgaussianMGF.measure_abs_ge_le`: two-sided Chernoff tail bound from a
  sub-Gaussian MGF.
* `ProbabilityTheory.hasSubgaussianMGF_sum_mul_measurePi`,
  `ProbabilityTheory.measurePi_abs_sum_mul_ge_le`: additive variance proxy and two-sided Chernoff
  bound for weighted sums of independent coordinatewise sub-Gaussian random variables on
  `Measure.pi`.
* `Cslib.Probability.hasSubgaussianMGF_integral_sub_sum_div`: the empirical mean of bounded
  i.i.d. samples is sub-Gaussian about its expectation.

## References

* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- The Gaussian integral `𝔼 exp (a g²) = 1 / √(1 - 2a)` for a standard Gaussian `g` and
`a < 1 / 2`. -/
private theorem lintegral_exp_mul_sq_gaussianReal {a : ℝ} (ha : a < 1 / 2) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (a * x ^ 2)) ∂gaussianReal 0 1 =
      ENNReal.ofReal (Real.sqrt (1 - 2 * a))⁻¹ := by
  have hb : 0 < 1 / 2 - a := by linarith
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop),
    lintegral_congr fun x => by
      rw [Pi.mul_apply, gaussianPDF, gaussianPDFReal, ← ENNReal.ofReal_mul (by positivity),
        mul_assoc, ← Real.exp_add, NNReal.coe_one, mul_one,
        show -(x - 0) ^ 2 / (2 * 1) + a * x ^ 2 = -(1 / 2 - a) * x ^ 2 by ring],
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hb).const_mul _)
      (ae_of_all _ fun _ => by positivity),
    integral_const_mul, integral_gaussian]
  congr 1
  rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- **The exponential moment of a square**: if `X` is sub-Gaussian with variance proxy `c` under
a probability measure, then `𝔼 exp (s X²) ≤ 1 / √(1 - 2 s c)` whenever `0 ≤ s` and `2 s c < 1`.
The proof integrates the sub-Gaussian bound against a standard Gaussian. -/
theorem HasSubgaussianMGF.lintegral_exp_mul_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ)
    {s : ℝ} (hs : 0 ≤ s) (hsc : 2 * s * c < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * X ω ^ 2)) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (1 - 2 * s * c))⁻¹ := by
  set t := Real.sqrt (2 * s)
  have ht : t ^ 2 = 2 * s := Real.sq_sqrt (by positivity)
  have hgauss (y : ℝ) : ENNReal.ofReal (Real.exp (s * y ^ 2)) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * y * x)) ∂gaussianReal 0 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal _)
      (ae_of_all _ fun _ => by positivity),
      show ∫ x, Real.exp (t * y * x) ∂gaussianReal 0 1 =
        Real.exp (0 * (t * y) + (1 : ℝ≥0) * (t * y) ^ 2 / 2) from
        congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (t * y), NNReal.coe_one]
    congr 2
    linear_combination -(y ^ 2 / 2) * ht
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * X ω ^ 2)) ∂μ
      = ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * x * X ω)) ∂μ ∂gaussianReal 0 1 := by
        rw [lintegral_congr fun ω => hgauss (X ω),
          lintegral_lintegral_swap (Real.measurable_exp.comp_aemeasurable
            ((hX.aemeasurable.comp_fst.const_mul t).mul
              measurable_snd.aemeasurable)).ennreal_ofReal]
        exact lintegral_congr fun _ => lintegral_congr fun _ => by rw [mul_right_comm]
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ((s * c) * x ^ 2)) ∂gaussianReal 0 1 :=
        lintegral_mono fun x => by
          rw [← ofReal_integral_eq_lintegral_ofReal (hX.integrable_exp_mul _)
            (ae_of_all _ fun _ => by positivity)]
          refine ENNReal.ofReal_le_ofReal ((hX.mgf_le (t * x)).trans_eq (congrArg Real.exp ?_))
          linear_combination ((c : ℝ) * x ^ 2 / 2) * ht
    _ = ENNReal.ofReal (Real.sqrt (1 - 2 * s * c))⁻¹ := by
        rw [lintegral_exp_mul_sq_gaussianReal (by linarith), mul_assoc]

/-- A `c`-sub-Gaussian random variable on a probability space has variance at most `c`. -/
theorem HasSubgaussianMGF.variance_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c P) :
    variance X P ≤ (c : ℝ) := by
  refine (variance_le_expectation_sq h.aestronglyMeasurable).trans ?_
  set V := ∫ ω, X ω ^ 2 ∂P
  change V ≤ c
  by_contra! hVc
  have hV : 0 < V := c.coe_nonneg.trans_lt hVc
  set s := (V - c) / (2 * c * V + 1)
  have hs : 0 < s := div_pos (by linarith) (by positivity)
  have hsd : (2 * (c : ℝ) * V + 1) * s = V - c := mul_div_cancel₀ _ (by positivity)
  have hsc : 2 * s * c < 1 := by nlinarith [c.coe_nonneg]
  have hsq := (by simpa using h.memLp (2 : ℝ≥0) : MemLp X 2 P).integrable_sq
  have hle : 1 + s * V ≤ (Real.sqrt (1 - 2 * s * c))⁻¹ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      show 1 + s * V = ∫ ω, (1 + s * X ω ^ 2) ∂P by
        simp [V, integral_add (integrable_const 1) (hsq.const_mul s), integral_const_mul],
      ofReal_integral_eq_lintegral_ofReal (f := fun ω => 1 + s * X ω ^ 2)
        ((integrable_const 1).add (hsq.const_mul s)) (ae_of_all _ fun _ => by positivity)]
    exact (lintegral_mono fun ω =>
      ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (s * X ω ^ 2)])).trans
      (h.lintegral_exp_mul_sq_le hs.le hsc)
  have hsqle := pow_le_pow_left₀ (by positivity) hle 2
  rw [inv_pow, Real.sq_sqrt (by linarith), ← one_div, le_div_iff₀ (by linarith)] at hsqle
  nlinarith [sq_nonneg (s * V), sq_nonneg s]

/-- Two-sided Chernoff tail bound `μ.real {ω | t ≤ |X ω|} ≤ 2 * exp (-t² / (2 * c))` from
`HasSubgaussianMGF X c μ`. -/
theorem HasSubgaussianMGF.measure_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have : IsFiniteMeasure μ := by simpa [integrable_const_iff] using h.integrable_exp_mul 0
  have hsub : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω} :=
    fun ω hω => (Set.mem_union ω _ _).mpr (le_abs.mp (Set.mem_ofPred_eq.mp hω))
  linarith [(measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _),
    h.measure_ge_le ht, h.neg.measure_ge_le ht]

/-- Weighted sum of independent coordinatewise sub-Gaussian random variables on `Measure.pi μ`:
variance proxies add weighted by squared coefficients `w i ^ 2`. -/
theorem hasSubgaussianMGF_sum_mul_measurePi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, α i → ℝ} {c : ι → ℝ≥0} (hf : ∀ i, HasSubgaussianMGF (f i) (c i) (μ i))
    (w : ι → ℝ) :
    HasSubgaussianMGF (fun x : ∀ i, α i => ∑ i, w i * f i (x i))
      (∑ i, NNReal.mk (w i ^ 2) (sq_nonneg (w i)) * c i) (Measure.pi μ) :=
  HasSubgaussianMGF.sum_of_iIndepFun
    (iIndepFun_pi fun i => (hf i).aemeasurable.const_mul (w i)) fun i _ =>
      (HasSubgaussianMGF.of_map (Y := Function.eval i) (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval μ i).map_eq.symm ▸ hf i)).const_mul (w i)

/-- Two-sided Chernoff tail bound for a weighted sum of independent coordinatewise sub-Gaussian
random variables on `Measure.pi μ`. -/
theorem measurePi_abs_sum_mul_ge_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, α i → ℝ} {c : ι → ℝ≥0} (hf : ∀ i, HasSubgaussianMGF (f i) (c i) (μ i))
    (w : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x : ∀ i, α i | t ≤ |∑ i, w i * f i (x i)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i, w i ^ 2 * (c i : ℝ))) := by
  have h := (hasSubgaussianMGF_sum_mul_measurePi hf w).measure_abs_ge_le ht
  simpa only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk] using h

end ProbabilityTheory

namespace Cslib.Probability

open ProbabilityTheory

/-- **Hoeffding's lemma for an empirical mean** [Hoeffding1963]: for `m > 0` independent samples
`S` from a probability measure `D` and a measurable `f` with values in `[0, 1]`, the deviation
`∫ f ∂D - (∑ i, f (S i)) / m` of the empirical mean is sub-Gaussian with variance proxy
`1 / (4 m)`. -/
theorem hasSubgaussianMGF_integral_sub_sum_div {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    [IsProbabilityMeasure D] {f : Z → ℝ} (hf : Measurable f) (hf01 : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 0 < m) :
    HasSubgaussianMGF (fun S : Fin m → Z => ∫ z, f z ∂D - (∑ i, f (S i)) / m) (4 * m : ℝ≥0)⁻¹
      (Measure.pi fun _ => D) := by
  have hcoord : HasSubgaussianMGF (fun z => ∫ y, f y ∂D - f z) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) D :=
    (hasSubgaussianMGF_of_mem_Icc hf.aemeasurable (ae_of_all _ hf01)).neg.congr
      (ae_of_all _ fun _ => by simp only [Pi.neg_apply, neg_sub])
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  convert hasSubgaussianMGF_sum_mul_measurePi (μ := fun _ : Fin m => D)
    (fun _ => hcoord) (fun _ => (m : ℝ)⁻¹) using 2 with S
  · simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero,
      nnNorm_one]
    ext1
    push_cast [NNReal.coe_mk]
    field_simp
    ring

end Cslib.Probability
