/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.AdaptiveHybrids.Rerand
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Map
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.ProductMeasure

/-!
# Unknown-noise-rate distinguisher for hybrid LWE distributions

This module formalizes Section 3.2 (Definition 3.5, equation (3.2), and Lemma 3.6) of Anthropic,
"Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction to decision LWE
in dimension kn with exponential modulus" (2026).

Given a stateless oracle `O` that distinguishes `m`-sample rounded-Gaussian LWE of noise rate `α`
from uniform with advantage at least `1 / p`, the distinguisher of Definition 3.5 takes
`m_* = (c_* + 1) r_* m` samples from an input distribution `R` on `HybridSample k n q`, adds a
grid of continuous Gaussian noises `α q √(c / c_*)` (`c = 0, …, c_*`), re-randomizes each group of
`m` samples by an independent uniform matrix in `BlockUnitri k n q`, rounds to `ℤ_q`, and accepts
whenever some noise level's empirical oracle acceptance rate differs from the uniform baseline by
at least `1 / (2 p)`.

Total variation uses Mathlib's full-L1 convention `MeasureTheory.tvDist` (range `[0, 2]`), so the
half-L1 statistical distance of the paper is `tvDist R R' / 2`.

## Main definitions

* `Cslib.Crypto.LWE.AdaptiveHybrids.addGaussianNoise`: addition of independent continuous Gaussian
  noise `widthGaussian w` to the last coordinate of a hybrid sample.
* `Cslib.Crypto.LWE.AdaptiveHybrids.StatelessOracle`, `StatelessOracle.advantage`: stateless
  randomized distinguisher and its advantage on `roundedLWE`.
* `Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams`: the Section 3.2 parameters
  `(k, m, p, n, q, α)` and derived counts `cs = 4 m p`, `rs = 32 p² ⌈log₂(16 (c_* + 2))⌉`,
  `ms = (c_* + 1) r_* m`.
* `Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.queryLaw`, `distinguishProb`, `acceptProb`:
  the query distribution, per-sample-tuple acceptance probability, and expected acceptance
  probability `acc(R)` of Definition 3.5.

## Main results

* `Cslib.Crypto.LWE.AdaptiveHybrids.smul_widthGaussian_le`, `tvDist_roundedLWE_le`: Gaussian
  density domination `(w' / w) • D_{w'} ≤ D_w` and the resulting `m`-sample LWE total variation
  bound `tvDist / 2 ≤ 1 - (w' / w) ^ m` for `0 < w' ≤ w`.
* `Cslib.Crypto.LWE.AdaptiveHybrids.addGaussianNoise_map_actSample`,
  `addGaussianNoise_uniformSample`, `addGaussianNoise_topHybrid`: noise addition commutes with
  `BlockUnitri`, preserves `uniformSample`, and shifts `topHybrid k n q Ω` to `Ω + w²`.
* `Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.abs_acceptProb_sub_le`: total variation
  Lipschitz bound `|acc(R) - acc(R')| ≤ m_* · (tvDist R R' / 2)` (equation (3.2)).
* `Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.acceptProb_map_actSample`: invariance of
  `acc(R)` under right multiplication by any element of `BlockUnitri k n q` (Section 3.2).
* `Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.acceptProb_uniformSample_le` and
  `Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.le_acceptProb_topHybrid`: soundness
  `acc(ℛ_{k+1}) ≤ 1/8` and completeness `acc(ℛ_k(Ω)) ≥ 7/8` for all `0 < Ω ≤ (α q)²` (Lemma 3.6).

## References

* Anthropic, *Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction to
  decision LWE in dimension kn with exponential modulus* (2026,
  `anthropics/formal-math@6bb031d7ecd6f25331359cd20e5d4333f389da9b`), Section 3.2 (Definition 3.5,
  equation (3.2), Lemma 3.6).
-/

@[expose] public section

namespace Cslib.Crypto.LWE.AdaptiveHybrids

open MeasureTheory ProbabilityTheory Matrix Real Cslib.Probability
open Cslib.ForMathlib.MeasureTheory (tvDist_map_le)
open scoped ENNReal NNReal unitInterval BigOperators

private instance instDiscreteMeasurableSpaceZModD (q : ℕ) : DiscreteMeasurableSpace (ZMod q) :=
  ⟨fun _ => trivial⟩

private instance instMeasurableSingletonClassMatrixD {m n α : Type*} [Finite m] [Finite n]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    MeasurableSingletonClass (Matrix m n α) :=
  inferInstanceAs <| MeasurableSingletonClass (m → n → α)

private instance instDiscreteMeasurableSpaceMatrixD {m n α : Type*} [Finite m] [Finite n]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    DiscreteMeasurableSpace (Matrix m n α) := by
  have : Countable (Matrix m n α) := inferInstanceAs <| Countable (m → n → α)
  exact ⟨fun s => (Set.to_countable s).measurableSet⟩

/-! ### Total variation helpers on Mathlib `tvDist` -/

section TotalVariationHelpers

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private theorem abs_measureReal_univ_sub_le_tvDist (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    |μ.real Set.univ - ν.real Set.univ| ≤ tvDist μ ν := by
  have h1 : μ.real Set.univ ≤ tvDist μ ν + ν.real Set.univ := by
    simpa only [tvDist_zero_right] using tvDist_triangle μ ν 0
  have h2 : ν.real Set.univ ≤ tvDist μ ν + μ.real Set.univ := by
    rw [tvDist_comm]
    simpa only [tvDist_zero_right] using tvDist_triangle ν μ 0
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- For probability measures, any event probability differs by at most half of full-L1 `tvDist`. -/
private theorem abs_real_sub_le_tvDist_div_two (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : Set α} (hB : MeasurableSet B) :
    |μ.real B - ν.real B| ≤ tvDist μ ν / 2 := by
  have h1 : |μ.real B - ν.real B| ≤ tvDist (μ.restrict B) (ν.restrict B) := by
    simpa only [measureReal_restrict_apply .univ, Set.univ_inter] using
      abs_measureReal_univ_sub_le_tvDist (μ.restrict B) (ν.restrict B)
  have h2 : |μ.real Bᶜ - ν.real Bᶜ| ≤ tvDist (μ.restrict Bᶜ) (ν.restrict Bᶜ) := by
    simpa only [measureReal_restrict_apply .univ, Set.univ_inter] using
      abs_measureReal_univ_sub_le_tvDist (μ.restrict Bᶜ) (ν.restrict Bᶜ)
  have hcompl : |μ.real Bᶜ - ν.real Bᶜ| = |μ.real B - ν.real B| := by
    rw [probReal_compl_eq_one_sub hB, probReal_compl_eq_one_sub hB,
      show (1 - μ.real B) - (1 - ν.real B) = -(μ.real B - ν.real B) by ring, abs_neg]
  have hsplit := tvDist_restrict_add_compl (μ := μ) (ν := ν) hB
  linarith

/-- Expectations of `[0, 1]`-valued measurable functions differ by at most `tvDist μ ν / 2`. -/
private theorem abs_integral_sub_le_tvDist_div_two (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ tvDist μ ν / 2 := by
  have hint (ρ : Measure α) [IsProbabilityMeasure ρ] : Integrable f ρ :=
    Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all _ fun x => ⟨h0 x, h1 x⟩)
  have hIoc (ρ : Measure α) [IsProbabilityMeasure ρ] :
      IntegrableOn (fun t => ρ.real {a | t ≤ f a}) (Set.Ioc 0 1) := by
    refine Measure.integrableOn_of_bounded (M := 1) (by simp)
      (Antitone.measurable fun s t hst =>
        measureReal_mono fun a ha => hst.trans ha).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [(hint μ).integral_eq_integral_Ioc_meas_le (ae_of_all _ h0) (ae_of_all _ h1),
    (hint ν).integral_eq_integral_Ioc_meas_le (ae_of_all _ h0) (ae_of_all _ h1),
    ← integral_sub (hIoc μ) (hIoc ν)]
  calc |∫ t in Set.Ioc 0 1, (μ.real {a | t ≤ f a} - ν.real {a | t ≤ f a})|
      ≤ ∫ t in Set.Ioc 0 1, |μ.real {a | t ≤ f a} - ν.real {a | t ≤ f a}| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, tvDist μ ν / 2 :=
        integral_mono ((hIoc μ).sub (hIoc ν)).abs (integrableOn_const (by simp)) fun t =>
          abs_real_sub_le_tvDist_div_two μ ν (measurableSet_le measurable_const hf)
    _ = tvDist μ ν / 2 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one, sub_zero,
          one_mul]

private theorem etvDist_prod_right (μ : Measure α) [IsProbabilityMeasure μ]
    (ν₁ ν₂ : Measure β) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    etvDist (μ.prod ν₁) (μ.prod ν₂) = etvDist ν₁ ν₂ := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition ν₁ ν₂
  have hcompl : ((Set.univ : Set α) ×ˢ s)ᶜ = (Set.univ : Set α) ×ˢ sᶜ := by
    ext ⟨a, b⟩
    simp
  have hprod : IsHahnDecomposition (μ.prod ν₁) (μ.prod ν₂) ((Set.univ : Set α) ×ˢ s) := by
    refine ⟨MeasurableSet.univ.prod hs.measurableSet, ?_, ?_⟩
    · rw [← Measure.prod_restrict, Measure.restrict_univ, ← Measure.prod_restrict,
        Measure.restrict_univ]
      exact Measure.prod_mono le_rfl hs.le_on
    · rw [hcompl, ← Measure.prod_restrict, Measure.restrict_univ, ← Measure.prod_restrict,
        Measure.restrict_univ]
      exact Measure.prod_mono le_rfl hs.ge_on_compl
  rw [hprod.etvDist_eq, hs.etvDist_eq, hcompl, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, one_mul, one_mul, one_mul]

/-- Subadditivity of `tvDist` for product probability measures. -/
theorem tvDist_prod_le (μ₁ μ₂ : Measure α) (ν₁ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    tvDist (μ₁.prod ν₁) (μ₂.prod ν₂) ≤ tvDist μ₁ μ₂ + tvDist ν₁ ν₂ := by
  have hleft : tvDist (μ₁.prod ν₁) (μ₂.prod ν₁) ≤ tvDist μ₁ μ₂ := by
    rw [← Measure.prod_swap (μ := ν₁) (ν := μ₁), ← Measure.prod_swap (μ := ν₁) (ν := μ₂)]
    exact (tvDist_map_le _ _ measurable_swap).trans_eq (by simp [tvDist, etvDist_prod_right])
  have hright : tvDist (μ₂.prod ν₁) (μ₂.prod ν₂) = tvDist ν₁ ν₂ := by
    simp [tvDist, etvDist_prod_right]
  exact (tvDist_triangle _ (μ₂.prod ν₁) _).trans (hright ▸ add_le_add hleft le_rfl)

private theorem tvDist_pi_fin_le : ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
    tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, tvDist (μ i) (ν i)
  | 0, _, _, μ, ν, _, _ => by
    have heq : Measure.pi μ = Measure.pi ν := by
      congr 1
      exact funext fun i => i.elim0
    rw [heq, tvDist_self, Finset.univ_eq_empty, Finset.sum_empty]
  | n + 1, _, _, μ, ν, _, _ => by
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove ν 0).symm.map_eq, Fin.sum_univ_succ]
    refine (tvDist_map_le _ _ (MeasurableEquiv.measurable _)).trans ?_
    exact (tvDist_prod_le _ _ _ _).trans
      (add_le_add le_rfl (tvDist_pi_fin_le (fun i => μ i.succ) (fun i => ν i.succ)))

/-- Subadditivity of `tvDist` for finite products of probability measures. -/
theorem tvDist_pi_le {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, tvDist (μ i) (ν i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft μ e).map_eq,
    ← (measurePreserving_piCongrLeft ν e).map_eq]
  refine (tvDist_map_le _ _ (MeasurableEquiv.measurable _)).trans ?_
  simpa only [← e.sum_comp] using tvDist_pi_fin_le (fun i => μ (e i)) (fun i => ν (e i))

/-- Pointwise measure domination `c • μ ≤ ν` between probability measures bounds `tvDist μ ν / 2`
by `1 - c`. -/
theorem tvDist_div_two_le_of_smul_le {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ≥0} (hc : c ≤ 1) (h : c • μ ≤ ν) :
    tvDist μ ν / 2 ≤ 1 - (c : ℝ) := by
  have hleμ : c • μ ≤ μ := by
    intro s
    calc (c • μ) s = (c : ℝ≥0∞) * μ s := rfl
      _ ≤ 1 * μ s := mul_le_mul_of_nonneg_right (ENNReal.coe_le_one_iff.2 hc) bot_le
      _ = μ s := one_mul _
  have hcμ : (c • μ).real Set.univ = (c : ℝ) := by
    change ((c : ℝ≥0∞) * μ Set.univ).toReal = (c : ℝ)
    rw [measure_univ, mul_one, ENNReal.coe_toReal]
  have h1 : tvDist μ (c • μ) = 1 - (c : ℝ) := by
    rw [tvDist_of_ge hleμ, hcμ, Measure.real, measure_univ, ENNReal.toReal_one]
  have h2 : tvDist (c • μ) ν = 1 - (c : ℝ) := by
    rw [tvDist_of_le h, hcμ, Measure.real, measure_univ, ENNReal.toReal_one]
  have htri := tvDist_triangle μ (c • μ) ν
  linarith

end TotalVariationHelpers

/-! ### Gaussian density domination, convolution, and noise addition -/

section GaussianNoise

variable {k n q m : ℕ}

/-- Pointwise density domination `(w' / w) • D_{w'} ≤ D_w` for `0 < w' ≤ w`. -/
theorem smul_widthGaussian_le {w w' : ℝ} (h0 : 0 < w') (h : w' ≤ w) :
    (w' / w).toNNReal • widthGaussian w' ≤ widthGaussian w := by
  have hw : 0 < w := h0.trans_le h
  have hv' : (w' ^ 2 / (2 * π)).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    positivity
  have hv : (w ^ 2 / (2 * π)).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    positivity
  unfold widthGaussian
  rw [gaussianReal_of_var_ne_zero 0 hv', gaussianReal_of_var_ne_zero 0 hv]
  refine Measure.le_iff.2 fun s hs => ?_
  rw [smul_apply, withDensity_apply _ hs, withDensity_apply _ hs, ENNReal.smul_def, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' hs fun x _ => ?_
  simp only [gaussianPDF, ← ENNReal.ofReal_coe_nnreal]
  rw [← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.coe_toNNReal _ (div_pos h0 hw).le, gaussianPDFReal_def, gaussianPDFReal_def,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  dsimp only
  rw [sub_zero]
  have hmul' : 2 * π * (w' ^ 2 / (2 * π)) = w' ^ 2 := by field_simp
  have hmul : 2 * π * (w ^ 2 / (2 * π)) = w ^ 2 := by field_simp
  have hexp' : 2 * (w' ^ 2 / (2 * π)) = w' ^ 2 / π := by ring
  have hexp : 2 * (w ^ 2 / (2 * π)) = w ^ 2 / π := by ring
  rw [hmul', hmul, sqrt_sq h0.le, sqrt_sq hw.le, hexp', hexp, ← mul_assoc,
    show w' / w * w'⁻¹ = w⁻¹ by field_simp]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (inv_nonneg.2 hw.le)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
    (div_le_div_of_nonneg_right (sq_le_sq' (by linarith) h) pi_pos.le)

private theorem smul_pi_fin_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ≥0} (h : c • μ ≤ ν) :
    ∀ m : ℕ, c ^ m • (Measure.pi fun _ : Fin m => μ) ≤ Measure.pi fun _ => ν
  | 0 => by
    rw [pow_zero, one_smul]
    exact le_of_eq (congrArg Measure.pi (funext fun i => i.elim0))
  | m + 1 => by
    rw [← (measurePreserving_piFinSuccAbove (fun _ => μ) 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove (fun _ => ν) 0).symm.map_eq,
      ← Measure.map_smul _ (MeasurableEquiv.measurable _).aemeasurable, pow_succ', mul_smul,
      ← Measure.prod_smul_right, ← Measure.prod_smul_left]
    exact Measure.map_mono (Measure.prod_mono h (smul_pi_fin_le h m)) (MeasurableEquiv.measurable _)

/-- Total variation between `m` rounded-Gaussian LWE samples of widths `0 < w' ≤ w`. -/
theorem tvDist_roundedLWE_le {ι : Type*} [Fintype ι] [NeZero q] {w w' : ℝ}
    (h0 : 0 < w') (h : w' ≤ w) :
    tvDist (roundedLWE ι m q w') (roundedLWE ι m q w) / 2 ≤ 1 - (w' / w) ^ m := by
  have hw : 0 < w := h0.trans_le h
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (ι → ZMod q))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hmeas : Measurable (fun x : (ι → ZMod q) × (Fin m → (ι → ZMod q) × ℝ) =>
      fun l : Fin m => ((x.2 l).1, (x.2 l).1 ⬝ᵥ x.1 + (round (x.2 l).2 : ℤ))) := by
    refine Measurable.of_eval fun l => ?_
    have hfst : Measurable fun x : (ι → ZMod q) × (Fin m → (ι → ZMod q) × ℝ) => (x.2 l).1 :=
      measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd)
    have hdot : Measurable fun x : (ι → ZMod q) × (Fin m → (ι → ZMod q) × ℝ) =>
        (x.2 l).1 ⬝ᵥ x.1 :=
      (Measurable.of_discrete (f := fun p : (ι → ZMod q) × (ι → ZMod q) => p.1 ⬝ᵥ p.2)).comp
        (hfst.prodMk measurable_fst)
    have herr : Measurable fun x : (ι → ZMod q) × (Fin m → (ι → ZMod q) × ℝ) =>
        ((round (x.2 l).2 : ℤ) : ZMod q) :=
      (Measurable.of_discrete (f := ((↑) : ℤ → ZMod q))).comp
        (measurable_round.comp (measurable_snd.comp ((measurable_pi_apply l).comp measurable_snd)))
    exact hfst.prodMk (hdot.add herr)
  have hdom : (w' / w).toNNReal ^ m •
      ((uniformOn (Set.univ : Set (ι → ZMod q))).prod
        (Measure.pi fun _ : Fin m =>
          (uniformOn (Set.univ : Set (ι → ZMod q))).prod (widthGaussian w'))) ≤
      (uniformOn (Set.univ : Set (ι → ZMod q))).prod
        (Measure.pi fun _ : Fin m =>
          (uniformOn (Set.univ : Set (ι → ZMod q))).prod (widthGaussian w)) := by
    rw [← Measure.prod_smul_right]
    refine Measure.prod_mono le_rfl (smul_pi_fin_le ?_ m)
    rw [← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl (smul_widthGaussian_le h0 h)
  have hc1 : (w' / w).toNNReal ^ m ≤ 1 := by
    refine pow_le_one₀ bot_le ?_
    rw [Real.toNNReal_le_one]
    exact (div_le_one hw).2 h
  calc tvDist (roundedLWE ι m q w') (roundedLWE ι m q w) / 2
      ≤ tvDist _ _ / 2 := div_le_div_of_nonneg_right (tvDist_map_le _ _ hmeas) zero_le_two
    _ ≤ 1 - (((w' / w).toNNReal ^ m : ℝ≥0) : ℝ) := tvDist_div_two_le_of_smul_le hc1 hdom
    _ = 1 - (w' / w) ^ m := by
      rw [NNReal.coe_pow, Real.coe_toNNReal _ (div_pos h0 hw).le]

/-- Convolution of independent width-`w₁` and width-`w₂` Gaussians has width `√(w₁² + w₂²)`. -/
theorem widthGaussian_conv {w₁ w₂ : ℝ} :
    Measure.conv (widthGaussian w₁) (widthGaussian w₂) = widthGaussian √(w₁ ^ 2 + w₂ ^ 2) := by
  unfold widthGaussian
  rw [gaussianReal_conv_gaussianReal, add_zero]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_add, sq_sqrt (by positivity : 0 ≤ w₁ ^ 2 + w₂ ^ 2), add_div,
    Real.coe_toNNReal _ (by positivity : 0 ≤ w₁ ^ 2 / (2 * π)),
    Real.coe_toNNReal _ (by positivity : 0 ≤ w₂ ^ 2 / (2 * π)),
    Real.coe_toNNReal _ (by positivity : 0 ≤ w₁ ^ 2 / (2 * π) + w₂ ^ 2 / (2 * π))]

variable [NeZero q]

/-- Adding continuous Gaussian noise of width `w` to the last entry of a hybrid sample
(Paper 4, Section 3.2). -/
noncomputable def addGaussianNoise (w : ℝ) (R : Measure (HybridSample k n q)) :
    Measure (HybridSample k n q) :=
  (R.prod (widthGaussian w)).map fun ⟨⟨a, b⟩, e⟩ => (a, b + (e : AddCircle (q : ℝ)))

omit [NeZero q] in
private theorem measurable_addNoise :
    Measurable fun x : HybridSample k n q × ℝ =>
      let ⟨⟨a, b⟩, e⟩ := x
      (a, b + (e : AddCircle (q : ℝ))) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).add (AddCircle.measurable_mk'.comp measurable_snd))

instance isProbabilityMeasure_addGaussianNoise (w : ℝ) (R : Measure (HybridSample k n q))
    [IsProbabilityMeasure R] : IsProbabilityMeasure (addGaussianNoise w R) :=
  ⟨by rw [addGaussianNoise, Measure.map_apply measurable_addNoise .univ, Set.preimage_univ,
    measure_univ]⟩

/-- Adding noise to the last entry commutes with right multiplication by any matrix `E`
(Paper 4, Section 3.2). -/
theorem addGaussianNoise_map_actSample (w : ℝ) (R : Measure (HybridSample k n q))
    [IsProbabilityMeasure R]
    (E : Matrix ((Fin k × Fin n) ⊕ Unit) ((Fin k × Fin n) ⊕ Unit) (ZMod q)) :
    addGaussianNoise w (R.map (actSample · E)) = (addGaussianNoise w R).map (actSample · E) := by
  have hact : Measurable (actSample · E) :=
    (measurable_actSample (k := k) (n := n) (q := q)).comp (measurable_id.prodMk measurable_const)
  rw [addGaussianNoise, addGaussianNoise, map_map_prod_left _ _ hact measurable_addNoise,
    Measure.map_map hact measurable_addNoise]
  congr 1 with ⟨⟨a, b⟩, e⟩ : 1
  simp [actSample, add_right_comm]

private theorem addGaussianNoise_prod (w : ℝ) (ν : Measure (AddCircle (q : ℝ)))
    [IsProbabilityMeasure ν] :
    addGaussianNoise w (((uniformOn Set.univ).prod ν : Measure (HybridSample k n q))) =
      (uniformOn Set.univ).prod
        ((ν.prod (widthGaussian w)).map fun x => x.1 + (x.2 : AddCircle (q : ℝ))) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin k × Fin n → ZMod q))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hadd : Measurable fun x : AddCircle (q : ℝ) × ℝ => x.1 + (x.2 : AddCircle (q : ℝ)) :=
    measurable_fst.add (AddCircle.measurable_mk'.comp measurable_snd)
  exact (((MeasurePreserving.id _).prod (hadd.measurePreserving _)).comp
    (measurePreserving_prodAssoc _ _ _)).map_eq

/-- Adding Gaussian noise preserves `uniformSample`. -/
theorem addGaussianNoise_uniformSample (w : ℝ) :
    addGaussianNoise w (uniformSample k n q) = uniformSample k n q := by
  rw [uniformSample, addGaussianNoise_prod]
  have hadd : Measurable fun x : AddCircle (q : ℝ) × ℝ => x.1 + (x.2 : AddCircle (q : ℝ)) :=
    measurable_fst.add (AddCircle.measurable_mk'.comp measurable_snd)
  refine congrArg _ (map_prod_eq_of_ae _ _ hadd (.of_forall fun e => ?_))
  exact map_add_right_eq_self AddCircle.haarAddCircle (e : AddCircle (q : ℝ))

/-- Adding width-`w` Gaussian noise shifts `topHybrid k n q Ω` to `topHybrid k n q (Ω + w²)`. -/
theorem addGaussianNoise_topHybrid {Ω : ℝ} (hΩ : 0 ≤ Ω) (w : ℝ) :
    addGaussianNoise w (topHybrid k n q Ω) = topHybrid k n q (Ω + w ^ 2) := by
  have hadd : Measurable fun x : AddCircle (q : ℝ) × ℝ => x.1 + (x.2 : AddCircle (q : ℝ)) :=
    measurable_fst.add (AddCircle.measurable_mk'.comp measurable_snd)
  rw [topHybrid, topHybrid, addGaussianNoise_prod,
    map_map_prod_left _ _ AddCircle.measurable_mk' hadd]
  congr 1
  have hconv : widthGaussian √(Ω + w ^ 2) = Measure.conv (widthGaussian √Ω) (widthGaussian w) := by
    rw [widthGaussian_conv, sq_sqrt hΩ]
  rw [hconv, Measure.conv, Measure.map_map AddCircle.measurable_mk' measurable_add]
  rfl

/-- Adding width-`w` Gaussian noise and rounding the last entry to `ℤ_q`. -/
noncomputable def roundNoisy (w : ℝ) (R : Measure (HybridSample k n q)) :
    Measure (RoundedPair (Fin k × Fin n) q) :=
  (R.prod (widthGaussian w)).map fun ⟨⟨a, b⟩, e⟩ => (a, roundModQ (b + (e : AddCircle (q : ℝ))))

/-- Re-randomization acting directly on `m`-tuples of rounded pairs. -/
noncomputable def rerandPairs (μ : Measure (Fin m → RoundedPair (Fin k × Fin n) q)) :
    Measure (Fin m → RoundedPair (Fin k × Fin n) q) :=
  (μ.prod (uniformOn (BlockUnitri k n q))).map fun ⟨samples, E⟩ j =>
    ((samples j).1 ᵥ* E.toBlocks₁₁,
      (samples j).2 + (samples j).1 ⬝ᵥ fun b => E (.inl b) (.inr ()))

private theorem map_roundSample_rerand_comm (μ : Measure (Fin m → HybridSample k n q))
    [SFinite μ] :
    (rerand μ).map (fun ϱ j => roundSample (ϱ j)) =
      rerandPairs (μ.map fun ϱ j => roundSample (ϱ j)) := by
  rw [rerand, Measure.map_map measurable_roundSample_pi measurable_actSample_pi, rerandPairs,
    map_map_prod_left _ _ measurable_roundSample_pi .of_discrete]
  congr 1 with x j : 2
  simp [roundSample, actSample, roundModQ_add_incl]

private theorem rerandPairs_roundNoisy (w : ℝ) (R : Measure (HybridSample k n q))
    [IsProbabilityMeasure R] :
    rerandPairs (Measure.pi fun _ : Fin m => roundNoisy w R) =
      (rerand (Measure.pi fun _ => addGaussianNoise w R)).map fun ϱ j => roundSample (ϱ j) := by
  have hrounded : roundNoisy w R = (addGaussianNoise w R).map roundSample := by
    rw [addGaussianNoise, Measure.map_map measurable_roundSample measurable_addNoise]
    rfl
  rw [hrounded, ← Measure.pi_map_pi fun _ => measurable_roundSample.aemeasurable,
    ← map_roundSample_rerand_comm]

end GaussianNoise

/-! ### Definition 3.5 distinguisher, equation (3.2), and Lemma 3.6 -/

/-- A stateless oracle returning an acceptance probability `pr x ∈ [0, 1]` on each query `x`
(Paper 4, Definition 1.1(d)). -/
structure StatelessOracle (Q : Type*) where
  /-- Acceptance probability returned on query `x`. -/
  pr : Q → ℝ
  /-- Acceptance probabilities are nonnegative. -/
  nonneg : ∀ x, 0 ≤ pr x
  /-- Acceptance probabilities are at most `1`. -/
  le_one : ∀ x, pr x ≤ 1

/-- Advantage of a stateless oracle on `m`-sample rounded-Gaussian LWE of error width `w`
(Paper 4, Definition 1.1(d)). -/
noncomputable def StatelessOracle.advantage {ι : Type*} [Fintype ι] {m q : ℕ}
    (O : StatelessOracle (Fin m → RoundedPair ι q)) (w : ℝ) : ℝ :=
  |∫ x, O.pr x ∂roundedLWE ι m q w - ∫ x, O.pr x ∂uniformOn Set.univ|

/-- Parameters for the unknown-noise-rate distinguisher of Paper 4, Section 3.2. -/
structure DistinguisherParams where
  /-- Number of LWE blocks `k`. -/
  k : ℕ
  /-- Number of LWE samples per oracle query `m`. -/
  m : ℕ
  /-- Inverse advantage parameter `p` (oracle advantage at least `1 / p`). -/
  p : ℕ
  /-- Lattice dimension `n`. -/
  n : ℕ
  /-- LWE modulus `q`. -/
  q : ℕ
  /-- Target LWE noise rate `α`. -/
  α : ℝ
  /-- Lower bound `1 ≤ k`. -/
  one_le_k : 1 ≤ k
  /-- Lower bound `1 ≤ m`. -/
  one_le_m : 1 ≤ m
  /-- Lower bound `1 ≤ p`. -/
  one_le_p : 1 ≤ p
  /-- Lower bound `1 ≤ n`. -/
  one_le_n : 1 ≤ n
  /-- Lower bound `2 ≤ q`. -/
  two_le_q : 2 ≤ q
  /-- Positivity of the noise rate `0 < α`. -/
  α_pos : 0 < α

namespace DistinguisherParams

variable (P : DistinguisherParams)

instance instNeZeroQ : NeZero P.q := ⟨(Nat.lt_of_lt_of_le (by decide : 0 < 2) P.two_le_q).ne'⟩

/-- Number of noise-level grid steps `c_* = 4 m p` (Paper 4, Definition 3.5). -/
def cs : ℕ := 4 * P.m * P.p

/-- Number of repetitions per noise level `r_* = 32 p² ⌈log₂(16 (c_* + 2))⌉`
(Paper 4, Definition 3.5). -/
def rs : ℕ := 32 * P.p ^ 2 * Nat.clog 2 (16 * (P.cs + 2))

/-- Total sample complexity `m_* = (c_* + 1) r_* m` (Paper 4, Definition 3.5). -/
def ms : ℕ := (P.cs + 1) * P.rs * P.m

/-- A query passed to the LWE oracle: `m` rounded samples in `ℤ_q^{kn} × ℤ_q`. -/
abbrev Query : Type := Fin P.m → RoundedPair (Fin P.k × Fin P.n) P.q

/-- Sample index slots for the `m_*` input samples. -/
abbrev Place : Type := Fin (P.cs + 1) × Fin P.rs × Fin P.m

/-- Oracle call index slots: `r_*` calls for each noise level `some c` and `r_*` uniform calls
(`none`). -/
abbrev Call : Type := Option (Fin (P.cs + 1)) × Fin P.rs

/-- The oracle has advantage at least `1 / p` at noise width `α q`. -/
def HasAdvantage (O : StatelessOracle P.Query) : Prop :=
  1 / (P.p : ℝ) ≤ O.advantage (P.α * P.q)

/-- Empirical acceptance fraction `μ̂_c` (or `μ̂_u` for `none`) over `r_*` oracle answers. -/
noncomputable def frac (β : P.Call → Bool) (c : Option (Fin (P.cs + 1))) : ℝ :=
  ((Finset.univ.filter fun r : Fin P.rs => β (c, r) = true).card : ℝ) / P.rs

/-- Acceptance predicate of Step 4 of Definition 3.5: some noise level differs from the uniform
baseline by at least `1 / (2 p)`. -/
def Accepts (β : P.Call → Bool) : Prop :=
  ∃ c : Fin (P.cs + 1), 1 / (2 * P.p : ℝ) ≤ |P.frac β (some c) - P.frac β none|

/-- Step 2 of Definition 3.5: query distribution formed from `m` input samples at grid level `c`. -/
noncomputable def queryLaw (c : ℕ) (l : Fin P.m → HybridSample P.k P.n P.q) : Measure P.Query :=
  (rerand ((Measure.pi fun _ : Fin P.m => widthGaussian (P.α * P.q * √(c / P.cs))).map
    fun g j => ((l j).1, (l j).2 + (g j : AddCircle (P.q : ℝ))))).map
    fun ϱ j => roundSample (ϱ j)

/-- Step 3 of Definition 3.5: oracle acceptance probability for call `t` given sample tuple `ϱ`. -/
noncomputable def callProb (O : StatelessOracle P.Query)
    (ϱ : P.Place → HybridSample P.k P.n P.q) : P.Call → ℝ
  | (some c, r) => ∫ x, O.pr x ∂P.queryLaw c.val fun j => ϱ (c, r, j)
  | (none, _) => ∫ x, O.pr x ∂uniformOn Set.univ

/-- Clamped Bernoulli coin on `Bool` for real probabilities (exact on `[0, 1]`). -/
noncomputable def coinReal (x : ℝ) : PMF Bool :=
  Cslib.Probability.PMF.coin (Set.projIcc (0 : ℝ) 1 zero_le_one x)

/-- Definition 3.5: probability that the distinguisher accepts a fixed tuple `ϱ` of `m_*` samples.
-/
noncomputable def distinguishProb (O : StatelessOracle P.Query)
    (ϱ : P.Place → HybridSample P.k P.n P.q) : ℝ :=
  ((Cslib.Probability.PMF.pi fun t => coinReal (P.callProb O ϱ t)).toOuterMeasure
    {β | P.Accepts β}).toReal

/-- Expected acceptance probability `acc(R)` of the distinguisher on `m_*` i.i.d. draws from `R`.
-/
noncomputable def acceptProb (O : StatelessOracle P.Query)
    (R : Measure (HybridSample P.k P.n P.q)) : ℝ :=
  ∫ ϱ, P.distinguishProb O ϱ ∂Measure.pi fun _ : P.Place => R

/-- Marginal query distribution for a call at noise level `some c` (or uniform for `none`) when
input samples are drawn i.i.d. from `R`. -/
noncomputable def queries (R : Measure (HybridSample P.k P.n P.q)) :
    Option (Fin (P.cs + 1)) → Measure P.Query
  | some c => rerandPairs (Measure.pi fun _ => roundNoisy (P.α * P.q * √(c.val / P.cs)) R)
  | none => uniformOn Set.univ

private theorem one_le_cs : 1 ≤ P.cs :=
  Nat.mul_pos (Nat.mul_pos (by decide) P.one_le_m) P.one_le_p

private theorem rs_pos : 0 < P.rs := by
  have hlog : 0 < Nat.clog 2 (16 * (P.cs + 2)) := Nat.clog_pos (by decide) (by omega)
  have hp : 0 < P.p ^ 2 := pow_pos P.one_le_p 2
  unfold rs
  positivity

private theorem queryLaw_eq (c : ℕ) (l : Fin P.m → HybridSample P.k P.n P.q) :
    P.queryLaw c l =
      ((Measure.pi fun _ : Fin P.m => widthGaussian (P.α * P.q * √(c / P.cs))).prod
        (uniformOn (BlockUnitri P.k P.n P.q))).map
        fun x j =>
          roundSample (actSample ((l j).1, (l j).2 + (x.1 j : AddCircle (P.q : ℝ))) x.2) := by
  have hshift : Measurable fun g : Fin P.m → ℝ =>
      fun j : Fin P.m => ((l j).1, (l j).2 + (g j : AddCircle (P.q : ℝ))) :=
    Measurable.of_eval fun j => measurable_const.prodMk
      (measurable_const.add (AddCircle.measurable_mk'.comp (measurable_pi_apply j)))
  rw [queryLaw, rerand, Measure.map_map measurable_roundSample_pi measurable_actSample_pi,
    map_map_prod_left _ _ hshift (measurable_roundSample_pi.comp measurable_actSample_pi)]
  rfl

private instance instIsProbabilityMeasureQueryLaw (c : ℕ)
    (l : Fin P.m → HybridSample P.k P.n P.q) : IsProbabilityMeasure (P.queryLaw c l) := by
  rw [queryLaw_eq]
  have hmeas : Measurable fun x : (Fin P.m → ℝ) ×
      Matrix ((Fin P.k × Fin P.n) ⊕ Unit) ((Fin P.k × Fin P.n) ⊕ Unit) (ZMod P.q) =>
      fun j : Fin P.m =>
        roundSample (actSample ((l j).1, (l j).2 + (x.1 j : AddCircle (P.q : ℝ))) x.2) :=
    Measurable.of_eval fun j => measurable_roundSample.comp <|
      (measurable_actSample (k := P.k) (n := P.n) (q := P.q)).comp <|
        (measurable_const.prodMk
          (measurable_const.add (AddCircle.measurable_mk'.comp
            ((measurable_pi_apply j).comp measurable_fst)))).prodMk measurable_snd
  exact ⟨by rw [Measure.map_apply hmeas .univ, Set.preimage_univ, measure_univ]⟩

private instance instIsProbabilityMeasureQueries (R : Measure (HybridSample P.k P.n P.q))
    [IsProbabilityMeasure R] : ∀ c, IsProbabilityMeasure (P.queries R c)
  | some c => by
    rw [queries, rerandPairs_roundNoisy]
    have hact : Measurable fun x : (Fin P.m → HybridSample P.k P.n P.q) ×
        Matrix ((Fin P.k × Fin P.n) ⊕ Unit) ((Fin P.k × Fin P.n) ⊕ Unit) (ZMod P.q) =>
        fun j => actSample (x.1 j) x.2 :=
      Measurable.of_eval fun j =>
        (measurable_actSample (k := P.k) (n := P.n) (q := P.q)).comp
          (f := fun x : (Fin P.m → HybridSample P.k P.n P.q) × _ => (x.1 j, x.2))
          (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd)
    have hrd : Measurable fun ϱ : Fin P.m → HybridSample P.k P.n P.q =>
        fun j => roundSample (ϱ j) :=
      Measurable.of_eval fun j => measurable_roundSample.comp (measurable_pi_apply j)
    rw [rerand, Measure.map_map hrd hact]
    exact ⟨by rw [Measure.map_apply (hrd.comp hact) .univ, Set.preimage_univ, measure_univ]⟩
  | none => isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

private theorem measurable_queryLaw (c : ℕ) : Measurable (P.queryLaw c) := by
  have huncurry : Measurable fun p : (Fin P.m → HybridSample P.k P.n P.q) ×
      ((Fin P.m → ℝ) × Matrix ((Fin P.k × Fin P.n) ⊕ Unit)
        ((Fin P.k × Fin P.n) ⊕ Unit) (ZMod P.q)) =>
      fun j : Fin P.m =>
        roundSample (actSample ((p.1 j).1, (p.1 j).2 + (p.2.1 j : AddCircle (P.q : ℝ))) p.2.2) :=
    Measurable.of_eval fun j => measurable_roundSample.comp <|
      (measurable_actSample (k := P.k) (n := P.n) (q := P.q)).comp <|
        ((measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)).prodMk
          ((measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)).add
            (AddCircle.measurable_mk'.comp
              ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))))).prodMk
          (measurable_snd.comp measurable_snd)
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hfun : (fun l => P.queryLaw c l A) = fun l =>
      ((Measure.pi fun _ : Fin P.m => widthGaussian (P.α * P.q * √(c / P.cs))).prod
        (uniformOn (BlockUnitri P.k P.n P.q)))
        (Prod.mk l ⁻¹' ((fun p => fun j =>
          roundSample (actSample ((p.1 j).1, (p.1 j).2 + (p.2.1 j : AddCircle (P.q : ℝ))) p.2.2))
          ⁻¹' A)) := by
    ext l
    have hl : Measurable fun x : (Fin P.m → ℝ) ×
        Matrix ((Fin P.k × Fin P.n) ⊕ Unit) ((Fin P.k × Fin P.n) ⊕ Unit) (ZMod P.q) =>
        fun j : Fin P.m =>
          roundSample (actSample ((l j).1, (l j).2 + (x.1 j : AddCircle (P.q : ℝ))) x.2) :=
      huncurry.comp measurable_prodMk_left
    rw [queryLaw_eq, Measure.map_apply hl hA]
    rfl
  rw [hfun]
  exact measurable_measure_prodMk_left (huncurry hA)

private theorem integral_pr_mem (O : StatelessOracle P.Query) (μ : Measure P.Query)
    [IsProbabilityMeasure μ] : ∫ x, O.pr x ∂μ ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact integral_nonneg O.nonneg
  · calc ∫ x, O.pr x ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ :=
        integral_mono Integrable.of_finite (integrable_const 1) O.le_one
      _ = 1 := by simp

private theorem measurable_integral_queryLaw (O : StatelessOracle P.Query) (c : ℕ) :
    Measurable fun l => ∫ x, O.pr x ∂P.queryLaw c l := by
  have hsum : (fun l => ∫ x, O.pr x ∂P.queryLaw c l) =
      fun l => ∑ x : P.Query, (P.queryLaw c l {x}).toReal * O.pr x := by
    ext l
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Measure.real, smul_eq_mul]
  rw [hsum]
  refine Finset.measurable_sum _ fun x _ => ?_
  exact (((Measure.measurable_coe .of_discrete).comp (P.measurable_queryLaw c)).ennreal_toReal).mul
    measurable_const

private theorem measurable_callProb (O : StatelessOracle P.Query) :
    ∀ t, Measurable (P.callProb O · t)
  | (some c, r) => (P.measurable_integral_queryLaw O c.val).comp
      (Measurable.of_eval fun j => measurable_pi_apply (c, r, j))
  | (none, _) => measurable_const

private theorem coinReal_toReal (x : ℝ) (b : Bool) :
    (coinReal x b).toReal = if b then (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
      else 1 - (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) :=
  Cslib.Probability.PMF.coin_apply_toReal _ b

private theorem coinReal_toReal_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    (coinReal x b).toReal = if b then x else 1 - x := by
  rw [coinReal_toReal, Set.projIcc_of_mem zero_le_one hx]

private theorem measurable_coinReal_toReal (b : Bool) :
    Measurable fun x : ℝ => (coinReal x b).toReal := by
  have hfun : (fun x : ℝ => (coinReal x b).toReal) =
      if b then fun x => (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
      else fun x => 1 - (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) := by
    ext x
    cases b <;> simp [coinReal_toReal]
  rw [hfun]
  cases b
  · exact measurable_const.sub (continuous_subtypeVal.comp continuous_projIcc).measurable
  · exact (continuous_subtypeVal.comp continuous_projIcc).measurable

open Classical in
private theorem distinguishProb_eq_sum (O : StatelessOracle P.Query)
    (ϱ : P.Place → HybridSample P.k P.n P.q) :
    P.distinguishProb O ϱ =
      ∑ β ∈ Finset.univ.filter (fun β : P.Call → Bool => P.Accepts β),
        ∏ t : P.Call, (coinReal (P.callProb O ϱ t) (β t)).toReal := by
  rw [distinguishProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases hβ : P.Accepts β
  · simp only [Set.mem_ofPred_eq, hβ, ↓reduceIte, Cslib.Probability.PMF.pi_apply,
      ENNReal.toReal_prod]
  · simp only [Set.mem_ofPred_eq, hβ, ↓reduceIte]

theorem measurable_distinguishProb (O : StatelessOracle P.Query) :
    Measurable (P.distinguishProb O) := by
  classical
  rw [funext (P.distinguishProb_eq_sum O)]
  refine Finset.measurable_sum _ fun β _ => Finset.measurable_prod _ fun t _ => ?_
  exact (measurable_coinReal_toReal (β t)).comp (P.measurable_callProb O t)

theorem distinguishProb_mem_Icc (O : StatelessOracle P.Query)
    (ϱ : P.Place → HybridSample P.k P.n P.q) :
    P.distinguishProb O ϱ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa only [ENNReal.ofReal_one] using Cslib.Probability.PMF.toOuterMeasure_le_one _ _)

theorem acceptProb_mem_Icc (O : StatelessOracle P.Query)
    (R : Measure (HybridSample P.k P.n P.q)) [IsProbabilityMeasure R] :
    P.acceptProb O R ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun ϱ => (P.distinguishProb_mem_Icc O ϱ).1, ?_⟩
  calc P.acceptProb O R
      ≤ ∫ _ϱ, (1 : ℝ) ∂Measure.pi fun _ : P.Place => R :=
        integral_mono
          (Integrable.of_mem_Icc 0 1 (P.measurable_distinguishProb O).aemeasurable
            (ae_of_all _ fun ϱ => P.distinguishProb_mem_Icc O ϱ))
          (integrable_const 1) (fun ϱ => (P.distinguishProb_mem_Icc O ϱ).2)
    _ = 1 := by simp

private theorem measurePreserving_zip_fin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ n : ℕ, MeasurePreserving (fun p : (Fin n → α) × (Fin n → β) => fun i => (p.1 i, p.2 i))
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν))
      (Measure.pi fun _ : Fin n => μ.prod ν)
  | 0 => by
    refine ⟨Measurable.of_eval fun i => i.elim0, ?_⟩
    refine (Measure.pi_eq (μ := fun _ : Fin 0 => μ.prod ν) fun s _ => ?_).symm
    have hpre : (fun p : (Fin 0 → α) × (Fin 0 → β) => fun i : Fin 0 => (p.1 i, p.2 i)) ⁻¹'
        Set.univ.pi s = Set.univ := by
      ext p
      simp
    rw [Measure.map_apply (Measurable.of_eval fun i => i.elim0)
      (MeasurableSet.univ_pi fun i => i.elim0), hpre, measure_univ, Finset.univ_eq_empty,
      Finset.prod_empty]
  | n + 1 => by
    have hstep1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).prod
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0)
    have hswap : MeasurePreserving
        (fun p : (α × (Fin n → α)) × (β × (Fin n → β)) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
        ((μ.prod (Measure.pi fun _ : Fin n => μ)).prod (ν.prod (Measure.pi fun _ : Fin n => ν)))
        ((μ.prod ν).prod ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν))) :=
      (measurePreserving_prodAssoc _ _ _).symm.comp <|
        ((MeasurePreserving.id μ).prod (measurePreserving_prodAssoc _ _ _)).comp <|
          ((MeasurePreserving.id μ).prod
            (Measure.measurePreserving_swap.prod (MeasurePreserving.id _))).comp <|
            ((MeasurePreserving.id μ).prod (measurePreserving_prodAssoc _ _ _).symm).comp
              (measurePreserving_prodAssoc _ _ _)
    have hih := (MeasurePreserving.id (μ.prod ν)).prod (measurePreserving_zip_fin μ ν n)
    have hback := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ.prod ν) 0).symm
    have hcomp := ((hback.comp hih).comp hswap).comp hstep1
    refine ⟨Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd), ?_⟩
    rw [← hcomp.map_eq]
    congr 1
    funext ⟨a, b⟩
    funext i
    simp only [Function.comp_apply, Prod.map_apply, id_eq,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.tail]

private theorem measurePreserving_zip {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ι : Type*} [Fintype ι] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (ι → α) × (ι → β) => fun i => (p.1 i, p.2 i))
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => ν))
      (Measure.pi fun _ : ι => μ.prod ν) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have h1 := (measurePreserving_piCongrLeft (fun _ : ι => μ) e).symm.prod
    (measurePreserving_piCongrLeft (fun _ : ι => ν) e).symm
  have h2 := measurePreserving_zip_fin μ ν (Fintype.card ι)
  have h3 := measurePreserving_piCongrLeft (fun _ : ι => μ.prod ν) e
  have hcomp := (h3.comp h2).comp h1
  refine ⟨Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd), ?_⟩
  rw [← hcomp.map_eq]
  congr 1
  funext ⟨a, b⟩
  funext i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

private theorem bind_queryLaw (R : Measure (HybridSample P.k P.n P.q)) [IsProbabilityMeasure R]
    (c : Fin (P.cs + 1)) :
    (Measure.pi fun _ : Fin P.m => R).bind (P.queryLaw c.val) = P.queries R (some c) := by
  let w := P.α * P.q * √(c.val / P.cs)
  have hsample : MeasurePreserving
      (fun x : HybridSample P.k P.n P.q × ℝ =>
        let ⟨⟨a, b⟩, e⟩ := x
        (a, b + (e : AddCircle (P.q : ℝ))))
      (R.prod (widthGaussian w)) (addGaussianNoise w R) := ⟨measurable_addNoise, rfl⟩
  have hlist := (measurePreserving_pi _ _ fun _ : Fin P.m => hsample).comp
    (measurePreserving_zip R (widthGaussian w))
  have hall := (hlist.prod (MeasurePreserving.id (uniformOn (BlockUnitri P.k P.n P.q)))).comp
    (measurePreserving_prodAssoc _ _ _).symm
  rw [queries, rerandPairs_roundNoisy, rerand,
    Measure.map_map measurable_roundSample_pi measurable_actSample_pi, ← hall.map_eq,
    Measure.map_map (measurable_roundSample_pi.comp measurable_actSample_pi) hall.measurable,
    map_prod_eq_bind _ _ ((measurable_roundSample_pi.comp measurable_actSample_pi).comp
      hall.measurable)]
  refine Measure.bind_congr_right (.of_forall fun l => ?_)
  rw [P.queryLaw_eq c.val l]
  rfl

private theorem integral_integral_queryLaw (O : StatelessOracle P.Query)
    (R : Measure (HybridSample P.k P.n P.q)) [IsProbabilityMeasure R] (c : Fin (P.cs + 1)) :
    ∫ l, (∫ x, O.pr x ∂P.queryLaw c.val l) ∂Measure.pi (fun _ : Fin P.m => R) =
      ∫ x, O.pr x ∂P.queries R (some c) := by
  have hmeas_x (x : P.Query) :
      Integrable (fun l => (P.queryLaw c.val l {x}).toReal * O.pr x)
        (Measure.pi fun _ : Fin P.m => R) := by
    refine Integrable.of_bound
      ((((Measure.measurable_coe .of_discrete).comp
        (P.measurable_queryLaw c.val)).ennreal_toReal).mul
        measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun l => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (O.nonneg x))]
    have h1 : (P.queryLaw c.val l {x}).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using prob_le_one (μ := P.queryLaw c.val l) (s := {x}))
    nlinarith [O.nonneg x, O.le_one x, ENNReal.toReal_nonneg (a := P.queryLaw c.val l {x})]
  have hstep (l : Fin P.m → HybridSample P.k P.n P.q) :
      ∫ x, O.pr x ∂P.queryLaw c.val l =
        ∑ x : P.Query, (P.queryLaw c.val l {x}).toReal * O.pr x := by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Measure.real, smul_eq_mul]
  simp_rw [hstep]
  rw [integral_finsetSum _ fun x _ => hmeas_x x, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_mul_const, Measure.real, smul_eq_mul, ← P.bind_queryLaw R c,
    Measure.bind_apply .of_discrete (P.measurable_queryLaw c.val).aemeasurable]
  congr 1
  have hq : Measurable fun l => P.queryLaw c.val l {x} :=
    (Measure.measurable_coe .of_discrete).comp (P.measurable_queryLaw c.val)
  exact integral_toReal (f := fun l => P.queryLaw c.val l {x}) hq.aemeasurable
    (ae_of_all _ fun l => measure_lt_top _ _)

/-- Factorization of `acceptProb`: because the `m_*` input samples are partitioned across disjoint
oracle calls, the oracle answers are independent Bernoulli variables with expectations
`∫ O.pr ∂P.queries R t.1`. -/
theorem acceptProb_eq_pmf (O : StatelessOracle P.Query)
    (R : Measure (HybridSample P.k P.n P.q)) [IsProbabilityMeasure R] :
    P.acceptProb O R =
      ((Cslib.Probability.PMF.pi fun t : P.Call =>
        coinReal (∫ x, O.pr x ∂P.queries R t.1)).toOuterMeasure {β | P.Accepts β}).toReal := by
  classical
  let eCurry : (P.Place → HybridSample P.k P.n P.q) ≃ᵐ
      ((Fin (P.cs + 1) × Fin P.rs) → (Fin P.m → HybridSample P.k P.n P.q)) :=
    (MeasurableEquiv.piCongrLeft (fun _ => HybridSample P.k P.n P.q)
      (Equiv.prodAssoc (Fin (P.cs + 1)) (Fin P.rs) (Fin P.m))).symm.trans
      (MeasurableEquiv.curry (Fin (P.cs + 1) × Fin P.rs) (Fin P.m) (HybridSample P.k P.n P.q))
  have hcurry : MeasurePreserving eCurry (Measure.pi fun _ : P.Place => R)
      (Measure.pi fun _ : Fin (P.cs + 1) × Fin P.rs => Measure.pi fun _ : Fin P.m => R) := by
    have h := Measure.infinitePi_map_curry
      (fun (_ : Fin (P.cs + 1) × Fin P.rs) (_ : Fin P.m) => R)
    simp only [Measure.infinitePi_eq_pi] at h
    exact (MeasurePreserving.mk (MeasurableEquiv.measurable _) h).comp
      (measurePreserving_piCongrLeft (fun _ => R) _).symm
  have hcoin_int (c : Fin (P.cs + 1)) (b : Bool) :
      ∫ l, (coinReal (∫ x, O.pr x ∂P.queryLaw c.val l) b).toReal
        ∂Measure.pi (fun _ : Fin P.m => R) =
      (coinReal (∫ x, O.pr x ∂P.queries R (some c)) b).toReal := by
    simp_rw [coinReal_toReal_of_mem (P.integral_pr_mem O _) b]
    cases b
    · have hint := Integrable.of_mem_Icc 0 1 (μ := Measure.pi fun _ : Fin P.m => R)
        (P.measurable_integral_queryLaw O c.val).aemeasurable
        (ae_of_all _ fun l => P.integral_pr_mem O _)
      simp [integral_sub (integrable_const 1) hint, P.integral_integral_queryLaw O R c]
    · simp [P.integral_integral_queryLaw O R c]
  have hprod_int (β : P.Call → Bool) :
      Integrable (fun ϱ => ∏ t : P.Call, (coinReal (P.callProb O ϱ t) (β t)).toReal)
        (Measure.pi fun _ : P.Place => R) :=
    Integrable.of_mem_Icc 0 1 (Finset.measurable_prod _ fun t _ =>
      (measurable_coinReal_toReal (β t)).comp (P.measurable_callProb O t)).aemeasurable
      (ae_of_all _ fun ϱ => ⟨Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg, by
        rw [← ENNReal.toReal_prod]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa only [ENNReal.ofReal_one] using
            Finset.prod_le_one fun _ _ => PMF.coe_le_one _ _)⟩)
  rw [acceptProb, funext (P.distinguishProb_eq_sum O), integral_finsetSum _ fun β _ => hprod_int β,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Set.mem_ofPred_eq, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  split_ifs
  · simp_rw [Fintype.prod_prod_type, Fintype.prod_option]
    dsimp only [callProb]
    rw [integral_const_mul]
    congr 1
    have hre : (fun ϱ => ∏ c : Fin (P.cs + 1), ∏ r : Fin P.rs,
          (coinReal (∫ x, O.pr x ∂P.queryLaw c.val fun j => ϱ (c, r, j))
            (β (some c, r))).toReal) =
        fun ϱ => ∏ t : Fin (P.cs + 1) × Fin P.rs,
          (coinReal (∫ x, O.pr x ∂P.queryLaw t.1.val (eCurry ϱ t)) (β (some t.1, t.2))).toReal :=
      funext fun ϱ => by
        rw [Fintype.prod_prod_type]
        rfl
    rw [hre, hcurry.integral_comp' (g := fun L => ∏ t : Fin (P.cs + 1) × Fin P.rs,
        (coinReal (∫ x, O.pr x ∂P.queryLaw t.1.val (L t)) (β (some t.1, t.2))).toReal),
      integral_fintype_prod_eq_prod
        (f := fun (t : Fin (P.cs + 1) × Fin P.rs) (l : Fin P.m → HybridSample P.k P.n P.q) =>
          (coinReal (∫ x, O.pr x ∂P.queryLaw t.1.val l) (β (some t.1, t.2))).toReal),
      Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun r _ =>
      hcoin_int c (β (some c, r))
  · rfl

/-- Total variation Lipschitz bound for the distinguisher acceptance probability
(Paper 4, equation (3.2), first assertion). -/
theorem abs_acceptProb_sub_le (O : StatelessOracle P.Query)
    {R R' : Measure (HybridSample P.k P.n P.q)}
    [IsProbabilityMeasure R] [IsProbabilityMeasure R'] :
    |P.acceptProb O R - P.acceptProb O R'| ≤ P.ms * (tvDist R R' / 2) := by
  calc |P.acceptProb O R - P.acceptProb O R'|
      ≤ tvDist (Measure.pi fun _ : P.Place => R) (Measure.pi fun _ : P.Place => R') / 2 :=
        abs_integral_sub_le_tvDist_div_two _ _ (P.measurable_distinguishProb O)
          (fun ϱ => (P.distinguishProb_mem_Icc O ϱ).1)
          (fun ϱ => (P.distinguishProb_mem_Icc O ϱ).2)
    _ ≤ (∑ _ : P.Place, tvDist R R') / 2 :=
        div_le_div_of_nonneg_right (tvDist_pi_le _ _) zero_le_two
    _ = P.ms * (tvDist R R' / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, ms, Nat.cast_mul, mul_div_assoc, mul_assoc]

/-- The distinguisher's acceptance probability is invariant under right multiplication by any
element of `BlockUnitri P.k P.n P.q` (Paper 4, Section 3.2). -/
theorem acceptProb_map_actSample (O : StatelessOracle P.Query)
    (R : Measure (HybridSample P.k P.n P.q)) [IsProbabilityMeasure R]
    {E : Matrix ((Fin P.k × Fin P.n) ⊕ Unit) ((Fin P.k × Fin P.n) ⊕ Unit) (ZMod P.q)}
    (hE : E ∈ BlockUnitri P.k P.n P.q) :
    P.acceptProb O (R.map (actSample · E)) = P.acceptProb O R := by
  have hact : Measurable (actSample · E) :=
    (measurable_actSample (k := P.k) (n := P.n) (q := P.q)).comp
      (measurable_id.prodMk measurable_const)
  have : IsProbabilityMeasure (R.map (actSample · E)) :=
    ⟨by rw [Measure.map_apply hact .univ, Set.preimage_univ, measure_univ]⟩
  have hsame : P.queries (R.map (actSample · E)) = P.queries R := by
    ext1 (_ | c)
    · rfl
    · rw [queries, queries, rerandPairs_roundNoisy, rerandPairs_roundNoisy,
        addGaussianNoise_map_actSample, ← Measure.pi_map_pi fun _ => hact.aemeasurable,
        rerand_map_actSample _ hE]
  rw [P.acceptProb_eq_pmf O (R.map (actSample · E)), P.acceptProb_eq_pmf O R, hsame]

/-! ### Lemma 3.6 -/

private theorem hoeffding_coin_frac (μ : ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ((Cslib.Probability.PMF.pi fun _ : Fin P.rs => coinReal μ).toOuterMeasure
      {b : Fin P.rs → Bool |
        t ≤ |((Finset.univ.filter fun r : Fin P.rs => b r = true).card : ℝ) / P.rs - μ|}).toReal ≤
      2 * Real.exp (-2 * t ^ 2 * P.rs) := by
  have hrs : (P.rs : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.rs_pos.ne'
  let f : (Fin P.rs → Bool) → ℝ := fun b =>
    ∑ r : Fin P.rs, (if b r = true then (1 : ℝ) / P.rs else 0)
  have hf_eq (b : Fin P.rs → Bool) :
      f b = ((Finset.univ.filter fun r : Fin P.rs => b r = true).card : ℝ) / P.rs := by
    simp only [f, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one_div, mul_zero, add_zero]
  have hdiff : HasBoundedDifferences f (fun _ : Fin P.rs => (1 : ℝ) / P.rs) :=
    hasBoundedDifferences_sum (α := fun _ : Fin P.rs => Bool)
      (score := fun _ b => if b = true then (1 : ℝ) / P.rs else 0)
      (c := fun _ => (1 : ℝ) / P.rs) fun _ a b => by cases a <;> cases b <;> simp
  have hmean : ∑ y : Fin P.rs → Bool,
      ((Cslib.Probability.PMF.pi fun _ : Fin P.rs => coinReal μ) y).toReal * f y = μ := by
    rw [Cslib.Probability.PMF.sum_pi_mul_sum
      (score := fun _ (b : Bool) => if b = true then (1 : ℝ) / P.rs else 0)]
    simp only [Fintype.sum_bool, coinReal_toReal_of_mem hμ true, coinReal_toReal_of_mem hμ false,
      ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hsum_sq : ∑ _ : Fin P.rs, ((1 : ℝ) / P.rs) ^ 2 = 1 / P.rs := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hbd := hdiff.pi_abs_sub_mean_ge (fun _ : Fin P.rs => coinReal μ)
    (hsum_sq.symm ▸ div_pos one_pos (Nat.cast_pos.2 P.rs_pos)) ht
  rw [hmean, hsum_sq, show -2 * t ^ 2 / (1 / (P.rs : ℝ)) = -2 * t ^ 2 * P.rs by field_simp] at hbd
  simpa only [← hf_eq] using hbd

private theorem pr_le_one_eighth_of_deviates {μ : Option (Fin (P.cs + 1)) → ℝ}
    (hμ : ∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) {A : Set (P.Call → Bool)}
    (hA : ∀ β, (∀ c, |P.frac β c - μ c| < 1 / (8 * P.p : ℝ)) → β ∉ A) :
    ((Cslib.Probability.PMF.pi fun t : P.Call => coinReal (μ t.1)).toOuterMeasure A).toReal ≤
      1 / 8 := by
  let p : PMF (P.Call → Bool) := Cslib.Probability.PMF.pi fun t : P.Call => coinReal (μ t.1)
  let bad (c : Option (Fin (P.cs + 1))) : Set (P.Call → Bool) :=
    {β | 1 / (8 * P.p : ℝ) ≤ |P.frac β c - μ c|}
  have hsub : A ⊆ ⋃ c : Option (Fin (P.cs + 1)), bad c := fun β hβ => by
    by_contra hnot
    exact hA β (by simpa only [Set.mem_iUnion, bad, Set.mem_ofPred_eq, not_exists, not_le] using
      hnot) hβ
  have hgroup (c : Option (Fin (P.cs + 1))) :
      (p.toOuterMeasure (bad c)).toReal ≤ 2 * Real.exp (-2 * (1 / (8 * P.p : ℝ)) ^ 2 * P.rs) := by
    let proj : (P.Call → Bool) → (Fin P.rs → Bool) := fun β r => β (c, r)
    have hmap : p.map proj = Cslib.Probability.PMF.pi fun _ : Fin P.rs => coinReal (μ c) := by
      let : MeasurableSpace Bool := ⊤
      have : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩
      apply PMF.toMeasure_injective
      rw [← PMF.toMeasure_map _ _ .of_discrete, Cslib.Probability.PMF.toMeasure_pi,
        Cslib.Probability.PMF.toMeasure_pi]
      have hcurry := Measure.infinitePi_map_curry
        (fun (c' : Option (Fin (P.cs + 1))) (_ : Fin P.rs) => (coinReal (μ c')).toMeasure)
      simp only [Measure.infinitePi_eq_pi] at hcurry
      rw [← (measurePreserving_eval (fun c' : Option (Fin (P.cs + 1)) =>
          Measure.pi fun _ : Fin P.rs => (coinReal (μ c')).toMeasure) c).map_eq,
        ← hcurry, Measure.map_map (measurable_pi_apply c) (MeasurableEquiv.curry ..).measurable]
      rfl
    have h := P.hoeffding_coin_frac (μ c) (hμ c) (show (0 : ℝ) ≤ 1 / (8 * P.p) by positivity)
    rwa [← hmap, PMF.toOuterMeasure_map_apply] at h
  have hexp_le :
      2 * Real.exp (-2 * (1 / (8 * P.p : ℝ)) ^ 2 * P.rs) ≤ 1 / (8 * (P.cs + 2) : ℝ) := by
    let N := Nat.clog 2 (16 * (P.cs + 2))
    have hp : (P.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.lt_of_lt_of_le zero_lt_one P.one_le_p).ne'
    have hval : -2 * (1 / (8 * P.p : ℝ)) ^ 2 * P.rs = -(N : ℝ) := by
      simp only [rs, N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
      ring
    have hclog : (16 * (P.cs + 2) : ℝ) ≤ Real.exp (N : ℝ) :=
      calc (16 * (P.cs + 2) : ℝ) ≤ (2 : ℝ) ^ N := by
            exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (16 * (P.cs + 2))
        _ ≤ (Real.exp 1) ^ N :=
            pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
        _ = Real.exp (N : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
    rw [hval, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left zero_le_two (by positivity) hclog).trans_eq (by
      have : (P.cs : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring)
  have hunion : p.toOuterMeasure A ≤ ∑ c : Option (Fin (P.cs + 1)), p.toOuterMeasure (bad c) := by
    let : MeasurableSpace (P.Call → Bool) := ⊤
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply p .of_discrete]
    simp_rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply p .of_discrete]
    exact (measure_mono hsub).trans (measure_iUnion_fintype_le p.toMeasure bad)
  ennreal_to_real at hunion
  exact hunion.trans <| (Finset.sum_le_sum fun c _ => (hgroup c).trans hexp_le).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hpos : (P.cs : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring)

private theorem exists_noise_window {Ω w : ℝ} (hw : 0 < w) (h0 : 0 < Ω) (h : Ω ≤ w ^ 2) :
    ∃ c : Fin (P.cs + 1),
      w ^ 2 * (1 - 1 / P.cs) < Ω + (w * √(c.val / P.cs)) ^ 2 ∧
      Ω + (w * √(c.val / P.cs)) ^ 2 ≤ w ^ 2 := by
  have hcs_pos : (0 : ℝ) < P.cs := Nat.cast_pos.2 P.one_le_cs
  have hstep : 0 < w ^ 2 / P.cs := div_pos (sq_pos_of_pos hw) hcs_pos
  let c : ℕ := ⌊(w ^ 2 - Ω) / (w ^ 2 / P.cs)⌋₊
  have hc_le : c ≤ P.cs := by
    refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ hstep]
    have hmul : (P.cs : ℝ) * (w ^ 2 / P.cs) = w ^ 2 := mul_div_cancel₀ _ hcs_pos.ne'
    linarith
  refine ⟨⟨c, Nat.lt_succ_of_le hc_le⟩, ?_⟩
  have h1 : (c : ℝ) ≤ (w ^ 2 - Ω) / (w ^ 2 / P.cs) :=
    Nat.floor_le (div_nonneg (sub_nonneg.2 h) hstep.le)
  have h2 : (w ^ 2 - Ω) / (w ^ 2 / P.cs) < (c : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hstep] at h1
  rw [div_lt_iff₀ hstep] at h2
  rw [mul_pow, sq_sqrt (by positivity), mul_sub, mul_one_div, mul_div_left_comm]
  constructor <;> linarith

private theorem tvDist_lwe_window {Ω' w : ℝ} (hw : 0 < w) (h0 : 0 < Ω')
    (hlo : w ^ 2 * (1 - 1 / P.cs) < Ω') (hhi : Ω' ≤ w ^ 2) :
    tvDist (roundedLWE (Fin P.k × Fin P.n) P.m P.q √Ω')
        (roundedLWE (Fin P.k × Fin P.n) P.m P.q w) / 2 ≤ 1 / (4 * P.p) := by
  have hcs_ge : (1 : ℝ) ≤ P.cs := Nat.one_le_cast.2 P.one_le_cs
  have hbase : 0 ≤ 1 - 1 / (P.cs : ℝ) := sub_nonneg.2 (div_le_one_of_le₀ hcs_ge (by positivity))
  have hratio : √(1 - 1 / P.cs) ≤ √Ω' / w := by
    rw [le_div_iff₀ hw, ← sqrt_sq hw.le, ← sqrt_mul hbase, mul_comm]
    exact sqrt_le_sqrt hlo.le
  calc tvDist (roundedLWE (Fin P.k × Fin P.n) P.m P.q √Ω')
        (roundedLWE (Fin P.k × Fin P.n) P.m P.q w) / 2
      ≤ 1 - (√Ω' / w) ^ P.m := tvDist_roundedLWE_le (sqrt_pos.2 h0) (sqrt_le_iff.2 ⟨hw.le, hhi⟩)
    _ ≤ 1 - √(1 - 1 / P.cs) ^ P.m := by gcongr
    _ = 1 - (1 - 1 / (P.cs : ℝ)) ^ (P.m / 2 : ℝ) := by
        rw [sqrt_eq_rpow, ← rpow_mul_natCast hbase, one_div_mul_eq_div]
    _ ≤ 1 - (1 + -(1 / (P.cs : ℝ))) ^ P.m := by
        rw [← sub_eq_add_neg, ← rpow_natCast]
        gcongr 1 - ?_
        exact rpow_le_rpow_of_exponent_ge' hbase (sub_le_self _ (by positivity)) (by positivity)
          (half_le_self (by positivity))
    _ ≤ 1 - (1 + P.m * -(1 / (P.cs : ℝ))) :=
        sub_le_sub_left (one_add_mul_le_pow (by linarith) P.m) 1
    _ = P.m / P.cs := by ring
    _ = 1 / (4 * P.p) := by
        have hm : (P.m : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.lt_of_lt_of_le zero_lt_one P.one_le_m).ne'
        have hp : (P.p : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.lt_of_lt_of_le zero_lt_one P.one_le_p).ne'
        simp only [cs, Nat.cast_mul, Nat.cast_ofNat]
        field_simp

/-- Soundness of the unknown-noise-rate distinguisher on the uniform distribution `ℛ_{k+1}`:
it accepts with probability at most `1 / 8` (Paper 4, Lemma 3.6, first assertion). -/
theorem acceptProb_uniformSample_le (O : StatelessOracle P.Query) :
    P.acceptProb O (uniformSample P.k P.n P.q) ≤ 1 / 8 := by
  have hsame (c : Fin (P.cs + 1)) :
      P.queries (uniformSample P.k P.n P.q) (some c) =
        P.queries (uniformSample P.k P.n P.q) none := by
    rw [queries, rerandPairs_roundNoisy, addGaussianNoise_uniformSample,
      map_roundSample_rerand_uniformSample, queries]
  rw [P.acceptProb_eq_pmf O (uniformSample P.k P.n P.q)]
  refine P.pr_le_one_eighth_of_deviates (fun c => P.integral_pr_mem O _) fun β hnear hacc => ?_
  obtain ⟨c, hfar⟩ := hacc
  refine hfar.not_gt ?_
  have h1 := hsame c ▸ hnear (some c)
  have h2 := (abs_sub_comm _ _).trans_lt (hnear none)
  have hp_pos : (0 : ℝ) < P.p := Nat.cast_pos.2 P.one_le_p
  calc |P.frac β (some c) - P.frac β none|
      < 1 / (8 * P.p : ℝ) + 1 / (8 * P.p : ℝ) := (abs_sub_le _ _ _).trans_lt (add_lt_add h1 h2)
    _ = 1 / (4 * P.p : ℝ) := by ring
    _ ≤ 1 / (2 * P.p : ℝ) := by
        gcongr
        norm_num

/-- Completeness of the unknown-noise-rate distinguisher on `topHybrid k n q Ω` for any bounded
unknown variance `0 < Ω ≤ (α q)²`: whenever the oracle has advantage at least `1 / p`, the
distinguisher accepts with probability at least `7 / 8` (Paper 4, Lemma 3.6, second assertion). -/
theorem le_acceptProb_topHybrid {O : StatelessOracle P.Query} (hO : P.HasAdvantage O)
    {Ω : ℝ} (h0 : 0 < Ω) (hΩ : Ω ≤ (P.α * P.q) ^ 2) :
    7 / 8 ≤ P.acceptProb O (topHybrid P.k P.n P.q Ω) := by
  have hw : 0 < P.α * P.q := mul_pos P.α_pos (Nat.cast_pos.2 (NeZero.pos P.q))
  obtain ⟨c, hlo, hhi⟩ := P.exists_noise_window hw h0 hΩ
  have hpos : 0 < Ω + (P.α * P.q * √(c.val / P.cs)) ^ 2 := by positivity
  have hnear_tv :
      |∫ x, O.pr x ∂roundedLWE (Fin P.k × Fin P.n) P.m P.q (P.α * P.q) -
        ∫ x, O.pr x ∂roundedLWE (Fin P.k × Fin P.n) P.m P.q
          √(Ω + (P.α * P.q * √(c.val / P.cs)) ^ 2)| ≤ 1 / (4 * P.p : ℝ) := by
    rw [abs_sub_comm]
    exact (abs_integral_sub_le_tvDist_div_two _ _ .of_discrete O.nonneg O.le_one).trans
      (P.tvDist_lwe_window hw hpos hlo hhi)
  let μ (i : Option (Fin (P.cs + 1))) : ℝ := ∫ x, O.pr x ∂P.queries (topHybrid P.k P.n P.q Ω) i
  have hdiff : 3 / (4 * P.p : ℝ) ≤ |μ (some c) - μ none| := by
    have hq_some : P.queries (topHybrid P.k P.n P.q Ω) (some c) =
        roundedLWE (Fin P.k × Fin P.n) P.m P.q √(Ω + (P.α * P.q * √(c.val / P.cs)) ^ 2) := by
      rw [queries, rerandPairs_roundNoisy, addGaussianNoise_topHybrid h0.le,
        map_roundSample_rerand_topHybrid]
    have htri := abs_sub_le
      (∫ x, O.pr x ∂roundedLWE (Fin P.k × Fin P.n) P.m P.q (P.α * P.q))
      (μ (some c)) (μ none)
    have hadv : 1 / (P.p : ℝ) ≤
        |∫ x, O.pr x ∂roundedLWE (Fin P.k × Fin P.n) P.m P.q (P.α * P.q) - μ none| := hO
    rw [show μ (some c) = ∫ x, O.pr x ∂roundedLWE (Fin P.k × Fin P.n) P.m P.q
        √(Ω + (P.α * P.q * √(c.val / P.cs)) ^ 2) by simp only [μ, hq_some]] at htri ⊢
    have hq4 : 3 / (4 * P.p : ℝ) = 1 / P.p - 1 / (4 * P.p) := by ring
    linarith
  let p : PMF (P.Call → Bool) := Cslib.Probability.PMF.pi fun t : P.Call => coinReal (μ t.1)
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl p {β | P.Accepts β}
  rw [P.acceptProb_eq_pmf O (topHybrid P.k P.n P.q Ω), show
    ((Cslib.Probability.PMF.pi fun t : P.Call => coinReal (μ t.1)).toOuterMeasure
      {β | P.Accepts β}).toReal = (p.toOuterMeasure {β | P.Accepts β}).toReal from rfl]
  have hbad : (p.toOuterMeasure {β | P.Accepts β}ᶜ).toReal ≤ 1 / 8 := by
    refine P.pr_le_one_eighth_of_deviates (fun i => P.integral_pr_mem O _) fun β hnear hrej => ?_
    refine hrej ⟨c, ?_⟩
    have h1 := abs_sub_le (μ (some c)) (P.frac β (some c)) (μ none)
    have h2 := abs_sub_le (P.frac β (some c)) (P.frac β none) (μ none)
    have hn1 := abs_sub_comm (μ (some c)) (P.frac β (some c)) ▸ hnear (some c)
    have hn2 := hnear none
    linarith [show 1 / (2 * P.p : ℝ) = 3 / (4 * P.p) - 1 / (8 * P.p) - 1 / (8 * P.p) by ring]
  linarith

end DistinguisherParams

/-! ### Concrete non-vacuity checks -/

section ConcreteExamples

private noncomputable def sampleParams : DistinguisherParams where
  k := 1
  m := 1
  p := 1
  n := 2
  q := 5
  α := 1 / 10
  one_le_k := le_rfl
  one_le_m := le_rfl
  one_le_p := le_rfl
  one_le_n := by decide
  two_le_q := by decide
  α_pos := by norm_num

private example : sampleParams.cs = 4 ∧ sampleParams.rs = 224 ∧ sampleParams.ms = 1120 := by
  decide

private example :
    let O : StatelessOracle sampleParams.Query :=
      ⟨fun _ => 0, fun _ => le_rfl, fun _ => zero_le_one⟩
    sampleParams.acceptProb O (uniformSample 1 2 5) ≤ 1 / 8 :=
  sampleParams.acceptProb_uniformSample_le _

end ConcreteExamples

end Cslib.Crypto.LWE.AdaptiveHybrids
