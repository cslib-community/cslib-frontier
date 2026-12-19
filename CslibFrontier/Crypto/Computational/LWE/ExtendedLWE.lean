/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.Defs
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.FirstErrorless
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.QualityAndPeikert
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.ReductionHelpers

import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.RealReduction
import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.UnifReduction
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Integral
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Extended LWE Reductions ([BrakerskiLangloisPeikertRegevStehle2013], Section 4.2)

This module formalizes the `noncomputable` exact distributional and total-variation intermediate
reduction steps of Section 4.2 of [BrakerskiLangloisPeikertRegevStehle2013], adapted from
`anthropics/formal-math` (`QL.Cited.BLPRS13.Extended`, commit
`6bb031d7ecd6f25331359cd20e5d4333f389da9b`), toward the concrete polynomial-time result (`#16720`).
All bounds hold against arbitrary measurable `[0, 1]`-valued distinguishers without modeling
PPT runtime bounds or constructive wrappers for `extLWEReduceDist` / `multiExtLWEHybDist`.

## Main definitions

* `Cslib.Crypto.LWE.ExtendedLWE.extLWEReduceDist`: pullback distinguisher on FirstErrorless LWE
  induced by `extLWERedKernel`.
* `Cslib.Crypto.LWE.ExtendedLWE.extColReal`, `extColUnif`: single-column real and uniform
  `extLWE` distributions conditioned on a shared matrix `A`.
* `Cslib.Crypto.LWE.ExtendedLWE.multiExtLWEHybDist`: hybrid single-secret reduction distinguisher
  for Lemma 4.8.
* Re-exports the ExtendedLWE submodules (Defs, FirstErrorless, QualityAndPeikert,
  ReductionHelpers), including `extLWEAdvantage`, `firstErrorlessReduceDist`,
  `HasBasisQuality`, and `extLWERedKernel`.

## Main results

* `Cslib.Crypto.LWE.ExtendedLWE.measurable_extLWEReduceDist`, `extLWEReduceDist_mem_Icc`:
  measurability and `[0, 1]`-boundedness of `extLWEReduceDist`.
* `Cslib.Crypto.LWE.ExtendedLWE.measurable_firstErrorlessReduceDist` (via FirstErrorless):
  measurability of `firstErrorlessReduceDist`.
* `Cslib.Crypto.LWE.ExtendedLWE.firstErrorlessToExtLWE`, `firstErrorlessToExtLWE_avg`,
  `firstErrorlessToExtLWE_adaptive`: fixed-secret, averaged-secret, and two-stage adaptive Lemma 4.7
  distributional / TV-distance inequalities ([BrakerskiLangloisPeikertRegevStehle2013], pp. 15–16).
* `Cslib.Crypto.LWE.ExtendedLWE.firstErrorlessToExtLWE_of_log_le`,
  `firstErrorlessToExtLWE_binary`: Lemma 2.5 (p. 7) and Claim 4.6 (p. 15) corollaries.
* `Cslib.Crypto.LWE.ExtendedLWE.extLWEHyb`, `extLWEHyb_le_mul`, `extLWEHyb_adaptive`,
  `extLWEHyb_adaptive_le_mul`: Lemma 4.8 (`t ≥ 0` secrets) explicit-distinguisher and `t * δ`
  hybrid bounds for fixed and adaptive `z` ([BrakerskiLangloisPeikertRegevStehle2013], pp. 16–17).

## References

* [Z. Brakerski, A. Langlois, C. Peikert, O. Regev, and D. Stehlé, *Classical Hardness of
  Learning with Errors*][BrakerskiLangloisPeikertRegevStehle2013], Section 2 (Lemma 2.5, p. 7),
  Section 4.1 (Definition 4.2, p. 13; Lemma 4.3, pp. 13–14), and Section 4.2 (Definitions 4.4–4.5,
  p. 15; Claim 4.6, p. 15; Lemma 4.7, pp. 15–16; Lemma 4.8, pp. 16–17 of ePrint 2013/069).
-/

open scoped BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07

namespace Cslib.Crypto.LWE.ExtendedLWE

public section

/-! ## Reduction Distinguisher -/

/-- Pullback distinguisher on `FirstErrorless` induced by applying `extLWERedKernel` before `D`. -/
@[expose] noncomputable def extLWEReduceDist {m n : ℕ} (q : ℕ) (z : Fin m → ℤ) (ξ α : ℝ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) : ℝ :=
  ∫ y, D y ∂extLWERedKernel q z ξ α U hs_p x_fe

lemma measurable_extLWEReduceDist {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ) (ξ α : ℝ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    Measurable (extLWEReduceDist (n := n) q z ξ α U hs_p D) := by
  have heq : extLWEReduceDist (n := n) q z ξ α U hs_p D =
      fun x_fe => (∑' y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ,
        ENNReal.ofReal (D y) * extLWERedKernel q z ξ α U hs_p x_fe {y}).toReal := by
    ext x_fe
    rw [extLWEReduceDist, integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun y => (hD_bd y).1) (measurable_of_countable _).aestronglyMeasurable,
      lintegral_countable']
  rw [heq]
  refine Measurable.ennreal_toReal (Measurable.tsum fun y => measurable_const.mul ?_)
  exact (Measure.measurable_coe (measurableSet_singleton y)).comp
    (measurable_extLWERedKernel q z ξ α U hs_p)

private lemma integral_mem_Icc {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] {f : α → ℝ} (hf_bd : ∀ a, f a ∈ Set.Icc 0 1) :
    ∫ a, f a ∂ρ ∈ Set.Icc 0 1 :=
  ⟨integral_nonneg fun a => (hf_bd a).1,
    (integral_mono_of_nonneg (.of_forall fun a => (hf_bd a).1) (integrable_const 1)
      (.of_forall fun a => (hf_bd a).2)).trans_eq (by simp)⟩

private lemma integrable_of_Icc {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] {f : α → ℝ} (hf_m : Measurable f)
    (hf_bd : ∀ a, f a ∈ Set.Icc 0 1) : Integrable f ρ :=
  Integrable.of_bound hf_m.aestronglyMeasurable 1 (.of_forall fun a => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hf_bd a).1] using (hf_bd a).2)

lemma extLWEReduceDist_mem_Icc {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ) (ξ α : ℝ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) :
    extLWEReduceDist q z ξ α U hs_p D x_fe ∈ Set.Icc 0 1 :=
  integral_mem_Icc _ hD_bd

private lemma integral_bind_eq_of_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) [IsProbabilityMeasure ρ] (κ : α → Measure β) (hmκ : Measurable κ)
    [∀ a, IsProbabilityMeasure (κ a)] {f : β → ℝ} (hf_m : Measurable f)
    (hf_bd : ∀ y, f y ∈ Set.Icc 0 1) :
    ∫ y, f y ∂(κ ∘ₘ ρ) = ∫ x, ∫ y, f y ∂κ x ∂ρ := by
  have _ : IsProbabilityMeasure (κ ∘ₘ ρ) :=
    isProbabilityMeasure_bind hmκ.aemeasurable (.of_forall fun _ => inferInstance)
  have hint : Integrable f (((⟨κ, hmκ⟩ : ProbabilityTheory.Kernel α β) ∘ₖ
      ProbabilityTheory.Kernel.const Unit ρ) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact integrable_of_Icc (κ ∘ₘ ρ) hf_m hf_bd
  simpa only [← Measure.comp_eq_comp_const_apply, Kernel.const_apply, Kernel.coe_mk] using
    ProbabilityTheory.Kernel.integral_comp hint

/-! ## Lemma 4.7: First-Errorless to Extended LWE -/

/-- **Lemma 4.7 (Fixed secret & fixed `z`, [BrakerskiLangloisPeikertRegevStehle2013],
pp. 15–16)**: distributional / total-variation inequality between first-is-errorless LWE with
noise `torusGaussian α` and `extLWE` with `discreteGaussian (gridLattice m q) t 0` where
`t = √((ξ * α) ^ 2 + s_p ^ 2)`. Both real and uniform sides match within `4 * ε` in full-L1
`tvDist` (`≤ 2 * ε` loss per side, total loss at most `4 * ε`). -/
theorem firstErrorlessToExtLWE {n m q : ℕ} [NeZero q] [NeZero m] (s : Fin n → ZMod q)
    {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    |∫ y, D y ∂extLWERealSample m q s ht z - ∫ y, D y ∂extLWEUnifSample n m q ht z| ≤
      |∫ x, extLWEReduceDist q z ξ α U hs_p D x
          ∂firstErrorlessRealVec m q s (torusGaussian α) -
        ∫ x, extLWEReduceDist q z ξ α U hs_p D x
          ∂firstErrorlessUnifVec n m q| + 4 * ε := by
  intro t ht
  have hD_meas : Measurable D := measurable_of_countable D
  let K := extLWERedKernel (n := n) q z ξ α U hs_p
  let μ_r := K ∘ₘ (firstErrorlessRealVec m q s (torusGaussian α))
  let μ_u := K ∘ₘ (firstErrorlessUnifVec n m q)
  have hmK : Measurable K := measurable_extLWERedKernel q z ξ α U hs_p
  have _ : IsProbabilityMeasure μ_r :=
    isProbabilityMeasure_bind hmK.aemeasurable (.of_forall fun _ => inferInstance)
  have _ : IsProbabilityMeasure μ_u :=
    isProbabilityMeasure_bind hmK.aemeasurable (.of_forall fun _ => inferInstance)
  have h1 : |∫ y, D y ∂extLWERealSample m q s ht z - ∫ y, D y ∂μ_r| ≤ 2 * ε := by
    have htv := tvDist_extLWERedKernel_real_le s hξ hα hs_p hε hη_s U hU
    dsimp only at htv
    rw [MeasureTheory.tvDist_comm] at htv
    linarith [Cslib.ForMathlib.MeasureTheory.abs_integral_sub_le_tvDist_div_two
      (extLWERealSample m q s ht z) μ_r hD_meas hD_bd]
  have h2 : |∫ y, D y ∂μ_u - ∫ y, D y ∂extLWEUnifSample n m q ht z| ≤ 2 * ε := by
    have htv := tvDist_extLWERedKernel_unif_le (n := n) hξ hα hs_p hε hη_s hη_α U hU
    linarith [Cslib.ForMathlib.MeasureTheory.abs_integral_sub_le_tvDist_div_two
      μ_u (extLWEUnifSample n m q ht z) hD_meas hD_bd]
  rw [integral_bind_eq_of_bound (firstErrorlessRealVec m q s (torusGaussian α)) K hmK hD_meas hD_bd]
    at h1
  rw [integral_bind_eq_of_bound (firstErrorlessUnifVec n m q) K hmK hD_meas hD_bd] at h2
  change |∫ y, D y ∂extLWERealSample m q s ht z -
      ∫ x, extLWEReduceDist q z ξ α U hs_p D x ∂firstErrorlessRealVec m q s (torusGaussian α)| ≤
    2 * ε at h1
  change |∫ x, extLWEReduceDist q z ξ α U hs_p D x ∂firstErrorlessUnifVec n m q -
      ∫ y, D y ∂extLWEUnifSample n m q ht z| ≤ 2 * ε at h2
  linarith [abs_sub_le (∫ y, D y ∂extLWERealSample m q s ht z)
      (∫ x, extLWEReduceDist q z ξ α U hs_p D x ∂firstErrorlessRealVec m q s (torusGaussian α))
      (∫ y, D y ∂extLWEUnifSample n m q ht z),
    abs_sub_le
      (∫ x, extLWEReduceDist q z ξ α U hs_p D x ∂firstErrorlessRealVec m q s (torusGaussian α))
      (∫ x, extLWEReduceDist q z ξ α U hs_p D x ∂firstErrorlessUnifVec n m q)
      (∫ y, D y ∂extLWEUnifSample n m q ht z)]

private lemma firstErrorlessToExtLWE_kernel_bounds {n m q : ℕ} [NeZero q] [NeZero m]
    (s_dist : PMF (Fin n → ZMod q)) {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hs_p : 0 < s_p) (hε : 0 < ε) (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let μ_fe_real := (fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure
    let B := extLWEReduceDist (n := n) q z ξ α U hs_p D
    |∫ y, D y ∂extLWERealAvg m q s_dist ht z - ∫ x, B x ∂μ_fe_real| ≤ 2 * ε ∧
    |∫ y, D y ∂extLWEUnifSample n m q ht z -
        ∫ x, B x ∂firstErrorlessUnifVec n m q| ≤ 2 * ε := by
  intro t ht μ_fe_real B
  have hD_meas : Measurable D := measurable_of_countable D
  let K := extLWERedKernel (n := n) q z ξ α U hs_p
  have hmK : Measurable K := measurable_extLWERedKernel q z ξ α U hs_p
  let κ₁ := fun s : Fin n → ZMod q => K ∘ₘ (firstErrorlessRealVec m q s (torusGaussian α))
  let κ₂ := fun s : Fin n → ZMod q => extLWERealSample m q s ht z
  have _ : IsProbabilityMeasure μ_fe_real :=
    isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
      (.of_forall fun _ => inferInstance)
  have _ : IsProbabilityMeasure (K ∘ₘ (firstErrorlessUnifVec n m q)) :=
    isProbabilityMeasure_bind hmK.aemeasurable (.of_forall fun _ => inferInstance)
  have h1 : |∫ y, D y ∂extLWERealAvg m q s_dist ht z - ∫ y, D y ∂(K ∘ₘ μ_fe_real)| ≤ 2 * ε := by
    have _ : ∀ s, IsProbabilityMeasure (κ₁ s) := fun s =>
      isProbabilityMeasure_bind hmK.aemeasurable (.of_forall fun _ => inferInstance)
    have hk_eq (κ : (Fin n → ZMod q) → Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ))
        [∀ s, IsProbabilityMeasure (κ s)] :
        ∫ y, D y ∂(κ ∘ₘ s_dist.toMeasure) =
          ∑ s : Fin n → ZMod q, (s_dist s).toReal * ∫ y, D y ∂κ s := by
      rw [integral_bind_eq_of_bound _ κ (measurable_of_countable _) hD_meas hD_bd,
        integral_fintype Integrable.of_finite]
      exact Finset.sum_congr rfl fun s _ => by simp [Measure.real_def, smul_eq_mul]
    rw [Measure.bind_bind (measurable_of_countable _).aemeasurable hmK.aemeasurable,
      hk_eq κ₁, show extLWERealAvg m q s_dist ht z = κ₂ ∘ₘ s_dist.toMeasure from rfl, hk_eq κ₂,
      ← Finset.sum_sub_distrib]
    have hsum_w : ∑ s : Fin n → ZMod q, (s_dist s).toReal = 1 := by
      have hcoe := s_dist.tsum_coe
      rw [tsum_fintype] at hcoe
      ennreal_to_real using hcoe
    calc |∑ s, ((s_dist s).toReal * ∫ y, D y ∂κ₂ s - (s_dist s).toReal * ∫ y, D y ∂κ₁ s)|
        ≤ ∑ s, |(s_dist s).toReal * ∫ y, D y ∂κ₂ s - (s_dist s).toReal * ∫ y, D y ∂κ₁ s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s, (s_dist s).toReal * |∫ y, D y ∂κ₂ s - ∫ y, D y ∂κ₁ s| :=
          Finset.sum_congr rfl fun s _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ s, (s_dist s).toReal * (2 * ε) := Finset.sum_le_sum fun s _ => by
          have htv := tvDist_extLWERedKernel_real_le s hξ hα hs_p hε hη_s U hU
          dsimp only at htv
          rw [MeasureTheory.tvDist_comm] at htv
          exact mul_le_mul_of_nonneg_left (by
            linarith [Cslib.ForMathlib.MeasureTheory.abs_integral_sub_le_tvDist_div_two
              (κ₂ s) (κ₁ s) hD_meas hD_bd]) ENNReal.toReal_nonneg
      _ = 2 * ε := by rw [← Finset.sum_mul, hsum_w, one_mul]
  have h2 : |∫ y, D y ∂(K ∘ₘ (firstErrorlessUnifVec n m q)) -
      ∫ y, D y ∂extLWEUnifSample n m q ht z| ≤ 2 * ε := by
    have htv_u := tvDist_extLWERedKernel_unif_le (n := n) hξ hα hs_p hε hη_s hη_α U hU
    linarith [Cslib.ForMathlib.MeasureTheory.abs_integral_sub_le_tvDist_div_two
      (K ∘ₘ (firstErrorlessUnifVec n m q)) (extLWEUnifSample n m q ht z) hD_meas hD_bd]
  rw [integral_bind_eq_of_bound μ_fe_real K hmK hD_meas hD_bd] at h1
  rw [integral_bind_eq_of_bound (firstErrorlessUnifVec n m q) K hmK hD_meas hD_bd] at h2
  exact ⟨h1, abs_sub_comm (∫ x, B x ∂firstErrorlessUnifVec n m q) _ ▸ h2⟩

private lemma firstErrorlessToExtLWE_avg_witness {n m q : ℕ} [NeZero q] [NeZero m]
    (s_dist : PMF (Fin n → ZMod q)) {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hs_p : 0 < s_p) (hε : 0 < ε) (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let B := extLWEReduceDist (n := n) q z ξ α U hs_p D
    extLWEAdvantage m q s_dist ht z D ≤
      |∫ x, B x ∂((fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure) -
        ∫ x, B x ∂firstErrorlessUnifVec n m q| + 4 * ε := by
  intro t ht B
  obtain ⟨h1, h2⟩ := firstErrorlessToExtLWE_kernel_bounds s_dist hξ hα hs_p hε hη_s hη_α U hU hD_bd
  rw [extLWEAdvantage]
  let μ_fe_real := (fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure
  have h2' : |∫ x, B x ∂firstErrorlessUnifVec n m q - ∫ y, D y ∂extLWEUnifSample n m q ht z| ≤
      2 * ε := by
    rw [abs_sub_comm]
    exact h2
  linarith [abs_sub_le (∫ y, D y ∂extLWERealAvg m q s_dist ht z) (∫ x, B x ∂μ_fe_real)
    (∫ y, D y ∂extLWEUnifSample n m q ht z),
    abs_sub_le (∫ x, B x ∂μ_fe_real) (∫ x, B x ∂firstErrorlessUnifVec n m q)
      (∫ y, D y ∂extLWEUnifSample n m q ht z)]

/-- **Lemma 4.7 (Averaged over arbitrary `s_dist`, [BrakerskiLangloisPeikertRegevStehle2013],
pp. 15–16)**: for any secret distribution `s_dist : PMF (Fin n → ZMod q)` and
`HasBasisQuality z ξ`, there exists a measurable `[0, 1]`-valued distinguisher `B` whose
first-is-errorless advantage bounds `extLWEAdvantage` up to `4 * ε`. -/
theorem firstErrorlessToExtLWE_avg {n m q : ℕ} [NeZero q] [NeZero m]
    (s_dist : PMF (Fin n → ZMod q)) {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hs_p : 0 < s_p) (hε : 0 < ε) (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (hz : HasBasisQuality z ξ)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    ∃ B : (Fin m → (Fin n → ZMod q) × UnitAddCircle) → ℝ,
      Measurable B ∧ (∀ x, B x ∈ Set.Icc 0 1) ∧
      extLWEAdvantage m q s_dist ht z D ≤
        |∫ x, B x ∂((fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure) -
          ∫ x, B x ∂firstErrorlessUnifVec n m q| + 4 * ε := by
  classical
  obtain ⟨U, hU⟩ := hz
  exact ⟨extLWEReduceDist (n := n) q z ξ α U hs_p D,
    measurable_extLWEReduceDist q z ξ α U hs_p hD_bd,
    extLWEReduceDist_mem_Icc q z ξ α U hs_p hD_bd,
    firstErrorlessToExtLWE_avg_witness s_dist hξ hα hs_p hε hη_s hη_α U hU hD_bd⟩

private lemma measurable_stage2_kernel_uncurry {Γ α δ β : Type*} [MeasurableSpace Γ]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace δ]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β] (stage2 : Γ → β → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2)) (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1)
    (κ : α → δ → Measure β) (hκ : ∀ a, Measurable (κ a))
    (hfin : ∀ a d, IsFiniteMeasure (κ a d)) :
    Measurable fun q : (α × Γ) × δ => ∫ y, stage2 q.fst.snd y ∂κ q.fst.fst q.snd := by
  have heq : (fun q : (α × Γ) × δ => ∫ y, stage2 q.fst.snd y ∂κ q.fst.fst q.snd) =
      fun q => (∑' y : β, ENNReal.ofReal (stage2 q.fst.snd y) * κ q.fst.fst q.snd {y}).toReal := by
    ext ⟨p, d⟩
    have _ := hfin p.fst d
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => (h2_bd p.snd y).1)
      (measurable_of_countable _).aestronglyMeasurable, lintegral_countable']
  rw [heq]
  exact Measurable.ennreal_toReal (Measurable.tsum fun y => (ENNReal.measurable_ofReal.comp
    ((h2_meas.comp (measurable_id.prodMk measurable_const)).comp
      (measurable_snd.comp measurable_fst))).mul
    ((measurable_from_prod_countable_right (f := fun ad : α × δ => κ ad.1 ad.2 {y})
      fun a => (Measure.measurable_coe (measurableSet_singleton y)).comp (hκ a)).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))

private lemma measurable_eval_countable {Γ α β : Type*} [MeasurableSpace Γ]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (stage2 : Γ → β → ℝ) (h2_meas : Measurable (Function.uncurry stage2))
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1)
    (ρ_of : α → Measure β) (hρ : ∀ a, IsProbabilityMeasure (ρ_of a)) :
    Measurable fun p : α × Γ => ∫ y, stage2 p.snd y ∂ρ_of p.fst :=
  (measurable_stage2_kernel_uncurry (δ := Unit) stage2 h2_meas h2_bd (fun a _ => ρ_of a)
    (fun _ => measurable_const)
    fun a _ => ⟨lt_of_eq_of_lt (@measure_univ _ _ (ρ_of a) (hρ a)) ENNReal.one_lt_top⟩).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : α × Γ => ()))

private lemma integrable_eval_countable {Γ α β : Type*} [MeasurableSpace Γ]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure (α × Γ)} [IsProbabilityMeasure μ] (stage2 : Γ → β → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2)) (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1)
    (ρ_of : α → Measure β) (hρ : ∀ a, IsProbabilityMeasure (ρ_of a)) :
    Integrable (fun p : α × Γ => ∫ y, stage2 p.snd y ∂ρ_of p.fst) μ :=
  integrable_of_Icc μ (measurable_eval_countable stage2 h2_meas h2_bd ρ_of hρ)
    fun p => @integral_mem_Icc _ _ (ρ_of p.fst) (hρ p.fst) _ (h2_bd p.snd)

/-- **Lemma 4.7 (Two-stage adaptive `z`, [BrakerskiLangloisPeikertRegevStehle2013],
pp. 15–16)**: if stage 1 outputs `(z, st)` satisfying `HasBasisQuality z ξ` almost surely,
there exists a measurable `[0, 1]`-valued distinguisher `B` whose first-is-errorless advantage
bounds `extLWEAdaptiveAdvantage` up to `4 * ε`. -/
theorem firstErrorlessToExtLWE_adaptive {n m q : ℕ} [NeZero q] [NeZero m] {Γ : Type*}
    [MeasurableSpace Γ] (s_dist : PMF (Fin n → ZMod q)) {ξ α s_p ε : ℝ} (hξ : 0 < ξ)
    (hα : 0 < α) (hs_p : 0 < s_p) (hε : 0 < ε)
    (hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    (stage1 : Measure ((Fin m → ℤ) × Γ)) [IsProbabilityMeasure stage1]
    (hqual : ∀ᵐ p ∂stage1, HasBasisQuality p.fst ξ)
    (stage2 : Γ → (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2))
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    ∃ B : (Fin m → (Fin n → ZMod q) × UnitAddCircle) → ℝ,
      Measurable B ∧ (∀ x, B x ∈ Set.Icc 0 1) ∧
      extLWEAdaptiveAdvantage s_dist ht stage1 stage2 ≤
        |∫ x, B x ∂((fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ
            s_dist.toMeasure) -
          ∫ x, B x ∂firstErrorlessUnifVec n m q| + 4 * ε := by
  classical
  have ht : 0 < √((ξ * α) ^ 2 + s_p ^ 2) := Real.sqrt_pos.mpr (by positivity)
  let K_of (z : Fin m → ℤ) :=
    if h : HasBasisQuality z ξ then extLWERedKernel (n := n) q z ξ α (Classical.choose h) hs_p
    else fun _ => 0
  let B_pos (p : (Fin m → ℤ) × Γ) x : ℝ := ∫ y, stage2 p.snd y ∂K_of p.fst x
  let B_avg (x : Fin m → (Fin n → ZMod q) × UnitAddCircle) : ℝ := ∫ p, B_pos p x ∂stage1
  have hm_joint : Measurable (Function.uncurry B_pos) :=
    measurable_stage2_kernel_uncurry stage2 h2_meas h2_bd K_of
      (fun z => by
        by_cases h : HasBasisQuality z ξ
        · simpa only [K_of, h, ↓reduceDIte] using measurable_extLWERedKernel q z ξ α _ hs_p
        · simp [K_of, h])
      fun z _ => by
        dsimp only [K_of]
        split_ifs
        · infer_instance
        · infer_instance
  have hB_pos_bd (p x) : B_pos p x ∈ Set.Icc 0 1 := if h : HasBasisQuality p.fst ξ then by
      simpa [B_pos, K_of, h] using integral_mem_Icc _ (h2_bd p.snd)
    else by simp [B_pos, K_of, h]
  refine ⟨B_avg, hm_joint.stronglyMeasurable.integral_prod_left.measurable,
    fun x => integral_mem_Icc stage1 fun p => hB_pos_bd p x, ?_⟩
  let μ_fe_real := (fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure
  have _ : IsProbabilityMeasure μ_fe_real := isProbabilityMeasure_bind
    (measurable_of_countable _).aemeasurable (.of_forall fun _ => inferInstance)
  let f1 (p : (Fin m → ℤ) × Γ) := ∫ y, stage2 p.snd y ∂extLWERealAvg m q s_dist ht p.fst
  let f2 (p : (Fin m → ℤ) × Γ) := ∫ y, stage2 p.snd y ∂extLWEUnifSample n m q ht p.fst
  let g (ρ : Measure (Fin m → (Fin n → ZMod q) × UnitAddCircle)) (p : (Fin m → ℤ) × Γ) :=
    ∫ x, B_pos p x ∂ρ
  have hf1_int : Integrable f1 stage1 := integrable_eval_countable stage2 h2_meas h2_bd
    (extLWERealAvg m q s_dist ht) fun _ => inferInstance
  have hf2_int : Integrable f2 stage1 := integrable_eval_countable stage2 h2_meas h2_bd
    (extLWEUnifSample n m q ht) fun _ => inferInstance
  have hg_int (ρ : _) [IsProbabilityMeasure ρ] : Integrable (g ρ) stage1 :=
    integrable_of_Icc stage1 hm_joint.stronglyMeasurable.integral_prod_right.measurable
      fun p => integral_mem_Icc _ (hB_pos_bd p)
  have hswap (ρ : _) [IsProbabilityMeasure ρ] : ∫ p, g ρ p ∂stage1 = ∫ x, B_avg x ∂ρ :=
    MeasureTheory.integral_integral_swap
      (integrable_of_Icc (stage1.prod ρ) hm_joint fun ⟨p, x⟩ => hB_pos_bd p x)
  let diff (p : (Fin m → ℤ) × Γ) := g μ_fe_real p - g (firstErrorlessUnifVec n m q) p
  have hg_sub := (hg_int μ_fe_real).sub (hg_int (firstErrorlessUnifVec n m q))
  have hae : ∀ᵐ p ∂stage1, |(f1 p - f2 p) - diff p| ≤ 4 * ε := hqual.mono fun p hp => by
    obtain ⟨h1, h2⟩ := firstErrorlessToExtLWE_kernel_bounds s_dist hξ hα hs_p hε hη_s hη_α
      (Classical.choose hp) (Classical.choose_spec hp) (h2_bd p.snd)
    have hB : B_pos p = extLWEReduceDist q p.fst ξ α (Classical.choose hp) hs_p (stage2 p.snd) :=
      funext fun x => by simp only [B_pos, K_of, hp, ↓reduceDIte, extLWEReduceDist]
    rw [show (f1 p - f2 p) - diff p =
      (f1 p - g μ_fe_real p) - (f2 p - g (firstErrorlessUnifVec n m q) p) by ring]
    exact (abs_sub _ _).trans ((add_le_add (by simpa only [f1, g, hB] using h1)
      (by simpa only [f2, g, hB] using h2)).trans_eq (by ring))
  have hdiff_int := (hf1_int.sub hf2_int).sub hg_sub
  rw [extLWEAdaptiveAdvantage, ← integral_sub hf1_int hf2_int,
    show (fun p => f1 p - f2 p) = fun p => diff p + (f1 p - f2 p - diff p) from
      funext fun _ => by ring,
    integral_add (f := diff) (g := fun p => f1 p - f2 p - diff p) hg_sub hdiff_int,
    integral_sub (hg_int _) (hg_int _), hswap μ_fe_real, hswap (firstErrorlessUnifVec n m q)]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_integral_le_integral_abs.trans
    ((integral_mono_ae hdiff_int.abs (integrable_const _) hae).trans_eq (by simp))))

private lemma log_thresh_pos (m q : ℕ) [NeZero m] [NeZero q] {ε : ℝ} (hε : 0 < ε) :
    0 < √(Real.log (2 * (m : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) := by
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (NeZero.pos m)
  have hlog_gt : 1 < 2 * (m : ℝ) * (1 + 1 / ε) := by
    have : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
    nlinarith
  have hlog_pos : 0 < Real.log (2 * (m : ℝ) * (1 + 1 / ε)) := Real.log_pos hlog_gt
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  positivity

/-- **Lemma 4.7 (`Lemma 2.5` log-threshold corollary,
[BrakerskiLangloisPeikertRegevStehle2013], p. 7 & pp. 15–16)**:
replaces the lattice smoothing parameter assumptions (and derived positivity on `α`, `s_p`) with
the explicit threshold `√(log (2 * m * (1 + 1 / ε)) / π) / q ≤ min α s_p`. -/
theorem firstErrorlessToExtLWE_of_log_le {n m q : ℕ} [NeZero q] [NeZero m]
    (s_dist : PMF (Fin n → ZMod q)) {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ)
    (hε : 0 < ε)
    (hlog : √(Real.log (2 * (m : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) ≤ min α s_p)
    (hz : HasBasisQuality z ξ)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by
      have hs_p := (log_thresh_pos m q hε).trans_le (hlog.trans (min_le_right α s_p))
      positivity)
    ∃ B : (Fin m → (Fin n → ZMod q) × UnitAddCircle) → ℝ,
      Measurable B ∧ (∀ x, B x ∈ Set.Icc 0 1) ∧
      extLWEAdvantage m q s_dist ht z D ≤
        |∫ x, B x ∂((fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure) -
          ∫ x, B x ∂firstErrorlessUnifVec n m q| + 4 * ε := by
  have hα : 0 < α := (log_thresh_pos m q hε).trans_le (hlog.trans (min_le_left α s_p))
  have hs_p : 0 < s_p := (log_thresh_pos m q hε).trans_le (hlog.trans (min_le_right α s_p))
  have hη_s : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p :=
    (smoothingParameter_gridLattice_le m q hε).trans (hlog.trans (min_le_right α s_p))
  have hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α := by
    by_cases hm_gt : 1 < m
    · have : NeZero (m - 1) := ⟨by omega⟩
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_le : Real.log (2 * ((m - 1 : ℕ) : ℝ) * (1 + 1 / ε)) ≤
          Real.log (2 * (m : ℝ) * (1 + 1 / ε)) := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le m 1)) (by norm_num))
          (by positivity))
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
      have hsqrt_le : √(Real.log (2 * ((m - 1 : ℕ) : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) ≤
          √(Real.log (2 * (m : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) := by gcongr
      exact (smoothingParameter_gridLattice_le (m - 1) q hε).trans
        (hsqrt_le.trans (hlog.trans (min_le_left α s_p)))
    · have hm0 : m - 1 = 0 := by omega
      rw [hm0, ZLattice.smoothingParameter_eq_zero_of_subsingleton (L := gridLattice 0 q) hε.le]
      exact hα.le
  exact firstErrorlessToExtLWE_avg s_dist hξ hα hs_p hε hη_s hη_α hz hD_bd

/-- **Lemma 4.7 for binary hint vectors `z ∈ {0, 1}^m`** (`Claim 4.6` p. 15 + `Lemma 4.7`
pp. 15–16 of [BrakerskiLangloisPeikertRegevStehle2013]): binary `z` automatically enjoys basis
quality `ξ = 2`. -/
theorem firstErrorlessToExtLWE_binary {n m q : ℕ} [NeZero q] [NeZero m]
    (s_dist : PMF (Fin n → ZMod q)) {z : Fin m → ℤ} (hz : ∀ i : Fin m, z i ∈ ({0, 1} : Set ℤ))
    {α s_p ε : ℝ} (hε : 0 < ε)
    (hlog : √(Real.log (2 * (m : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) ≤ min α s_p)
    {D : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let t := √((2 * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by
      have hs_p := (log_thresh_pos m q hε).trans_le (hlog.trans (min_le_right α s_p))
      positivity)
    ∃ B : (Fin m → (Fin n → ZMod q) × UnitAddCircle) → ℝ,
      Measurable B ∧ (∀ x, B x ∈ Set.Icc 0 1) ∧
      extLWEAdvantage m q s_dist ht z D ≤
        |∫ x, B x ∂((fun s => firstErrorlessRealVec m q s (torusGaussian α)) ∘ₘ s_dist.toMeasure) -
          ∫ x, B x ∂firstErrorlessUnifVec n m q| + 4 * ε :=
  firstErrorlessToExtLWE_of_log_le s_dist (by norm_num) hε hlog (hasBasisQuality_binary z hz) hD_bd

/-! ## Lemma 4.8: Multi-Secret Hybrid Reduction -/

/-- Single-column real `extLWE` distribution conditioned on shared matrix `A`. -/
@[expose] noncomputable def extColReal {n m q : ℕ} (s_dist : PMF (Fin n → ZMod q))
    {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) (A : Fin m → Fin n → ZMod q) :
    Measure ((Fin m → ZMod q) × ℤ) :=
  (s_dist.toMeasure.prod (ZLattice.discreteGaussian (gridLattice m q) r hr 0).toMeasure).map
    fun p => (fun i => A i ⬝ᵥ p.fst + gridMod q p.snd.val i, extHint q z p.snd.val)

/-- Single-column uniform `extLWE` distribution conditioned on shared matrix `A`. -/
@[expose] noncomputable def extColUnif (m q : ℕ) [NeZero q] {r : ℝ} (hr : 0 < r)
    (z : Fin m → ℤ) : Measure ((Fin m → ZMod q) × ℤ) :=
  ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod
    (ZLattice.discreteGaussian (gridLattice m q) r hr 0).toMeasure).map
    fun p => (p.fst, extHint q z p.snd.val)

instance instIsProbabilityMeasure_extColReal {n m q : ℕ} [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    (A : Fin m → Fin n → ZMod q) :
    IsProbabilityMeasure (extColReal s_dist hr z A) := by
  have _ : Countable (gridLattice m q) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  unfold extColReal
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

instance instIsProbabilityMeasure_extColUnif (m q : ℕ) [NeZero q] {r : ℝ} (hr : 0 < r)
    (z : Fin m → ℤ) :
    IsProbabilityMeasure (extColUnif m q hr z) := by
  have _ : Countable (gridLattice m q) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  unfold extColUnif
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- Hybrid distribution `H_k` (`0 ≤ k ≤ t`) for Lemma 4.8: columns `l < k` are uniform
(`extColUnif`), while columns `l ≥ k` follow real `extLWE` (`extColReal A`) sharing `A`. -/
private noncomputable def multiExtLWEHybrid (k t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    Measure ((Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ)) :=
  ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).bind fun A =>
    (Measure.pi fun l : Fin t =>
      if l.val < k then extColUnif m q hr z else extColReal s_dist hr z A).map
      fun cols => (A, cols)

private instance instIsProbabilityMeasure_multiExtLWEHybrid (k t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    IsProbabilityMeasure (multiExtLWEHybrid k t n m q s_dist hr z) :=
  isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
    (.of_forall fun _ => inferInstance)

private lemma multiExtLWEHybrid_zero_eq_real (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    multiExtLWEHybrid 0 t n m q s_dist hr z = multiExtLWERealSample t n m q s_dist hr z := by
  let μ_se := s_dist.toMeasure.prod (ZLattice.discreteGaussian (gridLattice m q) r hr 0).toMeasure
  have hpi (A : Fin m → Fin n → ZMod q) :
      (Measure.pi fun l : Fin t =>
        if l.val < 0 then extColUnif m q hr z else extColReal s_dist hr z A) =
      (Measure.pi fun _ : Fin t => μ_se).map (fun p j =>
        (fun i => A i ⬝ᵥ (p j).fst + gridMod q (p j).snd.val i, extHint q z (p j).snd.val)) := by
    simp only [Nat.not_lt_zero, ↓reduceIte]
    unfold extColReal
    rw [← Measure.pi_map_pi (fun _ => (measurable_of_countable _).aemeasurable)]
  unfold multiExtLWEHybrid multiExtLWERealSample
  ext S hS
  rw [Measure.bind_apply hS (measurable_of_countable _).aemeasurable,
    Measure.map_apply (measurable_of_countable _) hS,
    Measure.prod_apply ((measurable_of_countable _) hS)]
  refine lintegral_congr fun A => ?_
  rw [hpi A, Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_apply (measurable_of_countable _) hS]
  rfl

private lemma multiExtLWEHybrid_self_eq_unif (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    multiExtLWEHybrid t t n m q s_dist hr z = multiExtLWEUnifSample t n m q hr z := by
  let μ_ue := ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure).prod
    (ZLattice.discreteGaussian (gridLattice m q) r hr 0).toMeasure
  unfold multiExtLWEHybrid multiExtLWEUnifSample
  ext S hS
  rw [Measure.bind_apply hS (measurable_of_countable _).aemeasurable,
    Measure.map_apply (measurable_of_countable _) hS,
    Measure.prod_apply ((measurable_of_countable _) hS)]
  refine lintegral_congr fun A => ?_
  have hpiA : (Measure.pi fun l : Fin t =>
      if l.val < t then extColUnif m q hr z else extColReal s_dist hr z A) =
      (Measure.pi fun _ : Fin t => μ_ue).map
        (fun p j => ((p j).fst, extHint q z (p j).snd.val)) := by
    simp only [Fin.isLt, ↓reduceIte]
    unfold extColUnif
    rw [← Measure.pi_map_pi (fun _ => (measurable_of_countable _).aemeasurable)]
  rw [hpiA, Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_apply (measurable_of_countable _) hS]
  rfl

/-- Single-secret reduction distinguisher for hybrid step `j : Fin t` in Lemma 4.8: places the
single-secret challenge `(A, col_j)` at coordinate `j`, fills `l < j` with `extColUnif` and
`l > j` with `extColReal s_dist hr z A`, and evaluates `D`. -/
@[expose] noncomputable def multiExtLWEHybDist (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    (D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ)
    (j : Fin t) :
    (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ :=
  fun y =>
    let A : Fin m → Fin n → ZMod q := fun i => (y.fst i).fst
    let col_j : (Fin m → ZMod q) × ℤ := (fun i => (y.fst i).snd, y.snd)
    match t, j with
    | 0, j0 => Fin.elim0 j0
    | t' + 1, j0 =>
        ∫ rest, D (A, (Fin.insertNthEquiv (fun _ => (Fin m → ZMod q) × ℤ) j0) (col_j, rest))
          ∂(Measure.pi fun l' : Fin t' =>
            if (j0.succAbove l').val < j0.val then extColUnif m q hr z
            else extColReal s_dist hr z A)

lemma multiExtLWEHybDist_mem_Icc (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    {D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) (j : Fin t)
    (y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :
    multiExtLWEHybDist t n m q s_dist hr z D j y ∈ Set.Icc 0 1 :=
  match t, j with
  | 0, j0 => Fin.elim0 j0
  | _ + 1, _ => integral_mem_Icc _ fun _ => hD_bd _

private lemma map_prod_fintype_apply {α β γ : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] [MeasurableSpace γ]
    (μ : PMF α) (ν : Measure β) (f : α × β → γ) {S : Set γ} (hS : MeasurableSet S) :
    ((μ.toMeasure.prod ν).map f) S = ∑ a : α, ν (Prod.mk a ⁻¹' (f ⁻¹' S)) * μ a := by
  rw [Measure.map_apply (measurable_of_countable _) hS,
    Measure.prod_apply ((measurable_of_countable _) hS), lintegral_fintype]
  exact Finset.sum_congr rfl fun a _ => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private lemma map_prod_fintype_apply_eq_single {α β γ : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] (μ : PMF α) (ν : Measure β)
    (f : α × β → γ) {S : Set γ} (hS : MeasurableSet S) (a0 : α)
    (hf : ∀ a, a ≠ a0 → Prod.mk a ⁻¹' (f ⁻¹' S) = ∅) :
    ((μ.toMeasure.prod ν).map f) S = ν (Prod.mk a0 ⁻¹' (f ⁻¹' S)) * μ a0 := by
  classical
  have := Fintype.ofFinite α
  rw [map_prod_fintype_apply μ ν f hS, Finset.sum_eq_single a0]
  · intro a _ ha
    rw [hf a ha, measure_empty, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

private lemma singleExt_eq_bind_col (isUnif : Bool) {n m q : ℕ} [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    (if isUnif then extLWEUnifSample n m q hr z else extLWERealAvg m q s_dist hr z).map
        (fun y => (fun i => (y.fst i).fst, (fun i => (y.fst i).snd, y.snd))) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).bind
        fun A => (if isUnif then extColUnif m q hr z else extColReal s_dist hr z A).map
          fun col => (A, col) := by
  refine Measure.ext_of_singleton fun ⟨A0, (b0, h0)⟩ => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.bind_apply (measurableSet_singleton _) (measurable_of_countable _).aemeasurable,
    lintegral_fintype, Finset.sum_eq_single A0]
  · rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      show (fun col : (Fin m → ZMod q) × ℤ => (A0, col)) ⁻¹' {(A0, (b0, h0))} = {(b0, h0)} from
        Set.ext fun col => by simp]
    cases isUnif
    · simp only [Bool.false_eq_true, ↓reduceIte, extLWERealAvg, extLWERealSample, extColReal]
      rw [Measure.bind_apply ((measurable_of_countable _) (measurableSet_singleton _))
          (measurable_of_countable _).aemeasurable, lintegral_fintype,
        map_prod_fintype_apply _ _ _ (measurableSet_singleton _), Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        map_prod_fintype_apply_eq_single _ _ _
          ((measurable_of_countable _) (measurableSet_singleton _)) A0]
      · let S : Set ↥(gridLattice m q) :=
          {g | (fun i => A0 i ⬝ᵥ s + gridMod q g.val i) = b0 ∧ extHint q z g.val = h0}
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          show Prod.mk A0 ⁻¹' _ = S from Set.ext fun g => by simp [S, funext_iff, Prod.ext_iff],
          show Prod.mk s ⁻¹' _ = S from Set.ext fun g => by simp [S, funext_iff, Prod.ext_iff]]
        ring
      · intro A hA
        ext g
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          Prod.ext_iff, funext_iff]
        exact fun h => hA (funext fun i => funext (h.1 i))
    · simp only [↓reduceIte, extLWEUnifSample, extColUnif]
      rw [map_prod_fintype_apply_eq_single _ _ _
          ((measurable_of_countable _) (measurableSet_singleton _)) (fun i => (A0 i, b0 i)),
        map_prod_fintype_apply_eq_single _ _ _ (measurableSet_singleton _) b0]
      · let S : Set ↥(gridLattice m q) := {g | extHint q z g.val = h0}
        rw [show Prod.mk (fun i => (A0 i, b0 i)) ⁻¹' _ = S from Set.ext fun g => by simp [S],
          show Prod.mk b0 ⁻¹' _ = S from Set.ext fun g => by simp [S],
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
        simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_pi,
          ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_pow,
          Nat.cast_mul, Nat.cast_pow]
        rw [ENNReal.mul_inv (by simp) (by simp)]
        ring
      · intro b hb
        exact Set.ext fun g => by simp [hb]
      · intro au hau
        ext g
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          Prod.ext_iff, funext_iff]
        exact fun h => hau (funext fun i => Prod.ext (funext (h.1 i)) (h.2.1 i))
  · intro A _ hA
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      show (fun col => (A, col)) ⁻¹' {(A0, (b0, h0))} = ∅ from
        Set.eq_empty_of_forall_notMem fun _ h => hA (congrArg Prod.fst h),
      measure_empty, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

private lemma integral_hybrid_step_eq {t' n m q : ℕ} [NeZero q] (s_dist : PMF (Fin n → ZMod q))
    {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    {D : (Fin m → Fin n → ZMod q) × (Fin (t' + 1) → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) (j : Fin (t' + 1)) (k : ℕ)
    (hk_rest : ∀ l' : Fin t', ((j.succAbove l').val < k) ↔ ((j.succAbove l').val < j.val))
    (singleM : Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ))
    (hsingle : singleM.map
        (fun y => (fun i => (y.fst i).fst, (fun i => (y.fst i).snd, y.snd))) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).bind
        fun A => (if j.val < k then extColUnif m q hr z else extColReal s_dist hr z A).map
          fun col => (A, col)) :
    ∫ y, D y ∂multiExtLWEHybrid k (t' + 1) n m q s_dist hr z =
      ∫ y, multiExtLWEHybDist (t' + 1) n m q s_dist hr z D j y ∂singleM := by
  let μ_A := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
  let restM (A : Fin m → Fin n → ZMod q) : Measure (Fin t' → (Fin m → ZMod q) × ℤ) :=
    Measure.pi fun l' : Fin t' =>
      if (j.succAbove l').val < j.val then extColUnif m q hr z else extColReal s_dist hr z A
  let col_j (A : Fin m → Fin n → ZMod q) :=
    if j.val < k then extColUnif m q hr z else extColReal s_dist hr z A
  let e := (Fin.insertNthEquiv (fun _ : Fin (t' + 1) => (Fin m → ZMod q) × ℤ) j).symm
  let κ : (Fin m → Fin n → ZMod q) × ((Fin m → ZMod q) × ℤ) →
      Measure ((Fin m → Fin n → ZMod q) × (Fin (t' + 1) → (Fin m → ZMod q) × ℤ)) :=
    fun p => (restM p.fst).map fun rest => (p.fst, e.symm (p.snd, rest))
  let μ_base := μ_A.bind fun A => (col_j A).map fun c => (A, c)
  have hmulti_eq : multiExtLWEHybrid k (t' + 1) n m q s_dist hr z = μ_base.bind κ := by
    have hpi_eq (A : Fin m → Fin n → ZMod q) :
        (Measure.pi fun l : Fin (t' + 1) =>
          if l.val < k then extColUnif m q hr z else extColReal s_dist hr z A) =
        ((col_j A).prod (restM A)).map e.symm := by
      have hmp := (measurePreserving_piFinSuccAbove
        (fun l : Fin (t' + 1) =>
          if l.val < k then extColUnif m q hr z else extColReal s_dist hr z A) j).symm
      rw [show (Measure.pi fun l' : Fin t' =>
          if (j.succAbove l').val < k then extColUnif m q hr z else extColReal s_dist hr z A) =
          restM A from congrArg Measure.pi (funext fun l' => by
            by_cases hlt : (j.succAbove l').val < j.val
            · simp only [hlt, (hk_rest l').mpr hlt, ↓reduceIte]
            · simp only [hlt, show ¬ (j.succAbove l').val < k from
                fun h => hlt ((hk_rest l').mp h), ↓reduceIte])] at hmp
      exact hmp.map_eq.symm
    ext S hS
    rw [multiExtLWEHybrid, Measure.bind_apply hS (measurable_of_countable _).aemeasurable,
      Measure.bind_apply hS (measurable_of_countable _).aemeasurable,
      Measure.lintegral_bind (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aemeasurable]
    refine lintegral_congr fun A => ?_
    rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _), hpi_eq A,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      Measure.map_apply (measurable_of_countable _) hS,
      Measure.prod_apply ((measurable_of_countable _) hS)]
    exact lintegral_congr fun c => (Measure.map_apply (measurable_of_countable _) hS).symm
  have _ : IsProbabilityMeasure μ_base :=
    isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
      (.of_forall fun _ => (Measure.isProbabilityMeasure_map_iff
        (measurable_of_countable _).aemeasurable).mpr inferInstance)
  have _ (p) : IsProbabilityMeasure (κ p) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  rw [hmulti_eq, integral_bind_eq_of_bound μ_base κ (measurable_of_countable _)
    (measurable_of_countable D) hD_bd]
  dsimp only [μ_base, col_j, μ_A]
  rw [← hsingle, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun y =>
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable)

private lemma multiExtLWEHybrid_step_integrals {t' n m q : ℕ} [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    {D : (Fin m → Fin n → ZMod q) × (Fin (t' + 1) → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) (j : Fin (t' + 1)) :
    ∫ y, D y ∂multiExtLWEHybrid j.val (t' + 1) n m q s_dist hr z =
      ∫ y, multiExtLWEHybDist (t' + 1) n m q s_dist hr z D j y ∂extLWERealAvg m q s_dist hr z ∧
    ∫ y, D y ∂multiExtLWEHybrid (j.val + 1) (t' + 1) n m q s_dist hr z =
      ∫ y, multiExtLWEHybDist (t' + 1) n m q s_dist hr z D j y ∂extLWEUnifSample n m q hr z :=
  ⟨integral_hybrid_step_eq s_dist hr z hD_bd j j.val (fun _ => Iff.rfl)
      (extLWERealAvg m q s_dist hr z)
      (by simpa using singleExt_eq_bind_col false s_dist hr z),
    integral_hybrid_step_eq s_dist hr z hD_bd j (j.val + 1) (fun l' => by
        have := Fin.val_ne_of_ne (Fin.succAbove_ne j l')
        omega)
      (extLWEUnifSample n m q hr z)
      (by simpa using singleExt_eq_bind_col true s_dist hr z)⟩

private lemma multiExtLWEHyb_step (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    {D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) (j : Fin t) :
    |∫ y, D y ∂multiExtLWEHybrid j.val t n m q s_dist hr z -
      ∫ y, D y ∂multiExtLWEHybrid (j.val + 1) t n m q s_dist hr z| =
      extLWEAdvantage m q s_dist hr z (multiExtLWEHybDist t n m q s_dist hr z D j) := by
  cases t with
  | zero => exact Fin.elim0 j
  | succ t' =>
    obtain ⟨hL, hR⟩ := multiExtLWEHybrid_step_integrals s_dist hr z hD_bd j
    rw [hL, hR, extLWEAdvantage]

/-- **Lemma 4.8 (Multi-secret `extLWE` hybrid, [BrakerskiLangloisPeikertRegevStehle2013],
pp. 16–17)**: for any `t ≥ 0` and any secret distribution `s_dist : PMF (Fin n → ZMod q)`, the
multi-secret `extLWE` advantage of `D` is bounded by the sum of `t` single-secret `extLWE`
advantages of `multiExtLWEHybDist`. -/
theorem extLWEHyb (t n m q : ℕ) [NeZero q] (s_dist : PMF (Fin n → ZMod q))
    {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    {D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    multiExtLWEAdvantage t n m q s_dist hr z D ≤
      ∑ j : Fin t,
        extLWEAdvantage m q s_dist hr z (multiExtLWEHybDist t n m q s_dist hr z D j) := by
  unfold multiExtLWEAdvantage
  rw [← multiExtLWEHybrid_zero_eq_real t n m q s_dist hr z,
    ← multiExtLWEHybrid_self_eq_unif t n m q s_dist hr z,
    ← Finset.sum_range_sub' (fun k => ∫ y, D y ∂multiExtLWEHybrid k t n m q s_dist hr z) t,
    ← Fin.sum_univ_eq_sum_range (fun k =>
      (∫ y, D y ∂multiExtLWEHybrid k t n m q s_dist hr z) -
        ∫ y, D y ∂multiExtLWEHybrid (k + 1) t n m q s_dist hr z)]
  calc |∑ j : Fin t, (∫ y, D y ∂multiExtLWEHybrid j.val t n m q s_dist hr z -
        ∫ y, D y ∂multiExtLWEHybrid (j.val + 1) t n m q s_dist hr z)|
      ≤ ∑ j : Fin t, |∫ y, D y ∂multiExtLWEHybrid j.val t n m q s_dist hr z -
          ∫ y, D y ∂multiExtLWEHybrid (j.val + 1) t n m q s_dist hr z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin t, extLWEAdvantage m q s_dist hr z
          (multiExtLWEHybDist t n m q s_dist hr z D j) :=
        Finset.sum_congr rfl fun j _ => multiExtLWEHyb_step t n m q s_dist hr z hD_bd j

/-- **Lemma 4.8 (`t`-times advantage bound, [BrakerskiLangloisPeikertRegevStehle2013],
pp. 16–17)**: if every `[0, 1]`-bounded single-secret distinguisher has advantage at most `δ`, any
`[0, 1]`-bounded `t`-secret distinguisher has advantage at most `t * δ`. -/
theorem extLWEHyb_le_mul (t n m q : ℕ) [NeZero q] (s_dist : PMF (Fin n → ZMod q))
    {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) {δ : ℝ}
    (hsingle : ∀ B : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ,
      (∀ y, B y ∈ Set.Icc 0 1) → extLWEAdvantage m q s_dist hr z B ≤ δ)
    {D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ}
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    multiExtLWEAdvantage t n m q s_dist hr z D ≤ (t : ℝ) * δ := by
  calc multiExtLWEAdvantage t n m q s_dist hr z D
      ≤ ∑ j : Fin t, extLWEAdvantage m q s_dist hr z
          (multiExtLWEHybDist t n m q s_dist hr z D j) := extLWEHyb t n m q s_dist hr z hD_bd
    _ ≤ ∑ _j : Fin t, δ := Finset.sum_le_sum fun j _ =>
          hsingle _ (multiExtLWEHybDist_mem_Icc t n m q s_dist hr z hD_bd j)
    _ = (t : ℝ) * δ := by simp

private lemma multiExtLWEHybDist_stage2_meas (t n m q : ℕ) [NeZero q] {Γ : Type*}
    [MeasurableSpace Γ] (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r)
    (stage2 : Γ → (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2))
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1) (j : Fin t) :
    Measurable (Function.uncurry fun (p : (Fin m → ℤ) × Γ)
      (y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) =>
      multiExtLWEHybDist t n m q s_dist hr p.fst (stage2 p.snd) j y) := by
  cases t with
  | zero => exact Fin.elim0 j
  | succ t' =>
    let restM (z : Fin m → ℤ) (A : Fin m → Fin n → ZMod q) :
        Measure (Fin t' → (Fin m → ZMod q) × ℤ) :=
      Measure.pi fun l' : Fin t' =>
        if (j.succAbove l').val < j.val then extColUnif m q hr z else extColReal s_dist hr z A
    have hrest_prob (z : Fin m → ℤ) (A : Fin m → Fin n → ZMod q) :
        IsProbabilityMeasure (restM z A) := Measure.pi.instIsProbabilityMeasure _
    have heq : (Function.uncurry fun (p : (Fin m → ℤ) × Γ)
          (y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) =>
          multiExtLWEHybDist (t' + 1) n m q s_dist hr p.fst (stage2 p.snd) j y) =
        fun q' => (∑' rest, ENNReal.ofReal (stage2 q'.fst.snd
          ((fun i => (q'.snd.fst i).fst),
            Fin.insertNthEquiv (fun _ => (Fin m → ZMod q) × ℤ) j
              ((fun i => (q'.snd.fst i).snd, q'.snd.snd), rest))) *
          restM q'.fst.fst (fun i => (q'.snd.fst i).fst) {rest}).toReal := by
      ext q'
      have _ := hrest_prob q'.fst.fst (fun i => (q'.snd.fst i).fst)
      change ∫ rest, stage2 q'.fst.snd _ ∂(restM q'.fst.fst _) = _
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (h2_bd _ _).1)
        (measurable_of_countable _).aestronglyMeasurable, lintegral_countable']
    rw [heq]
    refine Measurable.ennreal_toReal (Measurable.tsum fun rest => ?_)
    have hm_y : Measurable fun y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ =>
        ((fun i => (y.fst i).fst),
          Fin.insertNthEquiv (fun _ : Fin (t' + 1) => (Fin m → ZMod q) × ℤ) j
            ((fun i => (y.fst i).snd, y.snd), rest)) :=
      measurable_of_countable _
    exact (ENNReal.measurable_ofReal.comp
        (h2_meas.comp ((measurable_snd.comp measurable_fst).prodMk (hm_y.comp measurable_snd)))).mul
      ((measurable_of_countable fun z_y : (Fin m → ℤ) ×
          ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) =>
        restM z_y.fst (fun i => (z_y.snd.fst i).fst) {rest}).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

private lemma extLWEHyb_adaptive_step (t n m q : ℕ) [NeZero q] {Γ : Type*} [MeasurableSpace Γ]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r)
    (stage1 : Measure ((Fin m → ℤ) × Γ))
    (stage2 : Γ → (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2))
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1) (j : Fin t) :
    let B : (Fin m → ℤ) × Γ → (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ :=
      fun p y => multiExtLWEHybDist t n m q s_dist hr p.fst (stage2 p.snd) j y
    |∫ p, (∫ y, stage2 p.snd y ∂multiExtLWEHybrid j.val t n m q s_dist hr p.fst) ∂stage1 -
      ∫ p, (∫ y, stage2 p.snd y ∂multiExtLWEHybrid (j.val + 1) t n m q s_dist hr p.fst) ∂stage1| =
      extLWEAdaptiveAdvantage s_dist hr (stage1.map fun p => (p.fst, p)) B := by
  intro B
  cases t with
  | zero => exact Fin.elim0 j
  | succ t' =>
    have hL (p : (Fin m → ℤ) × Γ) :=
      (multiExtLWEHybrid_step_integrals s_dist hr p.fst (h2_bd p.snd) j).1
    have hR (p : (Fin m → ℤ) × Γ) :=
      (multiExtLWEHybrid_step_integrals s_dist hr p.fst (h2_bd p.snd) j).2
    have hB_meas := multiExtLWEHybDist_stage2_meas (t' + 1) n m q s_dist hr stage2 h2_meas h2_bd j
    have hB_bd (p : (Fin m → ℤ) × Γ) (y : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :
        B p y ∈ Set.Icc 0 1 :=
      multiExtLWEHybDist_mem_Icc (t' + 1) n m q s_dist hr p.fst (h2_bd p.snd) j y
    simp_rw [hL, hR]
    have hmap_int (ρ_of : (Fin m → ℤ) → Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ))
        (hρ : ∀ z, IsProbabilityMeasure (ρ_of z)) :
        ∫ q' : (Fin m → ℤ) × ((Fin m → ℤ) × Γ), (∫ y, B q'.snd y ∂ρ_of q'.fst)
            ∂(stage1.map fun p => (p.fst, p)) =
          ∫ p, (∫ y, B p y ∂ρ_of p.fst) ∂stage1 :=
      integral_map (measurable_fst.prodMk measurable_id).aemeasurable
        (measurable_eval_countable B hB_meas hB_bd ρ_of hρ).aestronglyMeasurable
    rw [extLWEAdaptiveAdvantage,
      hmap_int (fun z => extLWERealAvg m q s_dist hr z) (fun _ => inferInstance),
      hmap_int (fun z => extLWEUnifSample n m q hr z) (fun _ => inferInstance)]

/-- **Lemma 4.8 (Two-stage adaptive multi-secret hybrid, explicit distinguisher,
[BrakerskiLangloisPeikertRegevStehle2013], pp. 16–17)**: for any measure `stage1`
producing `(z, st)` and `[0, 1]`-bounded stage-2 distinguisher `stage2`, the multi-secret adaptive
distinguishing advantage is at most the sum over `j : Fin t` of the single-secret adaptive
advantages of `fun p y => multiExtLWEHybDist t n m q s_dist hr p.fst (stage2 p.snd) j y`. -/
theorem extLWEHyb_adaptive (t n m q : ℕ) [NeZero q] {Γ : Type*} [MeasurableSpace Γ]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r)
    (stage1 : Measure ((Fin m → ℤ) × Γ))
    (stage2 : Γ → (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2))
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1) :
    multiExtLWEAdaptiveAdvantage t n m q s_dist hr stage1 stage2 ≤
      ∑ j : Fin t, extLWEAdaptiveAdvantage s_dist hr (stage1.map fun p => (p.fst, p))
        (fun p y => multiExtLWEHybDist t n m q s_dist hr p.fst (stage2 p.snd) j y) := by
  let H (k : ℕ) : ℝ :=
    ∫ p, (∫ y, stage2 p.snd y ∂multiExtLWEHybrid k t n m q s_dist hr p.fst) ∂stage1
  have hH0 : H 0 = ∫ p, (∫ y, stage2 p.snd y ∂multiExtLWERealSample t n m q s_dist hr p.fst)
      ∂stage1 := by simp only [H, multiExtLWEHybrid_zero_eq_real]
  have hHt : H t = ∫ p, (∫ y, stage2 p.snd y ∂multiExtLWEUnifSample t n m q hr p.fst) ∂stage1 := by
    simp only [H, multiExtLWEHybrid_self_eq_unif]
  rw [multiExtLWEAdaptiveAdvantage, ← hH0, ← hHt, ← Finset.sum_range_sub' H t,
    ← Fin.sum_univ_eq_sum_range (fun k => H k - H (k + 1))]
  calc |∑ j : Fin t, (H j.val - H (j.val + 1))|
      ≤ ∑ j : Fin t, |H j.val - H (j.val + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin t, extLWEAdaptiveAdvantage s_dist hr (stage1.map fun p => (p.fst, p))
          (fun p y => multiExtLWEHybDist t n m q s_dist hr p.fst (stage2 p.snd) j y) :=
        Finset.sum_congr rfl fun j _ =>
          extLWEHyb_adaptive_step t n m q s_dist hr stage1 stage2 h2_meas h2_bd j

/-- **Lemma 4.8 (Two-stage adaptive multi-secret hybrid, `t`-times bound,
[BrakerskiLangloisPeikertRegevStehle2013], pp. 16–17)**: if every `[0, 1]`-bounded measurable
single-secret stage-2 distinguisher against `stage1.map (fun p => (p.fst, p))` has advantage at
most `δ`, then `multiExtLWEAdaptiveAdvantage ≤ t * δ`. -/
theorem extLWEHyb_adaptive_le_mul (t n m q : ℕ) [NeZero q] {Γ : Type*} [MeasurableSpace Γ]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r)
    (stage1 : Measure ((Fin m → ℤ) × Γ))
    (stage2 : Γ → (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ)
    (h2_meas : Measurable (Function.uncurry stage2))
    (h2_bd : ∀ γ y, stage2 γ y ∈ Set.Icc 0 1) {δ : ℝ}
    (hsingle : ∀ B : (Fin m → ℤ) × Γ → (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ,
      (∀ p y, B p y ∈ Set.Icc 0 1) → Measurable (Function.uncurry B) →
      extLWEAdaptiveAdvantage s_dist hr (stage1.map fun p => (p.fst, p)) B ≤ δ) :
    multiExtLWEAdaptiveAdvantage t n m q s_dist hr stage1 stage2 ≤ (t : ℝ) * δ := by
  calc multiExtLWEAdaptiveAdvantage t n m q s_dist hr stage1 stage2
      ≤ ∑ j : Fin t, extLWEAdaptiveAdvantage s_dist hr (stage1.map fun p => (p.fst, p))
          (fun p y => multiExtLWEHybDist t n m q s_dist hr p.fst (stage2 p.snd) j y) :=
        extLWEHyb_adaptive t n m q s_dist hr stage1 stage2 h2_meas h2_bd
    _ ≤ ∑ _j : Fin t, δ := Finset.sum_le_sum fun j _ => hsingle _
        (fun p y => multiExtLWEHybDist_mem_Icc t n m q s_dist hr p.fst (h2_bd p.snd) j y)
        (multiExtLWEHybDist_stage2_meas t n m q s_dist hr stage2 h2_meas h2_bd j)
    _ = (t : ℝ) * δ := by simp

/-! ## Concrete Inline Examples (`n = 2, m = 3, q = 15, z = ![1, 0, 1]`) -/

private example : HasBasisQuality (![1, 0, 1] : Fin 3 → ℤ) 2 := by
  refine hasBasisQuality_binary (![1, 0, 1] : Fin 3 → ℤ) fun i => ?_
  fin_cases i <;> simp

private example (s_dist : PMF (Fin 2 → ZMod 15))
    (D : (Fin 3 → (Fin 2 → ZMod 15) × ZMod 15) × ℤ → ℝ)
    (hD_bd : ∀ y, D y ∈ Set.Icc 0 1) :
    let z : Fin 3 → ℤ := ![1, 0, 1]
    let t := √((2 * (1 : ℝ)) ^ 2 + (1 : ℝ) ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    ∃ B : (Fin 3 → (Fin 2 → ZMod 15) × UnitAddCircle) → ℝ,
      Measurable B ∧ (∀ x, B x ∈ Set.Icc 0 1) ∧
      extLWEAdvantage 3 15 s_dist ht z D ≤
        |∫ x, B x ∂((fun s => firstErrorlessRealVec 3 15 s (torusGaussian 1)) ∘ₘ
            s_dist.toMeasure) -
          ∫ x, B x ∂firstErrorlessUnifVec 2 3 15| + 4 * (1 / 16 : ℝ) := by
  have hlog_le : √(Real.log (2 * (3 : ℝ) * (1 + 1 / (1 / 16 : ℝ))) / Real.pi) / (15 : ℝ) ≤
      min (1 : ℝ) 1 := by
    rw [min_self]
    have hlog102 : Real.log (2 * (3 : ℝ) * (1 + 1 / (1 / 16 : ℝ))) ≤ 102 - 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 102)
      linarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv : Real.log (2 * (3 : ℝ) * (1 + 1 / (1 / 16 : ℝ))) / Real.pi ≤ 225 := by
      rw [div_le_iff₀ (Real.pi_pos)]
      nlinarith
    rw [div_le_one (by norm_num), Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  exact firstErrorlessToExtLWE_binary s_dist (fun i => by fin_cases i <;> simp)
    (by norm_num) hlog_le hD_bd

end

end Cslib.Crypto.LWE.ExtendedLWE
