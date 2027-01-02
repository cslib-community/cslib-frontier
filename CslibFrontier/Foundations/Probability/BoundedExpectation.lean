/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Probabilistic-method extraction for bounded measurable functions on high-probability events

Under a probability measure `μ`, if a bounded measurable function `f : Ω → [a, b]` is evaluated on
a measurable good event `A` whose complement has probability `μ.real Aᶜ < 1`, then:

* `Cslib.ForMathlib.ProbabilityTheory.exists_mem_ge_integral_sub_mul_measureReal_compl`: some
  `ω ∈ A` achieves `(∫ ω', f ω' ∂μ) - (b - a) * μ.real Aᶜ ≤ f ω`.
* `Cslib.ForMathlib.ProbabilityTheory.exists_mem_le_integral_add_mul_measureReal_compl`: some
  `ω ∈ A` achieves `f ω ≤ (∫ ω', f ω' ∂μ) + (b - a) * μ.real Aᶜ`.

These generalize standard averaging extraction (`MeasureTheory.exists_integral_le` /
`MeasureTheory.exists_le_integral`) when an auxiliary event `A` fails with small probability.
-/

public section

open MeasureTheory

namespace Cslib.ForMathlib.ProbabilityTheory

/-- Probabilistic-method extraction on a high-probability event (lower bound): for an
`AEStronglyMeasurable` function `f : Ω → ℝ` bounded in `[a, b]` under a probability measure `μ`
and a measurable event `A` with `μ.real Aᶜ < 1`, some `ω ∈ A` satisfies
`(∫ ω', f ω' ∂μ) - (b - a) * μ.real Aᶜ ≤ f ω`. -/
theorem exists_mem_ge_integral_sub_mul_measureReal_compl {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    {a b : ℝ} (ha : ∀ ω, a ≤ f ω) (hb : ∀ ω, f ω ≤ b) {A : Set Ω} (hA : MeasurableSet A)
    (hfail : μ.real Aᶜ < 1) :
    ∃ ω ∈ A, (∫ ω', f ω' ∂μ) - (b - a) * μ.real Aᶜ ≤ f ω := by
  set c := (∫ ω', f ω' ∂μ) - (b - a) * μ.real Aᶜ
  by_contra h
  push Not at h
  have hμA_eq : μ.real Aᶜ = 1 - μ.real A := probReal_compl_eq_one_sub hA
  have hμA : 0 < μ.real A := by linarith
  have hμA_pos : 0 < μ A := pos_iff_ne_zero.mpr fun h0' => by
    simp [Measure.real, h0'] at hμA
  have hAne : A.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne] at hμA
  obtain ⟨ω₁, hω₁⟩ := hAne
  have hca : a < c := (ha ω₁).trans_lt (h ω₁ hω₁)
  have hint : Integrable f μ :=
    Integrable.of_bound hf (max |a| |b|) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ha ω],
        by linarith [le_abs_self b, le_max_right |a| |b|, hb ω]⟩)
  have hpos : 0 < ∫ ω in A, (c - f ω) ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hA fun ω hω => (sub_pos.mpr (h ω hω)).le)
      ((integrable_const c).sub hint).integrableOn]
    rwa [Set.inter_eq_right.mpr fun ω hω => (sub_pos.mpr (h ω hω)).ne']
  rw [integral_sub (integrable_const c).integrableOn hint.integrableOn,
    setIntegral_const, smul_eq_mul] at hpos
  have hcompl : ∫ ω in Aᶜ, f ω ∂μ ≤ b * μ.real Aᶜ := by
    have hle := setIntegral_mono (s := Aᶜ) hint.integrableOn
      (integrable_const b).integrableOn hb
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at hle
  have hsplit := integral_add_compl hA hint
  have hmul : μ.real A * c = c - c * μ.real Aᶜ := by
    rw [show μ.real A = 1 - μ.real Aᶜ by linarith, sub_mul, one_mul, mul_comm]
  have hca_mul : a * μ.real Aᶜ ≤ c * μ.real Aᶜ :=
    mul_le_mul_of_nonneg_right hca.le (measureReal_nonneg (μ := μ) (s := Aᶜ))
  have hc : c = (∫ ω', f ω' ∂μ) - (b * μ.real Aᶜ - a * μ.real Aᶜ) := by
    rw [← sub_mul]
  linarith

/-- Probabilistic-method extraction on a high-probability event (upper bound): for an
`AEStronglyMeasurable` function `f : Ω → ℝ` bounded in `[a, b]` under a probability measure `μ`
and a measurable event `A` with `μ.real Aᶜ < 1`, some `ω ∈ A` satisfies
`f ω ≤ (∫ ω', f ω' ∂μ) + (b - a) * μ.real Aᶜ`. -/
theorem exists_mem_le_integral_add_mul_measureReal_compl {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    {a b : ℝ} (ha : ∀ ω, a ≤ f ω) (hb : ∀ ω, f ω ≤ b) {A : Set Ω} (hA : MeasurableSet A)
    (hfail : μ.real Aᶜ < 1) :
    ∃ ω ∈ A, f ω ≤ (∫ ω', f ω' ∂μ) + (b - a) * μ.real Aᶜ := by
  obtain ⟨ω, hω, hge⟩ := exists_mem_ge_integral_sub_mul_measureReal_compl
    (f := fun ω => -f ω) hf.neg (a := -b) (b := -a)
    (fun ω => neg_le_neg (hb ω)) (fun ω => neg_le_neg (ha ω)) hA hfail
  rw [integral_neg] at hge
  exact ⟨ω, hω, by linarith⟩

end Cslib.ForMathlib.ProbabilityTheory
