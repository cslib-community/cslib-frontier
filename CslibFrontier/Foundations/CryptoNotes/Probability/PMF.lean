/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Laws are Mathlib's probability mass functions of finite support

`Law.equivPMF` is the bijection. It preserves probabilities, expectations, point masses, sequencing
and uniform laws.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes



namespace Law

variable {α β : Type*}

/-- A law as a probability mass function. -/
def toPMF (μ : Law α) : PMF α :=
  PMF.ofFinset (fun a => ENNReal.ofReal (μ.mass a)) μ.support
    (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ =>
        μ.mass_nonneg a, sum_support_mass, ENNReal.ofReal_one])
    fun a ha => by rw [mass_eq_zero ha, ENNReal.ofReal_zero]

@[simp] theorem toPMF_apply (μ : Law α) (a : α) : μ.toPMF a = ENNReal.ofReal (μ.mass a) := rfl

@[simp] theorem support_toPMF (μ : Law α) : μ.toPMF.support = μ.support := by
  ext a
  simp [mem_support_iff_pos]

theorem toPMF_injective : Function.Injective (toPMF : Law α → PMF α) := fun μ ν h =>
  ext_mass fun a =>
      (ENNReal.ofReal_eq_ofReal_iff (μ.mass_nonneg a) (ν.mass_nonneg a)).1 (DFunLike.congr_fun h a)

theorem exists_toPMF_eq (p : PMF α) (h : p.support.Finite) : ∃ μ : Law α, μ.toPMF = p := by
  classical
  have outside (a : α) (ha : a ∉ h.toFinset) : p a = 0 := by simpa using ha
  have total : ∑ a ∈ h.toFinset, p a = 1 := (tsum_eq_sum outside).symm.trans p.tsum_coe
  refine ⟨ofFinset h.toFinset (fun a => (p a).toReal) (fun _ _ => ENNReal.toReal_nonneg)
    (by
        rw [← ENNReal.toReal_sum fun a _ =>
        p.apply_ne_top a, total, ENNReal.toReal_one]), PMF.ext fun a => ?_⟩
  rw [toPMF_apply, mass_ofFinset]
  split_ifs with ha
  · exact ENNReal.ofReal_toReal (p.apply_ne_top a)
  · rw [outside a ha, ENNReal.ofReal_zero]

/-- The laws on a type are exactly its probability mass functions of finite support. -/
def equivPMF : Law α ≃ {p : PMF α // p.support.Finite} :=
  .ofBijective (fun μ => ⟨μ.toPMF, by simp⟩)
    ⟨fun _ _ h =>
        toPMF_injective (congrArg Subtype.val h), fun p =>
        (exists_toPMF_eq p.val p.property).imp fun _ => Subtype.ext⟩

theorem ofReal_ex (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) :
    ENNReal.ofReal (μ.ex φ) = ∑' a, μ.toPMF a * ENNReal.ofReal (φ a) := by
  rw [tsum_eq_sum (s := μ.support) fun a ha => by simp [mass_eq_zero ha], ex_eq_sum_support,
    ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (μ.mass_nonneg a) (h a)]
  exact Finset.sum_congr rfl fun a _ => ENNReal.ofReal_mul (μ.mass_nonneg a)

/-- Probabilities agree. -/
theorem toPMF_toOuterMeasure (μ : Law α) (s : Set α) : μ.toPMF.toOuterMeasure s
    = ENNReal.ofReal (μ.pr (· ∈ s)) := by
  rw [PMF.toOuterMeasure_apply, pr, μ.ofReal_ex fun a => by split_ifs <;> norm_num]
  exact tsum_congr fun a => by by_cases h : a ∈ s <;> simp [h]

@[simp] theorem toPMF_pure (a : α) : (Law.pure a).toPMF = PMF.pure a := by
  classical
  ext b
  by_cases h : b = a <;> simp [mass_pure, h, @eq_comm _ a b]

@[simp] theorem toPMF_bind (μ : Law α) (f : α → Law β) : (μ.bind f).toPMF = μ.toPMF.bind fun a =>
    (f a).toPMF :=
  PMF.ext fun b => μ.ofReal_ex fun a => (f a).mass_nonneg b

@[simp] theorem toPMF_map (μ : Law α) (f : α → β) : (μ.map f).toPMF = μ.toPMF.map f := by
  simp only [map, toPMF_bind, toPMF_pure]
  rfl

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem toPMF_toMeasure_real (μ : Law α) (s : Set α) : μ.toPMF.toMeasure.real s = μ.pr (· ∈ s) := by
  rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure, toPMF_toOuterMeasure,
    ENNReal.toReal_ofReal (μ.pr_nonneg _)]

/-- Expectations agree. -/
theorem integral_toPMF (μ : Law α) (φ : α → ℝ) : ∫ a, φ a ∂μ.toPMF.toMeasure = μ.ex φ := by
  have integrable : MeasureTheory.Integrable φ μ.toPMF.toMeasure := by
    rw [← PMF.restrict_toMeasure_support, support_toPMF]
    exact MeasureTheory.IntegrableOn.finset
  rw [PMF.integral_eq_tsum _ _ integrable, tsum_eq_sum (s := μ.support) fun a ha =>
      by simp [mass_eq_zero ha],
    ex_eq_sum_support]
  simp only [toPMF_apply, ENNReal.toReal_ofReal (μ.mass_nonneg _), smul_eq_mul]

end Law

end Cslib.CryptoNotes
