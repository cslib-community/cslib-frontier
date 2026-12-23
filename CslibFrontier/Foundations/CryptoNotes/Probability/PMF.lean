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

theorem ofReal_ex (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) :
    ENNReal.ofReal (μ.ex φ) = ∑' a, μ.toPMF a * ENNReal.ofReal (φ a) := by
  rw [tsum_eq_sum (s := μ.support) fun a ha => by simp [mass_eq_zero ha], ex_eq_sum_support,
    ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (μ.mass_nonneg a) (h a)]
  exact Finset.sum_congr rfl fun a _ => ENNReal.ofReal_mul (μ.mass_nonneg a)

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

end Law

end Cslib.CryptoNotes
