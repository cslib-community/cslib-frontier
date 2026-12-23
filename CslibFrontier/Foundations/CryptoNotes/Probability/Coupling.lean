/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import CslibFrontier.Foundations.CryptoNotes.Probability.Expectation

/-! # Couplings, H-coefficients, and more on statistical distance

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

variable {α β γ : Type*} {μ ν : Law α} {ε : ℝ}

/-! ## Comparing masses -/

theorem Law.ex_le_ex_of_mass_mul_le {φ ψ : α → ℝ} (h : ∀ a,
    μ.mass a * φ a ≤ ν.mass a * ψ a) : μ.ex φ ≤ ν.ex ψ := by
  classical
  rw [μ.ex_eq_sum_of_subset (Finset.subset_union_left (s₂ := ν.support)),
    ν.ex_eq_sum_of_subset (Finset.subset_union_right (s₁ := μ.support))]
  exact Finset.sum_le_sum fun a _ => h a
theorem Law.ex_le_mul_ex_of_mass_le {c : ℝ} (h : ∀ a,
    μ.mass a ≤ c * ν.mass a) {φ : α → ℝ} (h0 : ∀ a, 0 ≤ φ a) :
    μ.ex φ ≤ c * ν.ex φ :=
  ν.ex_const_mul c φ ▸ ex_le_ex_of_mass_mul_le fun a =>
      by linarith [mul_le_mul_of_nonneg_right (h a) (h0 a)]
theorem Law.pr_le_mul_pr_of_mass_le {c : ℝ} (h : ∀ a,
    μ.mass a ≤ c * ν.mass a) (E : α → Prop) : μ.pr E ≤ c * ν.pr E :=
  ex_le_mul_ex_of_mass_le h fun _ => by split_ifs <;> norm_num

/-! ## Couplings -/

/-! ## Exact distances -/

end Cslib.CryptoNotes
