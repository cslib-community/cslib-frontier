/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
import CslibFrontier.Foundations.CryptoNotes.Probability.Conditioning
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Foundations.CryptoNotes.Probability.Product
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Independent random variables

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace Law

variable {Ω Ω' α β γ δ ι κ : Type*} {μ : Law Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}

theorem Indep.ex_eq (h : μ.Indep X Y) (φ : α → β → ℝ) :
    (μ.ex fun ω => φ (X ω) (Y ω)) = μ.ex fun ω => μ.ex fun ω' => φ (X ω) (Y ω') :=
  congrArg (fun ρ : Law (α × β) => ρ.ex fun w => φ w.1 w.2) h
theorem Indep.pr_and (h : μ.Indep X Y) (E : α → Prop) (F : β → Prop) :
    (μ.pr fun ω => E (X ω) ∧ F (Y ω)) = (μ.pr fun ω => E (X ω)) * μ.pr fun ω => F (Y ω) :=
  (congrArg (fun ρ : Law (α × β) => ρ.pr fun w => E w.1 ∧ F w.2) h).trans (pr_prod_and _ _ E F)
theorem indep_iff : μ.Indep X Y ↔ ∀ a b, (μ.pr fun ω =>
    X ω = a ∧ Y ω = b) = μ.pr (X · = a) * μ.pr (Y · = b) :=
  ⟨fun h a b => h.pr_and (· = a) (· = b), fun h => ext_mass fun w => by
    simp only [mass_prod, mass_map, ← h, Prod.ext_iff]⟩
/-- Conditional independence without division. -/
theorem condIndep_iff : μ.CondIndep X Y Z ↔ ∀ a b z,
    (μ.pr fun ω => Z ω = z ∧ X ω = a ∧ Y ω = b) * μ.pr (Z · = z) =
      (μ.pr fun ω => Z ω = z ∧ X ω = a) * μ.pr fun ω => Z ω = z ∧ Y ω = b := by
  simp only [CondIndep, indep_iff, ← μ.pr_mul_pr_cond]
  constructor
  · intro h a b z
    rcases (μ.pr_nonneg (Z · = z)).eq_or_lt with zero | pos
    · simp [← zero]
    · rw [h z pos]; ring
  · intro h z pos a b
    exact mul_left_cancel₀ (mul_pos pos pos).ne' (by linear_combination h a b z)
/-! ## Families -/

variable {A B : ι → Type*} [Finite ι] {W : ∀ i, Ω → A i}

theorem MutuallyIndep.ex_eq (h : μ.MutuallyIndep W) (φ : (∀ i, A i) → ℝ) :
    (μ.ex fun ω =>
        φ fun i => W i ω) = (pi fun i => μ.map (W i)).ex φ := congrArg (fun ρ : Law _ => ρ.ex φ) h
theorem MutuallyIndep.ex_prod (h : μ.MutuallyIndep W) (S : Finset ι) (φ : ∀ i, A i → ℝ) :
    (μ.ex fun ω => ∏ i ∈ S, φ i (W i ω)) = ∏ i ∈ S, μ.ex fun ω => φ i (W i ω) :=
  (h.ex_eq fun x => ∏ i ∈ S, φ i (x i)).trans (ex_pi_prod_finset _ S φ)
end Law

end Cslib.CryptoNotes
