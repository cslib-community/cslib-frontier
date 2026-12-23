/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.BigOperators.Field

/-! # Conditioning and reweighting

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace Law

variable {α β ι : Type*} {μ : Law α} {E F : α → Prop}

theorem ex_cond [DecidablePred E] (h : 0 < μ.pr E) (φ : α → ℝ) :
    (μ.cond E).ex φ = (μ.ex fun a => if E a then φ a else 0) / μ.pr E := by
  rw [Law.cond, dite_eq_left h, ex_ofFinset, μ.ex_eq_sum_support, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
theorem pr_mul_ex_cond (μ : Law α) (E : α → Prop) [DecidablePred E] (φ : α → ℝ) :
    μ.pr E * (μ.cond E).ex φ = μ.ex fun a => if E a then φ a else 0 := by
  rcases (μ.pr_nonneg E).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact ((μ.ex_congr_support fun a ha =>
        ite_eq_right (pr_eq_zero_iff.1 h.symm a ha)).trans (μ.ex_const 0)).symm
  · rw [ex_cond h, mul_div_cancel₀ _ h.ne']
theorem pr_mul_pr_cond (μ : Law α) (E F : α → Prop) : μ.pr E * (μ.cond E).pr F = μ.pr fun a =>
    E a ∧ F a := by
  classical
  rw [(μ.cond E).pr_eq, pr_mul_ex_cond, pr_eq]
  exact μ.ex_congr fun a => by by_cases h : E a <;> simp [h]
theorem pr_cond (h : 0 < μ.pr E) (F : α → Prop) : (μ.cond E).pr F = (μ.pr fun a =>
    E a ∧ F a) / μ.pr E := by
  rw [← pr_mul_pr_cond, mul_div_cancel_left₀ _ h.ne']
theorem mass_cond [DecidablePred E] (h : 0 < μ.pr E) (a : α) :
    (μ.cond E).mass a = if E a then μ.mass a / μ.pr E else 0 := by
  rw [mass, pr_cond h]
  split_ifs with ha
  · exact congrArg (· / _) (μ.pr_congr fun b => ⟨fun e => e.2, fun e => ⟨e ▸ ha, e⟩⟩)
  · rw [μ.pr_eq_zero fun b (e : E b ∧ b = a) => ha (e.2 ▸ e.1), zero_div]
theorem mem_support_cond (h : 0 < μ.pr E) {a : α} : a ∈ (μ.cond E).support ↔ a ∈ μ.support ∧ E a :=
    by
  classical
  by_cases ha : E a <;> simp [mem_support, mass_cond h, ha, h.ne']
theorem cond_eq_self (h : ∀ a ∈ μ.support, E a) : μ.cond E = μ := ext_pr fun a => by
  rw [← one_mul (pr _ _), ← pr_eq_one_iff.2 h, pr_mul_pr_cond]
  exact μ.pr_congr_support fun b hb => and_iff_right (h b hb)
@[simp] protected theorem cond_true (μ : Law α) : (μ.cond fun _ =>
    True) = μ := cond_eq_self fun _ _ => trivial
theorem pr_fiber_pos (X : α → β) {a : α} (h : a ∈ μ.support) : 0 < μ.pr (X ·
    = X a) := pr_pos_iff.2 ⟨a, h, rfl⟩

/-- The law of total expectation: draw `X` first, and then the outcome given `X`. -/
theorem ex_ex_cond (μ : Law α) (X : α → β) (φ : β → α → ℝ) :
    ((μ.map X).ex fun x => (μ.cond (X · = x)).ex (φ x)) = μ.ex fun a => φ (X a) a := by
  classical
  rw [(μ.map X).ex_eq_sum_support]
  simp only [mass_map, pr_mul_ex_cond, ← ex_sum]
  exact μ.ex_congr_support fun a ha =>
      by rw [Finset.sum_ite_eq, ite_eq_left (mem_support_map.2 ⟨a, ha, rfl⟩)]
theorem map_bind_cond (μ : Law α) (X : α → β) : ((μ.map X).bind fun x => μ.cond (X · = x)) = μ :=
  ext' fun φ => μ.ex_ex_cond X fun _ => φ

/-- The law whose density with respect to `μ` is `f`. -/
def tilt (μ : Law α) (f : α → ℝ) (h0 : ∀ a, 0 ≤ f a) (h1 : μ.ex f = 1) : Law α :=
  ofFinset μ.support (fun a => μ.mass a * f a) (fun a _ => mul_nonneg (μ.mass_nonneg a) (h0 a))
    ((μ.ex_eq_sum_support f).symm.trans h1)
@[simp] theorem ex_tilt (μ : Law α) (f : α → ℝ) (h0 h1) (φ : α → ℝ) :
    (μ.tilt f h0 h1).ex φ = μ.ex fun a => f a * φ a := by
  simp only [tilt, ex_ofFinset, μ.ex_eq_sum_support, mul_assoc]
end Law

end Cslib.CryptoNotes
