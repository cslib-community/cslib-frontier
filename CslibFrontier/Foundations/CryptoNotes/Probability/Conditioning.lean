/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Foundations.CryptoNotes.Probability.Product
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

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
theorem cond_of_pr_eq_zero (h : μ.pr E = 0) : μ.cond E = μ := by
    rw [Law.cond, dite_eq_right (not_lt.2 h.le)]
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
theorem pr_cond_le (h : 0 < μ.pr E) (F : α → Prop) : (μ.cond E).pr F ≤ μ.pr F / μ.pr E :=
  (pr_cond h F).trans_le (div_le_div_of_nonneg_right (μ.pr_mono fun _ h => h.2) h.le)
theorem pr_cond_self (h : 0 < μ.pr E) : (μ.cond E).pr E = 1 := by
    simp only [pr_cond h, and_self, div_self h.ne']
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
theorem support_cond_subset (μ : Law α) (E : α → Prop) : (μ.cond E).support ⊆ μ.support := by
  rcases (μ.pr_nonneg E).eq_or_lt with h | h
  · rw [cond_of_pr_eq_zero h.symm]
  · exact fun a ha => ((mem_support_cond h).1 ha).1
theorem cond_eq_self (h : ∀ a ∈ μ.support, E a) : μ.cond E = μ := ext_pr fun a => by
  rw [← one_mul (pr _ _), ← pr_eq_one_iff.2 h, pr_mul_pr_cond]
  exact μ.pr_congr_support fun b hb => and_iff_right (h b hb)
@[simp] protected theorem cond_true (μ : Law α) : (μ.cond fun _ =>
    True) = μ := cond_eq_self fun _ _ => trivial
theorem cond_cond (h : 0 < μ.pr fun a =>
    E a ∧ F a) : (μ.cond E).cond F = μ.cond fun a => E a ∧ F a := by
  have hE : 0 < μ.pr E := h.trans_le (μ.pr_mono fun _ h => h.1)
  have hF : 0 < (μ.cond E).pr F := (pr_cond hE F).symm ▸ div_pos h hE
  refine ext_pr fun a => ?_
  rw [pr_cond hF, pr_cond hE, pr_cond hE, pr_cond h, div_div_div_cancel_right₀ hE.ne']
  simp only [and_assoc]
theorem cond_map (μ : Law α) (f : α → β) (G : β → Prop) : (μ.map f).cond G = (μ.cond fun a =>
    G (f a)).map f := by
  rcases (μ.pr_nonneg fun a => G (f a)).eq_or_lt with h | h
  · rw [cond_of_pr_eq_zero h.symm, cond_of_pr_eq_zero (μ := μ.map f) h.symm]
  · exact ext_pr fun b => (pr_cond (μ := μ.map f) h _).trans (pr_cond h (f · = b)).symm
theorem pr_fiber_pos (X : α → β) {a : α} (h : a ∈ μ.support) : 0 < μ.pr (X ·
    = X a) := pr_pos_iff.2 ⟨a, h, rfl⟩

/-- The law of total expectation, for an event and its complement. -/
theorem ex_eq_cond_add_cond (μ : Law α) (E : α → Prop) (φ : α → ℝ) :
    μ.ex φ = μ.pr E * (μ.cond E).ex φ + (1 - μ.pr E) * (μ.cond fun a => ¬E a).ex φ := by
  classical
  rw [← pr_not, pr_mul_ex_cond, pr_mul_ex_cond, ← ex_add]
  exact μ.ex_congr fun a => by by_cases h : E a <;> simp [h]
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

/-- Independent samples stay independent when each is conditioned separately. -/
theorem prod_cond {ν : Law β} {G : β → Prop} (hE : 0 < μ.pr E) (hG : 0 < ν.pr G) :
    ((μ.prod ν).cond fun w => E w.1 ∧ G w.2) = (μ.cond E).prod (ν.cond G) := by
  classical
  refine ext_mass fun w => ?_
  rw [mass_cond ((mul_pos hE hG).trans_eq (pr_prod_and ..).symm), pr_prod_and, mass_prod, mass_prod,
      mass_cond hE,
    mass_cond hG]
  by_cases h : E w.1 <;> by_cases h' : G w.2 <;> simp [h, h', div_mul_div_comm]
theorem pi_cond [Finite ι] {A : ι → Type*} {μ : ∀ i, Law (A i)} {E : ∀ i, A i → Prop} (h : ∀ i,
    0 < (μ i).pr (E i)) :
    ((pi μ).cond fun x => ∀ i, E i (x i)) = pi fun i => (μ i).cond (E i) := by
  have := Fintype.ofFinite ι
  refine ext_mass fun x => ?_
  rw [mass_pi, mass, pr_cond ((Finset.prod_pos fun i _ =>
      h i).trans_eq (pr_pi_forall μ E).symm), pr_pi_forall]
  simp only [mass, pr_cond (h _), Finset.prod_div_distrib, ← pr_pi_forall, forall_and, funext_iff]

/-- The law whose density with respect to `μ` is `f`. -/
def tilt (μ : Law α) (f : α → ℝ) (h0 : ∀ a, 0 ≤ f a) (h1 : μ.ex f = 1) : Law α :=
  ofFinset μ.support (fun a => μ.mass a * f a) (fun a _ => mul_nonneg (μ.mass_nonneg a) (h0 a))
    ((μ.ex_eq_sum_support f).symm.trans h1)
@[simp] theorem ex_tilt (μ : Law α) (f : α → ℝ) (h0 h1) (φ : α → ℝ) :
    (μ.tilt f h0 h1).ex φ = μ.ex fun a => f a * φ a := by
  simp only [tilt, ex_ofFinset, μ.ex_eq_sum_support, mul_assoc]
theorem mass_tilt (μ : Law α) (f : α → ℝ) (h0 h1) (a : α) : (μ.tilt f h0 h1).mass a = μ.mass a
    * f a := by
  simp only [mass, pr, ex_tilt, ← ex_mul_const]
  exact μ.ex_congr fun b => by by_cases h : b = a <;> simp [h]

end Law

end Cslib.CryptoNotes
