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

/-! # Statistical distance

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

variable {α β Ξ ι : Type*} {ε δ : ℝ} {μ ν ρ : Law α}

/-! ## Being close -/

theorem Close.refl (μ : Law α) : Close 0 μ μ := fun _ => by simp
theorem Close.trans (h : Close ε μ ν) (h' : Close δ ν ρ) : Close (ε + δ) μ ρ :=
  fun E => (abs_sub_le _ _ _).trans (add_le_add (h E) (h' E))
theorem Close.nonneg (h : Close ε μ ν) : 0 ≤ ε := (abs_nonneg _).trans (h fun _ => True)
theorem Close.pr_le (h : Close ε μ ν) (E : α → Prop) : μ.pr E ≤ ν.pr E + ε :=
    by linarith [(abs_le.1 (h E)).2]
/-- A bound in one direction is enough. -/
theorem close_of_pr_le (h : ∀ E, μ.pr E ≤ ν.pr E + ε) : Close ε μ ν := fun E =>
  abs_le.2 ⟨by linarith [h fun a => ¬E a, μ.pr_not E, ν.pr_not E], by linarith [h E]⟩
theorem close_one (μ ν : Law α) : Close 1 μ ν := close_of_pr_le fun E =>
    by linarith [μ.pr_le_one E, ν.pr_nonneg E]
theorem Close.map (h : Close ε μ ν) (f : α → β) : Close ε (μ.map f) (ν.map f) := fun E =>
    h fun a => E (f a)
theorem Close.bind_support (ρ : Law Ξ) {f g : Ξ → Law α} (h : ∀ ξ ∈ ρ.support,
    Close ε (f ξ) (g ξ)) :
    Close ε (ρ.bind f) (ρ.bind g) := close_of_pr_le fun E =>
  (ρ.ex_mono_support fun ξ hξ =>
      (h ξ hξ).pr_le E).trans_eq (by rw [Law.ex_add, Law.ex_const, Law.pr_bind])
theorem Close.bind (ρ : Law Ξ) {f g : Ξ → Law α} (h : ∀ ξ,
    Close ε (f ξ) (g ξ)) : Close ε (ρ.bind f) (ρ.bind g) :=
  .bind_support ρ fun ξ _ => h ξ
/-- For independent coordinates, the distances add. -/
theorem Close.pi [Fintype ι] {A : ι → Type*} {μ ν : ∀ i, Law (A i)} {e : ι → ℝ} (h : ∀ i,
    Close (e i) (μ i) (ν i)) :
    Close (∑ i, e i) (Law.pi μ) (Law.pi ν) := by
  classical
  suffices ∀ S : Finset ι, Close (∑ i ∈ S, e i) (Law.pi (S.piecewise μ ν)) (Law.pi ν) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using Close.refl _
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.piecewise_insert, Law.pi_update]
    refine .trans ?_ ih
    have step := Close.bind (Law.pi (S.piecewise μ ν)) fun x => (h i).map (Function.update x i)
    rwa [← Finset.piecewise_eq_of_notMem S μ ν hi, Law.pi_resample_one] at step
/-! ## The distance as a number -/

theorem close_statDist (μ ν : Law α) : Close (statDist μ ν) μ ν :=
  le_ciSup (f := fun E => |μ.pr E - ν.pr E|) ⟨1, by rintro _ ⟨E, rfl⟩; exact close_one μ ν E⟩
theorem Close.statDist_le (h : Close ε μ ν) : statDist μ ν ≤ ε := ciSup_le h
theorem statDist_nonneg (μ ν : Law α) : 0 ≤ statDist μ ν := (close_statDist μ ν).nonneg
attribute [positivity_lemma] statDist_nonneg
@[simp] theorem statDist_self (μ : Law α) : statDist μ μ = 0 :=
    le_antisymm (Close.refl μ).statDist_le (statDist_nonneg _ _)
end Cslib.CryptoNotes
