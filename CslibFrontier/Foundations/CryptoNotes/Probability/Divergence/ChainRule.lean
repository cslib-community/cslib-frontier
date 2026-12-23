/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Entropy.Definitions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.CryptoNotes.Probability.Conditioning
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.ChangeOfMeasure
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The chain rule for the divergence, in terms of conditional laws

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes



open _root_.Real Law

variable {α β γ ι : Type*} {μ ν : Law α}

/-- The divergence is that of a statistic `X` plus the mean divergence given `X`. -/
theorem klDiv_eq_map_add_ex_cond (h : μ.support ⊆ ν.support) (X : α → β) :
    klDiv μ ν = klDiv (μ.map X) (ν.map X) + (μ.map X).ex fun x =>
        klDiv (μ.cond (X · = x)) (ν.cond (X · = x)) := by
  classical
  simp only [klDiv]
  rw [ex_ex_cond, ex_map, ← ex_add]
  refine μ.ex_congr_support fun a ha => ?_
  have p := pr_fiber_pos X ha
  have q := pr_fiber_pos X (h ha)
  rw [mass_cond p, mass_cond q, ite_eq_left rfl, ite_eq_left rfl, mass_map, mass_map,
      div_div_div_comm,
    log_div (ratio_pos h ha).ne' (div_pos p q).ne']
  ring

/-- The chain rule for two random variables. -/
theorem klDiv_map_pair (h : μ.support ⊆ ν.support) (X : α → β) (Y : α → γ) :
    klDiv (μ.map fun a => (X a, Y a)) (ν.map fun a => (X a, Y a)) = klDiv (μ.map X) (ν.map X) +
      (μ.map X).ex fun x => klDiv ((μ.cond (X · = x)).map Y) ((ν.cond (X · = x)).map Y) := by
  simp only [klDiv, ex_map _ Y]
  rw [ex_ex_cond, ex_map, ex_map, ← ex_add]
  refine μ.ex_congr_support fun a ha => ?_
  have p := pr_fiber_pos X ha
  have q := pr_fiber_pos X (h ha)
  have p' : 0 < μ.pr fun b => X b = X a ∧ Y b = Y a := pr_pos_iff.2 ⟨a, ha, rfl, rfl⟩
  simp only [mass_map, Prod.mk.injEq, pr_cond p, pr_cond q]
  rw [div_div_div_comm, log_div (div_pos p' (pr_pos_of_support_subset h p')).ne' (div_pos p q).ne']
  ring

/-- The chain rule for a sequence of random variables: each contributes its mean divergence given
the earlier ones. -/
theorem klDiv_map_family [Fintype ι] [LinearOrder ι] {B : ι
    → Type*} (h : μ.support ⊆ ν.support) (X : ∀ i, α → B i) :
    klDiv (μ.map fun a i => X i a) (ν.map fun a i => X i a) = ∑ i, μ.ex fun a =>
      klDiv ((μ.cond fun b => ∀ j < i, X j b = X j a).map (X i))
        ((ν.cond fun b => ∀ j < i, X j b = X j a).map (X i)) := by
  classical
  suffices ∀ S : Finset ι, (μ.ex fun a =>
      log ((μ.pr fun b =>
          ∀ j ∈ S, X j b = X j a) / ν.pr fun b => ∀ j ∈ S, X j b = X j a)) = ∑ i ∈ S, μ.ex fun a =>
        klDiv ((μ.cond fun b => ∀ j ∈ S, j < i → X j b = X j a).map (X i))
          ((ν.cond fun b => ∀ j ∈ S, j < i → X j b = X j a).map (X i)) by
    rw [klDiv]
    simpa only [ex_map, mass_map, funext_iff, Finset.mem_univ, forall_const] using this Finset.univ
  intro S
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert k S last ih =>
    have step := klDiv_map_pair h (fun a (j : S) => X j a) (X k)
    rw [klDiv, klDiv] at step
    simp only [ex_map, mass_map, Prod.mk.injEq, funext_iff, Subtype.forall, ih] at step
    rw [Finset.sum_insert fun hk => lt_irrefl k (last k hk), add_comm]
    simp only [Finset.forall_mem_insert]
    simp only [and_comm (b := X k _ = X k _)] at step
    rw [step]
    congr 1
    · exact Finset.sum_congr rfl fun i hi =>
        by simp only [not_lt.2 (last i hi).le, false_imp_iff, true_and]
    · simp +contextual only [lt_irrefl, false_imp_iff, true_and, last, forall_const]

/-- The chain rule for laws on sequences. -/
theorem klDiv_eq_sum_ex_cond [Fintype ι] [LinearOrder ι] {B : ι → Type*} {μ ν : Law (∀ i, B i)}
    (h : μ.support ⊆ ν.support) :
    klDiv μ ν = ∑ i, μ.ex fun x => klDiv ((μ.cond fun y => ∀ j < i, y j = x j).map fun y => y i)
      ((ν.cond fun y => ∀ j < i, y j = x j).map fun y => y i) :=
  klDiv_map_family h fun i x => x i

end Cslib.CryptoNotes
