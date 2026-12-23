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
import CslibFrontier.Foundations.CryptoNotes.Probability.Uniform
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Absolute continuity and change of measure

The divergence of `μ` from `ν` is finite when `μ.support ⊆ ν.support`. This file has the ways to
prove that inclusion,
and the rules for the likelihood ratio `μ.mass a / ν.mass a`.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes



namespace Law

variable {α β γ ι : Type*} {μ ν : Law α}

/-! ## Inclusions of supports -/

theorem support_subset_support_unif [Finite α] [Nonempty α] (μ : Law α) : μ.support ⊆ (unif
    α).support :=
  fun a _ => mem_support_unif a

theorem support_subset_of_mass_le_mul {C : ℝ} (h : ∀ a,
    μ.mass a ≤ C * ν.mass a) : μ.support ⊆ ν.support :=
  fun a ha => mem_support.2 fun zero => not_le.2 (mass_pos ha) (by simpa [zero] using h a)

theorem support_map_mono (h : μ.support ⊆ ν.support) (f : α
    → β) : (μ.map f).support ⊆ (ν.map f).support :=
  fun _ hb => mem_support_map.2 ((mem_support_map.1 hb).imp fun _ ha => ⟨h ha.1, ha.2⟩)

theorem support_bind_mono (h : μ.support ⊆ ν.support) {f g : α → Law β}
    (h' : ∀ a ∈ μ.support,
        (f a).support ⊆ (g a).support) : (μ.bind f).support ⊆ (ν.bind g).support :=
  fun _ hb => mem_support_bind.2 ((mem_support_bind.1 hb).imp fun a ha => ⟨h ha.1, h' a ha.1 ha.2⟩)

theorem support_prod_mono (h : μ.support ⊆ ν.support) {μ' ν' : Law β} (h' : μ'.support ⊆ ν'.support)
    :
    (μ.prod μ').support ⊆ (ν.prod ν').support :=
  support_bind_mono h fun _ _ => support_map_mono h' _

theorem support_pi_mono [Finite ι] {A : ι → Type*} {μ ν : ∀ i, Law (A i)} (h : ∀ i,
    (μ i).support ⊆ (ν i).support) :
    (pi μ).support ⊆ (pi ν).support :=
  fun _ hx => mem_support_pi.2 fun i => h i (mem_support_pi.1 hx i)

theorem support_subset_support_bind (f : α → Law β) {a : α} (ha : a ∈ μ.support) :
    (f a).support ⊆ (μ.bind f).support :=
  fun _ hb => mem_support_bind.2 ⟨a, ha, hb⟩

theorem support_subset_prod_marginals (μ : Law α) (X : α → β) (Y : α → γ) :
    (μ.map fun a => (X a, Y a)).support ⊆ ((μ.map X).prod (μ.map Y)).support := fun w hw => by
  obtain ⟨a, ha, rfl⟩ := mem_support_map.1 hw
  exact mem_support_prod.2 ⟨mem_support_map.2 ⟨a, ha, rfl⟩, mem_support_map.2 ⟨a, ha, rfl⟩⟩

theorem support_subset_pi_marginals [Finite ι] {A : ι → Type*} (μ : Law (∀ i, A i)) :
    μ.support ⊆ (pi fun i => μ.map fun x => x i).support :=
  fun x hx => mem_support_pi.2 fun _ => mem_support_map.2 ⟨x, hx, rfl⟩

theorem pr_pos_of_support_subset (h : μ.support ⊆ ν.support) {E : α → Prop} (pos : 0 < μ.pr E) : 0
    < ν.pr E :=
  pr_pos_iff.2 ((pr_pos_iff.1 pos).imp fun _ ha => ⟨h ha.1, ha.2⟩)

theorem support_cond_mono (h : μ.support ⊆ ν.support) {E : α → Prop} (pos : 0 < μ.pr E) :
    (μ.cond E).support ⊆ (ν.cond E).support :=
  fun _ ha =>
      (mem_support_cond (pr_pos_of_support_subset h pos)).2 (((mem_support_cond pos).1 ha).imp_left
      (h ·))

/-! ## The likelihood ratio -/

theorem ratio_pos (h : μ.support ⊆ ν.support) {a : α} (ha : a ∈ μ.support) : 0
    < μ.mass a / ν.mass a :=
  div_pos (mass_pos ha) (mass_pos (h ha))

/-- Change of measure. -/
theorem ex_ratio_mul (h : μ.support ⊆ ν.support) (φ : α → ℝ) :
    (ν.ex fun a => μ.mass a / ν.mass a * φ a) = μ.ex φ := by
  rw [μ.ex_eq_sum_of_subset h, ν.ex_eq_sum_support]
  exact Finset.sum_congr rfl fun a ha => by rw [← mul_assoc, mul_div_cancel₀ _ (mass_pos ha).ne']

theorem ex_ratio (h : μ.support ⊆ ν.support) : (ν.ex fun a => μ.mass a / ν.mass a) = 1 := by
  simpa using ex_ratio_mul h fun _ => 1

/-- Without absolute continuity, a change of measure misses some outcomes. -/
theorem ex_ratio_mul_le (μ ν : Law α) {φ : α → ℝ} (nonneg : ∀ a, 0 ≤ φ a) :
    (ν.ex fun a => μ.mass a / ν.mass a * φ a) ≤ μ.ex φ := by
  classical
  rw [μ.ex_eq_sum_of_subset (Finset.subset_union_left (s₂ := ν.support)), ν.ex_eq_sum_support]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a ha =>
      ?_)) (Finset.sum_le_sum_of_subset_of_nonneg
    Finset.subset_union_right fun a _ _ => mul_nonneg (μ.mass_nonneg a) (nonneg a))
  rw [← mul_assoc, mul_div_cancel₀ _ (mass_pos ha).ne']

/-- The joint masses of a two-step experiment. -/
theorem mass_twoStep (μ : Law α) (f : α → Law β) (a : α) (b : β) :
    (μ.bind fun x => (f x).map fun y => (x, y)).mass (a, b) = μ.mass a * (f a).mass b := by
  classical
  rw [mass_bind, μ.mass_def, pr_eq, ← ex_mul_const]
  exact μ.ex_congr fun x => by by_cases h : x = a <;> simp [mass, h]

end Law

end Cslib.CryptoNotes
