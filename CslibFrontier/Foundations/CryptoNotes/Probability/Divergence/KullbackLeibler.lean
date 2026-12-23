/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Entropy.Definitions
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.ChangeOfMeasure
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Foundations.CryptoNotes.Probability.Product
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Kullback–Leibler divergence

The Donsker–Varadhan inequality comes first. Gibbs' inequality and data processing are special cases
of it.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Real Law

variable {α β γ ι : Type*} {μ ν : Law α} {c d : ℝ}

theorem klDiv_eq_sum [Fintype α] (μ ν : Law α) : klDiv μ ν = ∑ a,
    μ.mass a * log (μ.mass a / ν.mass a) :=
  μ.ex_eq_sum_mass _

@[simp] theorem klDiv_self (μ : Law α) : klDiv μ μ = 0 := by
    simp only [klDiv, log_div_self, ex_const]

/-! ## The variational inequality -/

/-- The Donsker–Varadhan inequality, for a function `u` that may vanish outside the support of `μ`.
-/
theorem ex_log_le_klDiv_add_log (h : μ.support ⊆ ν.support) {u : α → ℝ} (nonneg : ∀ a, 0 ≤ u a)
    (pos : ∀ a ∈ μ.support, 0 < u a) : (μ.ex fun a => log (u a)) ≤ klDiv μ ν + log (ν.ex u) := by
  obtain ⟨a, ha⟩ := μ.support_nonempty
  have Z : 0 < ν.ex u := (mul_pos (mass_pos (h ha)) (pos a ha)).trans_le (ν.mass_mul_le_ex nonneg a)
  have tangent : ∀ a ∈ μ.support, log (u a) ≤
      log (μ.mass a / ν.mass a) + log (ν.ex u) + (ν.mass a / μ.mass a * u a / ν.ex u - 1) :=
          fun a ha => by
    have r := div_pos (mass_pos (h ha)) (mass_pos ha)
    have flip : log (ν.mass a / μ.mass a) = -log (μ.mass a / ν.mass a) := by rw [← log_inv, inv_div]
    have := log_le_sub_one_of_pos (div_pos (mul_pos r (pos a ha)) Z)
    rw [log_div (mul_pos r (pos a ha)).ne' Z.ne', log_mul r.ne' (pos a ha).ne', flip] at this
    linarith
  have sum := μ.ex_mono_support tangent
  rw [ex_add, ex_add, ex_sub, ex_div_const, ex_const, ex_const] at sum
  exact sum.trans (add_le_of_nonpos_right (sub_nonpos.2 ((div_le_one Z).2 (ex_ratio_mul_le ν μ
      nonneg))))

/-- The Donsker–Varadhan inequality, also called the Gibbs variational inequality. -/
theorem ex_le_klDiv_add_log_ex_exp (h : μ.support ⊆ ν.support) (φ : α → ℝ) :
    μ.ex φ ≤ klDiv μ ν + log (ν.ex fun a => exp (φ a)) := by
  simpa only [log_exp] using ex_log_le_klDiv_add_log h (fun a =>
      (exp_pos (φ a)).le) fun a _ => exp_pos (φ a)

/-- Gibbs' inequality. -/
theorem klDiv_nonneg (h : μ.support ⊆ ν.support) : 0 ≤ klDiv μ ν := by
  simpa using ex_le_klDiv_add_log_ex_exp h fun _ => 0

/-! ## Data processing, the chain rule and convexity -/

/-- Applying a function does not increase the divergence. -/
theorem klDiv_map_le (h : μ.support ⊆ ν.support) (f : α → β) : klDiv (μ.map f) (ν.map f)
    ≤ klDiv μ ν := by
  have one := ex_ratio (support_map_mono h f)
  have := ex_log_le_klDiv_add_log h (u := fun a => (μ.map f).mass (f a) / (ν.map f).mass (f a))
    (fun _ => div_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
    fun a ha => ratio_pos (support_map_mono h f) (mem_support_map.2 ⟨a, ha, rfl⟩)
  rw [ex_map] at one
  rwa [one, log_one, add_zero] at this

theorem klDiv_map_of_injective (μ ν : Law α) {f : α → β} (h : Function.Injective f) :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by simp only [klDiv, ex_map, mass_map_of_injective _ h]

/-- The chain rule, for two-step experiments. -/
theorem klDiv_twoStep (h : μ.support ⊆ ν.support) {f g : α → Law β}
    (h' : ∀ a ∈ μ.support, (f a).support ⊆ (g a).support) :
    klDiv (μ.bind fun a => (f a).map fun b => (a, b)) (ν.bind fun a => (g a).map fun b => (a, b)) =
      klDiv μ ν + μ.ex fun a => klDiv (f a) (g a) := by
  simp only [klDiv, ex_bind, ex_map, mass_twoStep]
  rw [← ex_add]
  refine μ.ex_congr_support fun a ha => ?_
  rw [← (f a).ex_const (log (μ.mass a / ν.mass a)), ← ex_add]
  exact ex_congr_support _ fun b hb => by
    rw [mul_div_mul_comm, log_mul (ratio_pos h ha).ne' (ratio_pos (h' a ha) hb).ne']

theorem klDiv_bind_le_add (h : μ.support ⊆ ν.support) {f g : α → Law β}
    (h' : ∀ a ∈ μ.support, (f a).support ⊆ (g a).support) :
    klDiv (μ.bind f) (ν.bind g) ≤ klDiv μ ν + μ.ex fun a => klDiv (f a) (g a) :=
  (klDiv_map_le (support_bind_mono h fun a ha =>
      support_map_mono (h' a ha) fun b => (a, b)) Prod.snd).trans_eq
    (klDiv_twoStep h h')

/-- The divergence is jointly convex. -/
theorem klDiv_bind_le_ex (μ : Law α) {f g : α → Law β} (h : ∀ a ∈ μ.support,
    (f a).support ⊆ (g a).support) :
    klDiv (μ.bind f) (μ.bind g) ≤ μ.ex fun a => klDiv (f a) (g a) := by
  simpa using klDiv_bind_le_add (Finset.Subset.refl _) h

/-! ## Products -/

theorem klDiv_prod (h : μ.support ⊆ ν.support) {μ' ν' : Law β} (h' : μ'.support ⊆ ν'.support) :
    klDiv (μ.prod μ') (ν.prod ν') = klDiv μ ν + klDiv μ' ν' :=
  (klDiv_twoStep h (f := fun _ => μ') (g := fun _ => ν') fun _ _ => h').trans (by rw [ex_const])

section Pi
variable [Fintype ι] {A : ι → Type*}

theorem klDiv_pi {μ ν : ∀ i, Law (A i)} (h : ∀ i, (μ i).support ⊆ (ν i).support) :
    klDiv (Law.pi μ) (Law.pi ν) = ∑ i, klDiv (μ i) (ν i) := by
  simp only [klDiv, ← ex_pi_sum, mass_pi, ← Finset.prod_div_distrib]
  exact ex_congr_support _ fun x hx =>
      log_prod fun i _ => (ratio_pos (h i) (mem_support_pi.1 hx i)).ne'

end Pi

/-! ## Bounded ratios, conditioning and reweighting -/

theorem klDiv_le_log_of_mass_le {C : ℝ} (h : ∀ a, μ.mass a ≤ C * ν.mass a) : klDiv μ ν ≤ log C :=
  have sub := support_subset_of_mass_le_mul h
  μ.ex_le_const_support fun a ha =>
      log_le_log (ratio_pos sub ha) ((div_le_iff₀ (mass_pos (sub ha))).2 (h a))

/-! ## Upper bounds that carry the inclusion of supports -/

namespace KLAtMost

theorem refl (μ : Law α) : KLAtMost μ μ 0 := ⟨Finset.Subset.refl _, (klDiv_self μ).le⟩
theorem nonneg (h : KLAtMost μ ν c) : 0 ≤ c := (klDiv_nonneg h.1).trans h.2
theorem mono (h : KLAtMost μ ν c) (le : c ≤ d) : KLAtMost μ ν d := ⟨h.1, h.2.trans le⟩
theorem map (h : KLAtMost μ ν c) (f : α → β) : KLAtMost (μ.map f) (ν.map f) c :=
  ⟨support_map_mono h.1 f, (klDiv_map_le h.1 f).trans h.2⟩
theorem bind (h : KLAtMost μ ν c) {f g : α → Law β} {e : α → ℝ} (h' : ∀ a ∈ μ.support,
    KLAtMost (f a) (g a) (e a)) :
    KLAtMost (μ.bind f) (ν.bind g) (c + μ.ex e) :=
  ⟨support_bind_mono h.1 fun a ha =>
      (h' a ha).1, (klDiv_bind_le_add h.1 fun a ha => (h' a ha).1).trans
    (add_le_add h.2 (μ.ex_mono_support fun a ha => (h' a ha).2))⟩
theorem prod (h : KLAtMost μ ν c) {μ' ν' : Law β} (h' : KLAtMost μ' ν' d) : KLAtMost (μ.prod μ')
    (ν.prod ν') (c + d) :=
  ⟨support_prod_mono h.1 h'.1, (klDiv_prod h.1 h'.1).trans_le (add_le_add h.2 h'.2)⟩
theorem pi [Fintype ι] {A : ι → Type*} {μ ν : ∀ i, Law (A i)} {e : ι → ℝ} (h : ∀ i,
    KLAtMost (μ i) (ν i) (e i)) :
    KLAtMost (Law.pi μ) (Law.pi ν) (∑ i, e i) :=
  ⟨support_pi_mono fun i =>
      (h i).1, (klDiv_pi fun i => (h i).1).trans_le (Finset.sum_le_sum fun i _ => (h i).2)⟩
end KLAtMost

end Cslib.CryptoNotes
