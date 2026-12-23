/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
import CslibFrontier.Foundations.CryptoNotes.Probability.Bernoulli
import CslibFrontier.Foundations.CryptoNotes.Probability.Conditioning
import CslibFrontier.Foundations.CryptoNotes.Probability.Distance
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Foundations.CryptoNotes.Probability.Product
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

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

/-- The expectation method of Hoang and Tessaro: H-coefficients with a loss that depends on the
outcome. -/
theorem close_of_mass_ratio_ex {real ideal : Law α} {bad : α → Prop} {e : α → ℝ} (nonneg : ∀ a,
    0 ≤ e a)
    (good : ∀ a ∈ ideal.support, ¬bad a → (1 - e a) * ideal.mass a ≤ real.mass a) :
    Close (ideal.ex e + ideal.pr bad) real ideal := by
  refine Close.symm (close_of_pr_le fun E => ?_)
  rw [← sub_le_iff_le_add]
  simp only [Law.pr, ← Law.ex_add, ← Law.ex_sub]
  refine Law.ex_le_ex_of_mass_mul_le fun a => ?_
  have := real.mass_nonneg a
  by_cases ha : a ∈ ideal.support
  · have := mul_nonneg (ideal.mass_nonneg a) (nonneg a)
    have := ideal.mass_nonneg a
    by_cases hb : bad a
    · rw [ite_eq_left hb]; split_ifs <;> linarith
    · rw [ite_eq_right hb]; split_ifs <;> linarith [good a ha hb]
  · rw [Law.mass_eq_zero ha, zero_mul]; split_ifs <;> linarith

/-- **Patarin's H-coefficient lemma.** -/
theorem close_of_mass_ratio {real ideal : Law α} {bad : α → Prop} (nonneg : 0 ≤ ε)
    (good : ∀ a ∈ ideal.support, ¬bad a → (1 - ε) * ideal.mass a ≤ real.mass a) :
    Close (ε + ideal.pr bad) real ideal := by
  simpa only [Law.ex_const] using close_of_mass_ratio_ex (e := fun _ => ε) (fun _ => nonneg) good

theorem close_of_mass_le (nonneg : 0 ≤ ε) (h : ∀ a ∈ ν.support,
    (1 - ε) * ν.mass a ≤ μ.mass a) : Close ε μ ν := by
  simpa using close_of_mass_ratio (bad := fun _ => False) nonneg fun a ha _ => h a ha

/-- A law that dominates `c` times another is a mixture in which the other has weight `c`. -/
theorem Law.exists_eq_mixture {c : ℝ} (nonneg : 0 ≤ c) (h : ∀ a, c * ν.mass a ≤ μ.mass a) :
    ∃ ρ : Law α, μ = (coin c).bind fun b => if b then ν else ρ := by
  classical
  have hμ := Finset.subset_union_left (s₁ := μ.support) (s₂ := ν.support)
  have hν := Finset.subset_union_right (s₁ := μ.support) (s₂ := ν.support)
  have le : c ≤ 1 := by
    simpa using ex_le_ex_of_mass_mul_le (μ := ν) (ν := μ) (φ := fun _ =>
        c) (ψ := fun _ => 1) fun a => by linarith [h a]
  rcases le.eq_or_lt with rfl | lt
  · exact ⟨ν, by
      simpa using close_zero_iff.1 (close_of_mass_le le_rfl fun a _ => by simpa using h a)⟩
  have pos := sub_pos.2 lt
  refine ⟨ofFinset (μ.support ∪ ν.support) (fun a => (μ.mass a - c * ν.mass a) / (1 - c))
    (fun a _ => div_nonneg (sub_nonneg.2 (h a)) pos.le) ?_, ext' fun φ => ?_⟩
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, μ.sum_mass_of_subset hμ,
      ν.sum_mass_of_subset hν,
      mul_one, div_self pos.ne']
  · rw [ex_bind, ex_coin nonneg le, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, ex_ofFinset,
      μ.ex_eq_sum_of_subset hμ,
      ν.ex_eq_sum_of_subset hν, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc (1 - c), mul_div_cancel₀ _ pos.ne']
    ring

/-! ## Couplings -/

/-- The mass that two laws have in common. -/
theorem sum_min_mass {s : Finset α} (hμ : μ.support ⊆ s) (hν : ν.support ⊆ s) :
    ∑ a ∈ s, min (μ.mass a) (ν.mass a) = 1 - statDist μ ν := by
  have one (x y : ℝ) : |x - y| = x + y - 2 * min x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp only [statDist_eq_half_sum_of_subset hμ hν, one, Finset.sum_sub_distrib,
      Finset.sum_add_distrib,
    ← Finset.mul_sum, μ.sum_mass_of_subset hμ, ν.sum_mass_of_subset hν]
  ring

theorem Law.IsCoupling.close {π : Law (α × α)} (h : π.IsCoupling μ ν) : Close (π.pr fun w =>
    w.1 ≠ w.2) μ ν := by
  obtain ⟨rfl, rfl⟩ := h
  exact close_map_map π _ _

/-- **The optimal coupling.** The two samples differ with probability equal to the statistical
distance. -/
theorem exists_optimal_coupling (μ ν : Law α) :
    ∃ π : Law (α × α), π.IsCoupling μ ν ∧ (π.pr fun w => w.1 ≠ w.2) = statDist μ ν := by
  classical
  suffices ∃ π : Law (α × α), π.IsCoupling μ ν ∧ (π.pr fun w => w.1 ≠ w.2) ≤ statDist μ ν from
    this.imp fun π h => ⟨h.1, le_antisymm h.2 h.1.close.statDist_le⟩
  rcases (statDist_le_one μ ν).eq_or_lt with far | lt
  · exact ⟨μ.prod ν, ⟨μ.prod_map_fst ν, μ.prod_map_snd ν⟩, far ▸ Law.pr_le_one _ _⟩
  have pos := sub_pos.2 lt
  have min_nonneg (a : α) := le_min (μ.mass_nonneg a) (ν.mass_nonneg a)
  let common : Law α := .ofFinset (μ.support ∪ ν.support) (fun a =>
      min (μ.mass a) (ν.mass a) / (1 - statDist μ ν))
    (fun a _ => div_nonneg (min_nonneg a) pos.le)
    (by
        rw [← Finset.sum_div, sum_min_mass Finset.subset_union_left Finset.subset_union_right,
        div_self pos.ne'])
  have le (a : α) : (1 - statDist μ ν) * common.mass a ≤ min (μ.mass a) (ν.mass a) := by
    rw [Law.mass_ofFinset]
    split_ifs
    · exact (mul_div_cancel₀ _ pos.ne').le
    · exact (mul_zero _).trans_le (min_nonneg a)
  obtain ⟨μ', hμ⟩ := Law.exists_eq_mixture pos.le fun a => (le a).trans (min_le_left _ _)
  obtain ⟨ν', hν⟩ := Law.exists_eq_mixture pos.le fun a => (le a).trans (min_le_right _ _)
  refine ⟨(coin (1 - statDist μ ν)).bind fun b =>
      if b then common.map fun a => (a, a) else μ'.prod ν', ⟨?_, ?_⟩, ?_⟩
  · exact ((Law.bind_map ..).trans (Law.bind_congr _ fun b => by cases b <;> simp)).trans hμ.symm
  · exact ((Law.bind_map ..).trans (Law.bind_congr _ fun b => by cases b <;> simp)).trans hν.symm
  · rw [Law.pr_bind, ex_coin pos.le (sub_le_self _ (statDist_nonneg μ ν))]
    simpa using mul_le_of_le_one_right (statDist_nonneg μ ν) ((μ'.prod ν').pr_le_one fun w =>
        w.1 ≠ w.2)

/-- The gluing lemma: two experiments in which `X` and `Y` have one law can be run together so that
`X = Y`. -/
theorem Law.exists_coupling_of_map_eq {ρ : Law β} {X : α → γ} {Y : β → γ} (h : μ.map X = ρ.map Y) :
    ∃ π : Law (α × β), π.IsCoupling μ ρ ∧ ∀ w ∈ π.support, X w.1 = Y w.2 := by
  refine ⟨μ.bind fun a => (ρ.cond (Y · = X a)).map (a, ·), ⟨by simp, ?_⟩, fun w hw => ?_⟩
  · exact (congrArg (fun σ : Law γ => σ.bind fun c => ρ.cond (Y · = c)) h).trans (ρ.map_bind_cond Y)
  · obtain ⟨a, ha, hw⟩ := mem_support_bind.1 hw
    obtain ⟨b, hb, rfl⟩ := mem_support_map.1 hw
    have pos : 0 < (ρ.map Y).mass (X a) := h ▸ pr_fiber_pos X ha
    exact ((mem_support_cond (μ := ρ) pos).1 hb).2.symm

/-! ## Exact distances -/

theorem statDist_map_of_injective (μ ν : Law α) {f : α → β} (h : Function.Injective f) :
    statDist (μ.map f) (ν.map f) = statDist μ ν := by
  simp only [statDist_eq_pr_sub_pr, Law.pr_map, Law.mass_map_of_injective _ h]

/-- When the first step of two experiments is the same and is shown, their distance is the mean
distance. -/
theorem statDist_bind_pair (ρ : Law β) (f g : β → Law α) :
    statDist (ρ.bind fun b => (f b).map (b, ·)) (ρ.bind fun b => (g b).map (b, ·)) =
      ρ.ex fun b => statDist (f b) (g b) := by
  refine le_antisymm (Close.bind_ex ρ fun b => (close_statDist _ _).map _).statDist_le ?_
  refine le_of_eq_of_le ?_ (abs_le.1 (close_statDist _ _ fun w : β × α =>
      (g w.1).mass w.2 < (f w.1).mass w.2)).2
  simp only [statDist_eq_pr_sub_pr, Law.ex_sub, Law.pr_bind, Law.pr_map]

theorem statDist_prod_right (ρ : Law β) (μ ν : Law α) : statDist (ρ.prod μ) (ρ.prod ν)
    = statDist μ ν :=
  (statDist_bind_pair ρ (fun _ => μ) fun _ => ν).trans (ρ.ex_const _)

theorem statDist_prod_left (μ ν : Law α) (ρ : Law β) : statDist (μ.prod ρ) (ν.prod ρ)
    = statDist μ ν := by
  rw [← ρ.prod_map_swap μ, ← ρ.prod_map_swap ν, statDist_map_of_injective _ _ Prod.swap_injective,
      statDist_prod_right]

theorem statDist_coin {p q : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    statDist (coin p) (coin q) = |p - q| := by
  simp [statDist_eq_half_sum, mass_coin p0 p1, mass_coin q0 q1, abs_sub_comm q p]

/-- Distance in terms of a density. -/
theorem statDist_eq_of_density {f : α → ℝ} (h : ∀ a, μ.mass a = ν.mass a * f a) :
    statDist μ ν = (ν.ex fun a => |f a - 1|) / 2 := by
  have sub : μ.support ⊆ ν.support := fun a ha =>
      Law.mem_support.2 (left_ne_zero_of_mul (h a ▸ Law.mem_support.1 ha))
  simp only [statDist_eq_half_sum_of_subset sub subset_rfl, ν.ex_eq_sum_support, h, ← mul_sub_one,
      abs_mul,
    abs_of_nonneg (ν.mass_nonneg _)]

end Cslib.CryptoNotes
