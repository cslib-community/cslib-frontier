/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Expectation
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Events: complements, the union bound and Markov's inequality

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes



namespace Law

variable {α β ι : Type*}

theorem pr_congr (μ : Law α) {E F : α → Prop} (h : ∀ a, E a ↔ F a) : μ.pr E = μ.pr F :=
  congrArg μ.pr (funext fun a => propext (h a))
@[simp] theorem pr_true (μ : Law α) : (μ.pr fun _ => True) = 1 := by simp [pr]
@[simp] theorem pr_false (μ : Law α) : (μ.pr fun _ => False) = 0 := by simp [pr]
theorem pr_mono_support (μ : Law α) {E F : α → Prop} (h : ∀ a ∈ μ.support,
    E a → F a) : μ.pr E ≤ μ.pr F :=
  μ.ex_mono_support fun a ha => by
    by_cases hE : E a
    · rw [ite_eq_left hE, ite_eq_left (h a ha hE)]
    · rw [ite_eq_right hE]
      split_ifs <;> norm_num
theorem pr_congr_support (μ : Law α) {E F : α → Prop} (h : ∀ a ∈ μ.support,
    E a ↔ F a) : μ.pr E = μ.pr F :=
  le_antisymm (μ.pr_mono_support fun a ha => (h a ha).1) (μ.pr_mono_support fun a ha => (h a ha).2)
theorem pr_mono (μ : Law α) {E E' : α → Prop} (h : ∀ a, E a → E' a) : μ.pr E ≤ μ.pr E' :=
  μ.pr_mono_support fun a _ => h a
theorem pr_nonneg (μ : Law α) (E : α → Prop) : 0 ≤ μ.pr E := μ.pr_false ▸ μ.pr_mono fun _ =>
    False.elim
theorem pr_le_one (μ : Law α) (E : α → Prop) : μ.pr E ≤ 1 := μ.pr_true ▸ μ.pr_mono fun _ _ =>
    trivial
theorem mass_le_one (μ : Law α) (a : α) : μ.mass a ≤ 1 := μ.pr_le_one _
theorem mass_le_pr (μ : Law α) {E : α → Prop} {a : α} (h : E a) : μ.mass a ≤ μ.pr E :=
    μ.pr_mono fun _ e => e ▸ h

attribute [positivity_lemma] pr_nonneg mass_nonneg variance_nonneg

theorem pr_and_add_pr_and_not (μ : Law α) (E F : α → Prop) :
    ((μ.pr fun a => E a ∧ F a) + μ.pr fun a => E a ∧ ¬F a) = μ.pr E := by
  simp only [pr, ← ex_add]
  exact μ.ex_congr fun a => by by_cases h : E a <;> by_cases h' : F a <;> simp [h, h']
theorem pr_or_add_pr_and (μ : Law α) (E F : α → Prop) :
    ((μ.pr fun a => E a ∨ F a) + μ.pr fun a => E a ∧ F a) = μ.pr E + μ.pr F := by
  simp only [pr, ← ex_add]
  exact μ.ex_congr fun a => by by_cases h : E a <;> by_cases h' : F a <;> simp [h, h']
theorem pr_not (μ : Law α) (E : α → Prop) : (μ.pr fun a => ¬E a) = 1 - μ.pr E := by
  have h := μ.pr_and_add_pr_and_not (fun _ => True) E
  simp only [true_and, pr_true] at h
  exact eq_sub_of_add_eq' h
theorem pr_or_le (μ : Law α) (E E' : α → Prop) : (μ.pr fun a => E a ∨ E' a) ≤ μ.pr E + μ.pr E' :=
  μ.pr_or_add_pr_and E E' ▸ le_add_of_nonneg_right (μ.pr_nonneg _)
/-- An event that implies one of two others. -/
theorem pr_le_add (μ : Law α) {E F G : α → Prop} (h : ∀ a,
    E a → F a ∨ G a) : μ.pr E ≤ μ.pr F + μ.pr G :=
  (μ.pr_mono h).trans (μ.pr_or_le F G)
theorem le_pr_and (μ : Law α) (E F : α → Prop) : μ.pr E + μ.pr F - 1 ≤ μ.pr fun a => E a ∧ F a := by
  linarith [μ.pr_or_add_pr_and E F, μ.pr_le_one fun a => E a ∨ F a]

theorem pr_eq_zero_iff {μ : Law α} {E : α → Prop} : μ.pr E = 0 ↔ ∀ a ∈ μ.support, ¬E a :=
  ⟨fun h _ ha hE => ((mass_pos ha).trans_le (μ.mass_le_pr hE)).ne' h,
    fun h => le_antisymm ((μ.pr_mono_support h).trans_eq μ.pr_false) (μ.pr_nonneg E)⟩
theorem pr_eq_one_iff {μ : Law α} {E : α → Prop} : μ.pr E = 1 ↔ ∀ a ∈ μ.support, E a := by
  rw [eq_comm, ← sub_eq_zero, ← pr_not, pr_eq_zero_iff]
  simp only [not_not]
theorem pr_pos_iff {μ : Law α} {E : α → Prop} : 0 < μ.pr E ↔ ∃ a ∈ μ.support, E a := by
  refine ⟨fun h => ?_, fun ⟨a, ha, hE⟩ => (mass_pos ha).trans_le (μ.mass_le_pr hE)⟩
  by_contra none
  exact h.ne' (pr_eq_zero_iff.2 fun a ha hE => none ⟨a, ha, hE⟩)
theorem pr_eq_zero (μ : Law α) {E : α → Prop} (h : ∀ a, ¬E a) : μ.pr E = 0 :=
    pr_eq_zero_iff.2 fun a _ => h a
theorem pr_eq_one (μ : Law α) {E : α → Prop} (h : ∀ a, E a) : μ.pr E = 1 :=
    pr_eq_one_iff.2 fun a _ => h a
theorem pr_or_of_disjoint (μ : Law α) {E F : α → Prop} (h : ∀ a, E a → ¬F a) :
    (μ.pr fun a => E a ∨ F a) = μ.pr E + μ.pr F := by
  rw [← pr_or_add_pr_and, μ.pr_eq_zero (E := fun a => E a ∧ F a) fun a e => h a e.1 e.2, add_zero]
/-- The probabilistic method. -/
theorem exists_of_pr_pos (μ : Law α) {E : α → Prop} (h : 0 < μ.pr E) : ∃ a, E a :=
    (pr_pos_iff.1 h).imp fun _ h => h.2
theorem exists_of_pr_lt (μ : Law α) {E F : α → Prop} (h : μ.pr F < μ.pr E) : ∃ a ∈ μ.support,
    E a ∧ ¬F a := by
  by_contra none
  exact not_le.2 h (μ.pr_mono_support fun a ha hE => not_not.1 fun hF => none ⟨a, ha, hE, hF⟩)
theorem exists_not_of_pr_lt_one (μ : Law α) {E : α → Prop} (h : μ.pr E < 1) : ∃ a ∈ μ.support,
    ¬E a :=
  pr_pos_iff.1 (μ.pr_not E ▸ sub_pos.2 h)

@[simp] theorem mem_support_map {μ : Law α} {f : α → β} {b : β} : b ∈ (μ.map f).support
    ↔ ∃ a ∈ μ.support, f a = b := by
  rw [mem_support_iff_pos, mass_map, pr_pos_iff]
@[simp] theorem mem_support_bind {μ : Law α} {f : α → Law β} {b : β} :
    b ∈ (μ.bind f).support ↔ ∃ a ∈ μ.support, b ∈ (f a).support := by
  simp only [mem_support (a := b), mass_bind, ne_eq, μ.ex_eq_zero_iff fun a =>
      (f a).mass_nonneg b, not_forall,
    exists_prop]
@[simp] theorem support_pure (a : α) : (Law.pure a).support = {a} := by
  classical
  ext b
  simp [mem_support, mass_pure, @eq_comm _ a]

/-! ## Sums -/

theorem pr_eq_sum_support (μ : Law α) (E : α → Prop) [DecidablePred E] : μ.pr E
    = ∑ a ∈ μ.support.filter E, μ.mass a := by
  simp only [pr_eq, ex_eq_sum_support, Finset.sum_filter, mul_ite, mul_one, mul_zero]
theorem pr_eq_sum [Fintype α] (μ : Law α) (E : α → Prop) [DecidablePred E] :
    μ.pr E = ∑ a ∈ Finset.univ.filter E, μ.mass a := by
  simp only [pr_eq, ex_eq_sum_mass, Finset.sum_filter, mul_ite, mul_one, mul_zero]
theorem pr_mem (μ : Law α) (s : Finset α) : μ.pr (· ∈ s) = ∑ a ∈ s, μ.mass a := by
  classical
  simp only [mass, pr_eq, ← ex_sum, Finset.sum_ite_eq]
/-- An event, split according to the value of a statistic. -/
theorem pr_eq_sum_fiber [Fintype β] (μ : Law α) (E : α → Prop) (X : α → β) :
    μ.pr E = ∑ b, μ.pr fun a => X a = b ∧ E a := by
  classical
  simp only [pr_eq, ← ex_sum]
  exact μ.ex_congr fun a => by by_cases h : E a <;> simp [h]
theorem ex_ite (μ : Law α) (E : α → Prop) [DecidablePred E] (x y : ℝ) :
    (μ.ex fun a => if E a then x else y) = μ.pr E * x + (1 - μ.pr E) * y := by
  rw [← pr_not, pr_eq, pr_eq, ← ex_mul_const, ← ex_mul_const, ← ex_add]
  exact μ.ex_congr fun a => by by_cases h : E a <;> simp [h]
/-- The expected number of events that happen. -/
theorem ex_card_filter (μ : Law α) (s : Finset ι) (E : ι → α → Prop) [∀ i a, Decidable (E i a)] :
    (μ.ex fun a => ((s.filter fun i => E i a).card : ℝ)) = ∑ i ∈ s, μ.pr (E i) := by
  simp only [pr_eq, ← ex_sum, Finset.sum_boole]

/-! ## Markov's inequality and the union bound -/

theorem pr_le_ex (μ : Law α) {E : α → Prop} {φ : α → ℝ} (h0 : ∀ a, 0 ≤ φ a) (h1 : ∀ a,
    E a → 1 ≤ φ a) :
    μ.pr E ≤ μ.ex φ :=
  μ.ex_mono fun a => by split_ifs with h; exacts [h1 a h, h0 a]
/-- Markov's inequality. -/
theorem pr_ge_le (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) {c : ℝ} (hc : 0 < c) :
    (μ.pr fun a => c ≤ φ a) ≤ μ.ex φ / c :=
  μ.ex_div_const φ c ▸ μ.pr_le_ex (fun a => div_nonneg (h a) hc.le) fun _ ha => (one_le_div hc).2 ha
theorem pr_gt_le (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) {c : ℝ} (hc : 0 < c) :
    (μ.pr fun a => c < φ a) ≤ μ.ex φ / c :=
  (μ.pr_mono fun _ => le_of_lt).trans (μ.pr_ge_le h hc)
/-- A variable that is at most 1, and at most `c` outside a bad event. -/
theorem ex_le_add_pr (μ : Law α) {φ : α → ℝ} {bad : α → Prop} {c : ℝ} (nonneg : 0 ≤ c)
    (one : ∀ a, φ a ≤ 1) (h : ∀ a, ¬bad a → φ a ≤ c) : μ.ex φ ≤ c + μ.pr bad := by
  rw [pr, ← μ.ex_const c, ← ex_add]
  exact μ.ex_mono fun a => by split_ifs with hb; exacts [by linarith [one a], by linarith [h a hb]]
/-- Markov's inequality from above: a variable bounded by `M` is often not far below its mean. -/
theorem ex_sub_le_mul_pr_gt (μ : Law α) {φ : α → ℝ} {M : ℝ} (h : ∀ a, φ a ≤ M) (c : ℝ) :
    μ.ex φ - c ≤ (M - c) * μ.pr fun a => c < φ a := by
  classical
  have := μ.ex_mono (φ := φ) (ψ := fun a => if c < φ a then M else c) fun a => by
    split_ifs with hc; exacts [h a, not_lt.1 hc]
  rw [ex_ite] at this
  linarith
/-- The union bound. -/
theorem pr_exists_mem_le (μ : Law α) (s : Finset ι) (E : ι → α → Prop) :
    (μ.pr fun a => ∃ i ∈ s, E i a) ≤ ∑ i ∈ s, μ.pr (E i) := by
  classical
  rw [← ex_card_filter]
  exact μ.pr_le_ex (fun _ => Nat.cast_nonneg _) fun a ⟨i, hi, h⟩ =>
    Nat.one_le_cast.2 (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, h⟩⟩)
theorem pr_exists_mem_le_card_mul (μ : Law α) (s : Finset ι) {E : ι → α
    → Prop} {p : ℝ} (h : ∀ i ∈ s, μ.pr (E i) ≤ p) :
    (μ.pr fun a => ∃ i ∈ s, E i a) ≤ s.card * p :=
  (μ.pr_exists_mem_le s E).trans ((Finset.sum_le_card_nsmul _ _ p h).trans_eq (nsmul_eq_mul _ _))
theorem pr_exists_le [Fintype ι] (μ : Law α) (E : ι → α → Prop) : (μ.pr fun a =>
    ∃ i, E i a) ≤ ∑ i, μ.pr (E i) := by
  simpa using μ.pr_exists_mem_le Finset.univ E
theorem pr_exists_le_card_mul_const [Fintype ι] (μ : Law α) {E : ι → α → Prop} {p : ℝ} (h : ∀ i,
    μ.pr (E i) ≤ p) :
    (μ.pr fun a => ∃ i, E i a) ≤ Fintype.card ι * p := by
  simpa using μ.pr_exists_mem_le_card_mul Finset.univ fun i _ => h i
/-- If the probabilities of some events sum to less than one, some outcome avoids them all. -/
theorem exists_forall_not [Fintype ι] (μ : Law α) {E : ι → α → Prop} (h : ∑ i,
    μ.pr (E i) < 1) : ∃ ω, ∀ i, ¬E i ω :=
  (μ.exists_not_of_pr_lt_one ((μ.pr_exists_le E).trans_lt h)).imp fun _ h => not_exists.1 h.2

end Law

end Cslib.CryptoNotes
