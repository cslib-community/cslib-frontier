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
import Mathlib.Algebra.Order.Star.Real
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
theorem Close.symm (h : Close ε μ ν) : Close ε ν μ := fun E => abs_sub_comm (μ.pr E) _ ▸ h E
theorem Close.trans (h : Close ε μ ν) (h' : Close δ ν ρ) : Close (ε + δ) μ ρ :=
  fun E => (abs_sub_le _ _ _).trans (add_le_add (h E) (h' E))
theorem Close.mono (h : Close ε μ ν) (he : ε ≤ δ) : Close δ μ ν := fun E => (h E).trans he
theorem Close.nonneg (h : Close ε μ ν) : 0 ≤ ε := (abs_nonneg _).trans (h fun _ => True)
theorem Close.of_eq (h : μ = ν) (nonneg : 0 ≤ ε) : Close ε μ ν := h ▸ (Close.refl μ).mono nonneg
theorem Close.pr_le (h : Close ε μ ν) (E : α → Prop) : μ.pr E ≤ ν.pr E + ε :=
    by linarith [(abs_le.1 (h E)).2]
/-- A bound in one direction is enough. -/
theorem close_of_pr_le (h : ∀ E, μ.pr E ≤ ν.pr E + ε) : Close ε μ ν := fun E =>
  abs_le.2 ⟨by linarith [h fun a => ¬E a, μ.pr_not E, ν.pr_not E], by linarith [h E]⟩
theorem close_one (μ ν : Law α) : Close 1 μ ν := close_of_pr_le fun E =>
    by linarith [μ.pr_le_one E, ν.pr_nonneg E]
theorem Close.map (h : Close ε μ ν) (f : α → β) : Close ε (μ.map f) (ν.map f) := fun E =>
    h fun a => E (f a)
theorem Close.bind_ex (ρ : Law Ξ) {f g : Ξ → Law α} {e : Ξ → ℝ} (h : ∀ ξ, Close (e ξ) (f ξ) (g ξ)) :
    Close (ρ.ex e) (ρ.bind f) (ρ.bind g) := fun E => ρ.abs_ex_sub_le fun ξ => h ξ E
theorem Close.bind_support (ρ : Law Ξ) {f g : Ξ → Law α} (h : ∀ ξ ∈ ρ.support,
    Close ε (f ξ) (g ξ)) :
    Close ε (ρ.bind f) (ρ.bind g) := close_of_pr_le fun E =>
  (ρ.ex_mono_support fun ξ hξ =>
      (h ξ hξ).pr_le E).trans_eq (by rw [Law.ex_add, Law.ex_const, Law.pr_bind])
theorem Close.bind (ρ : Law Ξ) {f g : Ξ → Law α} (h : ∀ ξ,
    Close ε (f ξ) (g ξ)) : Close ε (ρ.bind f) (ρ.bind g) :=
  .bind_support ρ fun ξ _ => h ξ
/-- Two experiments that are close unless a bad event happens. -/
theorem Close.bind_of_bad (ρ : Law Ξ) {f g : Ξ → Law α} {bad : Ξ → Prop} (nonneg : 0 ≤ ε)
    (h : ∀ ξ, ¬bad ξ → Close ε (f ξ) (g ξ)) : Close (ε + ρ.pr bad) (ρ.bind f) (ρ.bind g) := fun E =>
  (ρ.abs_ex_sub_le fun ξ => le_refl |(f ξ).pr E - (g ξ).pr E|).trans
    (ρ.ex_le_add_pr nonneg (fun _ => close_one _ _ E) fun ξ hξ => h ξ hξ E)
/-- Two experiments that agree unless a bad event happens. -/
theorem Close.of_bad (ρ : Law Ξ) {f g : Ξ → Law α} {bad : Ξ → Prop} (h : ∀ ξ, ¬bad ξ → f ξ = g ξ) :
    Close (ρ.pr bad) (ρ.bind f) (ρ.bind g) :=
  zero_add (ρ.pr bad) ▸ Close.bind_of_bad ρ le_rfl fun ξ hξ => .of_eq (h ξ hξ) le_rfl
/-- The coupling inequality. -/
theorem close_map_map (ρ : Law Ξ) (X Y : Ξ → α) : Close (ρ.pr fun ξ =>
    X ξ ≠ Y ξ) (ρ.map X) (ρ.map Y) :=
  .of_bad ρ fun _ h => congrArg _ (not_not.1 h)

/-- No test with values in `[0, 1]` does better than asking which law makes the outcome more likely.
-/
theorem Law.ex_sub_ex_le_pr_sub_pr (μ ν : Law α) {φ : α → ℝ} (h0 : ∀ a, 0 ≤ φ a) (h1 : ∀ a,
    φ a ≤ 1) :
    μ.ex φ - ν.ex φ ≤ (μ.pr fun a => ν.mass a < μ.mass a) - ν.pr fun a => ν.mass a < μ.mass a := by
  classical
  simp only [Law.pr_eq, μ.ex_eq_sum_of_subset (Finset.subset_union_left (s₂ := ν.support)),
    ν.ex_eq_sum_of_subset (Finset.subset_union_right (s₁ := μ.support)), ← Finset.sum_sub_distrib,
        ← sub_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (h1 a) (sub_nonneg.2 h.le)
  · exact mul_le_mul_of_nonpos_left (h0 a) (sub_nonpos.2 (not_lt.1 h))
theorem Close.abs_ex_sub_le (h : Close ε μ ν) {φ : α → ℝ} (h0 : ∀ a, 0 ≤ φ a) (h1 : ∀ a, φ a ≤ 1) :
    |μ.ex φ - ν.ex φ| ≤ ε :=
  abs_sub_le_iff.2 ⟨(μ.ex_sub_ex_le_pr_sub_pr ν h0 h1).trans (abs_le.1 (h _)).2,
    (ν.ex_sub_ex_le_pr_sub_pr μ h0 h1).trans (abs_le.1 (h.symm _)).2⟩
theorem Close.abs_ex_sub_le_mul (h : Close ε μ ν) {φ : α → ℝ} {l u : ℝ} (hl : ∀ a,
    l ≤ φ a) (hu : ∀ a, φ a ≤ u) :
    |μ.ex φ - ν.ex φ| ≤ (u - l) * ε := by
  rcases (μ.nonempty.elim fun a => (hl a).trans (hu a) : l ≤ u).eq_or_lt with rfl | lt
  · obtain rfl : φ = fun _ => l := funext fun a => le_antisymm (hu a) (hl a)
    simp
  have pos := sub_pos.2 lt
  have := h.abs_ex_sub_le (φ := fun a =>
      (φ a - l) / (u - l)) (fun a => div_nonneg (sub_nonneg.2 (hl a)) pos.le)
    fun a => (div_le_one pos).2 (sub_le_sub_right (hu a) l)
  simp only [Law.ex_div_const, Law.ex_sub, Law.ex_const] at this
  rwa [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos pos, div_le_iff₀' pos] at this
/-- Randomized processing does not increase the distance. -/
theorem Close.bind_left (h : Close ε μ ν) (f : α → Law β) : Close ε (μ.bind f) (ν.bind f) :=
  fun E => h.abs_ex_sub_le (fun a => (f a).pr_nonneg E) fun a => (f a).pr_le_one E
theorem Close.bind_bind (h : Close ε μ ν) {f g : α → Law β} (h' : ∀ a, Close δ (f a) (g a)) :
    Close (ε + δ) (μ.bind f) (ν.bind g) := (h.bind_left f).trans (.bind ν h')
theorem Close.prod (h : Close ε μ ν) {μ' ν' : Law β} (h' : Close δ μ' ν') : Close (ε
    + δ) (μ.prod μ') (ν.prod ν') :=
  h.bind_bind fun _ => h'.map _
/-- The hybrid argument. -/
theorem Close.hybrid (H : ℕ → Law α) {e : ℕ → ℝ} {n : ℕ} (h : ∀ i < n,
    Close (e i) (H i) (H (i + 1))) :
    Close (∑ i ∈ Finset.range n, e i) (H 0) (H n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
      exact Finset.sum_range_succ e n ▸ (ih fun i hi => h i (by omega)).trans (h n (by omega))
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
theorem Close.iid (h : Close ε μ ν) (ι : Type*) [Fintype ι] : Close (Fintype.card ι
    * ε) (μ.iid ι) (ν.iid ι) := by
  simpa using Close.pi fun _ : ι => h
/-- Conditioning on an event moves a law by at most the probability that the event fails. -/
theorem close_cond (μ : Law α) (E : α → Prop) : Close (μ.pr fun a =>
    ¬E a) μ (μ.cond E) := close_of_pr_le fun F => by
  have := μ.pr_le_add (E := F) (F := fun a => E a ∧ F a) (G := fun a => ¬E a) fun a => by tauto
  rw [← Law.pr_mul_pr_cond] at this
  linarith [mul_le_of_le_one_left ((μ.cond E).pr_nonneg F) (μ.pr_le_one E)]

/-! ## The distance as a number -/

theorem close_statDist (μ ν : Law α) : Close (statDist μ ν) μ ν :=
  le_ciSup (f := fun E => |μ.pr E - ν.pr E|) ⟨1, by rintro _ ⟨E, rfl⟩; exact close_one μ ν E⟩
theorem Close.statDist_le (h : Close ε μ ν) : statDist μ ν ≤ ε := ciSup_le h
theorem statDist_le_iff : statDist μ ν ≤ ε ↔ Close ε μ ν := ⟨(close_statDist μ ν).mono,
    Close.statDist_le⟩
theorem statDist_nonneg (μ ν : Law α) : 0 ≤ statDist μ ν := (close_statDist μ ν).nonneg
attribute [positivity_lemma] statDist_nonneg
theorem statDist_le_one (μ ν : Law α) : statDist μ ν ≤ 1 := (close_one μ ν).statDist_le
@[simp] theorem statDist_self (μ : Law α) : statDist μ μ = 0 :=
    le_antisymm (Close.refl μ).statDist_le (statDist_nonneg _ _)
theorem statDist_comm (μ ν : Law α) : statDist μ ν = statDist ν μ :=
  le_antisymm (close_statDist ν μ).symm.statDist_le (close_statDist μ ν).symm.statDist_le
theorem statDist_triangle (μ ν ρ : Law α) : statDist μ ρ ≤ statDist μ ν + statDist ν ρ :=
  ((close_statDist μ ν).trans (close_statDist ν ρ)).statDist_le
theorem close_zero_iff : Close 0 μ ν ↔ μ = ν :=
  ⟨fun h => Law.ext_pr fun _ => sub_eq_zero.1 (abs_nonpos_iff.1 (h _)), fun h => .of_eq h le_rfl⟩
theorem statDist_eq_zero_iff : statDist μ ν = 0 ↔ μ = ν :=
  ⟨fun h => close_zero_iff.1 (statDist_le_iff.1 h.le), fun h => h ▸ statDist_self μ⟩
theorem statDist_map_le (μ ν : Law α) (f : α → β) : statDist (μ.map f) (ν.map f) ≤ statDist μ ν :=
  ((close_statDist μ ν).map f).statDist_le
theorem statDist_bind_le (μ ν : Law α) (f : α → Law β) : statDist (μ.bind f) (ν.bind f)
    ≤ statDist μ ν :=
  ((close_statDist μ ν).bind_left f).statDist_le
theorem statDist_bind_le_ex (ρ : Law Ξ) (f g : Ξ → Law α) :
    statDist (ρ.bind f) (ρ.bind g) ≤ ρ.ex fun ξ => statDist (f ξ) (g ξ) :=
  (Close.bind_ex ρ fun _ => close_statDist _ _).statDist_le
/-- The best test asks which law makes the outcome more likely. -/
theorem statDist_eq_pr_sub_pr (μ ν : Law α) :
    statDist μ ν = (μ.pr fun a => ν.mass a < μ.mass a) - ν.pr fun a => ν.mass a < μ.mass a :=
  le_antisymm (close_of_pr_le fun _ => sub_le_iff_le_add'.1 (μ.ex_sub_ex_le_pr_sub_pr ν
    (fun _ => by split_ifs <;> norm_num) fun _ => by split_ifs <;> norm_num)).statDist_le
    (abs_le.1 (close_statDist μ ν _)).2
/-- Statistical distance is half the `ℓ¹` distance. -/
theorem statDist_eq_half_sum_of_subset {s : Finset α} (hμ : μ.support ⊆ s) (hν : ν.support ⊆ s) :
    statDist μ ν = (∑ a ∈ s, |μ.mass a - ν.mass a|) / 2 := by
  classical
  have one (a : α) : |μ.mass a - ν.mass a| = 2 * (μ.mass a * (if ν.mass a
      < μ.mass a then 1 else 0) -
      ν.mass a * (if ν.mass a < μ.mass a then 1 else 0)) - (μ.mass a - ν.mass a) := by
    split_ifs with h
    · rw [abs_of_pos (sub_pos.2 h)]; ring
    · rw [abs_of_nonpos (sub_nonpos.2 (not_lt.1 h))]; ring
  rw [statDist_eq_pr_sub_pr, Law.pr_eq, Law.pr_eq, μ.ex_eq_sum_of_subset hμ,
      ν.ex_eq_sum_of_subset hν]
  simp only [one, Finset.sum_sub_distrib, ← Finset.mul_sum, μ.sum_mass_of_subset hμ,
      ν.sum_mass_of_subset hν]
  ring
theorem statDist_eq_half_sum [Fintype α] (μ ν : Law α) : statDist μ ν = (∑ a,
    |μ.mass a - ν.mass a|) / 2 :=
  statDist_eq_half_sum_of_subset (Finset.subset_univ _) (Finset.subset_univ _)
theorem close_of_sum_abs [Fintype α] (h : ∑ a,
    |μ.pr (· = a) - ν.pr (· = a)| ≤ 2 * ε) : Close ε μ ν :=
  statDist_le_iff.1 ((statDist_eq_half_sum μ ν).trans_le ((div_le_iff₀' two_pos).2 h))

end Cslib.CryptoNotes
