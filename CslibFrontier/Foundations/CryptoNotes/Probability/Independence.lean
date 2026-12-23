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
theorem Indep.ex_mul (h : μ.Indep X Y) (f : α → ℝ) (g : β → ℝ) :
    (μ.ex fun ω => f (X ω) * g (Y ω)) = (μ.ex fun ω => f (X ω)) * μ.ex fun ω => g (Y ω) := by
  simp only [h.ex_eq fun a b => f a * g b, ex_const_mul, ex_mul_const]
theorem Indep.pr_and (h : μ.Indep X Y) (E : α → Prop) (F : β → Prop) :
    (μ.pr fun ω => E (X ω) ∧ F (Y ω)) = (μ.pr fun ω => E (X ω)) * μ.pr fun ω => F (Y ω) :=
  (congrArg (fun ρ : Law (α × β) => ρ.pr fun w => E w.1 ∧ F w.2) h).trans (pr_prod_and _ _ E F)
theorem indep_iff : μ.Indep X Y ↔ ∀ a b, (μ.pr fun ω =>
    X ω = a ∧ Y ω = b) = μ.pr (X · = a) * μ.pr (Y · = b) :=
  ⟨fun h a b => h.pr_and (· = a) (· = b), fun h => ext_mass fun w => by
    simp only [mass_prod, mass_map, ← h, Prod.ext_iff]⟩
theorem Indep.symm (h : μ.Indep X Y) : μ.Indep Y X :=
  (congrArg (fun ρ : Law (α × β) => ρ.map Prod.swap) h).trans (prod_map_swap _ _)
theorem Indep.comp (h : μ.Indep X Y) (f : α → γ) (g : β → δ) : μ.Indep (fun ω =>
    f (X ω)) fun ω => g (Y ω) :=
  congrArg (fun ρ : Law (α × β) => ρ.map fun w => (f w.1, g w.2)) h
theorem indep_map_iff {ρ : Law Ω'} {f : Ω' → Ω} :
    (ρ.map f).Indep X Y ↔ ρ.Indep (fun ω => X (f ω)) fun ω => Y (f ω) := Iff.rfl
theorem indep_const (μ : Law Ω) (X : Ω → α) (b : β) : μ.Indep X fun _ => b := by
  rw [Indep, Law.map_const]
  rfl
theorem indep_fst_snd (μ : Law α) (ν : Law β) : (μ.prod ν).Indep Prod.fst Prod.snd := by
  rw [Indep, prod_map_fst, prod_map_snd]
  rfl
theorem indep_of_map_eq_prod {ν : Law α} {ρ : Law β} (h : (μ.map fun ω =>
    (X ω, Y ω)) = ν.prod ρ) : μ.Indep X Y :=
  indep_map_iff.1 (h ▸ indep_fst_snd ν ρ : (μ.map fun ω => (X ω, Y ω)).Indep Prod.fst Prod.snd)
/-- Conditioning on an event about `Y` does not change the law of an independent `X`. -/
theorem Indep.map_cond (h : μ.Indep X Y) (F : β → Prop) : (μ.cond fun ω =>
    F (Y ω)).map X = μ.map X := by
  rcases (μ.pr_nonneg fun ω => F (Y ω)).eq_or_lt with zero | pos
  · rw [cond_of_pr_eq_zero zero.symm]
  · exact ext_pr fun a =>
      by rw [pr_map, pr_map, pr_cond pos, h.symm.pr_and F (· = a), mul_div_cancel_left₀ _ pos.ne']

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
theorem CondIndep.symm (h : μ.CondIndep X Y Z) : μ.CondIndep Y X Z := fun z pos => (h z pos).symm
theorem CondIndep.comp {α' β' : Type*} (h : μ.CondIndep X Y Z) (f : α → α') (g : β → β') :
    μ.CondIndep (fun ω => f (X ω)) (fun ω => g (Y ω)) Z := fun z pos => (h z pos).comp f g

/-! ## Families -/

variable {A B : ι → Type*} [Finite ι] {W : ∀ i, Ω → A i}

theorem mutuallyIndep_pi (ν : ∀ i, Law (A i)) : (pi ν).MutuallyIndep fun i x => x i := by
  simp only [MutuallyIndep, pi_map_apply]
  rfl
theorem mutuallyIndep_of_map_eq_pi {ν : ∀ i, Law (A i)} (h : (μ.map fun ω i =>
    W i ω) = pi ν) : μ.MutuallyIndep W :=
  (h ▸ mutuallyIndep_pi ν : (μ.map fun ω i => W i ω).MutuallyIndep fun i x => x i)
/-- Functions of disjoint sets of independent coordinates are independent. -/
theorem indep_pi_of_disjoint (ν : ∀ i, Law (A i)) (S : ι → Prop) {f : (∀ i, A i) → α} {g : (∀ i,
    A i) → β}
    (hf : ∀ x y, (∀ i, S i → x i = y i) → f x = f y) (hg : ∀ x y, (∀ i,
        ¬S i → x i = y i) → g x = g y) :
    (pi ν).Indep f g := by
  classical
  refine Indep.symm (ext' fun φ => ?_)
  conv_lhs => rw [← pi_resample ν S]
  simp only [ex_map, ex_bind, ex_prod]
  refine ex_congr _ fun x => ex_congr _ fun y => ?_
  rw [hf (fun i => if S i then y i else x i) y fun i hi => ite_eq_left hi,
    hg (fun i => if S i then y i else x i) x fun i hi => ite_eq_right hi]
theorem MutuallyIndep.ex_eq (h : μ.MutuallyIndep W) (φ : (∀ i, A i) → ℝ) :
    (μ.ex fun ω =>
        φ fun i => W i ω) = (pi fun i => μ.map (W i)).ex φ := congrArg (fun ρ : Law _ => ρ.ex φ) h
theorem MutuallyIndep.pr_eq (h : μ.MutuallyIndep W) (E : (∀ i, A i) → Prop) :
    (μ.pr fun ω =>
        E fun i => W i ω) = (pi fun i => μ.map (W i)).pr E := congrArg (fun ρ : Law _ => ρ.pr E) h
theorem MutuallyIndep.comp (h : μ.MutuallyIndep W) (f : ∀ i, A i → B i) : μ.MutuallyIndep fun i ω =>
    f i (W i ω) :=
  (congrArg (fun ρ : Law (∀ i, A i) => ρ.map fun x i => f i (x i)) h).trans (pi_map _ f).symm
theorem MutuallyIndep.precomp [Finite κ] (h : μ.MutuallyIndep W) {e : κ
    → ι} (he : Function.Injective e) :
    μ.MutuallyIndep fun k => W (e k) :=
  (congrArg (fun ρ : Law (∀ i, A i) => ρ.map fun x k => x (e k)) h).trans (pi_map_comp _ he)
theorem MutuallyIndep.ex_prod (h : μ.MutuallyIndep W) (S : Finset ι) (φ : ∀ i, A i → ℝ) :
    (μ.ex fun ω => ∏ i ∈ S, φ i (W i ω)) = ∏ i ∈ S, μ.ex fun ω => φ i (W i ω) :=
  (h.ex_eq fun x => ∏ i ∈ S, φ i (x i)).trans (ex_pi_prod_finset _ S φ)
theorem MutuallyIndep.pr_forall_mem (h : μ.MutuallyIndep W) (S : Finset ι) (E : ∀ i, A i → Prop) :
    (μ.pr fun ω => ∀ i ∈ S, E i (W i ω)) = ∏ i ∈ S, μ.pr fun ω => E i (W i ω) :=
  (h.pr_eq fun x => ∀ i ∈ S, E i (x i)).trans (pr_pi_forall_mem _ S E)
theorem MutuallyIndep.indep (h : μ.MutuallyIndep W) {i j : ι} (ne : i ≠ j) : μ.Indep (W i) (W j) :=
    by
  have := indep_pi_of_disjoint (fun i =>
      μ.map (W i)) (· = i) (f := fun x => x i) (g := fun x => x j)
    (fun _ _ e => e i rfl) fun _ _ e => e j ne.symm
  rw [← h] at this
  exact this

omit [Finite ι] in
theorem KWiseUniform.mono [Finite α] [Nonempty α] {ν : Law (ι
    → α)} {k l : ℕ} (h : ν.KWiseUniform k) (le : l ≤ k) :
    ν.KWiseUniform l := fun S hS => h S (hS.trans le)
theorem kWiseUniform_unif [Finite α] [Nonempty α] (k : ℕ) : (unif (ι → α)).KWiseUniform k :=
    fun S _ => by
  rw [unif_fun, unif_fun]
  exact pi_map_comp _ Subtype.val_injective
/-- A function of at most `k` coordinates cannot tell a `k`-wise uniform family from a uniform one.
-/
theorem KWiseUniform.map_eq_law [Finite α] [Nonempty α] {ν : Law (ι
    → α)} {k : ℕ} (h : ν.KWiseUniform k) {S : Finset ι}
    (hS : S.card ≤ k) {f : (ι → α) → β} (hf : ∀ x y, (∀ i ∈ S,
        x i = y i) → f x = f y) : ν.map f = law f := by
  classical
  let g (y : S → α) : β := f fun i => if hi : i ∈ S then y ⟨i, hi⟩ else Classical.arbitrary α
  rw [show f = fun x => g fun i => x i from funext fun x => hf _ _ fun i hi => by simp [hi]]
  exact congrArg (fun ρ : Law (S → α) => ρ.map g) ((h S hS).trans (kWiseUniform_unif k S hS).symm)

end Law

end Cslib.CryptoNotes
