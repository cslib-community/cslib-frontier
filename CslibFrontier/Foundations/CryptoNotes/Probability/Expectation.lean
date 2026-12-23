/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The rules for expectations and probabilities

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes



namespace Law

variable {α β γ ι : Type*}

/-! ## Linearity -/

@[ext] theorem ext' {μ ν : Law α} (h : ∀ φ, μ.ex φ = ν.ex φ) : μ = ν := by
  obtain ⟨μ, _⟩ := μ
  obtain ⟨ν, _⟩ := ν
  obtain rfl : μ = ν := funext h
  rfl

theorem ex_congr (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a, φ a = ψ a) : μ.ex φ = μ.ex ψ :=
    congrArg μ.ex (funext h)
theorem ex_congr_support (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a ∈ μ.support,
    φ a = ψ a) : μ.ex φ = μ.ex ψ := by
  simp only [ex_eq_sum_support]
  exact Finset.sum_congr rfl fun a ha => by rw [h a ha]
@[simp] theorem ex_const (μ : Law α) (c : ℝ) : (μ.ex fun _ => c) = c := by
  rw [ex_eq_sum_support, ← Finset.sum_mul, sum_support_mass, one_mul]
theorem ex_add (μ : Law α) (φ ψ : α → ℝ) : (μ.ex fun a => φ a + ψ a) = μ.ex φ + μ.ex ψ := by
  simp only [ex_eq_sum_support, mul_add, Finset.sum_add_distrib]
theorem ex_sub (μ : Law α) (φ ψ : α → ℝ) : (μ.ex fun a => φ a - ψ a) = μ.ex φ - μ.ex ψ := by
  simp only [ex_eq_sum_support, mul_sub, Finset.sum_sub_distrib]
theorem ex_neg (μ : Law α) (φ : α → ℝ) : (μ.ex fun a => -φ a) = -μ.ex φ := by
  simp only [ex_eq_sum_support, mul_neg, Finset.sum_neg_distrib]
theorem ex_const_mul (μ : Law α) (c : ℝ) (φ : α → ℝ) : (μ.ex fun a => c * φ a) = c * μ.ex φ := by
  simp only [ex_eq_sum_support, Finset.mul_sum, mul_left_comm c]
theorem ex_mul_const (μ : Law α) (φ : α → ℝ) (c : ℝ) : (μ.ex fun a => φ a * c) = μ.ex φ * c := by
  simp only [ex_eq_sum_support, Finset.sum_mul, mul_assoc]
theorem ex_div_const (μ : Law α) (φ : α → ℝ) (c : ℝ) : (μ.ex fun a => φ a / c) = μ.ex φ / c := by
  simp only [div_eq_mul_inv, ex_mul_const]
theorem ex_sum (μ : Law α) (s : Finset ι) (φ : ι → α → ℝ) :
    (μ.ex fun a => ∑ i ∈ s, φ i a) = ∑ i ∈ s, μ.ex (φ i) := by
  simp only [ex_eq_sum_support, Finset.mul_sum]
  exact Finset.sum_comm
/-- Two expectations may be exchanged. -/
theorem ex_comm (μ : Law α) (ν : Law β) (f : α → β → ℝ) :
    (μ.ex fun a => ν.ex fun b => f a b) = ν.ex fun b => μ.ex fun a => f a b := by
  simp only [μ.ex_eq_sum_support, ex_sum, ex_const_mul]
/-- An expectation, split according to the value of a statistic `c`. -/
theorem ex_comp_mul [DecidableEq β] (μ : Law α) {c : α → β} {S : Finset β} (hc : ∀ a,
    c a ∈ S) (h : β → ℝ)
    (σ : α → ℝ) : (μ.ex fun a =>
        h (c a) * σ a) = ∑ k ∈ S, h k * μ.ex fun a => if c a = k then σ a else 0 := by
  simp only [← μ.ex_const_mul, ← μ.ex_sum, mul_ite, mul_zero, Finset.sum_ite_eq, hc, ite_true]

/-! ## The support and the masses -/

theorem pr_eq (μ : Law α) (E : α → Prop) [DecidablePred E] : μ.pr E = μ.ex fun a =>
    if E a then 1 else 0 :=
  μ.ex_congr fun a => by split_ifs <;> rfl
theorem mass_def (μ : Law α) (a : α) : μ.mass a = μ.pr (· = a) := rfl
theorem mem_support {μ : Law α} {a : α} : a ∈ μ.support ↔ μ.mass a ≠ 0 := by simp [support]
theorem mem_support_iff_pos {μ : Law α} {a : α} : a ∈ μ.support ↔ 0 < μ.mass a :=
  mem_support.trans ⟨fun h => lt_of_le_of_ne (μ.mass_nonneg a) h.symm, fun h => h.ne'⟩
theorem mass_pos {μ : Law α} {a : α} (h : a ∈ μ.support) : 0 < μ.mass a := mem_support_iff_pos.1 h
theorem mass_eq_zero {μ : Law α} {a : α} (h : a ∉ μ.support) : μ.mass a = 0 :=
    not_not.1 (mt mem_support.2 h)
theorem support_nonempty (μ : Law α) : μ.support.Nonempty :=
  Finset.ne_empty_iff_nonempty.1 fun h => by simpa [h] using μ.sum_support_mass
protected theorem nonempty (μ : Law α) : Nonempty α := ⟨μ.support_nonempty.choose⟩
theorem ex_eq_sum_of_subset (μ : Law α) {s : Finset α} (h : μ.support ⊆ s) (φ : α → ℝ) :
    μ.ex φ = ∑ a ∈ s, μ.mass a * φ a :=
  (μ.ex_eq_sum_support φ).trans (Finset.sum_subset h fun a _ ha =>
      by rw [mass_eq_zero ha, zero_mul])
theorem ex_eq_sum_mass [Fintype α] (μ : Law α) (φ : α → ℝ) : μ.ex φ = ∑ a, μ.mass a * φ a :=
  μ.ex_eq_sum_of_subset (Finset.subset_univ _) φ
theorem ex_eq_sum [Fintype α] (μ : Law α) (φ : α → ℝ) : μ.ex φ = ∑ a, μ.pr (· = a) * φ a :=
    μ.ex_eq_sum_mass φ
theorem sum_mass_of_subset (μ : Law α) {s : Finset α} (h : μ.support ⊆ s) : ∑ a ∈ s, μ.mass a = 1 :=
    by
  simpa using (μ.ex_eq_sum_of_subset h fun _ => 1).symm
@[simp] theorem sum_mass [Fintype α] (μ : Law α) : ∑ a, μ.mass a = 1 :=
    μ.sum_mass_of_subset (Finset.subset_univ _)
theorem sum_pr [Fintype α] (μ : Law α) : ∑ a, μ.pr (· = a) = 1 := μ.sum_mass
theorem ex_sub_ex [Fintype α] (μ ν : Law α) (φ : α → ℝ) :
    μ.ex φ - ν.ex φ = ∑ a, (μ.pr (· = a) - ν.pr (· = a)) * φ a := by
  simp only [μ.ex_eq_sum φ, ν.ex_eq_sum φ, sub_mul, Finset.sum_sub_distrib]
/-- A law is determined by its masses. -/
theorem ext_mass {μ ν : Law α} (h : ∀ a, μ.mass a = ν.mass a) : μ = ν := by
  have : μ.support = ν.support := Finset.ext fun a => by rw [mem_support, mem_support, h]
  exact ext' fun φ => by simp only [ex_eq_sum_support, this, h]
theorem ext_pr {μ ν : Law α} (h : ∀ a, μ.pr (· = a) = ν.pr (· = a)) : μ = ν := ext_mass h
instance [Subsingleton α] : Subsingleton (Law α) := ⟨fun μ ν => ext' fun φ => by
  obtain ⟨a⟩ := μ.nonempty
  rw [show φ = fun _ =>
      φ a from funext fun _ => congrArg φ (Subsingleton.elim _ _), μ.ex_const, ν.ex_const]⟩
instance [Nonempty α] : Nonempty (Law α) := ‹Nonempty α›.map Law.pure

theorem ex_ofFinset (s : Finset α) (p : α → ℝ) (h0 h1) (φ : α → ℝ) :
    (ofFinset s p h0 h1).ex φ = ∑ a ∈ s, p a * φ a := rfl
theorem mass_ofFinset [DecidableEq α] (s : Finset α) (p : α → ℝ) (h0 h1) (a : α) :
    (ofFinset s p h0 h1).mass a = if a ∈ s then p a else 0 := by
  rw [mass, pr_eq, ex_ofFinset]
  simp
/-- The law on a finite type with given masses. -/
def ofMass [Fintype α] (p : α → ℝ) (nonneg : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1) : Law α :=
  ofFinset Finset.univ p (fun a _ => nonneg a) total
theorem ex_ofMass [Fintype α] (p : α → ℝ) (h0 h1) (φ : α → ℝ) : (ofMass p h0 h1).ex φ = ∑ a,
    p a * φ a := rfl
@[simp] theorem mass_ofMass [Fintype α] (p : α → ℝ) (h0 h1) (a : α) : (ofMass p h0 h1).mass a
    = p a := by
  classical
  simp [ofMass, mass_ofFinset]

/-! ## Order -/

theorem ex_mono_support (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a ∈ μ.support,
    φ a ≤ ψ a) : μ.ex φ ≤ μ.ex ψ := by
  simp only [ex_eq_sum_support]
  exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (μ.mass_nonneg a)
theorem ex_lt_ex (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a ∈ μ.support, φ a ≤ ψ a) (lt : ∃ a ∈ μ.support,
    φ a < ψ a) :
    μ.ex φ < μ.ex ψ := by
  simp only [ex_eq_sum_support]
  obtain ⟨a, ha, lt⟩ := lt
  exact Finset.sum_lt_sum (fun a ha => mul_le_mul_of_nonneg_left (h a ha) (μ.mass_nonneg a))
    ⟨a, ha, mul_lt_mul_of_pos_left lt (mass_pos ha)⟩
@[gcongr] theorem ex_mono (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a, φ a ≤ ψ a) : μ.ex φ ≤ μ.ex ψ :=
  μ.ex_mono_support fun a _ => h a
theorem ex_le_const_support (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a ∈ μ.support,
    φ a ≤ c) : μ.ex φ ≤ c :=
  (μ.ex_mono_support h).trans_eq (μ.ex_const c)
theorem const_le_ex_support (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a ∈ μ.support,
    c ≤ φ a) : c ≤ μ.ex φ :=
  (μ.ex_const c).ge.trans (μ.ex_mono_support h)
theorem ex_le_const (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a, φ a ≤ c) : μ.ex φ ≤ c :=
  μ.ex_le_const_support fun a _ => h a
theorem const_le_ex (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a, c ≤ φ a) : c ≤ μ.ex φ :=
  μ.const_le_ex_support fun a _ => h a
theorem ex_nonneg (μ : Law α) (φ : α → ℝ) (h : ∀ a, 0 ≤ φ a) : 0 ≤ μ.ex φ := μ.const_le_ex h
theorem ex_one (μ : Law α) : (μ.ex fun _ => 1) = 1 := μ.ex_const 1
theorem mass_mul_le_ex (μ : Law α) {φ : α → ℝ} (h : ∀ a,
    0 ≤ φ a) (a : α) : μ.mass a * φ a ≤ μ.ex φ := by
  classical
  rw [mass, pr_eq, ← ex_mul_const]
  exact μ.ex_mono fun b => by by_cases e : b = a <;> simp [e, h]
/-- Averaging: some possible outcome is at most the mean. -/
theorem exists_mem_le_ex (μ : Law α) (φ : α → ℝ) : ∃ a ∈ μ.support, φ a ≤ μ.ex φ := by
  obtain ⟨a, ha, h⟩ := μ.support.exists_min_image φ μ.support_nonempty
  exact ⟨a, ha, μ.const_le_ex_support h⟩
/-- Averaging: some possible outcome is at least the mean. -/
theorem exists_mem_ex_le (μ : Law α) (φ : α → ℝ) : ∃ a ∈ μ.support, μ.ex φ ≤ φ a := by
  obtain ⟨a, ha, h⟩ := μ.support.exists_max_image φ μ.support_nonempty
  exact ⟨a, ha, μ.ex_le_const_support h⟩
theorem exists_le_ex (μ : Law α) (φ : α → ℝ) : ∃ a, φ a ≤ μ.ex φ :=
    (μ.exists_mem_le_ex φ).imp fun _ h => h.2
theorem exists_ex_le (μ : Law α) (φ : α → ℝ) : ∃ a, μ.ex φ ≤ φ a :=
    (μ.exists_mem_ex_le φ).imp fun _ h => h.2
theorem ex_pos (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 < φ a) : 0 < μ.ex φ :=
  (μ.exists_le_ex φ).elim fun a ha => (h a).trans_le ha
theorem ex_eq_zero_iff (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) : μ.ex φ = 0 ↔ ∀ a ∈ μ.support,
    φ a = 0 := by
  refine ⟨fun e a ha => ?_, fun e => (μ.ex_congr_support e).trans (μ.ex_const 0)⟩
  by_contra ne
  exact ((mul_pos (mass_pos ha) (lt_of_le_of_ne (h a) (Ne.symm ne))).trans_le (μ.mass_mul_le_ex h
      a)).ne' e
theorem abs_ex_le (μ : Law α) (φ : α → ℝ) : |μ.ex φ| ≤ μ.ex fun a => |φ a| := by
  rw [abs_le, ← ex_neg]
  exact ⟨μ.ex_mono fun a => neg_abs_le _, μ.ex_mono fun a => le_abs_self _⟩
theorem abs_ex_le_const (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a, |φ a| ≤ c) : |μ.ex φ| ≤ c :=
  (μ.abs_ex_le φ).trans (μ.ex_le_const h)
theorem abs_ex_sub_le (μ : Law α) {φ ψ e : α → ℝ} (h : ∀ a,
    |φ a - ψ a| ≤ e a) : |μ.ex φ - μ.ex ψ| ≤ μ.ex e :=
  μ.ex_sub φ ψ ▸ (μ.abs_ex_le _).trans (μ.ex_mono h)
theorem abs_ex_sub_le_const (μ : Law α) {φ ψ : α → ℝ} {c : ℝ} (h : ∀ a,
    |φ a - ψ a| ≤ c) : |μ.ex φ - μ.ex ψ| ≤ c :=
  μ.ex_const c ▸ μ.abs_ex_sub_le h
theorem abs_ex_sub_const_le (μ : Law α) {φ : α → ℝ} {b c : ℝ} (h : ∀ a,
    |φ a - b| ≤ c) : |μ.ex φ - b| ≤ c :=
  μ.ex_const b ▸ μ.abs_ex_sub_le_const h

/-! ## Second moments -/

theorem variance_nonneg (μ : Law α) (X : α → ℝ) : 0 ≤ μ.variance X := μ.ex_nonneg _ fun _ =>
    sq_nonneg _
theorem variance_eq (μ : Law α) (X : α → ℝ) : μ.variance X = (μ.ex fun a =>
    X a ^ 2) - μ.ex X ^ 2 := by
  simp only [variance, sub_sq, ex_add, ex_sub, ex_mul_const, ex_const_mul, ex_const]
  ring
theorem ex_sq_le (μ : Law α) (φ : α → ℝ) : μ.ex φ ^ 2 ≤ μ.ex fun a => φ a ^ 2 :=
  sub_nonneg.1 (μ.variance_eq φ ▸ μ.variance_nonneg φ)
theorem ex_sub_ex_sq_le (μ : Law α) {u : α → ℝ} (hu : ∀ a, |u a| ≤ 1) : (μ.ex fun a =>
    (u a - μ.ex u) ^ 2) ≤ 1 :=
  (μ.variance_eq u).trans_le ((sub_le_self _ (sq_nonneg _)).trans
    (μ.ex_le_const fun a => (sq_le_one_iff_abs_le_one _).2 (hu a)))
/-- The Cauchy–Schwarz inequality. -/
theorem ex_mul_sq_le (μ : Law α) (φ ψ : α → ℝ) :
    (μ.ex fun a => φ a * ψ a) ^ 2 ≤ (μ.ex fun a => φ a ^ 2) * μ.ex fun a => ψ a ^ 2 := by
  have h : 0 ≤ μ.ex fun a =>
      μ.ex fun b => φ a ^ 2 * ψ b ^ 2 + ψ a ^ 2 * φ b ^ 2 - 2 * ((φ a * ψ a) * (φ b * ψ b)) :=
    μ.ex_nonneg _ fun a => μ.ex_nonneg _ fun b => by linarith [sq_nonneg (φ a * ψ b - ψ a * φ b)]
  simp only [ex_add, ex_sub, ex_const_mul, ex_mul_const] at h
  linarith

/-! ## Experiments -/

@[simp] theorem ex_pure (a : α) (φ : α → ℝ) : (Law.pure a).ex φ = φ a := rfl
@[simp] theorem ex_bind (μ : Law α) (f : α → Law β) (φ : β → ℝ) : (μ.bind f).ex φ = μ.ex fun a =>
    (f a).ex φ := rfl
@[simp] theorem ex_map (μ : Law α) (f : α → β) (φ : β → ℝ) : (μ.map f).ex φ = μ.ex fun a =>
    φ (f a) := rfl
@[simp] theorem pr_map (μ : Law α) (f : α → β) (E : β → Prop) : (μ.map f).pr E = μ.pr fun a =>
    E (f a) := rfl
@[simp] theorem pr_bind (μ : Law α) (f : α → Law β) (E : β → Prop) : (μ.bind f).pr E = μ.ex fun a =>
    (f a).pr E := rfl
theorem pr_pure (a : α) (E : α → Prop) [Decidable (E a)] : (Law.pure a).pr E
    = if E a then 1 else 0 := by
  rw [pr, ex_pure]
  split_ifs <;> rfl
theorem mass_pure [DecidableEq α] (a b : α) : (Law.pure a).mass b = if a = b then 1 else 0 :=
    pr_pure a (· = b)
theorem mass_map (μ : Law α) (f : α → β) (b : β) : (μ.map f).mass b = μ.pr (f · = b) := rfl
theorem mass_bind (μ : Law α) (f : α → Law β) (b : β) : (μ.bind f).mass b = μ.ex fun a =>
    (f a).mass b := rfl
theorem mass_map_of_injective (μ : Law α) {f : α → β} (h : Function.Injective f) (a : α) :
    (μ.map f).mass (f a) = μ.mass a := by simp only [mass, pr_map, h.eq_iff]
@[simp] protected theorem pure_bind (a : α) (f : α → Law β) : (Law.pure a).bind f = f a := rfl
@[simp] protected theorem bind_pure (μ : Law α) : μ.bind Law.pure = μ := rfl
@[simp] protected theorem map_pure (a : α) (f : α → β) : (Law.pure a).map f = Law.pure (f a) := rfl
protected theorem bind_pure_comp (μ : Law α) (f : α → β) : (μ.bind fun a =>
    Law.pure (f a)) = μ.map f := rfl
@[simp] theorem bind_bind (μ : Law α) (f : α → Law β) (g : β → Law γ) :
    (μ.bind f).bind g = μ.bind fun a => (f a).bind g := rfl
@[simp] theorem map_map (μ : Law α) (f : α → β) (g : β → γ) : (μ.map f).map g = μ.map fun a =>
    g (f a) := rfl
@[simp] protected theorem map_bind (μ : Law α) (f : α → β) (g : β → Law γ) :
    (μ.map f).bind g = μ.bind fun a => g (f a) := rfl
@[simp] theorem bind_map (μ : Law α) (f : α → Law β) (g : β → γ) :
    (μ.bind f).map g = μ.bind fun a => (f a).map g := rfl
@[simp] theorem map_id (μ : Law α) : (μ.map fun a => a) = μ := rfl
@[simp] theorem map_id' (μ : Law α) : μ.map id = μ := rfl
@[simp] theorem bind_const (μ : Law α) (ν : Law β) : (μ.bind fun _ =>
    ν) = ν := ext' fun _ => μ.ex_const _
@[simp] protected theorem map_const (μ : Law α) (b : β) : (μ.map fun _ =>
    b) = Law.pure b := μ.bind_const _
protected theorem bind_congr (μ : Law α) {f g : α → Law β} (h : ∀ a,
    f a = g a) : μ.bind f = μ.bind g :=
  congrArg _ (funext h)
protected theorem map_congr (μ : Law α) {f g : α → β} (h : ∀ a, f a = g a) : μ.map f = μ.map g :=
    congrArg _ (funext h)
theorem bind_congr_support (μ : Law α) {f g : α → Law β} (h : ∀ a ∈ μ.support,
    f a = g a) : μ.bind f = μ.bind g :=
  ext' fun φ => μ.ex_congr_support fun a ha => by rw [h a ha]
theorem map_congr_support (μ : Law α) {f g : α → β} (h : ∀ a ∈ μ.support,
    f a = g a) : μ.map f = μ.map g :=
  μ.bind_congr_support fun a ha => by rw [h a ha]
theorem bind_comm (μ : Law α) (ν : Law β) (f : α → β → Law γ) :
    (μ.bind fun a =>
        ν.bind fun b =>
        f a b) = ν.bind fun b => μ.bind fun a => f a b := ext' fun _ => μ.ex_comm ν _

@[simp] theorem bind_eq.{u} {α β : Type u} (μ : Law α) (f : α → Law β) : μ >>= f = μ.bind f := rfl
@[simp] theorem pure_eq (a : α) : (pure a : Law α) = Law.pure a := rfl
@[simp] theorem map_eq.{u} {α β : Type u} (μ : Law α) (f : α → β) : f <$> μ = μ.map f := rfl
instance : LawfulMonad Law := LawfulMonad.mk' Law (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)

end Law

end Cslib.CryptoNotes
