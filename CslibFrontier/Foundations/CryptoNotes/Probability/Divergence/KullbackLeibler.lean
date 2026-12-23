/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Conditioning
public import CslibFrontier.Foundations.CryptoNotes.Probability.Entropy.Definitions
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.ChangeOfMeasure
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Foundations.CryptoNotes.Probability.Product
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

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

theorem klDiv_eq_sum_of_subset {s : Finset α} (h : μ.support ⊆ s) (ν : Law α) :
    klDiv μ ν = ∑ a ∈ s, μ.mass a * log (μ.mass a / ν.mass a) := μ.ex_eq_sum_of_subset h _

theorem klDiv_eq_sum [Fintype α] (μ ν : Law α) : klDiv μ ν = ∑ a,
    μ.mass a * log (μ.mass a / ν.mass a) :=
  μ.ex_eq_sum_mass _

theorem klDiv_eq_sub (h : μ.support ⊆ ν.support) :
    klDiv μ ν = (μ.ex fun a => log (μ.mass a)) - μ.ex fun a => log (ν.mass a) := by
  rw [← ex_sub]
  exact μ.ex_congr_support fun a ha => log_div (mass_pos ha).ne' (mass_pos (h ha)).ne'

theorem klDiv_eq_ex_ratio_mul_log (h : μ.support ⊆ ν.support) :
    klDiv μ ν = ν.ex fun a =>
        μ.mass a / ν.mass a * log (μ.mass a / ν.mass a) := (ex_ratio_mul h _).symm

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

/-- A bound on an exponential moment under `ν` bounds the mean under `μ`. -/
theorem ex_le_klDiv_add (h : μ.support ⊆ ν.support) {φ : α → ℝ} (moment : (ν.ex fun a =>
    exp (φ a)) ≤ exp c) :
    μ.ex φ ≤ klDiv μ ν + c := by
  linarith [ex_le_klDiv_add_log_ex_exp h φ, (log_le_iff_le_exp (ν.ex_pos fun a =>
      exp_pos (φ a))).2 moment]

/-- Gibbs' inequality. -/
theorem klDiv_nonneg (h : μ.support ⊆ ν.support) : 0 ≤ klDiv μ ν := by
  simpa using ex_le_klDiv_add_log_ex_exp h fun _ => 0

open _root_.Real in
/-- The log-sum inequality. -/
theorem Real.sum_mul_log_div_sum_le (s : Finset ι) {a b : ι → ℝ} (ha : ∀ i ∈ s,
    0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (h : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) * log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤ ∑ i ∈ s, a i * log (a i / b i) := by
  rcases (Finset.sum_nonneg ha).eq_or_lt with A | A
  · rw [← A, zero_mul]
    exact Finset.sum_nonneg fun i hi =>
        by rw [(Finset.sum_eq_zero_iff_of_nonneg ha).1 A.symm i hi, zero_mul]
  have B : 0 < ∑ i ∈ s, b i := lt_of_le_of_ne (Finset.sum_nonneg hb) fun e =>
    A.ne' (Finset.sum_eq_zero fun i hi =>
        h i hi ((Finset.sum_eq_zero_iff_of_nonneg hb).1 e.symm i hi))
  have total := mul_div_cancel₀ (∑ i ∈ s, a i) B.ne'
  have pos := div_pos A B
  generalize (∑ i ∈ s, a i) / ∑ i ∈ s, b i = r at total pos ⊢
  have tangent : ∀ i ∈ s, a i * log r + (a i - b i * r) ≤ a i * log (a i / b i) := fun i hi => by
    rcases (ha i hi).eq_or_lt with ai | ai
    · simpa [← ai] using mul_nonneg (hb i hi) pos.le
    have bi : 0 < b i := lt_of_le_of_ne (hb i hi) fun e => ai.ne' (h i hi e.symm)
    have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos pos (div_pos ai bi))) ai.le
    rw [log_div pos.ne' (div_pos ai bi).ne', div_div_eq_mul_div, mul_sub, mul_sub,
        mul_div_cancel₀ _ ai.ne'] at this
    linarith
  have sum := Finset.sum_le_sum tangent
  rwa [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, total,
      sub_self,
    add_zero] at sum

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

/-- Randomized processing does not increase the divergence. -/
theorem klDiv_bind_le (h : μ.support ⊆ ν.support) (f : α → Law β) : klDiv (μ.bind f) (ν.bind f)
    ≤ klDiv μ ν := by
  simpa using klDiv_bind_le_add h (f := f) fun _ _ => Finset.Subset.refl _

/-- The divergence is jointly convex. -/
theorem klDiv_bind_le_ex (μ : Law α) {f g : α → Law β} (h : ∀ a ∈ μ.support,
    (f a).support ⊆ (g a).support) :
    klDiv (μ.bind f) (μ.bind g) ≤ μ.ex fun a => klDiv (f a) (g a) := by
  simpa using klDiv_bind_le_add (Finset.Subset.refl _) h

theorem klDiv_mixture_le (μ : Law α) {f : α → Law β} {ρ : Law β} (h : ∀ a ∈ μ.support,
    (f a).support ⊆ ρ.support) :
    klDiv (μ.bind f) ρ ≤ μ.ex fun a => klDiv (f a) ρ := by
  simpa using klDiv_bind_le_ex μ (g := fun _ => ρ) h

/-- The mean divergence from `ρ` is the mean divergence from the mixture plus the divergence of the
mixture. -/
theorem ex_klDiv_eq_add (μ : Law α) {f : α → Law β} {ρ : Law β} (h : ∀ a ∈ μ.support,
    (f a).support ⊆ ρ.support) :
    (μ.ex fun a =>
        klDiv (f a) ρ) = (μ.ex fun a => klDiv (f a) (μ.bind f)) + klDiv (μ.bind f) ρ := by
  have mix : (μ.bind f).support ⊆ ρ.support := fun b hb =>
      (mem_support_bind.1 hb).elim fun a ha => h a ha.1 ha.2
  rw [μ.ex_congr_support fun a ha => klDiv_eq_sub (h a ha),
    μ.ex_congr_support fun a ha =>
        klDiv_eq_sub (support_subset_support_bind f ha), klDiv_eq_sub mix]
  simp only [ex_sub, ex_bind, sub_add_sub_cancel]

/-! ## Products -/

theorem klDiv_prod (h : μ.support ⊆ ν.support) {μ' ν' : Law β} (h' : μ'.support ⊆ ν'.support) :
    klDiv (μ.prod μ') (ν.prod ν') = klDiv μ ν + klDiv μ' ν' :=
  (klDiv_twoStep h (f := fun _ => μ') (g := fun _ => ν') fun _ _ => h').trans (by rw [ex_const])

section Pi
variable [Fintype ι] {A : ι → Type*}

theorem klDiv_pi_right_eq_sub {μ : Law (∀ i, A i)} {ν : ∀ i,
    Law (A i)} (h : μ.support ⊆ (Law.pi ν).support) :
    klDiv μ (Law.pi ν) = (μ.ex fun x =>
        log (μ.mass x)) - ∑ i, μ.ex fun x => log ((ν i).mass (x i)) := by
  rw [klDiv_eq_sub h, ← ex_sum]
  exact congrArg _ (μ.ex_congr_support fun x hx => by
    rw [mass_pi, log_prod fun i _ => (mass_pos (mem_support_pi.1 (h hx) i)).ne'])

theorem klDiv_pi {μ ν : ∀ i, Law (A i)} (h : ∀ i, (μ i).support ⊆ (ν i).support) :
    klDiv (Law.pi μ) (Law.pi ν) = ∑ i, klDiv (μ i) (ν i) := by
  simp only [klDiv, ← ex_pi_sum, mass_pi, ← Finset.prod_div_distrib]
  exact ex_congr_support _ fun x hx =>
      log_prod fun i _ => (ratio_pos (h i) (mem_support_pi.1 hx i)).ne'

theorem klDiv_iid (h : μ.support ⊆ ν.support) : klDiv (μ.iid ι) (ν.iid ι) = Fintype.card ι
    * klDiv μ ν := by
  simpa using klDiv_pi fun _ : ι => h

/-- The divergence from a product law is at least the sum of the divergences of the coordinates. -/
theorem sum_klDiv_marginal_le {μ : Law (∀ i, A i)} {ν : ∀ i,
    Law (A i)} (h : μ.support ⊆ (Law.pi ν).support) :
    ∑ i, klDiv (μ.map fun x => x i) (ν i) ≤ klDiv μ (Law.pi ν) := by
  have one (i : ι) : (μ.map fun x =>
      x i).support ⊆ (ν i).support := pi_map_apply ν i ▸ support_map_mono h _
  have gibbs := klDiv_nonneg (support_subset_pi_marginals μ)
  rw [klDiv_pi_right_eq_sub (support_subset_pi_marginals μ)] at gibbs
  simp only [klDiv_pi_right_eq_sub h, klDiv_eq_sub (one _), ex_map, Finset.sum_sub_distrib]
  linarith

end Pi

/-! ## Bounded ratios, conditioning and reweighting -/

theorem klDiv_le_log_of_mass_le {C : ℝ} (h : ∀ a, μ.mass a ≤ C * ν.mass a) : klDiv μ ν ≤ log C :=
  have sub := support_subset_of_mass_le_mul h
  μ.ex_le_const_support fun a ha =>
      log_le_log (ratio_pos sub ha) ((div_le_iff₀ (mass_pos (sub ha))).2 (h a))

/-- Conditioning on an event costs the logarithm of its probability. -/
theorem klDiv_cond_self {E : α → Prop} (pos : 0 < μ.pr E) : klDiv (μ.cond E) μ = -log (μ.pr E) := by
  classical
  refine (ex_congr_support _ fun a ha => ?_).trans (ex_const _ _)
  obtain ⟨ha, hE⟩ := (mem_support_cond pos).1 ha
  rw [mass_cond pos, ite_eq_left hE, div_right_comm, div_self (mass_pos ha).ne', one_div, log_inv]

theorem klDiv_tilt (μ : Law α) (f : α → ℝ) (h0 h1) : klDiv (μ.tilt f h0 h1) μ = μ.ex fun a =>
    f a * log (f a) := by
  rw [klDiv, ex_tilt]
  exact μ.ex_congr_support fun a ha => by rw [mass_tilt, mul_div_cancel_left₀ _ (mass_pos ha).ne']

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
theorem bind_left (h : KLAtMost μ ν c) (f : α → Law β) : KLAtMost (μ.bind f) (ν.bind f) c := by
  simpa using h.bind fun a _ => KLAtMost.refl (f a)
theorem prod (h : KLAtMost μ ν c) {μ' ν' : Law β} (h' : KLAtMost μ' ν' d) : KLAtMost (μ.prod μ')
    (ν.prod ν') (c + d) :=
  ⟨support_prod_mono h.1 h'.1, (klDiv_prod h.1 h'.1).trans_le (add_le_add h.2 h'.2)⟩
theorem pi [Fintype ι] {A : ι → Type*} {μ ν : ∀ i, Law (A i)} {e : ι → ℝ} (h : ∀ i,
    KLAtMost (μ i) (ν i) (e i)) :
    KLAtMost (Law.pi μ) (Law.pi ν) (∑ i, e i) :=
  ⟨support_pi_mono fun i =>
      (h i).1, (klDiv_pi fun i => (h i).1).trans_le (Finset.sum_le_sum fun i _ => (h i).2)⟩
theorem of_mass_le {C : ℝ} (h : ∀ a, μ.mass a ≤ C * ν.mass a) : KLAtMost μ ν (log C) :=
  ⟨support_subset_of_mass_le_mul h, klDiv_le_log_of_mass_le h⟩
theorem of_cond {E : α → Prop} (pos : 0 < μ.pr E) : KLAtMost (μ.cond E) μ (-log (μ.pr E)) :=
  ⟨support_cond_subset μ E, (klDiv_cond_self pos).le⟩

/-- The divergence of two processes is at most the sum of the mean divergences of their steps. -/
theorem steps {S : ℕ → Type*} {μ ν : ∀ i, Law (S i)} {f g : ∀ i, S i → Law (S (i + 1))} {e : ∀ i,
    S i → ℝ} {n : ℕ}
    (start : μ 0 = ν 0) (hμ : ∀ i < n, μ (i + 1) = (μ i).bind (f i)) (hν : ∀ i < n,
        ν (i + 1) = (ν i).bind (g i))
    (h : ∀ i < n, ∀ s ∈ (μ i).support, KLAtMost (f i s) (g i s) (e i s)) :
    KLAtMost (μ n) (ν n) (∑ i ∈ Finset.range n, (μ i).ex (e i)) := by
  induction n with
  | zero => exact start ▸ KLAtMost.refl _
  | succ n ih =>
    rw [hμ n (by omega), hν n (by omega), Finset.sum_range_succ]
    exact (ih (fun i _ =>
        hμ i (by
        omega)) (fun i _ => hν i (by omega)) fun i _ => h i (by omega)).bind (h n (by omega))

end KLAtMost

end Cslib.CryptoNotes
