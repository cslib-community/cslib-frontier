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
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Uniform laws: counting, changing the coins, products and additive maps

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

variable {α β γ Ω Ω' Ξ ι : Type*}

/-! ## Counting -/

theorem ex_unifOn (s : Finset α) (h : s.Nonempty) (φ : α → ℝ) : (unifOn s h).ex φ = (∑ a ∈ s,
    φ a) / s.card := by
  rw [unifOn, Law.ex_ofFinset, ← Finset.mul_sum, inv_mul_eq_div]
theorem mass_unifOn [DecidableEq α] (s : Finset α) (h : s.Nonempty) (a : α) :
    (unifOn s h).mass a = if a ∈ s then 1 / (s.card : ℝ) else 0 := by
        rw [unifOn, Law.mass_ofFinset, one_div]
@[simp] theorem support_unifOn (s : Finset α) (h : s.Nonempty) : (unifOn s h).support = s := by
  classical
  ext a
  simp [Law.mem_support, mass_unifOn, h.ne_empty]
theorem unif_eq_unifOn (Ω : Type*) [Fintype Ω] [Nonempty Ω] : unif Ω
    = unifOn Finset.univ Finset.univ_nonempty := by
  rw [unif]
  exact congrArg (fun i : Fintype Ω => unifOn (@Finset.univ Ω i) (@Finset.univ_nonempty Ω i _))
    (Subsingleton.elim (Fintype.ofFinite Ω) _)

theorem ex_unif (Ω : Type*) [Fintype Ω] [Nonempty Ω] (φ : Ω → ℝ) : (unif Ω).ex φ = (∑ ω,
    φ ω) / Fintype.card Ω := by
  rw [unif_eq_unifOn, ex_unifOn, Finset.card_univ]
theorem mass_unif [Fintype Ω] [Nonempty Ω] (a : Ω) : (unif Ω).mass a = 1 / Fintype.card Ω := by
  classical
  rw [unif_eq_unifOn, mass_unifOn, ite_eq_left (Finset.mem_univ a), Finset.card_univ]
section Uniform
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ]

theorem mass_unif' (a : Ω) : (unif Ω).mass a = 1 / Nat.card Ω := by
  have := Fintype.ofFinite Ω
  rw [mass_unif, Nat.card_eq_fintype_card]
@[simp] theorem mem_support_unif (a : Ω) : a ∈ (unif Ω).support := by
  have := Fintype.ofFinite Ω
  simp [unif_eq_unifOn]
/-- A law with equal masses is uniform. -/
theorem Law.eq_unif_of_mass_eq {μ : Law Ω} (h : ∀ a b, μ.mass a = μ.mass b) : μ = unif Ω := by
  have := Fintype.ofFinite Ω
  refine Law.ext_mass fun a => ?_
  rw [mass_unif, ← μ.sum_mass, ← ex_unif, Law.ex_congr _ fun b => h b a, Law.ex_const]
/-! ## Functions of uniform coins -/

@[simp] theorem ex_law (X : Ω → α) (φ : α → ℝ) : (law X).ex φ = (unif Ω).ex fun ω => φ (X ω) := rfl
@[simp] theorem mem_support_law {X : Ω → α} {a : α} : a ∈ (law X).support ↔ ∃ ω, X ω = a := by
  simp only [law, Law.mem_support_map, mem_support_unif, true_and]
@[simp] theorem pr_law (X : Ω → α) (E : α → Prop) : (law X).pr E = (unif Ω).pr fun ω => E (X ω) :=
  rfl
@[simp] theorem law_id : (law fun ω : Ω => ω) = unif Ω := rfl
@[simp] theorem unif_map (X : Ω → α) : (unif Ω).map X = law X := rfl
@[simp] theorem law_map (X : Ω → α) (f : α → β) : (law X).map f = law fun ω => f (X ω) := rfl
@[simp] theorem law_bind (X : Ω → α) (f : α → Law β) : (law X).bind f = (unif Ω).bind fun ω =>
    f (X ω) := rfl
@[simp] theorem law_const (a : α) : (law fun _ : Ω => a) = Law.pure a :=
  (unif Ω).map_const a
/-- Changing the coins: a bijection sends uniform coins to uniform coins. -/
theorem law_bijective {e : Ω → Ω'} (h : Function.Bijective e) : law e = unif Ω' := by
  refine (Law.eq_map_of_mass_equiv (Equiv.ofBijective e h) fun ω => ?_).symm
  rw [mass_unif', mass_unif', Nat.card_congr (Equiv.ofBijective e h)]
theorem law_equiv (e : Ω' ≃ Ω) (X : Ω → α) : (law fun ω => X (e ω)) = law X :=
  congrArg (·.map X) (law_bijective e.bijective)
theorem unif_prod_unif : (unif Ξ).prod (unif Ω) = unif (Ξ × Ω) :=
  Law.ext_mass fun w =>
      by simp only [Law.mass_prod, mass_unif', Nat.card_prod, Nat.cast_mul, one_div, mul_inv]
theorem law_prod (X : Ξ × Ω → α) : law X = (unif Ξ).bind fun ξ => law fun ω => X (ξ, ω) :=
  congrArg (·.map X) unif_prod_unif.symm
theorem law_prod' (X : Ω × Ξ → α) : law X = (unif Ξ).bind fun ξ => law fun ω => X (ω, ξ) :=
  (law_equiv (Equiv.prodComm Ξ Ω) X).symm.trans (law_prod _)

theorem unif_prod : unif (Ξ × Ω) = (unif Ξ).bind fun ξ =>
    (unif Ω).map fun ω => (ξ, ω) := law_prod fun p => p
/-- The mean over a pair of independent coins is an iterated mean. -/
theorem ex_unif_pair (φ : Ξ × Ω → ℝ) :
    (unif (Ξ × Ω)).ex φ = (unif Ξ).ex fun ξ => (unif Ω).ex fun ω => φ (ξ, ω) := by
  rw [unif_prod]
  rfl

theorem pr_unif_prod (E : Ξ × Ω → Prop) :
    (unif (Ξ × Ω)).pr E = (unif Ξ).ex fun ξ => (unif Ω).pr fun ω => E (ξ, ω) :=
  ex_unif_pair _
@[simp] theorem law_fst (X : Ω → α) : (law fun p : Ω × Ξ => X p.1) = law X :=
  (law_prod' fun p : Ω × Ξ => X p.1).trans ((unif Ξ).bind_const (law X))
@[simp] theorem law_snd (X : Ω → α) : (law fun p : Ξ × Ω => X p.2) = law X :=
  (law_prod fun p : Ξ × Ω => X p.2).trans ((unif Ξ).bind_const (law X))
theorem ex_unif_comp {e : Ω' → Ω} (h : law e = unif Ω) (φ : Ω → ℝ) : ((unif Ω').ex fun ω =>
    φ (e ω)) = (unif Ω).ex φ :=
  congrArg (·.ex φ) h
theorem pr_unif_comp {e : Ω' → Ω} (h : law e = unif Ω) (E : Ω → Prop) : ((unif Ω').pr fun ω =>
    E (e ω)) = (unif Ω).pr E :=
  congrArg (·.pr E) h
theorem pr_unif_equiv (e : Ω' ≃ Ω) (E : Ω → Prop) : ((unif Ω').pr fun ω =>
    E (e ω)) = (unif Ω).pr E :=
  pr_unif_comp (law_bijective e.bijective) E
/-- A variable is uniform if, for any two values, some permutation of the coins turns one into the
other. -/
theorem law_eq_unif_of_symm {X : Ω → Ω'} (h : ∀ a b, ∃ e : Ω ≃ Ω, ∀ ω,
    X (e ω) = a ↔ X ω = b) : law X = unif Ω' :=
  Law.eq_unif_of_mass_eq fun a b =>
      (h a b).elim fun e he => (pr_unif_equiv e (X · = a)).symm.trans (Law.pr_congr _ he)
end Uniform

/-! ## Uniform families -/

/-- A uniform family has independent uniform coordinates. -/
theorem unif_pi [Finite ι] (Ω : ι → Type*) [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] :
    unif (∀ i, Ω i) = Law.pi fun i => unif (Ω i) := by
  classical
  have := Fintype.ofFinite ι
  have := fun i => Fintype.ofFinite (Ω i)
  exact Law.ext_mass fun x => by
    simp only [Law.mass_pi, mass_unif, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib,
        Finset.prod_const_one]
theorem unif_fun (ι Ω : Type*) [Finite ι] [Finite Ω] [Nonempty Ω] : unif (ι → Ω) = (unif Ω).iid ι :=
    unif_pi _
theorem ex_unif_bool (φ : Bool → ℝ) : (unif Bool).ex φ = (φ false + φ true) / 2 := by
    simp [ex_unif, add_comm]
end Cslib.CryptoNotes
