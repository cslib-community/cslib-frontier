/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Syntax
public import Mathlib.Logic.Relation

/-!
# Beta reduction for pure type systems

Full beta reduction on annotated dependent lambda terms reduces in both components of lambdas
and products, including type annotations. Reduction does not depend on the chosen sort axioms or
product rules. `Red` and `Conv` use Mathlib's reflexive transitive and equivalence closures.

## Main results

* `Beta.rename` and `Beta.subst`: full beta reduction is stable under renaming and substitution.
* `Red.subst_congr` and `Conv.subst_congr`: pointwise related substitutions act on whole terms.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

universe u

variable {S : Type u}

/-- Full beta reduction, including reduction inside annotations and dependent products. -/
inductive Beta : Term S → Term S → Prop
  /-- Contract a beta redex by capture-avoiding substitution. -/
  | beta (A t u : Term S) : Beta (.app (.lam A t) u) (t.instantiate u)
  /-- Reduce the function of an application. -/
  | appLeft {f f' a : Term S} : Beta f f' → Beta (.app f a) (.app f' a)
  /-- Reduce the argument of an application. -/
  | appRight {f a a' : Term S} : Beta a a' → Beta (.app f a) (.app f a')
  /-- Reduce a lambda's domain annotation. -/
  | lamDomain {A A' t : Term S} : Beta A A' → Beta (.lam A t) (.lam A' t)
  /-- Reduce a lambda's body. -/
  | lamBody {A t t' : Term S} : Beta t t' → Beta (.lam A t) (.lam A t')
  /-- Reduce a dependent product's domain. -/
  | piDomain {A A' B : Term S} : Beta A A' → Beta (.pi A B) (.pi A' B)
  /-- Reduce a dependent product's codomain under its binder. -/
  | piBody {A B B' : Term S} : Beta B B' → Beta (.pi A B) (.pi A B')

/-- Zero or more full beta-reduction steps. -/
abbrev Red : Term S → Term S → Prop := Relation.ReflTransGen Beta

/-- Beta convertibility, the equivalence closure of full beta reduction. -/
abbrev Conv : Term S → Term S → Prop := Relation.EqvGen Beta

variable {a a' f f' t t' A A' B B' : Term S}

/-- Full beta reduction commutes with capture-avoiding simultaneous substitution. -/
theorem Beta.subst (h : Beta t t') (σ : Nat → Term S) :
    Beta (t.subst σ) (t'.subst σ) := by
  induction h generalizing σ with
  | beta A t a =>
    simpa only [Term.subst, Term.subst_instantiate] using
      Beta.beta (A.subst σ) (t.subst (Term.liftSub σ)) (a.subst σ)
  | appLeft _ ih => exact .appLeft (ih σ)
  | appRight _ ih => exact .appRight (ih σ)
  | lamDomain _ ih => exact .lamDomain (ih σ)
  | lamBody _ ih => exact .lamBody (ih (Term.liftSub σ))
  | piDomain _ ih => exact .piDomain (ih σ)
  | piBody _ ih => exact .piBody (ih (Term.liftSub σ))

/-- Full beta reduction commutes with arbitrary variable renamings. -/
theorem Beta.rename (h : Beta t t') (ρ : Nat → Nat) :
    Beta (t.rename ρ) (t'.rename ρ) := by
  simpa only [Term.subst_eq_rename] using h.subst (fun n => .bvar (ρ n))

/-- Reduce both components of an application by any finite number of steps. -/
theorem Red.app (hf : Red f f') (ha : Red a a') : Red (.app f a) (.app f' a') :=
  (hf.lift (fun t => Term.app t a) (fun _ _ => Beta.appLeft)).trans
    (ha.lift (fun t => Term.app f' t) (fun _ _ => Beta.appRight))

/-- Reduce a lambda's annotation and body by any finite number of steps. -/
theorem Red.lam (hA : Red A A') (ht : Red t t') : Red (.lam A t) (.lam A' t') :=
  (hA.lift (fun B => Term.lam B t) (fun _ _ => Beta.lamDomain)).trans
    (ht.lift (fun u => Term.lam A' u) (fun _ _ => Beta.lamBody))

/-- Reduce a dependent product's domain and codomain by any finite number of steps. -/
theorem Red.pi (hA : Red A A') (hB : Red B B') : Red (.pi A B) (.pi A' B') :=
  (hA.lift (fun C => Term.pi C B) (fun _ _ => Beta.piDomain)).trans
    (hB.lift (fun C => Term.pi A' C) (fun _ _ => Beta.piBody))

/-- Renaming preserves multistep reduction. -/
theorem Red.rename (h : Red t t') (ρ : Nat → Nat) : Red (t.rename ρ) (t'.rename ρ) :=
  h.lift (Term.rename ρ) (fun _ _ h => h.rename ρ)

/-- Substitution preserves multistep reduction. -/
theorem Red.subst (h : Red t t') (σ : Nat → Term S) : Red (t.subst σ) (t'.subst σ) :=
  h.lift (Term.subst σ) (fun _ _ h => h.subst σ)

private theorem subst_congr_of {R : Term S → Term S → Prop}
    (hrefl : ∀ t, R t t)
    (happ : ∀ {f f' a a'}, R f f' → R a a' → R (.app f a) (.app f' a'))
    (hlam : ∀ {A A' t t'}, R A A' → R t t' → R (.lam A t) (.lam A' t'))
    (hpi : ∀ {A A' B B'}, R A A' → R B B' → R (.pi A B) (.pi A' B'))
    (hshift : ∀ {t t'}, R t t' → R (t.rename Nat.succ) (t'.rename Nat.succ))
    (t : Term S) {σ τ : Nat → Term S} (h : ∀ n, R (σ n) (τ n)) :
    R (t.subst σ) (t.subst τ) := by
  have hlift : ∀ {σ τ : Nat → Term S}, (∀ n, R (σ n) (τ n)) →
      ∀ n, R (Term.liftSub σ n) (Term.liftSub τ n)
    | _, _, _, 0 => hrefl _
    | _, _, h, n + 1 => hshift (h n)
  induction t generalizing σ τ with
  | sort => exact hrefl _
  | bvar n => exact h n
  | app _ _ ihf iha => exact happ (ihf h) (iha h)
  | lam _ _ ihA iht => exact hlam (ihA h) (iht (hlift h))
  | pi _ _ ihA ihB => exact hpi (ihA h) (ihB (hlift h))

/-- A term preserves pointwise multistep reduction of its substitution arguments. -/
theorem Red.subst_congr (t : Term S) {σ τ : Nat → Term S}
    (h : ∀ n, Red (σ n) (τ n)) : Red (t.subst σ) (t.subst τ) :=
  subst_congr_of (fun _ => .refl) Red.app Red.lam Red.pi (fun h => h.rename Nat.succ) t h

/-- Any term map preserving single beta steps preserves beta convertibility. -/
theorem Conv.lift {T : Type*} (g : Term S → Term T)
    (hg : ∀ {x y : Term S}, Beta x y → Beta (g x) (g y))
    (h : Conv t t') : Conv (g t) (g t') :=
  Relation.eqvGen_le (r' := fun x y => Conv (g x) (g y))
    (fun _ _ h => .rel _ _ (hg h)) _ _ h

private theorem Conv.lift₂ (g : Term S → Term S → Term S)
    (h₁ : ∀ {x x' y : Term S}, Beta x x' → Beta (g x y) (g x' y))
    (h₂ : ∀ {x y y' : Term S}, Beta y y' → Beta (g x y) (g x y'))
    (hx : Conv a a') (hy : Conv t t') : Conv (g a t) (g a' t') :=
  .trans _ (g a' t) _ (hx.lift (fun x => g x t) h₁) (hy.lift (g a') h₂)

/-- Beta convertibility is a congruence for application. -/
theorem Conv.app (hf : Conv f f') (ha : Conv a a') : Conv (.app f a) (.app f' a') :=
  Conv.lift₂ .app (fun h => .appLeft h) (fun h => .appRight h) hf ha

/-- Beta convertibility is a congruence for annotated abstraction. -/
theorem Conv.lam (hA : Conv A A') (ht : Conv t t') : Conv (.lam A t) (.lam A' t') :=
  Conv.lift₂ .lam (fun h => .lamDomain h) (fun h => .lamBody h) hA ht

/-- Beta convertibility is a congruence for dependent products. -/
theorem Conv.pi (hA : Conv A A') (hB : Conv B B') : Conv (.pi A B) (.pi A' B') :=
  Conv.lift₂ .pi (fun h => .piDomain h) (fun h => .piBody h) hA hB

/-- Renaming preserves beta convertibility. -/
theorem Conv.rename (h : Conv t t') (ρ : Nat → Nat) :
    Conv (t.rename ρ) (t'.rename ρ) :=
  h.lift (Term.rename ρ) (fun h => h.rename ρ)

/-- Substitution preserves beta convertibility. -/
theorem Conv.subst (h : Conv t t') (σ : Nat → Term S) :
    Conv (t.subst σ) (t'.subst σ) :=
  h.lift (Term.subst σ) (fun h => h.subst σ)

/-- A term preserves pointwise beta convertibility of its substitution arguments. -/
theorem Conv.subst_congr (t : Term S) {σ τ : Nat → Term S}
    (h : ∀ n, Conv (σ n) (τ n)) : Conv (t.subst σ) (t.subst τ) :=
  subst_congr_of .refl Conv.app Conv.lam Conv.pi (fun h => h.rename Nat.succ) t h

/-- Instantiating beta-convertible terms with the same argument yields convertible terms. -/
theorem Conv.instantiate_left (h : Conv t t') (a : Term S) :
    Conv (t.instantiate a) (t'.instantiate a) :=
  h.subst _

/-- Instantiating a term with beta-convertible arguments yields convertible terms. -/
theorem Conv.instantiate_right (t : Term S) (h : Conv a a') :
    Conv (t.instantiate a) (t.instantiate a') :=
  Conv.subst_congr t fun | 0 => h | _ + 1 => .refl _

/-- An application step reduces one component or contracts a beta redex at the root. -/
theorem Beta.app_inv {u : Term S} (h : Beta (.app f a) u) :
    (∃ f', Beta f f' ∧ u = .app f' a) ∨
      (∃ a', Beta a a' ∧ u = .app f a') ∨
        (∃ A t, f = .lam A t ∧ u = t.instantiate a) := by
  cases h with
  | beta => exact .inr (.inr ⟨_, _, rfl, rfl⟩)
  | appLeft h => exact .inl ⟨_, h, rfl⟩
  | appRight h => exact .inr (.inl ⟨_, h, rfl⟩)

/-- Renaming creates no beta redexes: every step of a renamed term reflects to a step
of the original term. No injectivity assumption on the renaming is required. -/
theorem Beta.rename_inv {ρ : Nat → Nat} {u : Term S} (h : Beta (t.rename ρ) u) :
    ∃ t', Beta t t' ∧ u = t'.rename ρ := by
  induction t generalizing ρ u with
  | sort => cases h
  | bvar => cases h
  | app f a ihf iha =>
    rcases h.app_inv with ⟨f', hf, rfl⟩ | ⟨a', ha, rfl⟩ | ⟨A, b, hf, rfl⟩
    · obtain ⟨g, hg, rfl⟩ := ihf hf
      exact ⟨.app g a, .appLeft hg, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := iha ha
      exact ⟨.app f b, .appRight hb, rfl⟩
    · cases f with
      | sort => cases hf
      | bvar => cases hf
      | app => cases hf
      | pi => cases hf
      | lam C d =>
        cases hf
        exact ⟨d.instantiate a, .beta C d a, (Term.rename_instantiate ρ d a).symm⟩
  | lam A t ihA iht =>
    cases h with
    | lamDomain h =>
      obtain ⟨C, hC, rfl⟩ := ihA h
      exact ⟨.lam C t, .lamDomain hC, rfl⟩
    | lamBody h =>
      obtain ⟨u, hu, rfl⟩ := iht h
      exact ⟨.lam A u, .lamBody hu, rfl⟩
  | pi A B ihA ihB =>
    cases h with
    | piDomain h =>
      obtain ⟨C, hC, rfl⟩ := ihA h
      exact ⟨.pi C B, .piDomain hC, rfl⟩
    | piBody h =>
      obtain ⟨D, hD, rfl⟩ := ihB h
      exact ⟨.pi A D, .piBody hD, rfl⟩

end Cslib.LambdaCalculus.PureTypeSystem
