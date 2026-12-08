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

/-- A term preserves pointwise multistep reduction of its substitution arguments. -/
theorem Red.subst_congr (t : Term S) {σ τ : Nat → Term S}
    (h : ∀ n, Red (σ n) (τ n)) : Red (t.subst σ) (t.subst τ) := by
  induction t generalizing σ τ with
  | sort => exact .refl
  | bvar n => exact h n
  | app _ _ ihf iha => exact Red.app (ihf h) (iha h)
  | lam _ _ ihA iht =>
    apply Red.lam (ihA h)
    apply iht
    intro n
    cases n with
    | zero => exact .refl
    | succ n => exact (h n).rename Nat.succ
  | pi _ _ ihA ihB =>
    apply Red.pi (ihA h)
    apply ihB
    intro n
    cases n with
    | zero => exact .refl
    | succ n => exact (h n).rename Nat.succ

/-- Beta convertibility is a congruence for application. -/
theorem Conv.app (hf : Conv f f') (ha : Conv a a') : Conv (.app f a) (.app f' a') := by
  apply Relation.EqvGen.trans _ (.app f' a) _
  · exact Relation.eqvGen_le (r' := fun x y => Conv (.app x a) (.app y a))
      (fun _ _ h => .rel _ _ (.appLeft h)) _ _ hf
  · exact Relation.eqvGen_le (r' := fun x y => Conv (.app f' x) (.app f' y))
      (fun _ _ h => .rel _ _ (.appRight h)) _ _ ha

/-- Beta convertibility is a congruence for annotated abstraction. -/
theorem Conv.lam (hA : Conv A A') (ht : Conv t t') : Conv (.lam A t) (.lam A' t') := by
  apply Relation.EqvGen.trans _ (.lam A' t) _
  · exact Relation.eqvGen_le (r' := fun x y => Conv (.lam x t) (.lam y t))
      (fun _ _ h => .rel _ _ (.lamDomain h)) _ _ hA
  · exact Relation.eqvGen_le (r' := fun x y => Conv (.lam A' x) (.lam A' y))
      (fun _ _ h => .rel _ _ (.lamBody h)) _ _ ht

/-- Beta convertibility is a congruence for dependent products. -/
theorem Conv.pi (hA : Conv A A') (hB : Conv B B') : Conv (.pi A B) (.pi A' B') := by
  apply Relation.EqvGen.trans _ (.pi A' B) _
  · exact Relation.eqvGen_le (r' := fun x y => Conv (.pi x B) (.pi y B))
      (fun _ _ h => .rel _ _ (.piDomain h)) _ _ hA
  · exact Relation.eqvGen_le (r' := fun x y => Conv (.pi A' x) (.pi A' y))
      (fun _ _ h => .rel _ _ (.piBody h)) _ _ hB

/-- Renaming preserves beta convertibility. -/
theorem Conv.rename (h : Conv t t') (ρ : Nat → Nat) :
    Conv (t.rename ρ) (t'.rename ρ) :=
  Relation.eqvGen_le (r' := fun (x y : Term S) => Conv (x.rename ρ) (y.rename ρ))
    (fun _ _ h => .rel _ _ (h.rename ρ)) _ _ h

/-- Substitution preserves beta convertibility. -/
theorem Conv.subst (h : Conv t t') (σ : Nat → Term S) :
    Conv (t.subst σ) (t'.subst σ) :=
  Relation.eqvGen_le (r' := fun (x y : Term S) => Conv (x.subst σ) (y.subst σ))
    (fun _ _ h => .rel _ _ (h.subst σ)) _ _ h

/-- A term preserves pointwise beta convertibility of its substitution arguments. -/
theorem Conv.subst_congr (t : Term S) {σ τ : Nat → Term S}
    (h : ∀ n, Conv (σ n) (τ n)) : Conv (t.subst σ) (t.subst τ) := by
  induction t generalizing σ τ with
  | sort => exact .refl _
  | bvar n => exact h n
  | app _ _ ihf iha => exact Conv.app (ihf h) (iha h)
  | lam _ _ ihA iht =>
    apply Conv.lam (ihA h)
    apply iht
    intro n
    cases n with
    | zero => exact .refl _
    | succ n => exact (h n).rename Nat.succ
  | pi _ _ ihA ihB =>
    apply Conv.pi (ihA h)
    apply ihB
    intro n
    cases n with
    | zero => exact .refl _
    | succ n => exact (h n).rename Nat.succ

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
