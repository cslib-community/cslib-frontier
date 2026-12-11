/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Typing

/-!
# Structural metatheory of pure type systems

Simultaneous substitution is proved for arbitrary specifications. A typed substitution maps each
source variable to a target term at its substituted declaration type; the target context must
be well formed. This one theorem supplies renaming, substitution for the newest variable, and
conversion of a context declaration.

## Main results

* `Typing.subst`: simultaneous typed substitution, including in dependent types.
* `Typing.rename`: transport through a context renaming.
* `Typing.instantiate`: eliminate the newest declaration using a term of its type.
* `Typing.convertContext`: replace a declaration by a convertible sorted type.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

universe u

variable {S : Type u} {P : Specification S}
variable {Γ Δ : List (Term S)} {t A B : Term S} {σ : Nat → Term S}

/-- A simultaneous substitution respecting all source variable declarations. -/
@[expose] def TypedSubstitution (P : Specification S) (Γ Δ : List (Term S))
    (σ : Nat → Term S) : Prop :=
  ∀ {n A}, Lookup Γ n A → Typing P Δ (σ n) (A.subst σ)

/-- Restrict a typed substitution by dropping the newest source declaration. -/
theorem TypedSubstitution.tail (hσ : TypedSubstitution P (B :: Γ) Δ σ) :
    TypedSubstitution P Γ Δ (σ ∘ Nat.succ) := by
  intro n A h
  simpa only [Term.subst_rename, Function.comp_apply] using hσ (Lookup.there h)

/-- Lift a typed substitution under a new, correspondingly substituted declaration. -/
theorem TypedSubstitution.lift (hσ : TypedSubstitution P Γ Δ σ) {s : S}
    (hA : Typing P Δ (A.subst σ) (.sort s)) :
    TypedSubstitution P (A :: Γ) (A.subst σ :: Δ) (Term.liftSub σ) := by
  intro n B h
  cases h with
  | here =>
      simpa only [Term.liftSub_zero, Term.subst_liftSub_rename] using Typing.var hA
  | there h =>
      simpa only [Term.liftSub_succ, Term.subst_liftSub_rename] using
        Typing.weaken (hσ h) hA

/-- Simultaneous typed substitution preserves every judgment of an arbitrary pure type system. -/
theorem Typing.subst (h : Typing P Γ t A) (hΔ : WellFormed P Δ)
    (hσ : TypedSubstitution P Γ Δ σ) : Typing P Δ (t.subst σ) (A.subst σ) := by
  induction h generalizing Δ σ with
  | sort h => exact hΔ.sort h
  | var _ _ => exact hσ .here
  | weaken _ _ iht _ =>
      simpa only [Term.subst_rename] using iht hΔ hσ.tail
  | pi _ _ hr ihA ihB =>
      have hA := ihA hΔ hσ
      exact .pi hA (ihB (.cons hΔ hA) (hσ.lift hA)) hr
  | lam _ _ hr _ ihA ihB iht =>
      have hA := ihA hΔ hσ
      exact .lam hA (ihB (.cons hΔ hA) (hσ.lift hA)) hr
        (iht (.cons hΔ hA) (hσ.lift hA))
  | app _ _ ihf iha =>
      simpa only [Term.subst, Term.subst_instantiate] using Typing.app (ihf hΔ hσ) (iha hΔ hσ)
  | conv _ _ hc iht ihB => exact .conv (iht hΔ hσ) (ihB hΔ hσ) (hc.subst σ)

/-- A renaming that transports source declarations to the corresponding target declarations. -/
@[expose] def ContextRenaming (Γ Δ : List (Term S)) (ρ : Nat → Nat) : Prop :=
  ∀ {n A}, Lookup Γ n A → Lookup Δ (ρ n) (A.rename ρ)

/-- Extending a context shifts all its variable declarations. -/
theorem ContextRenaming.weaken : ContextRenaming Γ (B :: Γ) Nat.succ := by
  intro n A h
  exact Lookup.there h

/-- Lift a context renaming through a binder in both contexts. -/
theorem ContextRenaming.lift {ρ : Nat → Nat} (hρ : ContextRenaming Γ Δ ρ) :
    ContextRenaming (A :: Γ) (A.rename ρ :: Δ) (Term.liftRen ρ) := by
  intro n B h
  cases h with
  | here =>
      have heq : (A.rename Nat.succ).rename (Term.liftRen ρ) =
          (A.rename ρ).rename Nat.succ := by
        rw [Term.rename_rename, Term.rename_rename]
        rfl
      rw [heq]
      exact .here
  | there h =>
      rw [Term.rename_rename, show Term.liftRen ρ ∘ Nat.succ = Nat.succ ∘ ρ from rfl,
        ← Term.rename_rename]
      exact .there (hρ h)

/-- Renaming preserves typing whenever it respects the declarations in the two contexts. -/
theorem Typing.rename (h : Typing P Γ t A) (hΔ : WellFormed P Δ) {ρ : Nat → Nat}
    (hρ : ContextRenaming Γ Δ ρ) : Typing P Δ (t.rename ρ) (A.rename ρ) := by
  have hσ : TypedSubstitution P Γ Δ (fun n => .bvar (ρ n)) := by
    intro n B hn
    simpa only [Term.subst_eq_rename] using Typing.of_lookup hΔ (hρ hn)
  simpa only [Term.subst_eq_rename] using h.subst hΔ hσ

/-- Weakening below a binder shifts the surrounding context and preserves its newest variable. -/
theorem Typing.weakenUnder (h : Typing P (A :: Γ) t B) {D : Term S} {s : S}
    (hD : Typing P Γ D (.sort s)) :
    Typing P (A.rename Nat.succ :: D :: Γ)
      (t.rename (Term.liftRen Nat.succ)) (B.rename (Term.liftRen Nat.succ)) := by
  cases h.wellFormed with
  | cons hΓ hA =>
      exact h.rename (.cons (.cons hΓ hD) (hA.weaken hD)) ContextRenaming.weaken.lift

/-- Substitution for the newest variable removes one context declaration. -/
theorem Typing.instantiate (h : Typing P (A :: Γ) t B) {a : Term S}
    (ha : Typing P Γ a A) : Typing P Γ (t.instantiate a) (B.instantiate a) := by
  have hσ : TypedSubstitution P (A :: Γ) Γ (fun | 0 => a | n + 1 => .bvar n) := by
    intro n C hn
    cases hn with
    | here =>
        change Typing P Γ a ((A.rename Nat.succ).instantiate a)
        rw [Term.instantiate_rename_succ]
        exact ha
    | there hn =>
        change Typing P Γ (.bvar _) ((Term.rename Nat.succ _).instantiate a)
        rw [Term.instantiate_rename_succ]
        exact Typing.of_lookup ha.wellFormed hn
  exact h.subst ha.wellFormed hσ

/-- A declaration may be replaced by any convertible type that is itself sorted. -/
theorem Typing.convertContext (h : Typing P (A :: Γ) t B) {A' : Term S} {s' : S}
    (hA' : Typing P Γ A' (.sort s')) (hc : Conv A A') : Typing P (A' :: Γ) t B := by
  cases h.wellFormed with
  | cons hΓ hA =>
      have hΓ' := WellFormed.cons hΓ hA'
      have hσ : TypedSubstitution P (A :: Γ) (A' :: Γ) Term.bvar := by
        intro n C hn
        rw [Term.subst_bvar]
        cases hn with
        | here =>
            exact .conv (.var hA') (hA.weaken hA')
              (Conv.rename (Relation.EqvGen.symm _ _ hc) Nat.succ)
        | there hn => exact Typing.of_lookup hΓ' (.there hn)
      simpa only [Term.subst_bvar] using h.subst hΓ' hσ

end Cslib.LambdaCalculus.PureTypeSystem
