/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Syntax

/-!
# Scope and the free-variable dependence of substitution

`Scoped n t` means that the free de Bruijn indices of `t` are smaller than `n`. The bound
increases under an abstraction or a dependent product, including in its codomain. Substitution
preserves scope and depends only on the variables actually occurring in its argument. The latter
fact is useful when removing an unused declaration or extending a finite substitution.

## Main definitions

* `Term.Occurs`: whether a de Bruijn variable occurs free in a term.
* `Term.Scoped`: all free variable indices of a term lie below `n`.

## Main results

* `Term.scoped_iff`: the recursive scope condition is equivalent to bounding all free occurrences.
* `Term.Scoped.subst`: a substitution of scoped terms preserves scope.
* `Term.Scoped.instantiate`: instantiating one binder with a scoped term preserves scope.
* `Term.subst_congr_on`: substitutions agreeing on the free variables give equal terms.
* `Term.Scoped.subst_eq`: a closed term is invariant under every substitution.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem.Term

universe u
variable {S : Type u}

/-- Whether a de Bruijn variable occurs free in a term. -/
@[expose] def Occurs (n : Nat) : Term S → Prop
  | .sort _ => False
  | .bvar k => n = k
  | .app f a => Occurs n f ∨ Occurs n a
  | .lam A t => Occurs n A ∨ Occurs (n + 1) t
  | .pi A B => Occurs n A ∨ Occurs (n + 1) B

/-- All free variable indices of a term lie below `n`. -/
@[expose] def Scoped (n : Nat) : Term S → Prop
  | .sort _ => True
  | .bvar k => k < n
  | .app f a => Scoped n f ∧ Scoped n a
  | .lam A t => Scoped n A ∧ Scoped (n + 1) t
  | .pi A B => Scoped n A ∧ Scoped (n + 1) B

/-- The recursive scope condition is exactly the bound on free occurrences. -/
theorem scoped_iff {n : Nat} {t : Term S} : Scoped n t ↔ ∀ k, Occurs k t → k < n := by
  induction t generalizing n with
  | sort _ => simp [Scoped, Occurs]
  | bvar k => simp [Scoped, Occurs]
  | app f a ihf iha => simp [Scoped, Occurs, ihf, iha, or_imp, forall_and]
  | lam A t ihA iht | pi A t ihA iht =>
      simp only [Scoped, ihA, iht, Occurs]
      constructor
      · rintro ⟨hA, ht⟩ k (hk | hk)
        · exact hA k hk
        · exact Nat.lt_of_succ_lt_succ (ht (k + 1) hk)
      · intro h
        refine ⟨fun k hk => h k (.inl hk), ?_⟩
        intro k hk
        cases k with
        | zero => exact Nat.zero_lt_succ n
        | succ k => exact Nat.succ_lt_succ (h k (.inr hk))

/-- Renaming into a scope preserves the scope bound. -/
theorem Scoped.rename {t : Term S} {n m : Nat} (h : Scoped n t) (ρ : Nat → Nat)
    (hρ : ∀ k, k < n → ρ k < m) : Scoped m (rename ρ t) := by
  induction t generalizing n m ρ with
  | sort _ => trivial
  | bvar k => exact hρ k h
  | app f a ihf iha => exact ⟨ihf h.1 ρ hρ, iha h.2 ρ hρ⟩
  | lam A t ihA iht | pi A t ihA iht =>
      refine ⟨ihA h.1 ρ hρ, iht h.2 (liftRen ρ) ?_⟩
      intro k hk
      cases k with
      | zero => exact Nat.zero_lt_succ m
      | succ k => exact Nat.succ_lt_succ (hρ k (Nat.lt_of_succ_lt_succ hk))

/-- Substituting terms from the target scope preserves well-scopedness. -/
theorem Scoped.subst {t : Term S} {n m : Nat} (h : Scoped n t) (σ : Nat → Term S)
    (hσ : ∀ k, k < n → Scoped m (σ k)) : Scoped m (subst σ t) := by
  induction t generalizing n m σ with
  | sort _ => trivial
  | bvar k => exact hσ k h
  | app f a ihf iha => exact ⟨ihf h.1 σ hσ, iha h.2 σ hσ⟩
  | lam A t ihA iht | pi A t ihA iht =>
      refine ⟨ihA h.1 σ hσ, iht h.2 (liftSub σ) ?_⟩
      intro k hk
      cases k with
      | zero => exact Nat.zero_lt_succ m
      | succ k =>
          exact (hσ k (Nat.lt_of_succ_lt_succ hk)).rename Nat.succ
            (fun _ h => Nat.succ_lt_succ h)

/-- Instantiating one binder with a term in the outer scope preserves that scope. -/
theorem Scoped.instantiate {n : Nat} {t a : Term S} (ht : Scoped (n + 1) t)
    (ha : Scoped n a) : Scoped n (instantiate t a) := by
  apply ht.subst
  intro k hk
  cases k with
  | zero => exact ha
  | succ k => exact Nat.lt_of_succ_lt_succ hk

/-- A substitution depends only on the free variables of the substituted term. -/
theorem subst_congr_on (t : Term S) (σ τ : Nat → Term S)
    (h : ∀ k, Occurs k t → σ k = τ k) : subst σ t = subst τ t := by
  induction t generalizing σ τ with
  | sort _ => rfl
  | bvar k => exact h k rfl
  | app f a ihf iha =>
      exact congrArg₂ app (ihf σ τ (fun k hk => h k (.inl hk)))
        (iha σ τ (fun k hk => h k (.inr hk)))
  | lam A t ihA iht | pi A t ihA iht =>
      have hA := ihA σ τ (fun k hk => h k (.inl hk))
      have ht : subst (liftSub σ) t = subst (liftSub τ) t := by
        apply iht
        intro k hk
        cases k with
        | zero => rfl
        | succ k => exact congrArg (rename Nat.succ) (h k (.inr hk))
      first | exact congrArg₂ lam hA ht | exact congrArg₂ pi hA ht

/-- Substitutions that agree on a scope act identically on all terms in that scope. -/
theorem Scoped.subst_congr {t : Term S} {n : Nat} (ht : Scoped n t)
    (σ τ : Nat → Term S) (h : ∀ k, k < n → σ k = τ k) : Term.subst σ t = Term.subst τ t :=
  subst_congr_on t σ τ (fun k hk => h k (scoped_iff.mp ht k hk))

/-- Closed terms are invariant under arbitrary capture-avoiding substitutions. -/
theorem Scoped.subst_eq {t : Term S} (ht : Scoped 0 t) (σ : Nat → Term S) :
    Term.subst σ t = t := by
  rw [ht.subst_congr σ bvar (fun _ h => False.elim (Nat.not_lt_zero _ h)), subst_bvar]

end Cslib.LambdaCalculus.PureTypeSystem.Term
