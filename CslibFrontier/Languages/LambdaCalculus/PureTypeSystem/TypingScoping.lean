/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Scoping
public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Typing

/-!
# Typing rules exclude escaping variables

Both the subject and the type of every derivable judgment are scoped by the actual context
length. This checks the binding convention at the interface between syntax and typing, including
the dependent result of application. Empty-context judgments therefore have closed subjects and
closed types, which are invariant under arbitrary substitutions.

## Main results

* `Typing.scoped`: every derivable judgment has subject and type scoped by the context length.
* `Typing.closed_subst`: empty-context judgments are invariant under arbitrary substitutions.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

universe u
variable {S : Type u}

/-- Typing bounds every free index in both its subject and its type by the context length. -/
theorem Typing.scoped {P : Specification S} {Γ : List (Term S)} {t A : Term S}
    (h : Typing P Γ t A) : Term.Scoped Γ.length t ∧ Term.Scoped Γ.length A := by
  induction h with
  | sort _ => exact ⟨trivial, trivial⟩
  | var _ ih =>
      exact ⟨Nat.zero_lt_succ _, ih.1.rename Nat.succ (fun _ h => Nat.succ_lt_succ h)⟩
  | weaken _ _ ih _ =>
      exact ⟨ih.1.rename Nat.succ (fun _ h => Nat.succ_lt_succ h),
        ih.2.rename Nat.succ (fun _ h => Nat.succ_lt_succ h)⟩
  | pi _ _ _ ihA ihB => exact ⟨⟨ihA.1, ihB.1⟩, trivial⟩
  | lam _ _ _ _ ihA ihB iht => exact ⟨⟨ihA.1, iht.1⟩, ⟨ihA.1, ihB.1⟩⟩
  | app _ _ ihf iha => exact ⟨⟨ihf.1, iha.1⟩, ihf.2.2.instantiate iha.1⟩
  | conv _ _ _ iht ihB => exact ⟨iht.1, ihB.1⟩

/-- Neither a term nor its type in an empty-context judgment depends on a substitution. -/
theorem Typing.closed_subst {P : Specification S} {t A : Term S}
    (h : Typing P [] t A) (σ : Nat → Term S) : t.subst σ = t ∧ A.subst σ = A :=
  ⟨h.scoped.1.subst_eq σ, h.scoped.2.subst_eq σ⟩

end Cslib.LambdaCalculus.PureTypeSystem
