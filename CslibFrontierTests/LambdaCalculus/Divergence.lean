/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Untyped.Divergence

open Cslib LambdaCalculus.LocallyNameless Untyped Term

-- `omega` cannot step to a distinct term such as `fvar 0`.
example : ¬ FullBeta (omega : Term Nat) (fvar 0) := by
  intro h
  have heq := omega_step_iff.mp h
  cases heq

-- `omega`, `curry`, and `turing` have no normal form and no simple type over `Nat`.
example : ¬ Relation.Normalizable FullBeta (omega : Term Nat) := not_normalizable_omega
example : ¬ Relation.Normalizable FullBeta (curry : Term Nat) := not_normalizable_curry
example : ¬ Relation.Normalizable FullBeta (turing : Term Nat) := not_normalizable_turing

example : ¬ Stlc.Typing ([] : Context Nat (Stlc.Ty Unit)) curry
    ((.base () : Stlc.Ty Unit) |>.arrow (.base ())) :=
  not_typing_curry [] _

example : ¬ Stlc.Typing ([] : Context Nat (Stlc.Ty Unit)) turing
    ((.base () : Stlc.Ty Unit) |>.arrow (.base ())) :=
  not_typing_turing [] _

-- Boundary witness: without `HasFresh Var`, `omega : Term Unit` IS normalizable via `Xi.abs {()}`.
example : Relation.Normalizable FullBeta (omega : Term Unit) := by
  let selfApp : Term Unit := (app (bvar 0) (bvar 0)).abs
  have hself : selfApp.LC := .abs ∅ _ fun x _ => .app (.fvar x) (.fvar x)
  have hconst : ((fvar ()).abs : Term Unit).LC := .abs ∅ _ fun _ _ => .fvar ()
  have h₁ : FullBeta selfApp (fvar ()).abs :=
    .abs {()} fun x hx => (hx (by simp)).elim
  have h₂ : FullBeta ((fvar ()).abs.app selfApp) (fvar ()) := by
    simpa [open', openRec] using Xi.base (Beta.beta hconst hself)
  refine ⟨fvar (), .head (.appR hself h₁) (.single h₂), ?_⟩
  rintro ⟨_, h⟩
  cases h with
  | base h => cases h
