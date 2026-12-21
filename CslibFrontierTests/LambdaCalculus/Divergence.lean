/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Untyped.Divergence
import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Untyped.FixedPoint

open Cslib LambdaCalculus.LocallyNameless Untyped Term

-- Curry's Y combinator is closed and locally closed without requiring fresh names.
example : (curry : Term PEmpty).LC := curry_lc

example (x : Nat) : (curry.app (fvar x)).fv = {x} := by simp

-- Curry's Y combinator joins `Y x` and `x (Y x)` on a concrete free variable.
example : Relation.Join (Relation.ReflTransGen FullBeta)
    (curry.app (fvar (0 : Nat))) ((fvar 0).app (curry.app (fvar 0))) :=
  curry_join (fvar 0) (.fvar 0)

-- `omega` cannot step to a distinct term such as `fvar 0`.
example : ¬ FullBeta (omega : Term Nat) (fvar 0) := by
  intro h
  have heq := omega_step_iff.mp h
  cases heq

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
