/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.Eta

open Cslib LambdaCalculus.LocallyNameless Stlc Untyped Untyped.Term

example {Base : Type} {Γ : Context Nat (Ty Base)} {t t' : Term Nat} {τ : Ty Base}
    (h : Typing Γ t τ) (step : Untyped.Term.FullBetaEta t t') : Typing Γ t' τ :=
  Stlc.FullBetaEta.preservation step h

-- The eta side condition forbids capturing the function's argument.
example : ¬ Eta (Var := Nat) (abs (app (bvar 0) (bvar 0))) (bvar 0) := by
  intro h
  cases h with
  | eta hc => cases hc
