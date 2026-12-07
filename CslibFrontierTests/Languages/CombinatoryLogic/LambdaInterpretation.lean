/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.CombinatoryLogic.LambdaInterpretation

open Cslib Cslib.LambdaCalculus.LocallyNameless.Untyped

-- A normal SKI partial application can still contain a beta redex after interpretation.
example : Relation.Normal SKI.Red (SKI.app .K .I) := by
  rintro ⟨u, hu⟩
  cases hu with
  | red_head _ _ _ h => cases h
  | red_tail _ _ _ h => cases h

example : Term.FullBeta ((SKI.app .K .I).toLambda : Term Nat) (SKI.I.toLambda.abs) :=
  .base (.beta (SKI.toLambda_lc .K) (SKI.toLambda_lc .I))
