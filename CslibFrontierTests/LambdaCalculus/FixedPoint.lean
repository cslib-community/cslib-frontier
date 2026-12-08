/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Untyped.FixedPoint

open Cslib LambdaCalculus.LocallyNameless.Untyped Term

-- Free variables are permitted by the fixed-point theorem.
example (x : Nat) : Relation.ReflTransGen FullBeta
    (turing.app (fvar x)) ((fvar x).app (turing.app (fvar x))) :=
  turing_unfold _ (.fvar x)

example (x : Nat) : (turing.app (fvar x)).fv = {x} := by simp

-- Fixed points do not require a supply of free-variable names.
example : (turing : Term PEmpty).LC := turing_lc

example (f : Term PEmpty) (hf : f.LC) :
    Relation.ReflTransGen FullBeta (turing.app f) (f.app (turing.app f)) :=
  turing_unfold f hf
