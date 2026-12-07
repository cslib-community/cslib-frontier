/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.CombinatoryLogic.LambdaBracketAbstraction

open Cslib LambdaCalculus.LocallyNameless.Untyped Term

-- The arguments are free lambda variables, and their ordering is observable in the result.
example :
    let p : SKI.Polynomial 2 := .app (.var 1) (.var 0)
    Relation.ReflTransGen FullBeta
      ((p.toSKI.toLambda : Term Nat).multiApp [fvar 7, fvar 11])
      (app (fvar 11) (fvar 7)) := by
  intro p
  simpa [p, SKI.Polynomial.interpretLambda] using
    p.toSKI_toLambda [fvar 7, fvar 11] rfl (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact .fvar _)
