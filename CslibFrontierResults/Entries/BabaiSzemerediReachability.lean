/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Algebra.Group.StraightLineProgram

/-! # Babai–Szemerédi straight-line program reachability bound -/

register_result "babai-szemeredi-reachability" where
  title := "Babai–Szemerédi reachability theorem: (1 + ⌊log₂ |G|⌋)² straight-line programs"
  topic := "algebraic complexity"
  sources := [
    { paper := BabaiSzemeredi1984, theorem := "Theorem 3.1",
      locator := "FOCS 1984, pp. 229–240" }
  ]
  theorems := [Cslib.Group.StraightLineProgram.babai_szemeredi_reachability]
  scope := "For every finite group G, subset S : Set G, and g ∈ Subgroup.closure S, there exists \
    a well-formed straight-line program prog : List (SLPInstr S) of length at most \
    (1 + Nat.log 2 (Nat.card G)) ^ 2 evaluating to g via slpEval Subtype.val prog. Length counts \
    all gen, inv, and mul steps; the empty program evaluates to 1 so 1 ∈ Subgroup.closure ∅ is \
    reached in length 0. Abstract finite-group bound without black-box oracle encoding."
