/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Multistep Transitions from Terminal States

Basic properties of `Cslib.LTS.MTr` starting from a terminal (`Cslib.LTS.IsTerminal`) state.

## Main results

* `Cslib.LTS.MTr.eq_nil_of_isTerminal`: any multistep transition starting at a terminal state has
  an empty label trace and ends at that same state.
-/

public section

namespace Cslib.LTS

/-- Any multistep transition starting from a terminal state has an empty trace and stays at that
state. -/
theorem MTr.eq_nil_of_isTerminal {State Label : Type*} {lts : LTS State Label}
    {s t : State} {μs : List Label}
    (h : lts.MTr s μs t) (hterm : lts.IsTerminal s) :
    μs = [] ∧ s = t := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | stepL htr _ => exact absurd htr (hterm _ _)

end Cslib.LTS
