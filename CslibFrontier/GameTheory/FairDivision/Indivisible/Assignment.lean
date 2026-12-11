/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Defs

/-! # Fibers of complete assignments -/

public section

namespace Cslib.GameTheory.FairDivision.Indivisible

/-- All items assigned to the given agent. -/
@[expose] def assignmentFiber {Item Agent : Type*} [Fintype Item] [DecidableEq Agent]
    (assign : Item → Agent) (agent : Agent) : Finset Item :=
  Finset.univ.filter fun item => assign item = agent

/-- An item is in the fiber precisely when assigned to its recipient. -/
@[simp] theorem mem_assignmentFiber {Item Agent : Type*} [Fintype Item] [DecidableEq Agent]
    {assign : Item → Agent} {item : Item} {agent : Agent} :
    item ∈ assignmentFiber assign agent ↔ assign item = agent := by
  simp [assignmentFiber]

end Cslib.GameTheory.FairDivision.Indivisible
