/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.NL
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness

/-! # Tests for logspace-reduction closure of `CL`, `NL ⊆ CL`, `coNL ⊆ CL`, and `NC¹ ⊆ CL`

Concrete membership witnesses and class-inclusion checks for `LogSpaceReducible.mem_CL`,
`NL_subset_CL`, `coNL_subset_CL`, and `LUniformNC_one_subset_CL`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.NL

open Cslib.Complexity
open Cslib.Complexity.CatalyticStep
open Cslib.Circuits.Boolean
open Turing.MultiTapeTM

example : STCON ∈ CL encSTCON :=
  NL_subset_CL STCON.mem_NL

example : STCONᶜ ∈ CL encSTCON :=
  NL_subset_CL STCON.compl_mem_NL

example : STCONᶜ ∈ coNL encSTCON → STCONᶜ ∈ CL encSTCON :=
  fun h => coNL_subset_CL h

example : STCON ∈ CL encSTCON :=
  (LogSpaceReducible.refl encSTCON STCON).mem_CL (NL_subset_CL STCON.mem_NL)

example : LogspaceUniformNC 0 ⊆ CL encBits :=
  (LogspaceUniformNC_mono (Nat.zero_le 1)).trans LUniformNC_one_subset_CL

example : LogspaceUniformNC 1 ⊆ ZPP encBits :=
  LUniformNC_one_subset_CL.trans CL_subset_ZPP

example : STCON ∈ ZPP encSTCON :=
  CL_subset_ZPP (NL_subset_CL STCON.mem_NL)

example :
    let yesGraph : STCONInstance :=
      { n := 2
        s := 0
        t := 1
        adj := fun u v => decide (u = 0 ∧ v = 1) }
    let noGraph : STCONInstance :=
      { yesGraph with adj := fun _ _ => false }
    yesGraph ∈ STCON ∧ noGraph ∉ STCON := by
  intro yesGraph noGraph
  refine ⟨?_, ?_⟩
  · rw [mem_STCON]
    exact Relation.ReflTransGen.single (by simp [STCONInstance.Adj, yesGraph])
  · rw [mem_STCON]
    intro h
    have h01 := Relation.ReflTransGen.cases_head h
    rcases h01 with h01 | ⟨w, hw, _⟩
    · exact absurd h01 (by decide)
    · exact absurd hw (by simp [STCONInstance.Adj, noGraph])

end CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.NL
