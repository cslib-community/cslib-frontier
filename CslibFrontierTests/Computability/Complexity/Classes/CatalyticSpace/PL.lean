/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.PL
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness

/-! # Tests for `PL ⊆ CL` and its corollaries

Concrete witnesses exercising `logSpaceReducible_matPowThreshold_of_mem_PL`,
`CatalyticStep.PL_subset_CL`, `CatalyticStep.BPL_subset_CL`, `CatalyticStep.RL_subset_CL`,
`CatalyticStep.CeqL_subset_CL`, and `CatalyticStep.coCeqL_subset_CL` on `STCON`, `STCONᶜ`, and
concrete `L`/`RL`/`BPL` languages.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.PL

open Cslib.Complexity
open Cslib.Complexity.CatalyticStep
open Turing.MultiTapeTM

/-- `STCON` lies in `C=L`, `PL`, and `CL`, reduces in logspace to `MatPowThreshold` via
`logSpaceReducible_matPowThreshold_of_mem_PL`, and `STCONᶜ` lies in `coC=L` and `CL`, with
concrete yes/no graph witnesses. -/
example :
    STCON ∈ CL encSTCON ∧
    STCONᶜ ∈ CL encSTCON ∧
    LogSpaceReducible encSTCON encMatPowThreshold STCON MatPowThreshold ∧
    ({ n := 2, s := 0, t := 1, adj := fun u v => decide (u = 0 ∧ v = 1) } : STCONInstance) ∈ STCON ∧
    ({ n := 2, s := 0, t := 1, adj := fun _ _ => false } : STCONInstance) ∉ STCON := by
  have hCeq : STCON ∈ CeqL encSTCON := NL_subset_CeqL STCON.mem_NL
  have hPL : STCON ∈ PL encSTCON := CeqL_subset_PL hCeq
  have hcoCeq : STCONᶜ ∈ coCeqL encSTCON :=
    show (STCONᶜ)ᶜ ∈ CeqL encSTCON by simpa using hCeq
  refine ⟨CeqL_subset_CL hCeq, coCeqL_subset_CL hcoCeq,
    logSpaceReducible_matPowThreshold_of_mem_PL hPL, ?_, ?_⟩
  · rw [mem_STCON]
    exact Relation.ReflTransGen.single (by simp [STCONInstance.Adj])
  · rw [mem_STCON]
    intro h
    rcases Relation.ReflTransGen.cases_head h with hEq | ⟨_, hw, _⟩
    · exact absurd hEq (by decide)
    · exact absurd hw (by simp [STCONInstance.Adj])

/-- Concrete `RL` and `BPL` witnesses (`{true}` and `∅` over `Bool`) land in `CL encBool` via
`RL_subset_CL` and `BPL_subset_CL`. -/
example : ({true} : Set Bool) ∈ CL encBool ∧ (∅ : Set Bool) ∈ CL encBool := by
  have hTrueL : ({true} : Set Bool) ∈ L encBool :=
    ⟨id, ComputableInLogSpace.id, fun b => by simp⟩
  have hEmptyL : (∅ : Set Bool) ∈ L encBool :=
    ⟨fun _ => false, ComputableInLogSpace.const false, fun _ => by simp⟩
  exact ⟨RL_subset_CL (L_subset_RL hTrueL), BPL_subset_CL (L_subset_BPL hEmptyL)⟩

end CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.PL
