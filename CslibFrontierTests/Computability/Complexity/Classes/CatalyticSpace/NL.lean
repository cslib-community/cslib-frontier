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

Concrete graph boundary witnesses for `STCON` (multi-hop directed reachability, asymmetric
directionality, and `s = t` reflexivity with empty adjacency) and concrete language membership
witnesses exercising `LogSpaceReducible.mem_CL`, `NL_subset_CL`, `coNL_subset_CL`, and
`LUniformNC_one_subset_CL`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.NL

open Cslib.Complexity
open Cslib.Complexity.CatalyticStep
open Cslib.Circuits.Boolean
open Turing.MultiTapeTM

/-- Directed 3-vertex path `0 → 1 → 2` accepts `(0, 2)` while rejecting the reverse query `(2, 0)`
(testing edge asymmetry), and the `s = t` reflexivity boundary accepts even with no edges. -/
example :
    let adjPath : Fin 3 → Fin 3 → Bool := fun u v =>
      decide ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))
    let pathYes : STCONInstance := { n := 3, s := 0, t := 2, adj := adjPath }
    let pathRevNo : STCONInstance := { n := 3, s := 2, t := 0, adj := adjPath }
    let reflEmpty : STCONInstance := { n := 2, s := 1, t := 1, adj := fun _ _ => false }
    pathYes ∈ STCON ∧ pathRevNo ∉ STCON ∧ reflEmpty ∈ STCON := by
  intro adjPath pathYes pathRevNo reflEmpty
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_STCON]
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (b := (1 : Fin 3))
        (by simp [STCONInstance.Adj, pathYes, adjPath]))
      (Relation.ReflTransGen.single (by simp [STCONInstance.Adj, pathYes, adjPath]))
  · rw [mem_STCON]
    intro h
    rcases Relation.ReflTransGen.cases_head h with hEq | ⟨w, hw, _⟩
    · exact absurd hEq (by decide)
    · simp [STCONInstance.Adj, pathRevNo, adjPath] at hw
  · rw [mem_STCON]

/-- Concrete membership witnesses: both `STCON` and `STCONᶜ` lie in `CL encSTCON`, and the
identity reduction preserves `CL` membership via `LogSpaceReducible.mem_CL`. -/
example : STCON ∈ CL encSTCON ∧ STCONᶜ ∈ CL encSTCON ∧
    LogspaceUniformNC 1 ⊆ CL encBits := by
  have hstcon : STCON ∈ CL encSTCON := NL_subset_CL STCON.mem_NL
  have hcompl : STCONᶜ ∈ CL encSTCON :=
    coNL_subset_CL (show (STCONᶜ)ᶜ ∈ NL encSTCON by simpa using STCON.mem_NL)
  exact ⟨(LogSpaceReducible.refl encSTCON STCON).mem_CL hstcon, hcompl, LUniformNC_one_subset_CL⟩

end CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.NL
