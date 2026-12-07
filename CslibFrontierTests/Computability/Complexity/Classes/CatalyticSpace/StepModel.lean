/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepModel

/-! # Tests for native catalytic space (`CatalyticStep`)

Concrete boundary witnesses for `catalyticTape`, `IsBinaryCatalytic`, `CleanInWindow`, and
composition of `L_subset_CL`, `compl_mem_CL`, and `CL_subset_ZPP`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.StepModel

open Cslib.Complexity
open Cslib.Complexity.CatalyticStep

example : catalyticTape [true, false] (-1) = none := rfl
example : catalyticTape [true, false] 0 = some true := rfl
example : catalyticTape [true, false] 1 = some false := rfl
example : catalyticTape [true, false] 2 = none := rfl

example : IsBinaryCatalytic 2 (catalyticTape [true, false]) 0 := by
  refine ⟨by decide, by decide, fun z => ?_⟩
  split_ifs with h
  · have : z = 0 ∨ z = 1 := by omega
    rcases this with rfl | rfl <;> simp [catalyticTape]
  · by_cases h0 : 0 ≤ z
    · simp only [catalyticTape, h0, ↓reduceIte]
      exact List.getElem?_eq_none (by simp; omega)
    · simp [catalyticTape, h0]

example : ¬ IsBinaryCatalytic 2 (catalyticTape [true, false]) 3 := by
  rintro ⟨_, hle, _⟩
  omega

example : ¬ IsBinaryCatalytic 1 (catalyticTape [true, false]) 0 := by
  rintro ⟨_, _, hcells⟩
  have h1 := hcells 1
  simp [catalyticTape] at h1

example {α : Type} {enc : α ↪ List Bool} {A : Set α} (h : A ∈ L enc) :
    Aᶜ ∈ ZPP enc :=
  CL_subset_ZPP (compl_mem_CL (L_subset_CL h))

example {α : Type} {enc : α ↪ List Bool} {A : Set α} (h : Aᶜ ∈ CL enc) :
    A ∈ PSPACE enc :=
  CL_subset_PSPACE (compl_mem_CL_iff.mp h)

end CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.StepModel
