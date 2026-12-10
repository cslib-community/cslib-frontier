/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.BooleanHierarchy.Kadin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! Concrete block-level membership checks for `kadinChain` and `allWordsIn`. -/

namespace CslibFrontierTests.Kadin

open Cslib.Complexity Turing.MultiTapeTM Polynomial

private abbrev sampleE : Set (List Bool × List Bool) :=
  {y | y.2.headD false = true}

/-- Level-2 `kadinChain`: `[false, true]` has block 2 in `sampleE` and block 1 outside level 1. -/
example : ([], [false, true]) ∈ kadinChain encBits (1 : ℕ[X]) sampleE 2 := by
  have hsplit : ([false, true] : List Bool) = [false] ++ [true] := rfl
  rw [hsplit]
  have h1 : ([false] : List Bool).length =
      (1 • (1 : ℕ[X])).eval (encBits ([] : List Bool)).length := by simp
  rw [mem_kadinChain_succ_append h1]
  refine ⟨rfl, ?_⟩
  have h0 : ([] : List Bool).length =
      (0 • (1 : ℕ[X])).eval (encBits ([] : List Bool)).length := by simp
  simpa [sampleE] using (mem_kadinChain_succ_append (E := sampleE) (y := [false]) h0).not.mpr
    (by simp [sampleE])

/-- `allWordsIn`: `[true, true]` has both 1-bit blocks in `sampleE`. -/
example : ([], [true, true]) ∈ allWordsIn encBits (1 : ℕ[X]) sampleE 2 := by
  have hsplit : ([true, true] : List Bool) = [true] ++ [true] := rfl
  rw [hsplit]
  have h1 : ([true] : List Bool).length = (1 : ℕ[X]).eval (encBits ([] : List Bool)).length := by
    simp
  rw [mem_allWordsIn_succ_append h1]
  refine ⟨rfl, ?_⟩
  simpa using (mem_allWordsIn_succ_append (E := sampleE) (d := 0) (z := []) h1).mpr
    ⟨rfl, by simp [allWordsIn]⟩

end CslibFrontierTests.Kadin
