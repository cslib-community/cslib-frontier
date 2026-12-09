/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.PIT.SetMultilinear.Budget

/-!
# Tests for `CslibFrontier.Computability.Circuit.Arithmetic.PIT.SetMultilinear.Budget`

Concrete witnesses exercising `SMCircuit.HasConstBound`, `SMCircuit.stdBudget`, and
`SMCircuit.HasBudget` on sample circuits.
-/

@[expose] public section

namespace CslibFrontierTests.SetMultilinearBudget

open Cslib.Circuits.Arithmetic.SetMultilinearPIT Finset

/-- Sample circuit test for budget checks. -/
def sampleC : SMCircuit ℤ 3 2 where
  size := 3
  gates
    | ⟨0, _⟩ => .var 0 0 2
    | ⟨1, _⟩ => .var 1 1 3
    | ⟨2, _⟩ => .mul ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩
  blocks
    | ⟨0, _⟩ => {0}
    | ⟨1, _⟩ => {1}
    | ⟨2, _⟩ => {0, 1}
  blocks_nonempty i := by
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  typed i := by
    fin_cases i
    · rfl
    · rfl
    · exact ⟨by decide, by decide⟩
  root := ⟨2, by decide⟩

theorem sampleC_constBound : sampleC.HasConstBound 2 := by
  intro i
  fin_cases i
  · dsimp [sampleC]; decide
  · dsimp [sampleC]; decide
  · trivial

end CslibFrontierTests.SetMultilinearBudget
