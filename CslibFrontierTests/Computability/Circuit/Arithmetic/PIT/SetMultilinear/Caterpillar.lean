/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.PIT.SetMultilinear.Caterpillar

/-!
# Tests for `CslibFrontier.Computability.Circuit.Arithmetic.PIT.SetMultilinear.Caterpillar`

Concrete witnesses exercising `SMCircuit.kill`, `SMCircuit.diffAt`, `SMCircuit.pivotList`,
`SMCircuit.poly_kill_eq_add_mul_diff`, `SMCircuit.caterpillarDecomp_spec`, and
`SMCircuit.decompBuildGates_le`.
-/

@[expose] public section

namespace CslibFrontierTests.SetMultilinearCaterpillar

open Cslib.Circuits.Arithmetic.SetMultilinearPIT Finset

/-- A 5-gate `SMCircuit ℤ 3 2` computing `2 * X (0, 0) * X (1, 1) * X (2, 0)`. -/
def sampleC : SMCircuit ℤ 3 2 where
  size := 5
  gates
    | ⟨0, _⟩ => .var 0 0 2
    | ⟨1, _⟩ => .var 1 1 1
    | ⟨2, _⟩ => .mul ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩
    | ⟨3, _⟩ => .var 2 0 1
    | ⟨4, _⟩ => .mul ⟨2, show 2 < 4 from by decide⟩ ⟨3, show 3 < 4 from by decide⟩
  blocks
    | ⟨0, _⟩ => {0}
    | ⟨1, _⟩ => {1}
    | ⟨2, _⟩ => {0, 1}
    | ⟨3, _⟩ => {2}
    | ⟨4, _⟩ => {0, 1, 2}
  blocks_nonempty i := by
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨0, by simp⟩
  typed i := by
    fin_cases i
    · rfl
    · rfl
    · exact ⟨by decide, by decide⟩
    · rfl
    · exact ⟨by decide, by decide⟩
  root := ⟨4, by decide⟩

/-- For `D = 2` (`τ = 2`), gate `2` (block `{0, 1}`) is the unique pivot gate of `sampleC`. -/
theorem pivotList_sampleC_two :
    sampleC.pivotList 2 = [⟨2, show 2 < 5 from by decide⟩] := by
  decide

/-- Single-step differentiation of `sampleC` at pivot gate `2` satisfies the decomposition
identity. -/
theorem poly_kill_sampleC :
    (sampleC.kill ∅).poly =
      (sampleC.kill {⟨2, show 2 < 5 from by decide⟩}).poly +
        (sampleC.diffAt ∅ ⟨2, show 2 < 5 from by decide⟩).poly *
          (sampleC.kill ∅).polyAt ⟨2, show 2 < 5 from by decide⟩ :=
  sampleC.poly_kill_eq_add_mul_diff ∅ ⟨2, show 2 < 5 from by decide⟩ (by decide)

/-- Caterpillar decomposition of `sampleC` at cap `D = 2` matches `sampleC.poly` with at most
`5 ^ 1` terms, at most `2` factors per term, and bounded intermediate gate copies. -/
theorem caterpillarDecomp_sampleC_two :
    let terms := sampleC.caterpillarDecomp 2
    SMCircuit.decompPoly terms = sampleC.poly ∧
    terms.length ≤ 5 ∧
    sampleC.decompBuildGates 2 ≤ 25 := by
  have hspec := sampleC.caterpillarDecomp_spec (D := 2) (by decide)
  have hgates := sampleC.decompBuildGates_le (D := 2) (by decide)
  have hcard : (sampleC.blocks sampleC.root).card = 3 := by decide
  rw [hcard] at hspec hgates
  exact ⟨hspec.1, by simpa [sampleC] using hspec.2.1, by simpa [sampleC] using hgates⟩

end CslibFrontierTests.SetMultilinearCaterpillar
