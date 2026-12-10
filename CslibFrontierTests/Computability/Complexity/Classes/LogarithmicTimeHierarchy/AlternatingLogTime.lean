/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime

/-!
# Tests for `AlternatingLogTime`

Concrete boundary and evaluation witnesses for `readIndexBits`, `RandomAccessAltCfg.indexAddr`,
`RandomAccessAltMachine` execution and halted-state lemmas (`next_of_halted`, `stepCoins_of_halted`,
`altCount_of_halted`), and `BoundedAltLogTime_eq_LH`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AltLogTime

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- `readIndexBits` stops at the first blank (`none`) cell and `indexAddr` decodes the
little-endian prefix (ignoring non-blank symbols after a blank gap or at negative indices). -/
example :
    let tape : ℤ → Option Bool := fun z =>
      if z = 0 then some true
      else if z = 1 then some false
      else if z = 2 then some true
      else if z = 4 then some true
      else none
    let cfg : RandomAccessAltCfg 0 Unit :=
      { state := (), indexTape := tape, indexPos := 0,
        workTapes := Fin.elim0, workTapePos := Fin.elim0, steps := 5 }
    readIndexBits tape 6 0 = [true, false, true] ∧ cfg.indexAddr = 5 := by
  decide

/-- Concrete 1-alternation `RandomAccessAltMachine` boundary witness: an existential initial state
branches to a universal query state inspecting `input[0]?` (returning `none` on empty input `[]`),
recording `altCount = 1` along every length-2 coin trace, distinguishing `[true]`, `[false]`, and
`[]`, and satisfying halted-state stability (`next_of_halted`, `stepCoins_of_halted`,
`altCount_of_halted`). -/
example :
    let M : RandomAccessAltMachine 0 (Fin 4) :=
      { q₀ := 0
        kind | 0 => .existential | 1 => .universal | 2 => .accept | 3 => .reject
        tr q ib is ws _ :=
          let next := match q with
            | 0 => 1
            | 1 => if ib == some true then 2 else 3
            | q => q
          { nextState := next, indexWrite := is, indexDir := 0,
            workWrite := ws, workDir := fun _ => 0 } }
    let accCfg : RandomAccessAltCfg 0 (Fin 4) := { M.initCfg with state := 2 }
    M.AcceptsWithin [true] 2 M.initCfg ∧
    ¬ M.AcceptsWithin [false] 2 M.initCfg ∧
    ¬ M.AcceptsWithin [] 2 M.initCfg ∧
    M.altCount [true] [false, true] M.initCfg = 1 ∧
    M.next [true] false accCfg = accCfg ∧
    M.stepCoins [true] [false, true] accCfg = accCfg ∧
    M.altCount [true] [false, true] accCfg = 0 := by
  intro M accCfg
  have hhalted : M.IsHalted accCfg.state := Or.inl rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨false, fun b => by cases b <;> rfl⟩
  · rintro ⟨b, h⟩; cases b <;> exact absurd (h false) (by intro hc; cases hc)
  · rintro ⟨b, h⟩; cases b <;> exact absurd (h false) (by intro hc; cases hc)
  · decide
  · exact M.next_of_halted [true] false hhalted
  · exact M.stepCoins_of_halted [true] [false, true] hhalted
  · exact M.altCount_of_halted [true] [false, true] hhalted

/-- Headline witness: `BoundedAltLogTime_eq_LH` identifies `BoundedAltLogTime encBits` with
`LH encBits` and lifts `Set.univ ∈ LH encBits` into `BoundedAltLogTime encBits`. -/
example :
    BoundedAltLogTime encBits = LH encBits ∧
    (Set.univ : Set (List Bool)) ∈ BoundedAltLogTime encBits := by
  refine ⟨BoundedAltLogTime_eq_LH encBits, ?_⟩
  rw [BoundedAltLogTime_eq_LH encBits]
  exact ⟨⊤, fun _ _ => ⟨fun _ => by simp only [FirstOrder.Language.Sentence.realize_top],
    fun _ => Set.mem_univ _⟩⟩

end CslibFrontierTests.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AltLogTime
