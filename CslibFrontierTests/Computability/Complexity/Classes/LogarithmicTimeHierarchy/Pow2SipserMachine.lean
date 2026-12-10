/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.Pow2SipserMachine

/-!
# Tests for `Pow2SipserMachine` and `AlternatingLogTime`

Concrete boundary and evaluation witnesses for `pow2SipserSlice`, `pow2SipserLang`,
`exists_machine_pow2SipserLang`, and the `BoundedAltLogTime_eq_LH` characterization.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.LogarithmicTimeHierarchy.Pow2Sipser

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Depth-1 (`D = 1, k = 1, n = 2`) computes 2-input OR; depth-2 (`D = 2, k = 1, n = 4`)
computes `(x₀ ∧ x₁) ∨ (x₂ ∧ x₃)`. -/
example :
    pow2SipserSlice 1 2 ![false, false] = false ∧
    pow2SipserSlice 1 2 ![false, true] = true ∧
    pow2SipserSlice 1 2 ![true, false] = true ∧
    pow2SipserSlice 2 4 ![true, true, false, false] = true ∧
    pow2SipserSlice 2 4 ![false, false, true, true] = true ∧
    pow2SipserSlice 2 4 ![true, false, true, false] = false ∧
    pow2SipserSlice 2 4 ![false, true, false, true] = false := by
  decide

/-- Non-canonical input lengths and the degenerate depth `D = 0` all evaluate to `false`. -/
example :
    pow2SipserSlice 1 0 Fin.elim0 = false ∧
    pow2SipserSlice 1 1 ![true] = false ∧
    pow2SipserSlice 1 3 ![true, true, true] = false ∧
    pow2SipserSlice 2 2 ![true, true] = false ∧
    pow2SipserSlice 0 2 ![true, true] = false := by
  decide

/-- Concrete membership and non-membership witnesses for `pow2SipserLang 2`. -/
example :
    [true, true, false, false] ∈ pow2SipserLang 2 ∧
    [true, false, true, false] ∉ pow2SipserLang 2 ∧
    [true, true, true] ∉ pow2SipserLang 2 := by
  have h1 : [true, true, false, false] = List.ofFn ![true, true, false, false] := by decide
  have h2 : [true, false, true, false] = List.ofFn ![true, false, true, false] := by decide
  have h3 : [true, true, true] = List.ofFn ![true, true, true] := by decide
  rw [h1, h2, h3]
  simp only [← Language.slice_eq_true_iff, pow2SipserLang, Language.slice_ofSlices]
  decide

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
recording `altCount = 1` along every length-2 coin trace and distinguishing `[true]`, `[false]`,
and `[]`. -/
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
    M.AcceptsWithin [true] 2 M.initCfg ∧
    ¬ M.AcceptsWithin [false] 2 M.initCfg ∧
    ¬ M.AcceptsWithin [] 2 M.initCfg ∧
    M.altCount [true] [false, true] M.initCfg = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨false, fun b => by cases b <;> rfl⟩
  · rintro ⟨b, h⟩; cases b <;> exact absurd (h false) (by intro hc; cases hc)
  · rintro ⟨b, h⟩; cases b <;> exact absurd (h false) (by intro hc; cases hc)
  · decide

end CslibFrontierTests.Computability.Complexity.Classes.LogarithmicTimeHierarchy.Pow2Sipser
