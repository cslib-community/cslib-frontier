/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkCell

/-!
# Native work-cell operations across the origin

A width-two logical tape contains the largest fitting symbol to the left of zero. A read replaces
a dirty scratch word, a blank write erases that negative block, and a move crosses to zero. Each
test uses the physical run from the stated initial configuration.
-/

namespace CslibFrontierTests.UniversalWorkCell

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Turing.MultiTapeTM.Universal.WorkCell

private def logical (p : ℤ) : Option ℕ := if p = -1 then some 1 else some 0

private def reader : Cfg 3 Bool Unit [true] :=
  ⟨none, 2, ![tape 2 logical, tapeOfList [false], tapeOfList [true, true]], ![-2, 0, 0], [false]⟩

private def writer : Cfg 3 Bool Unit [true] :=
  ⟨none, 2, ![tapeOfList [], tape 2 logical, tapeOfList [true, true]], ![0, -2, 0], [false]⟩

example :
    let c := reader.withState (some transfer.q₀)
    let f := transfer.runFrom c 7
    transfer.HaltsAt c 7 ∧ f.workTapes 1 = tapeOfList [true, true] ∧
      f.workTapes 2 = reader.workTapes 2 ∧ f.workTapePos = reader.workTapePos ∧
      (MultiTapeNTM.RunPath.ofDeterministic transfer c 7).visitedByTapeHead 0 ⊆
        Finset.Icc (-2) 0 := by
  have h := read_run reader (w := 2) (by decide) logical (-1) (WidthAt.unary 2) rfl rfl rfl
    (fun z hz => (tapeOfList_eq_none_iff [false] z).mpr (by simp; omega)) (by decide)
  refine ⟨h.haltsAt, ?_, ?_, ?_, h.confined 0⟩ <;> rw [h.reaches]
  · change Function.update reader.workTapes 1 _ 1 = _
    rw [Function.update_self]
    rfl
  · exact Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1) (tapeOfList (eSym (logical (-1)))) _
  · rfl

example :
    let c := writer.withState (some transfer.q₀)
    let f := transfer.runFrom c 7
    f.workTapes 1 (-2) = none ∧ f.workTapes 1 (-1) = none ∧ f.workTapes 1 0 = some true ∧
      f.inputPos = writer.inputPos ∧ f.output = writer.output := by
  have h := write_run writer (w := 2) (by decide) logical (-1) none (WidthAt.unary 2)
    (fun j _ _ => by change tapeOfList [] (0 + j) = _; rw [zero_add]; rfl) rfl rfl
  dsimp only
  rw [h.reaches]
  change (Function.update writer.workTapes 1 _) 1 (-2) = _ ∧ _
  simp only [Cfg.withState, Function.update_self]
  decide

example :
    let tm := shift 1
    let c := reader.withState (some tm.q₀)
    let f := tm.runFrom c 8
    tm.HaltsAt c 8 ∧ f.workTapePos 0 = 0 ∧ f.workTapes = reader.workTapes ∧
      (MultiTapeNTM.RunPath.ofDeterministic tm c 8).visitedByTapeHead 1 ⊆ {0} := by
  have h := move_run reader (w := 2) (-1) 1 (WidthAt.unary 2) rfl
  refine ⟨h.haltsAt, ?_, ?_, ?_⟩
  · rw [h.reaches]
    decide
  · rw [h.reaches]
    rfl
  · simpa [shiftCells, shifted, reader] using h.confined 1

end CslibFrontierTests.UniversalWorkCell
