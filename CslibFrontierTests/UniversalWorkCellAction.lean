/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkCell.Action
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct

/-!
# Applying a work-tape action across the origin

The native write phase distinguishes an absent write from a write of the blank symbol. The
negative and zero logical addresses share a boundary. A nonblank replacement uses the same
native transition table and writes the second bit of a width-two word.
-/

namespace CslibFrontierTests.UniversalWorkCellAction

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Turing.MultiTapeTM.Universal.WorkCell

private def logical (p : ℤ) : Option ℕ := if p = -1 then some 1 else some 0

private def source (p : ℤ) : Cfg 1 ℕ ℕ [4] :=
  ⟨some 3, 1, fun _ => logical, fun _ => p, [2]⟩

private def physical (p : ℤ) (scratch : List Bool) (scratchHead : ℤ := 0) :
    Cfg 3 Bool Unit [true] :=
  ⟨none, 2, ![tape 2 logical, tapeOfList scratch, tapeOfList [true, true]],
    ![2 * p, scratchHead, 0], [false]⟩

private def erase : Turing.Action 1 ℕ ℕ := ⟨0, fun _ => (some none, 1), none, some 5⟩

example :
    let a := (Act.ofAction erase).workTapes[0]?.getD (none, 0)
    let tm := applyAction a.1.isSome a.2
    let c := physical (-1) []
    let init := c.withState (some tm.q₀)
    let f := tm.runFrom init 15
    tm.HaltsAt init 15 ∧ f.workTapes 0 = tape 2 ((erase.apply (source (-1))).workTapes 0) ∧
      f.workTapePos 0 = 2 * (erase.apply (source (-1))).workTapePos 0 ∧
      f.workTapes 0 (-2) = none ∧ f.workTapes 0 0 = some true ∧
      f.workTapes 2 = c.workTapes 2 ∧ f.workTapePos 2 = c.workTapePos 2 ∧
      (MultiTapeNTM.RunPath.ofDeterministic tm init 15).visitedByTapeHead 0 ⊆
        Finset.Icc (-2) 0 := by
  have h := applyAction_run (physical (-1) []) (w := 2) (by decide) logical (-1) (some none, 1)
    (WidthAt.unary 2) rfl rfl (by
      intro v hv
      cases hv
      intro j _ _
      change tapeOfList _ (0 + j) = _
      rw [zero_add]
      rfl)
  refine ⟨h.haltsAt, ?_⟩
  erw [h.reaches]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Function.update (physical (-1) []).workTapes 0 _ 0 = _
    rw [Function.update_self]
    rfl
  · decide
  · decide
  · decide
  · simp only [Cfg.withState, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  · decide
  · refine (h.confined 0).trans ?_
    decide

example :
    let tm := applyAction false (-1)
    let c := physical 0 [true, true] 9
    let init := c.withState (some tm.q₀)
    let f := tm.runFrom init 8
    tm.HaltsAt init 8 ∧ f.workTapes = c.workTapes ∧ f.workTapePos 0 = -2 ∧
      f.workTapePos 1 = 9 ∧ f.inputPos = c.inputPos ∧ f.output = c.output ∧
      (MultiTapeNTM.RunPath.ofDeterministic tm init 8).visitedByTapeHead 1 ⊆ {9} := by
  have h := applyAction_run (physical 0 [true, true] 9) (w := 2) (by decide) logical 0 (none, -1)
    (WidthAt.unary 2) rfl rfl (by intro _ h; cases h)
  refine ⟨h.haltsAt, ?_⟩
  erw [h.reaches]
  refine ⟨Function.update_eq_self _ _, by decide, by decide, rfl, rfl, ?_⟩
  refine (h.confined 1).trans ?_
  decide

example :
    let tm := applyAction true 0
    let c := physical 0 [true, true]
    let init := c.withState (some tm.q₀)
    let f := tm.runFrom init 15
    tm.tr = (applyAction false 1).tr ∧ tm.HaltsAt init 15 ∧
      f.workTapes 0 1 = some true ∧ f.workTapePos = c.workTapePos ∧
      f.workTapes 1 = c.workTapes 1 := by
  have h := applyAction_run (physical 0 [true, true]) (w := 2) (by decide) logical 0
    (some (some 1), 0) (WidthAt.unary 2) rfl rfl (by
      intro v hv
      cases hv
      intro j _ _
      change tapeOfList _ (0 + j) = _
      rw [zero_add]
      rfl)
  refine ⟨applyAction_tr_eq _ _ _ _, h.haltsAt, ?_⟩
  erw [h.reaches]
  refine ⟨by decide, Function.update_eq_self _ _, ?_⟩
  simp only [Cfg.withState, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]

end CslibFrontierTests.UniversalWorkCellAction
