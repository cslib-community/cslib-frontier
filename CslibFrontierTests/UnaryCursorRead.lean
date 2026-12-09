/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.UnaryCursorRead

/-!
# Bounded unary cursor read regressions

The cursor begins at the second bit of the physical input. Runs cover an oversized token, zero
capacity, a real zero, and the physical blank. The preexisting output prefix is preserved.
-/

namespace CslibFrontierTests.UnaryCursorRead

open Turing Turing.MultiTapeTM Turing.MultiTapeMachine

private noncomputable def observe (suffix : List Bool) (cap steps : ℕ) :=
  let input := true :: false :: suffix
  let cfg := wordsCfgAt input ⟨2, by simp [input]⟩ (some unaryCursorRead.toTM.q₀)
    (fun _ => List.replicate cap true) [false]
  let final := unaryCursorRead.toTM.runFrom cfg steps
  (final.state, final.inputPos.val, final.workTapePos 0, final.output)

private theorem observe_some (a cap : ℕ) :
    observe (List.replicate (2 * a) true ++ [false]) cap (4 * min a cap + 4) =
      (none, 2, 0, false :: true :: List.replicate (min a cap) true) := by
  let input := true :: false :: (List.replicate (2 * a) true ++ [false])
  let p : Fin (input.length + 2) := ⟨2, by simp [input]⟩
  obtain ⟨q, ws, e, hrun, ⟨rfl, rfl, rfl⟩, _⟩ :=
    transformsTapesAt_unaryCursorRead [true] [] a cap input p (fun _ => List.replicate cap true)
      [false] ⟨rfl, rfl, rfl⟩
  dsimp only [observe]
  rw [hrun]
  rfl

example : observe (List.replicate 100 true ++ [false]) 2 12 =
    (none, 2, 0, [false, true, true, true]) := observe_some 50 2

example : observe [true, true, false] 0 4 = (none, 2, 0, [false, true]) := observe_some 1 0

example : observe [false] 3 4 = (none, 2, 0, [false, true]) := observe_some 0 3

example : observe [] 3 2 = (none, 2, 0, [false]) := by
  obtain ⟨q, ws, e, hrun, ⟨rfl, rfl, rfl⟩, _⟩ :=
    transformsTapesAt_unaryCursorRead_end [true] [true, false] ⟨2, by decide⟩
      (fun _ => List.replicate 3 true) [false] ⟨rfl, rfl⟩
  dsimp only [observe]
  rw [hrun]
  rfl

end CslibFrontierTests.UnaryCursorRead
