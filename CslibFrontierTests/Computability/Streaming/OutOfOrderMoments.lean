/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Streaming.OutOfOrderMoments

open Cslib Cslib.BitString Cslib.Streaming

-- Position zero contributes to the count, although it contributes zero to higher moments.
example : orderedMoment (fun _ : Fin 1 => true) 0 = 1 := by decide
example : orderedMoment (fun _ : Fin 1 => true) 1 = 0 := by decide

-- Initial, repeated, and terminal cutoffs exercise empty blocks and cancellation.
example : cutoffWord ([0, 2, 2, 4, 4] : List (Fin 5)) =
    (fun _ : Fin 4 => true) := by decide

-- The empty word is accepted even with all five boundaries coincident at zero.
example : (outOfOrderMoments 0 5).run [] = true := by decide

-- Execute the decoder on reversed arrival order, with an accepted aab and a rejected aba.
example : (outOfOrderMoments 3 1).run
    [⟨2, true⟩, ⟨0, false⟩, ⟨1, false⟩] = true := by decide
example : (outOfOrderMoments 3 1).run
    [⟨2, false⟩, ⟨1, true⟩, ⟨0, false⟩] = false := by decide

-- All six nonempty blocks occur in the named motivating language.
example : alternatingBlocks 5 (fun i : Fin 6 => decide (i.val % 2 = 1)) := by
  refine ⟨fun i => ⟨i.val + 1, by omega⟩, ?_, ?_⟩
  · intro i j hij
    exact_mod_cast Nat.add_le_add_right hij 1
  · decide
