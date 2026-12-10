/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.WordTape

/-! Boundary witnesses for `Cslib.WordRAM.WordTape` and `Cslib.WordRAM.TapeMode`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMWordTape

open Cslib.WordRAM

private def bitTape10 : WordTape :=
  WordTape.ofList 1 [1, 0, 1, 0, 1, 0, 1, 0, 1, 1]

example : 2 ^ bitTape10.width < bitTape10.frontier := by decide

example : bitTape10.Bounded := by
  rw [bitTape10, WordTape.bounded_ofList_iff]
  decide

example : bitTape10.bitSpace = 10 := rfl
example : bitTape10.read? 9 = some 1 := rfl
example : bitTape10.read? 10 = none := rfl

example : ∃ t, (WordTape.empty 0).push? 0 = some t ∧ t.frontier = 1 ∧ t.bitSpace = 0 := by
  refine ⟨_, rfl, rfl, rfl⟩

example : (WordTape.empty 0).push? 1 = none := rfl

example : (WordTape.ofList 2 [0, 3]).Bounded := by
  rw [WordTape.bounded_ofList_iff]
  decide

example : (WordTape.ofList 2 [0, 3]).toList = [0, 3] := rfl

example : ¬(WordTape.ofList 2 [0, 4]).Bounded := by
  rw [WordTape.bounded_ofList_iff]
  decide

private def sampleTape : WordTape :=
  WordTape.ofList 2 [1, 2, 3]

example : sampleTape.Bounded := by
  rw [sampleTape, WordTape.bounded_ofList_iff]
  decide

example : ∃ t, sampleTape.write? 1 0 = some t ∧ t.read? 0 = some 1 ∧
    t.read? 1 = some 0 ∧ t.read? 2 = some 3 := by
  refine ⟨_, rfl, rfl, rfl, rfl⟩

example : sampleTape.write? sampleTape.frontier 0 = none := rfl

example : sampleTape.write? 0 (2 ^ sampleTape.width) = none := rfl

example :
    ((WordTape.mk 1 0 fun _ => 1).push? 0).bind WordTape.pop? ≠ some ⟨1, 0, fun _ => 1⟩ := by
  intro h
  have h0 : some 0 = some 1 := congrArg (Option.map fun t : WordTape => t.mem 0) h
  exact Nat.zero_ne_one (Option.some.inj h0)

example : sampleTape.push? (2 ^ sampleTape.width) = none := rfl

example : (WordTape.empty 2).pop? = none := rfl

example : (sampleTape.subtape 1 2).read? 0 = sampleTape.read? 1 ∧
    (sampleTape.subtape 1 2).read? 1 = sampleTape.read? 2 ∧
    (sampleTape.subtape 1 2).read? 2 = none :=
  ⟨rfl, rfl, rfl⟩

example : (sampleTape.subtape 1 4).read? 2 = some 0 ∧ sampleTape.read? 3 = none := ⟨rfl, rfl⟩

private def rawGarbageTape : WordTape :=
  ⟨2, 2, fun a => if a = 2 then 4 else 0⟩

example : ¬(rawGarbageTape.subtape 1 2).Bounded := by
  intro h
  have hfit : Fits 2 4 := h.mem_fits 1
  exact absurd hfit (by decide)

example : TapeMode.readOnly.Le (.readWrite .fixed) := by decide
example : (TapeMode.readWrite .fixed).Le (.readWrite .full) := by decide
example : TapeMode.readOnly.Le (.readWrite .full) := by decide
example : ¬(TapeMode.readWrite .fixed).Le .readOnly := by decide
example : ¬(TapeMode.readWrite .full).Le (.readWrite .fixed) := by decide
example : ¬(TapeMode.readWrite .full).Le .readOnly := by decide

end CslibFrontierTests.WordRAMWordTape
