/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.AddressSpace

/-! Boundary witnesses for `Cslib.WordRAM.AddressSpace` and `Cslib.WordRAM.AddressSpaceMode`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMAddressSpace

open Cslib.WordRAM

private def bitAddressSpace10 : AddressSpace :=
  AddressSpace.ofList 1 [1, 0, 1, 0, 1, 0, 1, 0, 1, 1]

example : 2 ^ bitAddressSpace10.width < bitAddressSpace10.frontier := by decide

example : bitAddressSpace10.Bounded := by
  rw [bitAddressSpace10, AddressSpace.bounded_ofList_iff]
  decide

example : bitAddressSpace10.bitSpace = 10 := rfl
example : bitAddressSpace10.read? 9 = some 1 := rfl
example : bitAddressSpace10.read? 10 = none := rfl

example : ∃ t, (AddressSpace.empty 0).push? 0 = some t ∧ t.frontier = 1 ∧ t.bitSpace = 0 := by
  refine ⟨_, rfl, rfl, rfl⟩

example : (AddressSpace.empty 0).push? 1 = none := rfl

example : (AddressSpace.ofList 2 [0, 3]).Bounded := by
  rw [AddressSpace.bounded_ofList_iff]
  decide

example : (AddressSpace.ofList 2 [0, 3]).toList = [0, 3] := rfl

example : ¬(AddressSpace.ofList 2 [0, 4]).Bounded := by
  rw [AddressSpace.bounded_ofList_iff]
  decide

private def sampleAddressSpace : AddressSpace :=
  AddressSpace.ofList 2 [1, 2, 3]

example : sampleAddressSpace.Bounded := by
  rw [sampleAddressSpace, AddressSpace.bounded_ofList_iff]
  decide

example : ∃ t, sampleAddressSpace.write? 1 0 = some t ∧ t.read? 0 = some 1 ∧
    t.read? 1 = some 0 ∧ t.read? 2 = some 3 := by
  refine ⟨_, rfl, rfl, rfl, rfl⟩

example : sampleAddressSpace.write? sampleAddressSpace.frontier 0 = none := rfl

example : sampleAddressSpace.write? 0 (2 ^ sampleAddressSpace.width) = none := rfl

example :
    ((AddressSpace.mk 1 0 fun _ => 1).push? 0).bind AddressSpace.pop? ≠
      some ⟨1, 0, fun _ => 1⟩ := by
  intro h
  have h0 : some 0 = some 1 := congrArg (Option.map fun t : AddressSpace => t.mem 0) h
  exact Nat.zero_ne_one (Option.some.inj h0)

example : sampleAddressSpace.push? (2 ^ sampleAddressSpace.width) = none := rfl

example : (AddressSpace.empty 2).pop? = none := rfl

example : (sampleAddressSpace.slice 1 2).read? 0 = sampleAddressSpace.read? 1 ∧
    (sampleAddressSpace.slice 1 2).read? 1 = sampleAddressSpace.read? 2 ∧
    (sampleAddressSpace.slice 1 2).read? 2 = none :=
  ⟨rfl, rfl, rfl⟩

example : (sampleAddressSpace.slice 1 4).frontier = 2 ∧
    (sampleAddressSpace.slice 1 4).bitSpace ≤ sampleAddressSpace.bitSpace ∧
    (sampleAddressSpace.slice 1 4).read? 1 = some 3 ∧
    (sampleAddressSpace.slice 1 4).read? 2 = none ∧
    (sampleAddressSpace.slice 1 4).mem 2 = 0 :=
  ⟨rfl, by decide, rfl, rfl, rfl⟩

example : (sampleAddressSpace.slice 5 4).frontier = 0 ∧
    (sampleAddressSpace.slice 5 4).read? 0 = none ∧
    (sampleAddressSpace.slice 5 4).mem 0 = 0 :=
  ⟨rfl, rfl, rfl⟩

private def rawGarbageAddressSpace : AddressSpace :=
  ⟨2, 2, fun a => if a = 2 then 4 else 0⟩

example : (rawGarbageAddressSpace.slice 1 3).frontier = 1 ∧
    (rawGarbageAddressSpace.slice 1 3).bitSpace ≤ rawGarbageAddressSpace.bitSpace ∧
    (rawGarbageAddressSpace.slice 1 3).read? 0 = some 0 ∧
    (rawGarbageAddressSpace.slice 1 3).read? 1 = none ∧
    (rawGarbageAddressSpace.slice 1 3).mem 1 = 0 ∧
    (rawGarbageAddressSpace.slice 1 3).Bounded :=
  ⟨rfl, by decide, rfl, rfl, rfl,
    ⟨fun i hi => by
      have hi0 : i = 0 := by
        dsimp only [rawGarbageAddressSpace, AddressSpace.slice] at hi
        omega
      subst hi0
      decide,
    fun i hi => by
      dsimp only [rawGarbageAddressSpace, AddressSpace.slice] at hi ⊢
      simp only [ite_eq_right_iff]
      omega⟩⟩

example : (AddressSpaceMode.readOnly : AddressSpaceMode) ≤ .readWrite .fixed := by decide
example : AddressSpaceMode.readWrite .fixed ≤ .readWrite .full := by decide
example : (AddressSpaceMode.readOnly : AddressSpaceMode) ≤ .readWrite .full := by decide
example : ¬ AddressSpaceMode.readWrite .fixed ≤ .readOnly := by decide
example : ¬ AddressSpaceMode.readWrite .full ≤ .readWrite .fixed := by decide
example : ¬ AddressSpaceMode.readWrite .full ≤ .readOnly := by decide

end CslibFrontierTests.WordRAMAddressSpace
