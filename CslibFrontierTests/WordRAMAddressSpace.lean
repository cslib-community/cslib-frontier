/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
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

example : (sampleAddressSpace.slice 1 4).read? 2 = some 0 ∧
    sampleAddressSpace.read? 3 = none := ⟨rfl, rfl⟩

private def rawGarbageAddressSpace : AddressSpace :=
  ⟨2, 2, fun a => if a = 2 then 4 else 0⟩

example : ¬(rawGarbageAddressSpace.slice 1 2).Bounded := by
  intro h
  have hfit : Fits 2 4 := h.mem_fits 1
  exact absurd hfit (by decide)

example : AddressSpaceMode.readOnly.Le (.readWrite .fixed) := by decide
example : (AddressSpaceMode.readWrite .fixed).Le (.readWrite .full) := by decide
example : AddressSpaceMode.readOnly.Le (.readWrite .full) := by decide
example : ¬(AddressSpaceMode.readWrite .fixed).Le .readOnly := by decide
example : ¬(AddressSpaceMode.readWrite .full).Le (.readWrite .fixed) := by decide
example : ¬(AddressSpaceMode.readWrite .full).Le .readOnly := by decide

end CslibFrontierTests.WordRAMAddressSpace
