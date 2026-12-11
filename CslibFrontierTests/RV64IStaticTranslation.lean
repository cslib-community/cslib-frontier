/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.RISCV.RV64I.StaticTranslation

/-! Boundary witnesses for static translation, including the user-alias obstruction. -/

set_option linter.privateModule false

open Cslib.RISCV.RV64I

private def privateMap (page : BitVec 52) : StaticPageMap :=
  ⟨fun virtual =>
    if virtual = 2 then some ⟨page, true, true⟩
    else if virtual = 3 then some ⟨page, false, true⟩ else none⟩

-- Supervisor-only aliases do not violate user-map injectivity.
example (page : BitVec 52) : (privateMap page).Injective := by
  intro a b ea eb ha hb hua hub _
  simp only [privateMap] at ha hb
  split_ifs at ha hb <;> simp_all only [Option.some.injEq]
  all_goals subst ea; subst eb; simp_all

-- The same virtual byte belongs to different physical pages in the two address spaces.
example : (privateMap 5).translate 0x2000 = some 0x5000 ∧
    (privateMap 6).translate 0x2000 = some 0x6000 := by decide

-- A supervisor-only alias and a missing entry are both absent from the user view.
example : (privateMap 5).translate 0x3000 = none ∧
    (privateMap 5).translate 0x4000 = none := by decide

private def aliases : StaticPageMap :=
  ⟨fun virtual => if virtual = 2 ∨ virtual = 3 then some ⟨5, true, true⟩ else none⟩

example : ¬ aliases.Injective := by
  intro injective
  have impossible : (2 : BitVec 52) = 3 :=
    injective 2 3 ⟨5, true, true⟩ ⟨5, true, true⟩
      (by rfl) (by rfl) rfl rfl rfl
  contradiction

-- Replaying a store into physical memory changes both aliases. The flat virtual write
-- changes only 0x2000: the two post-states observably disagree at virtual address 0x3000.
example : aliases.view (write64 (fun _ => some 0) 0x5000 0x1122334455667788) ≠
    write64 (aliases.view (fun _ => some 0)) 0x2000 0x1122334455667788 := by
  intro equal
  have byte := congrFun equal 0x3000
  have different : aliases.view (write64 (fun _ => some 0) 0x5000 0x1122334455667788) 0x3000 ≠
      write64 (aliases.view (fun _ => some 0)) 0x2000 0x1122334455667788 0x3000 := by decide
  exact different byte

private def storeStart (base : BitVec 64) : MemoryState :=
  ⟨⟨0x2000, fun r => if r = 5 then 0x1122334455667788 else if r = 10 then base else 0⟩,
    write64 (fun _ => some 0) 0x5000 0x00553023⟩ -- sd t0, 0(a0)

-- Fetch uses the same translated byte view as data access. The stored value reaches the
-- last aligned word of the physical page while the observation retains the virtual address.
-- The first byte of the next physical page remains unchanged.
example : ((privateMap 5).step (storeStart 0x2ff8)).map (fun retired =>
    (retired.observation, retired.state.registers.pc,
      read64 retired.state.memory 0x5ff8, retired.state.memory 0x6000)) =
    .ok (⟨⟨0x2000, 0x00553023, 0x2004⟩, some (.store64 0x2ff8 0x1122334455667788)⟩,
      0x2004, some 0x1122334455667788, some 0) := rfl

-- The same fetched SD faults through the supervisor-only alias and the missing mapping.
example : ((privateMap 5).step (storeStart 0x3000)).map MemoryRetired.observation =
    .error .storeAccess := rfl
example : ((privateMap 5).step (storeStart 0x4000)).map MemoryRetired.observation =
    .error .storeAccess := rfl

-- No additional trace-induction API is needed: the upstream simulation map transfers runs.
example (map : StaticPageMap) (injective : map.Injective) {start finish : MemoryState}
    {events : List MemoryRetirement} (run : map.lts.MTr start events finish) :
    (memoryLTS map.writable).MTr ⟨start.registers, map.view start.memory⟩ events
      ⟨finish.registers, map.view finish.memory⟩ :=
  (map.isSimulationMap injective).sim_trace run
