/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.RISCV.RV64I.StaticTranslation
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Set.Function

/-!
# An abstract two-process timer switch over RV64I

Each process has a saved RV64I register state and a static user page map; both share physical
byte memory. After each switch, a turn retires a positive fixed number of shared RV64I
instructions, then an abstract timer transition selects the other saved context. The initial
countdown is supplied by the caller. Faults are failed executable steps,
not LTS transitions. No partial instruction writes occur.

`changed_byte_has_owner_store` identifies a successful store in the finite trace for every
physical byte whose final value differs from its initial value. Its ownership premise concerns
only writable translations, admitting shared read-only pages. `memory_eqOn_of_no_store` frames
the private bytes of any process that did not store in the trace. Here "private" means protected
from other writers, not unreadable by other processes. Physical scheduling admits user aliases;
the flat user-instruction projection requires the active process's map to be injective.

The timer and context switch are abstract state updates, not privileged instructions or kernel
code. This original fragment makes no fairness or wall-clock claim. Ownership and mappings are
static; there are no shared writable pages, kernel/trapframe writes, page-table A/D effects,
TLBs, dynamic mapping updates, or enforced execute permission. The kernel/Sv39 projection
remains open in #11889. User-instruction projection reuses `StaticPageMap.step_view`.
-/

public section

namespace Cslib.RISCV.RV64I.TimerSwitch

/-- The two process identities eligible for scheduling. -/
inductive Process
  | first
  | second
  deriving DecidableEq, Repr

/-- Select the other runnable process. -/
@[expose] def Process.other : Process → Process
  | .first => .second
  | .second => .first

/-- Static address spaces and the positive number of retirements per timer turn. -/
structure Config where
  /-- User address space for each process. -/
  maps : Process → StaticPageMap
  /-- A timer becomes enabled after this many successful instruction retirements. -/
  quantum : ℕ+

/-- Saved contexts, shared physical memory, and the abstract timer countdown. -/
structure State where
  /-- Full register-slice state (including virtual PC) saved for each process. -/
  contexts : Process → RV64I.State
  /-- One physical byte map for both instruction fetch and data. -/
  memory : ByteMemory
  /-- The process whose next user instruction may execute. -/
  active : Process
  /-- Remaining successful retirements before the abstract timer switch. -/
  remaining : Nat

/-- User retirements retain virtual observations; timer labels identify the interrupted process. -/
inductive Event
  | user (process : Process) (observation : MemoryRetirement)
  | timer (interrupted : Process)
  deriving DecidableEq, Repr

/-- A successful scheduler transition and its observation. -/
structure Retired where
  /-- Resulting saved contexts and physical memory. -/
  state : State
  /-- User-instruction or abstract-timer observation. -/
  event : Event

/-- Perform a timer switch at countdown zero, or retire one shared RV64I instruction.
The timer touches neither saved contexts nor memory. A fault returns no resulting state. -/
@[expose] def Config.step (config : Config) (start : State) : Except MemoryFault Retired :=
  if start.remaining = 0 then
    .ok ⟨{ start with active := start.active.other, remaining := config.quantum },
      .timer start.active⟩
  else do
    let retired ← (config.maps start.active).step ⟨start.contexts start.active, start.memory⟩
    return ⟨{ start with
      contexts := Function.update start.contexts start.active retired.state.registers
      memory := retired.state.memory
      remaining := start.remaining - 1 }, .user start.active retired.observation⟩

/-- Successful scheduler transitions. Failed executable steps are not transitions. -/
@[expose] def Config.lts (config : Config) : LTS State Event :=
  ⟨fun start event finish => config.step start = .ok ⟨finish, event⟩⟩

/-- Every writable user byte is owned by that process. Read-only sharing is unrestricted.
This is a static property of mappings and permissions, independent of execution. -/
@[expose] def Config.OwnsWrites (config : Config) (owner : BitVec 64 → Option Process) : Prop :=
  ∀ process address physical, (config.maps process).translate address = some physical →
    (config.maps process).writable address = true → owner physical = some process

/-- With an injective active map, a user transition projects to the shared instruction semantics,
including its full virtual post-memory and retirement observation. -/
theorem Config.user_step_view {config : Config} {start finish : State}
    {process : Process} {observation : MemoryRetirement}
    (injective : (config.maps start.active).Injective)
    (step : config.lts.Tr start (.user process observation) finish) :
    process = start.active ∧
      memoryStep (config.maps process).writable
        ⟨start.contexts process, (config.maps process).view start.memory⟩ =
      .ok ⟨⟨finish.contexts process, (config.maps process).view finish.memory⟩, observation⟩ := by
  change config.step start = .ok ⟨finish, .user process observation⟩ at step
  unfold Config.step at step
  split at step
  · simp [Except.ok.injEq, Retired.mk.injEq] at step
  · cases executed : (config.maps start.active).step
        ⟨start.contexts start.active, start.memory⟩ with
    | error fault => simp [executed, bind, Except.bind] at step
    | ok retired =>
      simp only [executed, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Retired.mk.injEq, Event.user.injEq] at step
      rcases step with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, by simpa using
        ((config.maps start.active).step_view injective executed)⟩

private theorem step_changed {config : Config} {start finish : State} {event : Event}
    {position : BitVec 64} (step : config.lts.Tr start event finish)
    (changed : finish.memory position ≠ start.memory position) :
    ∃ observation address value physical,
      event = .user start.active observation ∧
      observation.access = some (.store64 address value) ∧
      (config.maps start.active).translate address = some physical ∧
      (position - physical).toNat < 8 ∧
      (config.maps start.active).translate (address + (position - physical)) = some position ∧
      (config.maps start.active).writable (address + (position - physical)) = true := by
  change config.step start = .ok ⟨finish, event⟩ at step
  unfold Config.step at step
  split at step
  · cases step
    exact (changed rfl).elim
  · cases executed : (config.maps start.active).step
        ⟨start.contexts start.active, start.memory⟩ with
    | error fault => simp [executed, bind, Except.bind] at step
    | ok retired =>
      simp only [executed, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Retired.mk.injEq] at step
      rcases step with ⟨rfl, rfl⟩
      have effect := StaticPageMap.step_memory executed
      cases access : retired.observation.access with
      | none =>
        simp only [access] at effect
        exact (changed (congrFun effect position)).elim
      | some memoryAccess =>
        cases memoryAccess with
        | load64 address value =>
          simp only [access] at effect
          exact (changed (congrFun effect position)).elim
        | store64 address value =>
          rw [access] at effect
          obtain ⟨physical, translated, written, aligned, permitted⟩ := effect
          have inside : (position - physical).toNat < 8 := by
            by_contra outside
            exact changed (congrFun written position |>.trans
              (write64_frame _ _ _ _ (Nat.le_of_not_gt outside)))
          have target := StaticPageMap.translate_add_byte translated aligned inside
          rw [BitVec.add_comm physical, BitVec.sub_add_cancel] at target
          have permission := permitted (position - physical).toNat (List.mem_range.mpr inside)
          simp only [BitVec.ofNat_toNat] at permission
          exact ⟨retired.observation, address, value, physical, rfl, access, translated,
            inside, target, permission⟩

/-- Every changed physical byte has an owner's successful store in the finite scheduler trace.
The witness records the virtual store and its translated eight-byte physical footprint;
timer switches cannot be the source of the change. -/
theorem Config.changed_byte_has_owner_store {config : Config}
    {owner : BitVec 64 → Option Process} (owned : config.OwnsWrites owner)
    {start finish : State} {trace : List Event} (run : config.lts.MTr start trace finish)
    {position : BitVec 64} (changed : finish.memory position ≠ start.memory position) :
    ∃ process observation address value physical,
      .user process observation ∈ trace ∧ observation.access = some (.store64 address value) ∧
      (config.maps process).translate address = some physical ∧
      (position - physical).toNat < 8 ∧ owner position = some process := by
  induction run with
  | refl => exact (changed rfl).elim
  | @stepL start event middle trace finish step run ih =>
    by_cases later : finish.memory position = middle.memory position
    · have first : middle.memory position ≠ start.memory position := by
        intro same
        exact changed (later.trans same)
      obtain ⟨observation, address, value, physical, rfl, access, translated, inside,
        target, permission⟩ := step_changed step first
      exact ⟨start.active, observation, address, value, physical, List.mem_cons_self,
        access, translated, inside, owned start.active _ position target permission⟩
    · obtain ⟨process, observation, address, value, physical, member, rest⟩ := ih later
      exact ⟨process, observation, address, value, physical, List.mem_cons_of_mem _ member, rest⟩

/-- A process's write-owned physical bytes are preserved by any finite run with no store
by that process. Other processes may read them, retire instructions, and take timer switches. -/
theorem Config.memory_eqOn_of_no_store {config : Config}
    {owner : BitVec 64 → Option Process} (owned : config.OwnsWrites owner)
    {start finish : State} {trace : List Event} (run : config.lts.MTr start trace finish)
    (process : Process)
    (quiet : ∀ observation address value, .user process observation ∈ trace →
      observation.access ≠ some (.store64 address value)) :
    Set.EqOn finish.memory start.memory {position | owner position = some process} := by
  intro position belongs
  by_contra changed
  obtain ⟨writer, observation, address, value, physical, member, access, _, _, writes⟩ :=
    config.changed_byte_has_owner_store owned run changed
  have same : writer = process := Option.some.inj (writes.symm.trans belongs)
  subst writer
  exact quiet observation address value member access

end Cslib.RISCV.RV64I.TimerSwitch
