/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.AtomicCommit.TwoPhaseCommit.Defs

/-!
# Global-Phase Three-Phase Commit Definitions

This module defines the local states, coordinator phases, global configurations, survivor-polling
backup phase rule (`backupPhase`, `threePCTerminate`), and operational `Cslib.LTS` semantics
(`threePCStep?`, `threePCLts`, `ThreePCReachable`) of the global-phase Three-Phase Commit (`3PC`)
step toward [Skeen1981], §§2–5 (pp. 135–141), not the cited message-passing `3PC` and
crash-recovery endpoint (#7289).

## Main definitions

* `Cslib.Distributed.AtomicCommit.ThreePCLocalState`: local states of `3PC` (`init`, `uncertain`,
  `preCommitted`, `committed`, `aborted`).
* `Cslib.Distributed.AtomicCommit.ThreePCLocalState.isCommittable`: committability predicate
  (`preCommitted` or `committed`).
* `Cslib.Distributed.AtomicCommit.ThreePCPhase`,
  `Cslib.Distributed.AtomicCommit.ThreePCState`,
  `Cslib.Distributed.AtomicCommit.ThreePCAction`: coordinator phases, global configurations, and
  transition labels of the global-phase `3PC` step.
* `Cslib.Distributed.AtomicCommit.backupPhase`,
  `Cslib.Distributed.AtomicCommit.threePCTerminate`: survivor-polling backup coordinator phase rule
  and termination map for the global-phase `3PC` step.
* `Cslib.Distributed.AtomicCommit.threePCStep?`,
  `Cslib.Distributed.AtomicCommit.threePCLts`,
  `Cslib.Distributed.AtomicCommit.ThreePCReachable`: operational `Cslib.LTS` semantics of the
  global-phase `3PC` step.

## References

* [D. Skeen, *Nonblocking Commit Protocols*][Skeen1981]
-/

public section

namespace Cslib.Distributed.AtomicCommit

open Cslib

/-! ### Global-phase Three-Phase Commit (`3PC`) model -/

/-- Local automaton states of Skeen's Three-Phase Commit ([Skeen1981], §4, Figure 6, p. 139;
§5, Figure 7, p. 140). -/
inductive ThreePCLocalState where
  /-- Initial state (`q_i`) prior to casting a vote. -/
  | init
  /-- Uncertain / wait state (`w_i`) after voting `.yes`, prior to receiving `PreCommit`. -/
  | uncertain
  /-- Buffer "prepare to commit" state (`p_i`), occupancy of which guarantees all sites voted
  `.yes` while still permitting coordinated abort if no survivor has committed. -/
  | preCommitted
  /-- Irreversible committed state (`c_i`). -/
  | committed
  /-- Irreversible aborted state (`a_i`). -/
  | aborted
  deriving @[expose] DecidableEq, Repr

/-- Decision recorded by a `ThreePCLocalState` (`none` in `.init`, `.uncertain`, and
`.preCommitted`). -/
@[expose] def ThreePCLocalState.decision : ThreePCLocalState → Option Decision
  | .committed => some .commit
  | .aborted => some .abort
  | .init | .uncertain | .preCommitted => none

/-- Skeen's committability predicate ([Skeen1981], §2, pp. 136–137): occupancy of `.preCommitted`
or `.committed` implies every site voted `.yes`. -/
@[expose] def ThreePCLocalState.isCommittable : ThreePCLocalState → Bool
  | .preCommitted | .committed => true
  | .init | .uncertain | .aborted => false

@[simp] theorem ThreePCLocalState.decision_committed :
    ThreePCLocalState.committed.decision = some .commit := rfl

@[simp] theorem ThreePCLocalState.decision_aborted :
    ThreePCLocalState.aborted.decision = some .abort := rfl

@[simp] theorem ThreePCLocalState.decision_init : ThreePCLocalState.init.decision = none := rfl

@[simp] theorem ThreePCLocalState.decision_uncertain :
    ThreePCLocalState.uncertain.decision = none := rfl

@[simp] theorem ThreePCLocalState.decision_preCommitted :
    ThreePCLocalState.preCommitted.decision = none := rfl

/-- A `ThreePCLocalState` decides `.commit` iff it is `.committed`. -/
theorem ThreePCLocalState.decision_eq_some_commit_iff {st : ThreePCLocalState} :
    st.decision = some .commit ↔ st = .committed := by
  cases st <;> simp [ThreePCLocalState.decision]

/-- A `ThreePCLocalState` decides `.abort` iff it is `.aborted`. -/
theorem ThreePCLocalState.decision_eq_some_abort_iff {st : ThreePCLocalState} :
    st.decision = some .abort ↔ st = .aborted := by
  cases st <;> simp [ThreePCLocalState.decision]

/-- Protocol phase directed by the active primary or backup coordinator in `3PC`. -/
inductive ThreePCPhase where
  /-- Phase 1: sites cast their initial `.yes` / `.no` votes. -/
  | collectingVotes
  /-- Phase 2 (or Phase 1 of backup failover when a survivor is `.preCommitted`): advancing
  operational `.uncertain` sites into `.preCommitted` before any site commits. -/
  | preCommitting
  /-- Phase 3: advancing operational `.preCommitted` sites into `.committed` once all operational
  sites are committable. -/
  | committing
  /-- Coordinated abort broadcast to undecided operational sites. -/
  | aborting
  deriving @[expose] DecidableEq, Repr

/-- Global configuration of Skeen's `3PC` in the fail-stop accurate-timeout model. -/
structure ThreePCState (P : Type*) where
  /-- Currently designated coordinator (primary initially; updated by `electBackup` on crash). -/
  coord : P
  /-- Active phase of `coord`. -/
  phase : ThreePCPhase
  /-- Operational (non-crashed) sites. -/
  alive : Finset P
  /-- Local state of each site (preserved permanently across crashes). -/
  localState : P → ThreePCLocalState

/-- Decision vector of a `ThreePCState` across all sites (operational or crashed). -/
@[expose] def ThreePCState.decision {P : Type*} (s : ThreePCState P) (p : P) : Option Decision :=
  (s.localState p).decision

/-- Initial global configuration of `3PC` with primary coordinator `coord`. -/
@[expose] def threePCStart (P : Type*) [Fintype P] (coord : P) : ThreePCState P where
  coord := coord
  phase := .collectingVotes
  alive := Finset.univ
  localState := fun _ => .init

/-- Survivor-polling backup coordinator phase rule for the global-phase `3PC` step (after
[Skeen1981], pp. 140–141, not the message-passing Central Site Termination Protocol; #7289): poll
the operational survivors `alive`:
* if any survivor is `.aborted`, enter `.aborting`;
* else if any survivor is `.committed`, enter `.committing`;
* else if any survivor is `.preCommitted`, enter `.preCommitting` (running the 2-step
  `PreCommit → Commit` round across `alive` before committing);
* otherwise all survivors are `.init` or `.uncertain`, so enter `.aborting`.

Unlike [Skeen1981]'s Central Site Termination Protocol on p. 141, which branches on the elected
backup coordinator's own local state and broadcasts that state over messages in Phase 1, this step
polls all survivors in `alive` directly (#7289). -/
@[expose] def backupPhase {P : Type*} (alive : Finset P) (st : P → ThreePCLocalState) :
    ThreePCPhase :=
  if ∃ p ∈ alive, st p = .aborted then .aborting
  else if ∃ p ∈ alive, st p = .committed then .committing
  else if ∃ p ∈ alive, st p = .preCommitted then .preCommitting
  else .aborting

/-- Closed-form post-failover configuration computed when surviving backup coordinator `b`
completes Skeen's termination protocol across `s.alive` without further crashes. -/
@[expose] def threePCTerminate {P : Type*} [DecidableEq P] (b : P) (s : ThreePCState P) :
    ThreePCState P :=
  match backupPhase s.alive s.localState with
  | .committing | .preCommitting =>
    { coord := b
      phase := .committing
      alive := s.alive
      localState := fun p => if p ∈ s.alive then .committed else s.localState p }
  | .collectingVotes | .aborting =>
    { coord := b
      phase := .aborting
      alive := s.alive
      localState := fun p => if p ∈ s.alive then .aborted else s.localState p }

/-- Transition labels of the `3PC` operational `LTS`. -/
inductive ThreePCAction (P : Type*) where
  /-- Operational site `p` casts `votes p` in Phase 1 (`.init → .uncertain | .aborted`). -/
  | castVote (p : P)
  /-- Primary coordinator enters Phase 2 (`.preCommitting`) once all sites in `P` are operational
  and `.uncertain`. -/
  | startPreCommit
  /-- Primary coordinator enters `.aborting` in Phase 1 upon any `.aborted` site or crash
  timeout. -/
  | primaryAbort
  /-- Active coordinator delivers `PreCommit` to operational `.uncertain` site `p`. -/
  | stepPreCommit (p : P)
  /-- Active coordinator advances `.preCommitting → .committing` once all operational sites are
  committable. -/
  | finishPreCommit
  /-- Active coordinator delivers `Commit` to operational `.preCommitted` site `p`. -/
  | stepCommit (p : P)
  /-- Active coordinator delivers `Abort` to operational undecided site `p`. -/
  | stepAbort (p : P)
  /-- Fail-stop crash of operational site `p`. -/
  | crash (p : P)
  /-- Surviving cohort `b ∈ alive` takes over as backup coordinator when `coord ∉ alive`. -/
  | electBackup (b : P)
  deriving @[expose] DecidableEq, Repr

/-- Whether a `ThreePCAction` involves no new site crashes. -/
@[expose] def ThreePCAction.isCrashFree {P : Type*} : ThreePCAction P → Bool
  | .crash _ => false
  | _ => true

/-- Partial transition function of Skeen's `3PC` with fail-stop crashes and backup coordinator
failover. -/
@[expose] def threePCStep? {P : Type*} [DecidableEq P] [Fintype P] (votes : P → Vote)
    (s : ThreePCState P) (act : ThreePCAction P) : Option (ThreePCState P) :=
  match act with
  | .castVote p =>
    if p ∈ s.alive ∧ s.phase = .collectingVotes ∧ s.localState p = .init then
      let nextSt : ThreePCLocalState := if votes p = .yes then .uncertain else .aborted
      some { s with localState := Function.update s.localState p nextSt }
    else none
  | .startPreCommit =>
    if s.coord ∈ s.alive ∧ s.phase = .collectingVotes ∧ s.alive = Finset.univ ∧
        ∀ q ∈ s.alive, s.localState q = .uncertain then
      some { s with
        phase := .preCommitting
        localState := Function.update s.localState s.coord .preCommitted }
    else none
  | .primaryAbort =>
    if s.coord ∈ s.alive ∧ s.phase = .collectingVotes ∧ ¬(s.localState s.coord).isCommittable ∧
        (s.alive ≠ Finset.univ ∨ ∃ q, s.localState q = .aborted) then
      some { s with
        phase := .aborting
        localState := Function.update s.localState s.coord .aborted }
    else none
  | .stepPreCommit p =>
    if s.coord ∈ s.alive ∧ p ∈ s.alive ∧ s.phase = .preCommitting ∧
        s.localState p = .uncertain then
      some { s with localState := Function.update s.localState p .preCommitted }
    else none
  | .finishPreCommit =>
    if s.coord ∈ s.alive ∧ s.phase = .preCommitting ∧ s.localState s.coord ≠ .aborted ∧
        ∀ q ∈ s.alive, (s.localState q).isCommittable = true then
      some { s with
        phase := .committing
        localState := Function.update s.localState s.coord .committed }
    else none
  | .stepCommit p =>
    if s.coord ∈ s.alive ∧ p ∈ s.alive ∧ s.phase = .committing ∧
        s.localState p = .preCommitted then
      some { s with localState := Function.update s.localState p .committed }
    else none
  | .stepAbort p =>
    if s.coord ∈ s.alive ∧ p ∈ s.alive ∧ s.phase = .aborting ∧
        (s.localState p = .init ∨ s.localState p = .uncertain) then
      some { s with localState := Function.update s.localState p .aborted }
    else none
  | .crash p =>
    if p ∈ s.alive then
      some { s with alive := s.alive.erase p }
    else none
  | .electBackup b =>
    if s.coord ∉ s.alive ∧ b ∈ s.alive then
      some { s with
        coord := b
        phase := backupPhase s.alive s.localState }
    else none

/-- Operational `Cslib.LTS` of the global-phase `3PC` step under fail-stop crashes and survivor
polling (after [Skeen1981], §§2–5, pp. 135–141; #7289). -/
@[expose] def threePCLts {P : Type*} [DecidableEq P] [Fintype P] (votes : P → Vote) :
    LTS (ThreePCState P) (ThreePCAction P) where
  Tr s a s' := threePCStep? votes s a = some s'

/-- Reachability of a `3PC` configuration from `threePCStart P coord₀` in the global-phase `3PC`
step. -/
@[expose] def ThreePCReachable {P : Type*} [DecidableEq P] [Fintype P] (coord₀ : P)
    (votes : P → Vote) (s : ThreePCState P) : Prop :=
  (threePCLts votes).CanReach (threePCStart P coord₀) s

end Cslib.Distributed.AtomicCommit
