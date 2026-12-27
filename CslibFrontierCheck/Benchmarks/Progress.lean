/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (standalone zero-TCB explicit-state checker)

public import CslibFrontierCheck.BFS

/-!
# Executable benchmarks: `RacingClaim` and `CASCounter` progress systems

Pure `Init`/`Std` finite-state executable harnesses mirroring the two non-blocking
progress separation models in `CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress`:

1. `RacingClaim` ([HerlihyLuchangcoMoir2003]): obstruction-free, not lock-free.
   Exercises weak-fairness livelock lasso extraction (the 4-step out-of-phase cycle),
   strong-fairness Streett SCC elimination (both full elimination and a surviving fair
   sub-SCC after pruning), and large single-SCC iterative Tarjan scaling.
2. `CASCounter` ([MoirShavit2007]): lock-free, not wait-free.
   * Bounded mode (`modulus? = none`) tracks completed increments to check
     `CounterEqualsCompletions`, `ExpectedLeCounter`, and `CounterMonotone`, catching the
     lost-update bug when `useCAS = false`.
   * Modular mode (`modulus? = some M`, `M ≥ 2`) forms a finite-state cyclic quotient
     separating lock-freedom (passes under `WF`) from wait-freedom (violated under both
     `WF` and `SF` on all steps of process `0`, passing under `SF` on winning `CAS` steps
     of process `0`).

Step-level conformance of `RacingClaim` and bounded `CASCounter` against
`Cslib.Distributed.ConcurrentObjects.racingClaimSystem` and `casCounterSystem` is proved
in `CslibFrontierCheck.Benchmarks.Conformance` (outside `Main`'s import closure).

## Main definitions

* `CslibFrontierCheck.Benchmarks.Progress.StepLabel`: shared `invoke`/`exec` label.
* `CslibFrontierCheck.Benchmarks.Progress.RacingClaim`: executable `RacingClaim` harness.
* `CslibFrontierCheck.Benchmarks.Progress.CASCounter`: executable `CASCounter` harness.

## References

* [M. Herlihy, V. Luchangco, M. Moir, *Obstruction-Free Synchronization: Double-Ended
  Queues as an Example*][HerlihyLuchangcoMoir2003]
* [M. Moir, N. Shavit, *Concurrent Data Structures*][MoirShavit2007]
-/

public section

namespace CslibFrontierCheck.Benchmarks.Progress

/-- Label of an asynchronous step in a progress system. -/
inductive StepLabel where
  /-- Idle process `proc` begins a new pending operation. -/
  | invoke (proc : Nat)
  /-- Active process `proc` executes one step; `completed = true` iff it finishes. -/
  | exec (proc : Nat) (completed : Bool)
  deriving @[expose] DecidableEq, Hashable, Repr

/-- Whether `lbl` is an implementation step of process `p`. -/
@[expose] def StepLabel.isExecOf (p : Nat) : StepLabel → Bool
  | .exec q _ => q == p
  | .invoke _ => false

/-- Whether `lbl` is a completing implementation step of process `p`. -/
@[expose] def StepLabel.isWinOf (p : Nat) : StepLabel → Bool
  | .exec q done => q == p && done
  | .invoke _ => false

/-- Whether `lbl` is an invocation by process `p`. -/
@[expose] def StepLabel.isInvokeOf (p : Nat) : StepLabel → Bool
  | .invoke q => q == p
  | .exec _ _ => false

/-- Human-readable label for a `StepLabel`. -/
def StepLabel.label : StepLabel → String
  | .invoke p => s!"invoke({p})"
  | .exec p true => s!"exec({p},done)"
  | .exec p false => s!"exec({p},cont)"

/-! ### `RacingClaim` (obstruction-free, not lock-free) -/

namespace RacingClaim

/-- Local execution phase of a process in `RacingClaim`. -/
inductive ClaimPhase where
  /-- No pending operation. -/
  | idle
  /-- Ready to write own process ID into `owner`. -/
  | writeClaim
  /-- Ready to verify `owner == some p` (completing on match, retrying otherwise). -/
  | verifyClaim
  deriving @[expose] DecidableEq, Hashable, Repr, Inhabited

/-- Short display tag for a `ClaimPhase`. -/
def ClaimPhase.tag : ClaimPhase → String
  | .idle => "idle"
  | .writeClaim => "write"
  | .verifyClaim => "verify"

/-- Global configuration of `RacingClaim`. -/
structure State where
  /-- Shared register holding the last process to execute `writeClaim`. -/
  owner : Option Nat
  /-- Per-process local control phase. -/
  threads : Array ClaimPhase
  deriving @[expose] DecidableEq, Hashable, Repr

/-- Read process `p`'s phase (defaulting to `.idle` if out of bounds). -/
@[expose, inline] def State.getThread (s : State) (p : Nat) : ClaimPhase :=
  s.threads.getD p .idle

instance : DiffState State where
  fields s := #[
    ("owner", reprStr s.owner),
    ("threads", toString (s.threads.toList.map ClaimPhase.tag))
  ]

/-- Fairness regime for `RacingClaim` liveness experiments. -/
inductive FairMode where
  /-- Weak fairness on `exec p` for every process `p`. -/
  | wfAll
  /-- Weak fairness on `exec p` for every `p`, plus strong fairness on `exec 0 true`. -/
  | wfAndSfWin0
  /-- Strong fairness on `exec 0 true`, plus weak fairness on `exec p` and `invoke p` for
  `p > 0` (no weak fairness on `exec 0 false`), leaving a surviving fair sub-SCC after
  Streett pruning deletes `owner = some 0` verify states. -/
  | sfWin0NoWf0
  deriving @[expose] DecidableEq, Repr

/-- Configuration for a `RacingClaim` instance. -/
structure Config where
  /-- Number of processes (`0 .. numProcs - 1`). -/
  numProcs : Nat := 2
  /-- Fairness regime attached to the `ExecSpec`. -/
  fairMode : FairMode := .wfAll
  deriving @[expose] DecidableEq, Repr

/-- Initial state: `owner = none` and all threads `.idle`. -/
@[expose] def initState (cfg : Config) : State where
  owner := none
  threads := Array.replicate cfg.numProcs .idle

/-- Computable partial transition function matching `racingClaimSystem.lts`. -/
@[expose] def step? (cfg : Config) (s : State) (lbl : StepLabel) : Option State :=
  match lbl with
  | .invoke p =>
    if p < cfg.numProcs && s.getThread p == .idle then
      some { s with threads := s.threads.setIfInBounds p .writeClaim }
    else none
  | .exec p done =>
    if p < cfg.numProcs then
      match s.getThread p with
      | .idle => none
      | .writeClaim =>
        if !done then
          some { owner := some p, threads := s.threads.setIfInBounds p .verifyClaim }
        else none
      | .verifyClaim =>
        if s.owner == some p then
          if done then some { s with threads := s.threads.setIfInBounds p .idle }
          else none
        else
          if !done then some { s with threads := s.threads.setIfInBounds p .writeClaim }
          else none
    else none

/-- Candidate transitions at `s` (exactly one enabled action per process). -/
def candidates (cfg : Config) (s : State) : Array StepLabel := Id.run do
  let mut out : Array StepLabel := Array.mkEmpty cfg.numProcs
  for p in *...cfg.numProcs do
    match s.getThread p with
    | .idle => out := out.push (.invoke p)
    | .writeClaim => out := out.push (.exec p false)
    | .verifyClaim => out := out.push (.exec p (s.owner == some p))
  return out

/-- Build the executable `ExecSpec` for `RacingClaim`. -/
def mkExecSpec (cfg : Config) : ExecSpec State StepLabel := Id.run do
  let mut wf : Array (FairGroup StepLabel) := #[]
  let mut sf : Array (FairGroup StepLabel) := #[]
  match cfg.fairMode with
  | .wfAll =>
    for p in *...cfg.numProcs do
      wf := wf.push { name := s!"exec({p})", mem := StepLabel.isExecOf p }
  | .wfAndSfWin0 =>
    for p in *...cfg.numProcs do
      wf := wf.push { name := s!"exec({p})", mem := StepLabel.isExecOf p }
    sf := sf.push { name := "win(0)", mem := StepLabel.isWinOf 0 }
  | .sfWin0NoWf0 =>
    for p in 1...cfg.numProcs do
      wf := wf.push { name := s!"exec({p})", mem := StepLabel.isExecOf p }
      wf := wf.push { name := s!"invoke({p})", mem := StepLabel.isInvokeOf p }
    sf := sf.push { name := "win(0)", mem := StepLabel.isWinOf 0 }
  return ExecSpec.ofStepFn #[initState cfg] (candidates cfg) (step? cfg) StepLabel.label wf sf

/-- Invariant: whenever any thread is in `.verifyClaim`, `owner` is `some _`. -/
@[expose] def verifyImpliesOwned (s : State) : Bool :=
  !s.threads.any (· == .verifyClaim) || s.owner.isSome

/-- Process `p` eventually finishes whenever it has a pending operation. -/
def completesProp (p : Nat) : ExecLeadsTo State where
  name := s!"Completes({p})"
  lhs := fun s => s.getThread p != .idle
  rhs := fun s => s.getThread p == .idle

/-- Global progress: when every thread is active, eventually some thread becomes idle. -/
def someCompletesProp : ExecLeadsTo State where
  name := "SomeCompletes"
  lhs := fun s => !s.threads.isEmpty && s.threads.all (· != .idle)
  rhs := fun s => s.threads.any (· == .idle)

end RacingClaim

/-! ### `CASCounter` (lock-free, not wait-free) -/

namespace CASCounter

/-- Local execution phase of a process in the two-step `CAS` counter. -/
inductive CASPhase where
  /-- No pending operation. -/
  | idle
  /-- Ready to read the shared counter. -/
  | readCounter
  /-- Read `expected`; ready to attempt `CAS(&counter, expected, expected + 1)`. -/
  | tryCAS (expected : Nat)
  deriving @[expose] DecidableEq, Hashable, Repr, Inhabited

/-- Short display tag for a `CASPhase`. -/
def CASPhase.tag : CASPhase → String
  | .idle => "idle"
  | .readCounter => "read"
  | .tryCAS e => s!"cas({e})"

/-- Global configuration of `CASCounter`. -/
structure State where
  /-- Shared counter register. -/
  counter : Nat
  /-- Per-process local control phase. -/
  threads : Array CASPhase
  /-- Completed-increment count in bounded mode (`0` in modular mode). -/
  completed : Nat := 0
  deriving @[expose] DecidableEq, Hashable, Repr

/-- Read process `p`'s phase (defaulting to `.idle` if out of bounds). -/
@[expose, inline] def State.getThread (s : State) (p : Nat) : CASPhase :=
  s.threads.getD p .idle

/-- Number of currently active (non-idle) processes. -/
@[expose] def State.activeCount (s : State) : Nat :=
  s.threads.foldl (fun c ph => if ph == .idle then c else c + 1) 0

instance : DiffState State where
  fields s := #[
    ("counter", toString s.counter),
    ("completed", toString s.completed),
    ("threads", toString (s.threads.toList.map CASPhase.tag))
  ]

/-- Fairness regime for `CASCounter` liveness experiments. -/
inductive FairMode where
  /-- Weak fairness on `exec p` for every process `p`. -/
  | wfAll
  /-- Strong fairness on `exec 0` (any step, including failed `CAS`), `WF` on others. -/
  | sfExec0
  /-- Weak fairness on all `exec p`, plus strong fairness on winning `exec 0 true`. -/
  | wfAndSfWin0
  deriving @[expose] DecidableEq, Repr

/-- Configuration for a `CASCounter` instance. -/
structure Config where
  /-- Number of processes (`0 .. numProcs - 1`). -/
  numProcs : Nat := 2
  /-- Total invocation cap in bounded mode (ignored when `modulus?` is `some _`). -/
  maxOps : Nat := 4
  /-- Optional modulus `M ≥ 2` giving a finite-state cyclic quotient for infinite-run
  lock-freedom vs. wait-freedom checks. -/
  modulus? : Option Nat := none
  /-- When `true`, check `s.counter == expected`; when `false`, overwrite unconditionally
  (classic lost-update bug). -/
  useCAS : Bool := true
  /-- Fairness regime attached to the `ExecSpec`. -/
  fairMode : FairMode := .wfAll
  deriving @[expose] DecidableEq, Repr

/-- Initial configuration with `counter = 0`, `completed = 0`, and all threads `.idle`. -/
@[expose] def initState (cfg : Config) : State where
  counter := 0
  threads := Array.replicate cfg.numProcs .idle
  completed := 0

/-- Next counter value after incrementing `expected`. -/
@[expose] def nextVal (cfg : Config) (expected : Nat) : Nat :=
  match cfg.modulus? with
  | none => expected + 1
  | some m => if m == 0 then expected + 1 else (expected + 1) % m

/-- Whether a new invocation is allowed at `s`. -/
@[expose] def canInvoke (cfg : Config) (s : State) : Bool :=
  cfg.modulus?.isSome || s.completed + s.activeCount < cfg.maxOps

/-- Computable partial transition function for `CASCounter`. -/
@[expose] def step? (cfg : Config) (s : State) (lbl : StepLabel) : Option State :=
  match lbl with
  | .invoke p =>
    if p < cfg.numProcs && s.getThread p == .idle && canInvoke cfg s then
      some { s with threads := s.threads.setIfInBounds p .readCounter }
    else none
  | .exec p done =>
    if p < cfg.numProcs then
      match s.getThread p with
      | .idle => none
      | .readCounter =>
        if !done then
          some { s with threads := s.threads.setIfInBounds p (.tryCAS s.counter) }
        else none
      | .tryCAS expected =>
        if !cfg.useCAS || s.counter == expected then
          if done then
            let comp' := if cfg.modulus?.isSome then 0 else s.completed + 1
            some {
              counter := nextVal cfg expected
              threads := s.threads.setIfInBounds p .idle
              completed := comp'
            }
          else none
        else
          if !done then
            some { s with threads := s.threads.setIfInBounds p .readCounter }
          else none
    else none

/-- Candidate transitions at `s`. -/
def candidates (cfg : Config) (s : State) : Array StepLabel := Id.run do
  let mut out : Array StepLabel := Array.mkEmpty cfg.numProcs
  let allowInv := canInvoke cfg s
  for p in *...cfg.numProcs do
    match s.getThread p with
    | .idle => if allowInv then out := out.push (.invoke p)
    | .readCounter => out := out.push (.exec p false)
    | .tryCAS expected => out := out.push (.exec p (!cfg.useCAS || s.counter == expected))
  return out

/-- Build the executable `ExecSpec` for `CASCounter`. -/
def mkExecSpec (cfg : Config) : ExecSpec State StepLabel := Id.run do
  let mut wf : Array (FairGroup StepLabel) := #[]
  let mut sf : Array (FairGroup StepLabel) := #[]
  for p in *...cfg.numProcs do
    let grp : FairGroup StepLabel := { name := s!"exec({p})", mem := StepLabel.isExecOf p }
    if p == 0 && cfg.fairMode == .sfExec0 then
      sf := sf.push grp
    else
      wf := wf.push grp
  if cfg.fairMode == .wfAndSfWin0 then
    sf := sf.push { name := "winCAS(0)", mem := StepLabel.isWinOf 0 }
  return ExecSpec.ofStepFn #[initState cfg] (candidates cfg) (step? cfg) StepLabel.label wf sf

/-- Bounded-mode invariant: no lost updates (`counter == completed`). -/
@[expose] def counterEqualsCompletions (s : State) : Bool :=
  s.counter == s.completed

/-- Bounded-mode invariant: every cached `expected` value is at most `counter`. -/
@[expose] def expectedLeCounter (s : State) : Bool :=
  s.threads.all fun ph => match ph with
    | .tryCAS e => e ≤ s.counter
    | _ => true

/-- Bounded-mode safety invariants. -/
def boundedInvs : Array (String × (State → Bool)) := #[
  ("CounterEqualsCompletions", counterEqualsCompletions),
  ("ExpectedLeCounter", expectedLeCounter)
]

/-- Bounded-mode action property: `counter` never decreases and advances by at most `1`. -/
def counterMonotoneProp : String × (State → StepLabel → State → Bool) :=
  ("CounterMonotone", fun s _ s' => s.counter ≤ s'.counter && s'.counter ≤ s.counter + 1)

/-- Bounded-mode quiescence: all operations have completed and every thread is idle. -/
@[expose] def isQuiescent (cfg : Config) (s : State) : Bool :=
  cfg.modulus?.isNone && s.completed == cfg.maxOps && s.threads.all (· == .idle)

/-- Wait-freedom for process `p`: `active p ~> idle p`. -/
def waitFreeProp (p : Nat) : ExecLeadsTo State where
  name := s!"WaitFree({p})"
  lhs := fun s => s.getThread p != .idle
  rhs := fun s => s.getThread p == .idle

/-- Lock-freedom in modular mode (`M ≥ 2`): for each residue `c < M`, whenever some thread
is active with `counter == c`, eventually `counter != c` (some `CAS` succeeds). -/
def lockFreeProps (m : Nat) : Array (ExecLeadsTo State) :=
  (Array.range m).map fun c => {
    name := s!"LockFree({c})"
    lhs := fun s => s.counter == c && s.threads.any (· != .idle)
    rhs := fun s => s.counter != c
  }

end CASCounter

end CslibFrontierCheck.Benchmarks.Progress

end
