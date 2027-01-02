/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (standalone zero-TCB explicit-state checker)

public import CslibFrontierCheck.BFS
public import CslibFrontierCheck.OrdSet

/-!
# Executable benchmark: Lamport's Bakery algorithm over safe registers

Pure `Init`/`Std` finite-state executable harness mirroring
`CslibFrontier.Computability.Distributed.MutualExclusion.Bakery.Defs` ([Lamport1974])
with split-phase writes, arbitrary-order doorway scans (`OrdSet Nat`), optional
overlapping safe-register reads, and optional transient failures.

To keep the state space finite, `Config` supports either a bounded ticket ceiling
(`maxTicket`, capping `enterDoorway` when any active ticket reaches `maxTicket` and
capping `beginWriteNumber` at `maxTicket`) or a finite doorway-entry budget
(`maxEntries`, which never blocks a process mid-doorway so starvation-freedom `P ~> Q`
runs without artificial ticket-cap stalls). Toggleable flags (`checkChoosing`,
`tieBreakByPid`, `allowFail`, `fairProc0`, `strongFairProc0`) expose classic safety and
liveness counterexamples.

Step-level soundness of the unmutated model against
`Cslib.Distributed.MutualExclusion.bakeryLTS` is proved in
`CslibFrontierCheck.Benchmarks.Conformance` (outside `Main`'s import closure).

## Main definitions

* `CslibFrontierCheck.Benchmarks.Bakery.Phase`, `State`, `Action`, `Config`: finite-state
  Bakery representation and ablation flags.
* `CslibFrontierCheck.Benchmarks.Bakery.step?`, `mkExecSpec`: computable transition
  function and `ExecSpec` builder.
* `CslibFrontierCheck.Benchmarks.Bakery.safetyInvs`, `starvationFreeProp`: mutual
  exclusion, critical-section ticket ordering, and per-process starvation freedom.

## References

* [L. Lamport, *A New Solution of Dijkstra's Concurrent Programming Problem*][Lamport1974]
-/

public section

namespace CslibFrontierCheck.Benchmarks.Bakery

/-- Control phase of a single process in Lamport's Bakery algorithm. -/
inductive Phase where
  /-- Noncritical remainder section. -/
  | remainder
  /-- Doorway (`L1`): mid-write setting `choosing[p] := true`. -/
  | writeChoosingTrue
  /-- Doorway (`L1`): scanning `number[j]` in arbitrary order. -/
  | readMax (scanned : OrdSet Nat) (acc : Nat)
  /-- Doorway (`L1`): mid-write setting `number[p] := nextTicket`. -/
  | writeNumber (nextTicket : Nat)
  /-- Doorway (`L1`): mid-write resetting `choosing[p] := false`. -/
  | writeChoosingFalse
  /-- Waiting loop (`L2`): polling `choosing[target]`. -/
  | waitL2 (checked : OrdSet Nat) (target : Nat)
  /-- Waiting loop (`L3`): polling `number[target]`. -/
  | waitL3 (checked : OrdSet Nat) (target : Nat)
  /-- Critical section. -/
  | cs
  /-- Exit section: mid-write resetting `number[p] := 0`. -/
  | writeNumberZero
  /-- Transient failure state prior to recovery. -/
  | failed
  deriving @[expose] DecidableEq, Hashable, Repr, Inhabited

/-- Whether a phase lies in the doorway (`L1`). -/
@[expose] def Phase.isDoorway : Phase → Bool
  | .writeChoosingTrue | .readMax _ _ | .writeNumber _ | .writeChoosingFalse => true
  | _ => false

/-- Whether a phase lies in the waiting loop (`L2`/`L3`). -/
@[expose] def Phase.isWaiting : Phase → Bool
  | .waitL2 _ _ | .waitL3 _ _ => true
  | _ => false

/-- Whether a phase is in the bakery (waiting loop or critical section). -/
@[expose] def Phase.inBakery : Phase → Bool
  | .waitL2 _ _ | .waitL3 _ _ | .cs => true
  | _ => false

/-- Whether a phase is trying to enter the critical section (doorway or waiting). -/
@[expose] def Phase.isTrying (ph : Phase) : Bool :=
  ph.isDoorway || ph.isWaiting

/-- Short display string for a `Phase`. -/
def Phase.tag : Phase → String
  | .remainder => "rem"
  | .writeChoosingTrue => "wChT"
  | .readMax sc acc => s!"scan({sc.elems.toList},{acc})"
  | .writeNumber t => s!"wNum({t})"
  | .writeChoosingFalse => "wChF"
  | .waitL2 ch tg => s!"L2({ch.elems.toList},{tg})"
  | .waitL3 ch tg => s!"L3({ch.elems.toList},{tg})"
  | .cs => "CS"
  | .writeNumberZero => "wNum0"
  | .failed => "fail"

/-- Global configuration of `numProcs`-process Bakery. -/
structure State where
  /-- Per-process control phase. -/
  phase : Array Phase
  /-- Last completed value of `choosing[p]`. -/
  choosing : Array Bool
  /-- Last completed value of `number[p]`. -/
  number : Array Nat
  /-- Remaining doorway-entry budget (`0` and unused when `Config.maxEntries = none`). -/
  entriesLeft : Nat := 0
  deriving @[expose] DecidableEq, Hashable, Repr

/-- Read `phase[p]` (defaulting to `.remainder` if out of bounds). -/
@[expose, inline] def State.getPhase (s : State) (p : Nat) : Phase :=
  s.phase.getD p .remainder

/-- Read `choosing[p]` (defaulting to `false` if out of bounds). -/
@[expose, inline] def State.getChoosing (s : State) (p : Nat) : Bool :=
  s.choosing.getD p false

/-- Read `number[p]` (defaulting to `0` if out of bounds). -/
@[expose, inline] def State.getNumber (s : State) (p : Nat) : Nat :=
  s.number.getD p 0

/-- Whether `p` is mid-write (or transiently failing) on `choosing[p]`. -/
@[expose] def State.isWritingChoosing (s : State) (p : Nat) : Bool :=
  match s.getPhase p with
  | .writeChoosingTrue | .writeChoosingFalse | .failed => true
  | _ => false

/-- Whether `p` is mid-write (or transiently failing) on `number[p]`. -/
@[expose] def State.isWritingNumber (s : State) (p : Nat) : Bool :=
  match s.getPhase p with
  | .writeNumber _ | .writeNumberZero | .failed => true
  | _ => false

/-- Safe-register read check for `choosing[j]`. -/
@[expose] def State.safeReadChoosing (s : State) (j : Nat) (val : Bool) : Bool :=
  s.isWritingChoosing j || val == s.getChoosing j

/-- Safe-register read check for `number[j]`. -/
@[expose] def State.safeReadNumber (s : State) (j : Nat) (val : Nat) : Bool :=
  s.isWritingNumber j || val == s.getNumber j

instance : DiffState State where
  fields s := #[
    ("phase", toString (s.phase.toList.map Phase.tag)),
    ("choosing", toString s.choosing.toList),
    ("number", toString s.number.toList),
    ("entriesLeft", toString s.entriesLeft)
  ]

/-- Transition labels of Lamport's Bakery algorithm. -/
inductive Action where
  /-- Leave `.remainder` and start writing `choosing[p] := true`. -/
  | enterDoorway (p : Nat)
  /-- Complete `choosing[p] := true` and begin scanning tickets. -/
  | finishChoosingTrue (p : Nat)
  /-- Read `number[j]`, observing safe-read value `val`. -/
  | readTicket (p j val : Nat)
  /-- Finish scanning all processes and begin writing `number[p] := acc + 1`. -/
  | beginWriteNumber (p : Nat)
  /-- Complete writing `number[p]` and begin resetting `choosing[p] := false`. -/
  | finishWriteNumber (p : Nat)
  /-- Complete resetting `choosing[p] := false` and enter `L2`. -/
  | finishChoosingFalse (p : Nat)
  /-- Poll `choosing[target]` at `L2`, observing `val`. -/
  | pollChoosing (p : Nat) (val : Bool)
  /-- Poll `number[target]` at `L3`, observing `val`. -/
  | pollNumber (p val : Nat)
  /-- Exit `.cs` and begin resetting `number[p] := 0`. -/
  | exitCS (p : Nat)
  /-- Complete resetting `number[p] := 0` and return to `.remainder`. -/
  | finishResetNumber (p : Nat)
  /-- Enter transient `.failed` state. -/
  | fail (p : Nat)
  /-- Recover from `.failed` to `.remainder` with zeroed registers. -/
  | recover (p : Nat)
  /-- Stuttering step leaving the state unchanged. -/
  | stutter
  deriving @[expose] DecidableEq, Hashable, Repr

/-- Whether `a` is a non-entry, non-failure progress step of process `p`. -/
@[expose] def Action.isActiveStepOf (p : Nat) : Action → Bool
  | .finishChoosingTrue q | .readTicket q _ _ | .beginWriteNumber q
  | .finishWriteNumber q | .finishChoosingFalse q | .pollChoosing q _
  | .pollNumber q _ | .exitCS q | .finishResetNumber q | .recover q => q == p
  | .enterDoorway _ | .fail _ | .stutter => false

/-- Human-readable label for an `Action`. -/
def Action.label : Action → String
  | .enterDoorway p => s!"enterDoorway({p})"
  | .finishChoosingTrue p => s!"finishChoosingTrue({p})"
  | .readTicket p j v => s!"readTicket({p},{j},{v})"
  | .beginWriteNumber p => s!"beginWriteNumber({p})"
  | .finishWriteNumber p => s!"finishWriteNumber({p})"
  | .finishChoosingFalse p => s!"finishChoosingFalse({p})"
  | .pollChoosing p v => s!"pollChoosing({p},{v})"
  | .pollNumber p v => s!"pollNumber({p},{v})"
  | .exitCS p => s!"exitCS({p})"
  | .finishResetNumber p => s!"finishResetNumber({p})"
  | .fail p => s!"fail({p})"
  | .recover p => s!"recover({p})"
  | .stutter => "stutter"

/-- Parameters and fault/ablation flags for a bounded Bakery instance. -/
structure Config where
  /-- Number of processes (`0 .. numProcs - 1`). -/
  numProcs : Nat := 2
  /-- Ticket ceiling when `maxEntries = none`. -/
  maxTicket : Nat := 2
  /-- Upper bound on arbitrary values returned by overlapping safe-register reads. -/
  maxSafeRead : Nat := 2
  /-- Allow arbitrary overlapping safe-register reads (when `false`, reads return only
  the last completed register value). -/
  safeReads : Bool := true
  /-- Optional total doorway-entry budget. When `some k`, `beginWriteNumber` is never
  blocked by `maxTicket`, avoiding artificial mid-doorway stalls in liveness checks. -/
  maxEntries : Option Nat := none
  /-- Allow transient `.fail` transitions. -/
  allowFail : Bool := false
  /-- Whether process `0` may also fail when `allowFail = true`. -/
  failProc0 : Bool := true
  /-- Enforce the `L2` wait on `choosing[target] = false`. -/
  checkChoosing : Bool := true
  /-- Break equal-ticket ties by process index `(val, target) < (number[p], p)`. -/
  tieBreakByPid : Bool := true
  /-- Attach weak fairness to process `0`'s active steps (when `!strongFairProc0`). -/
  fairProc0 : Bool := true
  /-- Attach strong fairness (instead of weak fairness) to process `0`'s active steps. -/
  strongFairProc0 : Bool := false
  deriving @[expose] DecidableEq, Repr

/-- Initial quiescent configuration with all processes in `.remainder`. -/
@[expose] def initState (cfg : Config) : State where
  phase := Array.replicate cfg.numProcs .remainder
  choosing := Array.replicate cfg.numProcs false
  number := Array.replicate cfg.numProcs 0
  entriesLeft := cfg.maxEntries.getD 0

/-- Whether every process in `0 .. n - 1` appears in `sc`. -/
@[expose] def allScanned (n : Nat) (sc : OrdSet Nat) : Bool :=
  (Array.range n).all fun j => sc.contains j

/-- Smallest process index in `0 .. n - 1` not contained in `checked`. -/
@[expose] def nextUnchecked (n : Nat) (checked : OrdSet Nat) : Option Nat :=
  (Array.range n).find? fun j => !checked.contains j

/-- Whether `(v₁, p₁)` has strictly higher priority than `(v₂, p₂)`. -/
@[expose] def hasPriority (tieBreak : Bool) (v₁ p₁ v₂ p₂ : Nat) : Bool :=
  v₁ < v₂ || (tieBreak && v₁ == v₂ && p₁ < p₂)

/-- Whether a new doorway entry is permitted under `cfg`'s finiteness bound. -/
@[expose] def canEnter (cfg : Config) (s : State) : Bool :=
  match cfg.maxEntries with
  | some _ => s.entriesLeft > 0
  | none =>
    s.number.all (· < cfg.maxTicket) &&
      s.phase.all fun ph => match ph with
        | .writeNumber t => t < cfg.maxTicket
        | .readMax _ acc => acc + 1 < cfg.maxTicket
        | _ => true

/-- Computable partial transition function for bounded Bakery. -/
@[expose] def step? (cfg : Config) (s : State) (act : Action) : Option State :=
  let n := cfg.numProcs
  match act with
  | .enterDoorway p =>
    if p < n && s.getPhase p == .remainder && canEnter cfg s then
      let left' := if cfg.maxEntries.isSome then s.entriesLeft - 1 else 0
      some { s with
        phase := s.phase.setIfInBounds p .writeChoosingTrue
        entriesLeft := left' }
    else none
  | .finishChoosingTrue p =>
    if p < n && s.getPhase p == .writeChoosingTrue then
      some { s with
        phase := s.phase.setIfInBounds p (.readMax .empty 0)
        choosing := s.choosing.setIfInBounds p true }
    else none
  | .readTicket p j val =>
    if p < n && j < n then
      match s.getPhase p with
      | .readMax scanned acc =>
        if !scanned.contains j && s.safeReadNumber j val then
          some { s with
            phase := s.phase.setIfInBounds p (.readMax (scanned.insert j) (max acc val)) }
        else none
      | _ => none
    else none
  | .beginWriteNumber p =>
    if p < n then
      match s.getPhase p with
      | .readMax scanned acc =>
        let okBound := cfg.maxEntries.isSome || acc + 1 ≤ cfg.maxTicket
        if allScanned n scanned && okBound then
          some { s with phase := s.phase.setIfInBounds p (.writeNumber (acc + 1)) }
        else none
      | _ => none
    else none
  | .finishWriteNumber p =>
    if p < n then
      match s.getPhase p with
      | .writeNumber nextTicket =>
        some { s with
          phase := s.phase.setIfInBounds p .writeChoosingFalse
          number := s.number.setIfInBounds p nextTicket }
      | _ => none
    else none
  | .finishChoosingFalse p =>
    if p < n && s.getPhase p == .writeChoosingFalse then
      some { s with
        phase := s.phase.setIfInBounds p (.waitL2 .empty 0)
        choosing := s.choosing.setIfInBounds p false }
    else none
  | .pollChoosing p val =>
    if p < n then
      match s.getPhase p with
      | .waitL2 checked target =>
        if s.safeReadChoosing target val then
          if cfg.checkChoosing && val then some s
          else some { s with phase := s.phase.setIfInBounds p (.waitL3 checked target) }
        else none
      | _ => none
    else none
  | .pollNumber p val =>
    if p < n then
      match s.getPhase p with
      | .waitL3 checked target =>
        if s.safeReadNumber target val then
          if val != 0 && hasPriority cfg.tieBreakByPid val target (s.getNumber p) p then
            some s
          else
            let checked' := checked.insert target
            match nextUnchecked n checked' with
            | some nextTarget =>
              some { s with phase := s.phase.setIfInBounds p (.waitL2 checked' nextTarget) }
            | none =>
              some { s with phase := s.phase.setIfInBounds p .cs }
        else none
      | _ => none
    else none
  | .exitCS p =>
    if p < n && s.getPhase p == .cs then
      some { s with phase := s.phase.setIfInBounds p .writeNumberZero }
    else none
  | .finishResetNumber p =>
    if p < n && s.getPhase p == .writeNumberZero then
      some { s with
        phase := s.phase.setIfInBounds p .remainder
        number := s.number.setIfInBounds p 0 }
    else none
  | .fail p =>
    if p < n && cfg.allowFail && (cfg.failProc0 || p != 0) then
      some { s with phase := s.phase.setIfInBounds p .failed }
    else none
  | .recover p =>
    if p < n && s.getPhase p == .failed then
      some { s with
        phase := s.phase.setIfInBounds p .remainder
        choosing := s.choosing.setIfInBounds p false
        number := s.number.setIfInBounds p 0 }
    else none
  | .stutter => some s

/-- Candidate actions at `s` (excluding explicit `.stutter`). -/
def candidates (cfg : Config) (s : State) : Array Action := Id.run do
  let n := cfg.numProcs
  let mut out : Array Action := Array.mkEmpty (n * 4)
  for p in *...n do
    match s.getPhase p with
    | .remainder =>
      if canEnter cfg s then out := out.push (.enterDoorway p)
    | .writeChoosingTrue => out := out.push (.finishChoosingTrue p)
    | .readMax scanned _ =>
      let mut missing := false
      for j in *...n do
        if !scanned.contains j then
          missing := true
          if cfg.safeReads && s.isWritingNumber j then
            for v in *...(cfg.maxSafeRead + 1) do
              out := out.push (.readTicket p j v)
          else
            out := out.push (.readTicket p j (s.getNumber j))
      if !missing then
        out := out.push (.beginWriteNumber p)
    | .writeNumber _ => out := out.push (.finishWriteNumber p)
    | .writeChoosingFalse => out := out.push (.finishChoosingFalse p)
    | .waitL2 _ target =>
      if cfg.safeReads && s.isWritingChoosing target then
        out := out.push (.pollChoosing p false)
        out := out.push (.pollChoosing p true)
      else
        out := out.push (.pollChoosing p (s.getChoosing target))
    | .waitL3 _ target =>
      if cfg.safeReads && s.isWritingNumber target then
        for v in *...(cfg.maxSafeRead + 1) do
          out := out.push (.pollNumber p v)
      else
        out := out.push (.pollNumber p (s.getNumber target))
    | .cs => out := out.push (.exitCS p)
    | .writeNumberZero => out := out.push (.finishResetNumber p)
    | .failed => out := out.push (.recover p)
    if cfg.allowFail && (cfg.failProc0 || p != 0) && s.getPhase p != .failed then
      out := out.push (.fail p)
  return out

/-- Build the executable `ExecSpec` for `cfg`. -/
def mkExecSpec (cfg : Config) : ExecSpec State Action := Id.run do
  let mut wf : Array (FairGroup Action) := #[]
  let mut sf : Array (FairGroup Action) := #[]
  for p in *...cfg.numProcs do
    let grp : FairGroup Action := { name := s!"active({p})", mem := Action.isActiveStepOf p }
    if p == 0 then
      if cfg.strongFairProc0 then sf := sf.push grp
      else if cfg.fairProc0 then wf := wf.push grp
    else
      wf := wf.push grp
  return ExecSpec.ofStepFn #[initState cfg] (candidates cfg) (step? cfg) Action.label wf sf

/-! ### Safety and liveness properties -/

/-- Mutual exclusion: at most one process is in `.cs`. -/
@[expose] def mutualExclusion (s : State) : Bool :=
  let cnt := s.phase.foldl (fun c ph => if ph == .cs then c + 1 else c) 0
  cnt ≤ 1

/-- Critical-section ticket ordering: any process in `.cs` strictly precedes every other
process currently in the bakery under lexicographic `(number[p], p)`. -/
@[expose] def csHasSmallestTicket (s : State) : Bool :=
  let n := s.phase.size
  (Array.range n).all fun p =>
    s.getPhase p != .cs ||
      (Array.range n).all fun q =>
        q == p || !(s.getPhase q).inBakery ||
          hasPriority true (s.getNumber p) p (s.getNumber q) q

/-- Every process in the bakery holds a strictly positive ticket. -/
@[expose] def inBakeryPosTicket (s : State) : Bool :=
  (Array.range s.phase.size).all fun p =>
    !(s.getPhase p).inBakery || s.getNumber p > 0

/-- Quiescent state when all processes are back in `.remainder` (or, under bounded
`maxEntries`, have no remaining entries). -/
@[expose] def isQuiescent (s : State) : Bool :=
  s.phase.all (· == .remainder)

/-- Standard Bakery safety invariants. -/
def safetyInvs : Array (String × (State → Bool)) := #[
  ("MutualExclusion", mutualExclusion),
  ("CSHasSmallestTicket", csHasSmallestTicket),
  ("InBakeryPosTicket", inBakeryPosTicket)
]

/-- Per-process starvation freedom: `isTrying p ~> inCS p`. -/
def starvationFreeProp (p : Nat) : ExecLeadsTo State where
  name := s!"StarvationFree({p})"
  lhs := fun s => (s.getPhase p).isTrying
  rhs := fun s => s.getPhase p == .cs

end CslibFrontierCheck.Benchmarks.Bakery

end
