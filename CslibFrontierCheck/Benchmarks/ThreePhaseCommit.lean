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
# Executable benchmark: global-phase Three-Phase Commit (`3PC`)

Pure `Init`/`Std` finite-state executable harness mirroring
`CslibFrontier.Computability.Distributed.AtomicCommit.ThreePhaseCommit.Defs`
(global-phase `3PC` after [Skeen1981]) with `Array` local states and `OrdSet Nat`
operational-site sets, plus toggleable protocol-bug flags for counterexample and
`#ablate_spec` testing.

Keeping this module free of `CslibFrontier` and `Mathlib` imports avoids compiling or
linking `Mathlib` and `libLean` (which `Cslib.Init` pulls in transitively via
`Cslib.Foundations.Lint.Basic`) into `cslib-frontier-check`. Step-level conformance of
the unmutated configuration against `Cslib.Distributed.AtomicCommit.threePCLts` is proved
in `CslibFrontierCheck.Benchmarks.Conformance` (outside `Main`'s import closure).

## Main definitions

* `CslibFrontierCheck.Benchmarks.ThreePhaseCommit.Vote`, `Decision`, `LocalState`,
  `Phase`, `State`, `Action`, `Config`: finite-state `3PC` model and ablation flags.
* `CslibFrontierCheck.Benchmarks.ThreePhaseCommit.step?`, `mkExecSpec`: computable
  transition function and `ExecSpec` builder.
* `CslibFrontierCheck.Benchmarks.ThreePhaseCommit.safetyInvs`, `decisionStableProp`,
  `refinesAbstractCommitProp`, `survivorsDecideProp`: safety, refinement, and liveness
  properties.

## References

* [D. Skeen, *Nonblocking Commit Protocols*][Skeen1981]
-/

public section

namespace CslibFrontierCheck.Benchmarks.ThreePhaseCommit

/-- Initial vote of a site. -/
inductive Vote where
  /-- Prepared to commit. -/
  | yes
  /-- Unilateral abort. -/
  | no
  deriving @[expose] DecidableEq, Hashable, Repr, Inhabited

/-- Irreversible transaction outcome decided by a site. -/
inductive Decision where
  /-- Commit the transaction. -/
  | commit
  /-- Abort the transaction. -/
  | abort
  deriving @[expose] DecidableEq, Hashable, Repr, Inhabited

/-- Local automaton state of a site in global-phase `3PC`. -/
inductive LocalState where
  /-- Initial state prior to casting a vote. -/
  | init
  /-- Uncertain state after voting `.yes`, prior to `PreCommit`. -/
  | uncertain
  /-- Buffer prepare-to-commit state. -/
  | preCommitted
  /-- Irreversible committed state. -/
  | committed
  /-- Irreversible aborted state. -/
  | aborted
  deriving @[expose] DecidableEq, Hashable, Repr, Inhabited

/-- Decision recorded in a `LocalState`. -/
@[expose] def LocalState.decision : LocalState → Option Decision
  | .committed => some .commit
  | .aborted => some .abort
  | .init | .uncertain | .preCommitted => none

/-- Whether a `LocalState` is committable (`.preCommitted` or `.committed`). -/
@[expose] def LocalState.isCommittable : LocalState → Bool
  | .preCommitted | .committed => true
  | .init | .uncertain | .aborted => false

/-- Short display tag for a `LocalState`. -/
def LocalState.tag : LocalState → String
  | .init => "init"
  | .uncertain => "unc"
  | .preCommitted => "pre"
  | .committed => "com"
  | .aborted => "abt"

/-- Active coordinator phase in global-phase `3PC`. -/
inductive Phase where
  /-- Phase 1: collecting initial votes. -/
  | collectingVotes
  /-- Phase 2: advancing operational `.uncertain` sites to `.preCommitted`. -/
  | preCommitting
  /-- Phase 3: advancing operational `.preCommitted` sites to `.committed`. -/
  | committing
  /-- Coordinated abort of undecided operational sites. -/
  | aborting
  deriving @[expose] DecidableEq, Hashable, Repr, Inhabited

/-- Global configuration of `numSites`-site global-phase `3PC`. -/
structure State where
  /-- Currently designated coordinator site index. -/
  coord : Nat
  /-- Active phase of `coord`. -/
  phase : Phase
  /-- Operational (non-crashed) site indices. -/
  alive : OrdSet Nat
  /-- Per-site local state (retained across crashes). -/
  localState : Array LocalState
  deriving @[expose] DecidableEq, Hashable, Repr

/-- Read site `p`'s local state (defaulting to `.init` if out of bounds). -/
@[expose, inline] def State.getLocal (s : State) (p : Nat) : LocalState :=
  s.localState.getD p .init

instance : DiffState State where
  fields s := #[
    ("coord", toString s.coord),
    ("phase", reprStr s.phase),
    ("alive", toString s.alive.elems.toList),
    ("local", toString (s.localState.toList.map LocalState.tag))
  ]

/-- Transition labels of global-phase `3PC`. -/
inductive Action where
  /-- Operational site `p` casts its configured vote in Phase 1. -/
  | castVote (p : Nat)
  /-- Primary coordinator enters `.preCommitting`. -/
  | startPreCommit
  /-- Primary coordinator enters `.aborting` in Phase 1. -/
  | primaryAbort
  /-- Active coordinator moves operational `.uncertain` site `p` to `.preCommitted`. -/
  | stepPreCommit (p : Nat)
  /-- Active coordinator advances `.preCommitting` to `.committing`. -/
  | finishPreCommit
  /-- Active coordinator moves operational `.preCommitted` site `p` to `.committed`. -/
  | stepCommit (p : Nat)
  /-- Active coordinator moves operational undecided site `p` to `.aborted`. -/
  | stepAbort (p : Nat)
  /-- Fail-stop crash of operational site `p`. -/
  | crash (p : Nat)
  /-- Surviving site `b` takes over as backup coordinator after `coord` crashes. -/
  | electBackup (b : Nat)
  deriving @[expose] DecidableEq, Hashable, Repr

/-- Whether an `Action` introduces no new site crash. -/
@[expose] def Action.isCrashFree : Action → Bool
  | .crash _ => false
  | _ => true

/-- Human-readable label for an `Action`. -/
def Action.label : Action → String
  | .castVote p => s!"castVote({p})"
  | .startPreCommit => "startPreCommit"
  | .primaryAbort => "primaryAbort"
  | .stepPreCommit p => s!"stepPreCommit({p})"
  | .finishPreCommit => "finishPreCommit"
  | .stepCommit p => s!"stepCommit({p})"
  | .stepAbort p => s!"stepAbort({p})"
  | .crash p => s!"crash({p})"
  | .electBackup b => s!"electBackup({b})"

/-- Parameters and fault/ablation flags for a `3PC` model-checking instance. -/
structure Config where
  /-- Number of participating sites (`0 .. numSites - 1`). -/
  numSites : Nat := 3
  /-- Initial primary coordinator index. -/
  coord0 : Nat := 0
  /-- Initial vote profile indexed by site (defaults to `.yes` if shorter). -/
  votes : Array Vote := #[.yes, .yes, .yes]
  /-- Optional cap on total site crashes (`none` allows arbitrary crashes). -/
  maxCrashes : Option Nat := none
  /-- Require all sites alive and `.uncertain` before `startPreCommit`. -/
  requireAllYes : Bool := true
  /-- Require all operational sites to be committable before `finishPreCommit`. -/
  requireAllCommittable : Bool := true
  /-- Keep `.preCommitted` survivors from being aborted during backup failover. -/
  backupRespectsPreCommit : Bool := true
  /-- Re-run `.preCommitting` (rather than jumping to `.committing`) when a backup sees
  a `.preCommitted` survivor and no `.committed` survivor. -/
  backupRePreCommits : Bool := true
  /-- Allow `electBackup` when the current coordinator has crashed. -/
  allowBackup : Bool := true
  /-- Attach weak fairness to all crash-free actions. -/
  fairCrashFree : Bool := true
  deriving @[expose] DecidableEq, Repr

/-- Default all-`.yes` configuration for `n` sites. -/
@[expose] def Config.allYes (n : Nat) : Config :=
  { numSites := n, coord0 := 0, votes := Array.replicate n .yes }

/-- Configuration for `n` sites where the last site votes `.no`. -/
@[expose] def Config.oneNo (n : Nat) : Config :=
  { numSites := n, coord0 := 0,
    votes := (Array.replicate n .yes).setIfInBounds (n - 1) .no }

/-- Initial configuration with all `cfg.numSites` sites operational in `.init`. -/
@[expose] def initState (cfg : Config) : State where
  coord := cfg.coord0
  phase := .collectingVotes
  alive := OrdSet.range cfg.numSites
  localState := Array.replicate cfg.numSites .init

/-- Whether every site in `0 .. n - 1` is currently in `s.alive`. -/
@[expose] def allAlive (n : Nat) (s : State) : Bool :=
  (Array.range n).all fun q => s.alive.contains q

/-- Survivor-polling backup coordinator phase rule (with ablation flags). -/
@[expose] def backupPhase (cfg : Config) (s : State) : Phase :=
  if s.alive.any (fun p => s.getLocal p == .aborted) then .aborting
  else if s.alive.any (fun p => s.getLocal p == .committed) then .committing
  else if cfg.backupRespectsPreCommit &&
      s.alive.any (fun p => s.getLocal p == .preCommitted) then
    if cfg.backupRePreCommits then .preCommitting else .committing
  else .aborting

/-- Computable partial transition function for global-phase `3PC`. -/
@[expose] def step? (cfg : Config) (s : State) (act : Action) : Option State :=
  let n := cfg.numSites
  match act with
  | .castVote p =>
    if p < n && s.alive.contains p && s.phase == .collectingVotes && s.getLocal p == .init then
      let nextSt : LocalState := if cfg.votes.getD p .yes == .yes then .uncertain else .aborted
      some { s with localState := s.localState.setIfInBounds p nextSt }
    else none
  | .startPreCommit =>
    let guard :=
      if cfg.requireAllYes then
        allAlive n s && s.alive.all (fun q => s.getLocal q == .uncertain)
      else
        s.getLocal s.coord == .uncertain
    if s.alive.contains s.coord && s.phase == .collectingVotes && guard then
      some { s with
        phase := .preCommitting
        localState := s.localState.setIfInBounds s.coord .preCommitted }
    else none
  | .primaryAbort =>
    if s.alive.contains s.coord && s.phase == .collectingVotes &&
        !(s.getLocal s.coord).isCommittable &&
        (!allAlive n s || s.localState.any (fun st => st == .aborted)) then
      some { s with
        phase := .aborting
        localState := s.localState.setIfInBounds s.coord .aborted }
    else none
  | .stepPreCommit p =>
    if p < n && s.alive.contains s.coord && s.alive.contains p &&
        s.phase == .preCommitting && s.getLocal p == .uncertain then
      some { s with localState := s.localState.setIfInBounds p .preCommitted }
    else none
  | .finishPreCommit =>
    let barrier := !cfg.requireAllCommittable ||
      s.alive.all (fun q => (s.getLocal q).isCommittable)
    if s.alive.contains s.coord && s.phase == .preCommitting &&
        s.getLocal s.coord != .aborted && barrier then
      some { s with
        phase := .committing
        localState := s.localState.setIfInBounds s.coord .committed }
    else none
  | .stepCommit p =>
    if p < n && s.alive.contains s.coord && s.alive.contains p &&
        s.phase == .committing && s.getLocal p == .preCommitted then
      some { s with localState := s.localState.setIfInBounds p .committed }
    else none
  | .stepAbort p =>
    let canAbort := match s.getLocal p with
      | .init | .uncertain => true
      | .preCommitted => !cfg.backupRespectsPreCommit
      | .committed | .aborted => false
    if p < n && s.alive.contains s.coord && s.alive.contains p &&
        s.phase == .aborting && canAbort then
      some { s with localState := s.localState.setIfInBounds p .aborted }
    else none
  | .crash p =>
    let underCap := match cfg.maxCrashes with
      | none => true
      | some k => n - s.alive.size < k
    if p < n && s.alive.contains p && underCap then
      some { s with alive := s.alive.erase p }
    else none
  | .electBackup b =>
    if cfg.allowBackup && b < n && !s.alive.contains s.coord && s.alive.contains b then
      some { s with coord := b, phase := backupPhase cfg s }
    else none

/-- Candidate actions covering every transition enabled at `s`. -/
def candidates (cfg : Config) (s : State) : Array Action := Id.run do
  let mut out : Array Action := Array.mkEmpty (cfg.numSites * 2 + 2)
  if s.alive.contains s.coord then
    match s.phase with
    | .collectingVotes =>
      for p in s.alive.elems do
        if s.getLocal p == .init then out := out.push (.castVote p)
      out := out.push .startPreCommit
      out := out.push .primaryAbort
    | .preCommitting =>
      for p in s.alive.elems do
        if s.getLocal p == .uncertain then out := out.push (.stepPreCommit p)
      out := out.push .finishPreCommit
    | .committing =>
      for p in s.alive.elems do
        if s.getLocal p == .preCommitted then out := out.push (.stepCommit p)
    | .aborting =>
      for p in s.alive.elems do
        out := out.push (.stepAbort p)
  else
    if s.phase == .collectingVotes then
      for p in s.alive.elems do
        if s.getLocal p == .init then out := out.push (.castVote p)
    if cfg.allowBackup then
      for b in s.alive.elems do
        out := out.push (.electBackup b)
  let underCap := match cfg.maxCrashes with
    | none => true
    | some k => cfg.numSites - s.alive.size < k
  if underCap then
    for p in s.alive.elems do
      out := out.push (.crash p)
  return out

/-- Build the executable `ExecSpec` for `cfg`. -/
def mkExecSpec (cfg : Config) : ExecSpec State Action :=
  let wf : Array (FairGroup Action) :=
    if cfg.fairCrashFree then #[{ name := "crashFree", mem := Action.isCrashFree }] else #[]
  ExecSpec.ofStepFn #[initState cfg] (candidates cfg) (step? cfg) Action.label wf

/-! ### Safety, refinement, and liveness properties -/

/-- Uniform Agreement (`AC1`): no two sites (alive or crashed) decide differently. -/
@[expose] def uniformAgreement (s : State) : Bool :=
  let hasCom := s.localState.any (· == .committed)
  let hasAbt := s.localState.any (· == .aborted)
  !(hasCom && hasAbt)

/-- Abort Validity (`AC2`): if any site votes `.no`, no site ever commits. -/
@[expose] def abortValidity (cfg : Config) (s : State) : Bool :=
  let anyNo := (Array.range cfg.numSites).any fun p => cfg.votes.getD p .yes == .no
  !anyNo || !s.localState.any (· == .committed)

/-- Skeen's non-blocking state invariant: once any site has committed, every operational
site is committable (`.preCommitted` or `.committed`). -/
@[expose] def noUncertainAndCommitted (s : State) : Bool :=
  !s.localState.any (· == .committed) ||
    s.alive.all (fun q => (s.getLocal q).isCommittable)

/-- Every operational site has reached a decision (vacuously `true` when all crashed). -/
@[expose] def allSurvivorsDecided (s : State) : Bool :=
  s.alive.all fun p => (s.getLocal p).decision.isSome

/-- Standard `3PC` state invariants (`AC1`, `AC2`, and Skeen's non-blocking invariant). -/
def safetyInvs (cfg : Config) : Array (String × (State → Bool)) := #[
  ("UniformAgreement", uniformAgreement),
  ("AbortValidity", abortValidity cfg),
  ("NoUncertainAndCommitted", noUncertainAndCommitted)
]

/-- Action property asserting local decisions are irreversible. -/
def decisionStableProp : String × (State → Action → State → Bool) :=
  ("DecisionStable", fun s _ s' =>
    (Array.range s.localState.size).all fun p =>
      match (s.getLocal p).decision with
      | none => true
      | some d => (s'.getLocal p).decision == some d)

/-- Abstract one-shot atomic-commit outcome used for stuttering-refinement checking. -/
inductive AbsOutcome where
  /-- No site has decided yet. -/
  | undecided
  /-- At least one site committed and none aborted. -/
  | committed
  /-- At least one site aborted and none committed. -/
  | aborted
  /-- Conflicting decisions exist (never reachable in valid atomic commit). -/
  | conflict
  deriving @[expose] DecidableEq, Repr

/-- Refinement projection from a `3PC` state to `AbsOutcome`. -/
def absProject (s : State) : AbsOutcome :=
  match s.localState.any (· == .committed), s.localState.any (· == .aborted) with
  | false, false => .undecided
  | true, false => .committed
  | false, true => .aborted
  | true, true => .conflict

/-- Stuttering-refinement action property checking `3PC` refines a single irreversible
atomic-commit decision. -/
def refinesAbstractCommitProp : String × (State → Action → State → Bool) :=
  refinesActionProp "RefinesAbstractCommit" absProject fun a a' =>
    match a, a' with
    | .undecided, .committed | .undecided, .aborted => true
    | _, _ => false

/-- Non-blocking survivor termination (`true ~> allSurvivorsDecided`). -/
def survivorsDecideProp : ExecLeadsTo State where
  name := "SurvivorsDecide"
  lhs := fun s => !s.alive.isEmpty
  rhs := allSurvivorsDecided

end CslibFrontierCheck.Benchmarks.ThreePhaseCommit

end
