/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ChandyLamport.Basic

/-!
# Chandy–Lamport Marker Snapshot Transformation: Definitions and LTS

This module defines the Chandy–Lamport global-state recording transformation ([ChandyLamport1985],
§3.2, p. 70) on top of any asynchronous FIFO message-passing `System P S M`, including wire
messages (`WireMsg`), marker-splitting projections (`unmarker`, `takeBeforeMarker`,
`dropAfterMarker`), augmented process/global states (`SnapProcState`, `SnapGlobalState`),
`project`, `liftState`, `extractSnapshot`, `IsSnapshotComplete`, augmented transition labels
(`SnapEvent`), the augmented labelled transition system (`System.snapLts`), and its executable
trace runners (`runSnapEvents`, `snapStates`, `validSnapTrace`).

## Main definitions

* `Cslib.Distributed.ChandyLamport.WireMsg`, `Cslib.Distributed.ChandyLamport.unmarker`,
  `Cslib.Distributed.ChandyLamport.takeBeforeMarker`,
  `Cslib.Distributed.ChandyLamport.dropAfterMarker`: wire messages and FIFO channel projections
  before/after a `.marker`.
* `Cslib.Distributed.ChandyLamport.ChannelRec`: incoming-channel recorder (`recording` or `done`).
* `Cslib.Distributed.ChandyLamport.SnapProcState`,
  `Cslib.Distributed.ChandyLamport.SnapGlobalState`: snapshot-augmented local and global states.
* `Cslib.Distributed.ChandyLamport.project`, `Cslib.Distributed.ChandyLamport.liftState`,
  `Cslib.Distributed.ChandyLamport.extractSnapshot`,
  `Cslib.Distributed.ChandyLamport.IsSnapshotComplete`: forgetful projection, pre-snapshot
  embedding, assembled global snapshot `S*`, and completion predicate.
* `Cslib.Distributed.ChandyLamport.SnapEvent`, `Cslib.Distributed.ChandyLamport.eraseTrace`,
  `Cslib.Distributed.ChandyLamport.SnapGlobalState.applyApp`: augmented transition labels,
  marker-step erasure, and application-event transition equations.
* `Cslib.Distributed.ChandyLamport.System.snapLts`,
  `Cslib.Distributed.ChandyLamport.System.runSnapEvents`,
  `Cslib.Distributed.ChandyLamport.System.snapStates`,
  `Cslib.Distributed.ChandyLamport.System.validSnapTrace`: LTS of the Chandy–Lamport augmented
  system and its executable trace runners.

## Main results

* `Cslib.Distributed.ChandyLamport.applyApp_snapState`,
  `Cslib.Distributed.ChandyLamport.applyApp_chan`: `snapState` invariance and unified FIFO channel
  evolution equation for `SnapGlobalState.applyApp`.
* `Cslib.Distributed.ChandyLamport.System.snapMTr_iff_validSnapTrace`,
  `Cslib.Distributed.ChandyLamport.System.mem_snapStates_iff_split`: finite executions of
  `sys.snapLts` match `validSnapTrace` + `runSnapEvents`, and `snapStates` enumerates their exact
  intermediate states.

## References

* [K. M. Chandy, L. Lamport, *Distributed Snapshots: Determining Global States of Distributed
  Systems*][ChandyLamport1985]
-/

public section

namespace Cslib.Distributed.ChandyLamport

open Cslib

/-! ### Wire messages and channel marker projections -/

/-- Wire message on a FIFO channel of the Chandy–Lamport augmented network. -/
inductive WireMsg (M : Type*) where
  /-- Normal underlying application payload. -/
  | app (m : M)
  /-- Chandy–Lamport snapshot control marker. -/
  | marker
  deriving @[expose] DecidableEq

/-- Extract `some m` from `.app m` and `none` from `.marker`. -/
@[expose] def WireMsg.toApp {M : Type*} : WireMsg M → Option M
  | .app m => some m
  | .marker => none

/-- Boolean test checking whether a `WireMsg` is `.marker` (without needing `DecidableEq M`). -/
@[expose] def WireMsg.isMarker {M : Type*} : WireMsg M → Bool
  | .app _ => false
  | .marker => true

@[simp]
theorem WireMsg.isMarker_eq_true_iff {M : Type*} {w : WireMsg M} :
    w.isMarker = true ↔ w = .marker := by
  cases w <;> simp [isMarker]

/-- Erase all `.marker`s from a wire channel, preserving the FIFO order of application messages. -/
@[expose] def unmarker {M : Type*} (ws : List (WireMsg M)) : List M :=
  ws.filterMap WireMsg.toApp

@[simp]
theorem unmarker_nil {M : Type*} : unmarker ([] : List (WireMsg M)) = [] := rfl

@[simp]
theorem unmarker_cons_app {M : Type*} (m : M) (ws : List (WireMsg M)) :
    unmarker (.app m :: ws) = m :: unmarker ws := rfl

@[simp]
theorem unmarker_cons_marker {M : Type*} (ws : List (WireMsg M)) :
    unmarker (.marker :: ws) = unmarker ws := rfl

@[simp]
theorem unmarker_append {M : Type*} (ws₁ ws₂ : List (WireMsg M)) :
    unmarker (ws₁ ++ ws₂) = unmarker ws₁ ++ unmarker ws₂ :=
  List.filterMap_append

@[simp]
theorem unmarker_map_app {M : Type*} (ms : List M) :
    unmarker (ms.map WireMsg.app) = ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [ih]

theorem marker_notMem_map_app {M : Type*} (ms : List M) :
    WireMsg.marker ∉ ms.map WireMsg.app := by
  simp

/-- Application messages preceding the first `.marker` in a wire channel. -/
@[expose] def takeBeforeMarker {M : Type*} : List (WireMsg M) → List M
  | [] => []
  | .app m :: ws => m :: takeBeforeMarker ws
  | .marker :: _ => []

/-- Application messages strictly following the first `.marker` in a wire channel. -/
@[expose] def dropAfterMarker {M : Type*} : List (WireMsg M) → List M
  | [] => []
  | .app _ :: ws => dropAfterMarker ws
  | .marker :: ws => unmarker ws

theorem unmarker_eq_takeBeforeMarker_append_dropAfterMarker {M : Type*}
    (ws : List (WireMsg M)) :
    unmarker ws = takeBeforeMarker ws ++ dropAfterMarker ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases w with
    | app m => simp [takeBeforeMarker, dropAfterMarker, ih]
    | marker => rfl

theorem takeBeforeMarker_append_marker_of_notMem {M : Type*} {ws : List (WireMsg M)}
    (h : .marker ∉ ws) : takeBeforeMarker (ws ++ [.marker]) = unmarker ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases w with
    | app m =>
      simp only [List.mem_cons, reduceCtorEq, false_or] at h
      simp [takeBeforeMarker, ih h]
    | marker => exact absurd List.mem_cons_self h

theorem dropAfterMarker_append_marker_of_notMem {M : Type*} {ws : List (WireMsg M)}
    (h : .marker ∉ ws) : dropAfterMarker (ws ++ [.marker]) = [] := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases w with
    | app m =>
      simp only [List.mem_cons, reduceCtorEq, false_or] at h
      exact ih h
    | marker => exact absurd List.mem_cons_self h

theorem takeBeforeMarker_append_app_of_mem {M : Type*} {ws : List (WireMsg M)}
    (h : .marker ∈ ws) (ms : List M) :
    takeBeforeMarker (ws ++ ms.map .app) = takeBeforeMarker ws := by
  induction ws with
  | nil => cases h
  | cons w ws ih =>
    cases w with
    | app m =>
      simp only [List.mem_cons, reduceCtorEq, false_or] at h
      simp [takeBeforeMarker, ih h]
    | marker => rfl

theorem dropAfterMarker_append_app_of_mem {M : Type*} {ws : List (WireMsg M)}
    (h : .marker ∈ ws) (ms : List M) :
    dropAfterMarker (ws ++ ms.map .app) = dropAfterMarker ws ++ ms := by
  induction ws with
  | nil => cases h
  | cons w ws ih =>
    cases w with
    | app m =>
      simp only [List.mem_cons, reduceCtorEq, false_or] at h
      exact ih h
    | marker => simp [dropAfterMarker]

/-! ### Snapshot-augmented local and global configurations -/

/-- Per-incoming-channel recorder state at a process that has recorded its local snapshot. -/
inductive ChannelRec (M : Type*) where
  /-- Actively buffering application messages arriving on this channel until `.marker` arrives. -/
  | recording (buf : List M)
  /-- Recording finalized with saved message sequence `saved`. -/
  | done (saved : List M)
  deriving @[expose] DecidableEq

/-- Recorded message buffer currently stored in a `ChannelRec`. -/
@[expose] def ChannelRec.msgs {M : Type*} : ChannelRec M → List M
  | .recording buf => buf
  | .done saved => saved

/-- Boolean test checking whether a `ChannelRec` has reached `.done`. -/
@[expose] def ChannelRec.isDone {M : Type*} : ChannelRec M → Bool
  | .recording _ => false
  | .done _ => true

/-- Record incoming application message `m` if still `.recording`, or leave unchanged if `.done`. -/
@[expose] def ChannelRec.recordApp {M : Type*} (m : M) : ChannelRec M → ChannelRec M
  | .recording buf => .recording (buf ++ [m])
  | .done saved => .done saved

/-- Augmented local state of a process in the Chandy–Lamport snapshot protocol. -/
@[ext]
structure SnapProcState (P S M : Type*) where
  /-- Current local state in the underlying application system. -/
  appState : S
  /-- Recorded local state (`none` before recording, `some s_p` once recorded). -/
  snapState : Option S
  /-- Per-incoming-channel recorder state (active once `snapState.isSome`). -/
  chanRec : P → ChannelRec M

instance instDecidableEqSnapProcState {P S M : Type*}
    [Fintype P] [DecidableEq S] [DecidableEq M] :
    DecidableEq (SnapProcState P S M) := fun s₁ s₂ =>
  decidable_of_iff
    (s₁.appState = s₂.appState ∧ s₁.snapState = s₂.snapState ∧ s₁.chanRec = s₂.chanRec)
    ⟨fun ⟨h₁, h₂, h₃⟩ => SnapProcState.ext h₁ h₂ h₃, fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- Global configuration of the Chandy–Lamport snapshot-augmented system. -/
@[ext]
structure SnapGlobalState (P S M : Type*) where
  /-- Augmented local state of each process. -/
  proc : P → SnapProcState P S M
  /-- Point-to-point FIFO wire channels carrying application messages and markers. -/
  chan : P → P → List (WireMsg M)

instance instDecidableEqSnapGlobalState {P S M : Type*}
    [Fintype P] [DecidableEq S] [DecidableEq M] :
    DecidableEq (SnapGlobalState P S M) := fun s₁ s₂ =>
  decidable_of_iff (s₁.proc = s₂.proc ∧ s₁.chan = s₂.chan)
    ⟨fun ⟨hp, hc⟩ => SnapGlobalState.ext hp hc, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- Project an augmented global configuration to its underlying `GlobalState` by forgetting snapshot
fields and erasing `.marker`s from every channel. -/
@[expose] def project {P S M : Type*} (S_aug : SnapGlobalState P S M) : GlobalState P S M where
  proc p := (S_aug.proc p).appState
  chan u v := unmarker (S_aug.chan u v)

/-- Embed an underlying `GlobalState` as an initial pre-snapshot `SnapGlobalState` with
`snapState = none` everywhere and no markers in flight. -/
@[expose] def liftState {P S M : Type*} (s : GlobalState P S M) : SnapGlobalState P S M where
  proc p := ⟨s.proc p, none, fun _ => .recording []⟩
  chan u v := (s.chan u v).map .app

@[simp]
theorem project_liftState {P S M : Type*} (s : GlobalState P S M) :
    project (liftState s) = s :=
  GlobalState.ext rfl (funext fun u => funext fun v => unmarker_map_app (s.chan u v))

/-- Assemble the recorded global snapshot `S*` from `S_aug`: each process takes its recorded
`snapState` (falling back to `appState` only if unrecorded) and each channel `(q, p)` takes the
saved message sequence `((S_aug.proc p).chanRec q).msgs`. -/
@[expose] def extractSnapshot {P S M : Type*}
    (S_aug : SnapGlobalState P S M) : GlobalState P S M where
  proc p := ((S_aug.proc p).snapState).getD (S_aug.proc p).appState
  chan q p := ((S_aug.proc p).chanRec q).msgs

/-- Global snapshot recording is complete when every process has recorded its local state and every
incoming-channel recorder has reached `.done`. -/
@[expose] def IsSnapshotComplete {P S M : Type*} (S_aug : SnapGlobalState P S M) : Prop :=
  (∀ p, ((S_aug.proc p).snapState).isSome = true) ∧
  (∀ q p, (((S_aug.proc p).chanRec q)).isDone = true)

instance instDecidableIsSnapshotComplete {P S M : Type*} [Fintype P]
    (S_aug : SnapGlobalState P S M) : Decidable (IsSnapshotComplete S_aug) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ### Augmented transition labels and Chandy–Lamport rules -/

/-- Transition label of the Chandy–Lamport snapshot-augmented system. -/
inductive SnapEvent (P S M : Type*) where
  /-- Normal underlying application event (`internal` or `recv` of `.app m`). -/
  | app (e : Event P S M)
  /-- Spontaneous snapshot initiation by process `p` (when `snapState = none`). -/
  | initiateSnapshot (p : P)
  /-- Delivery of `.marker` at the head of channel `(src, dest)`. -/
  | recvMarker (src dest : P)
  /-- Stuttering step leaving the augmented state unchanged (used to extend finite executions to
  infinite executions). -/
  | stutter
  deriving @[expose] DecidableEq

/-- Extract `some e` for an application transition `.app e`, and `none` for pure snapshot/stutter
transitions. -/
@[expose] def SnapEvent.toAppEvent {P S M : Type*} : SnapEvent P S M → Option (Event P S M)
  | .app e => some e
  | .initiateSnapshot _ => none
  | .recvMarker _ _ => none
  | .stutter => none

/-- Erase pure marker-control and stuttering steps from an augmented trace, retaining underlying
application events in order. -/
@[expose] def eraseTrace {P S M : Type*} (xl : List (SnapEvent P S M)) : List (Event P S M) :=
  xl.filterMap SnapEvent.toAppEvent

@[simp]
theorem eraseTrace_nil {P S M : Type*} : eraseTrace ([] : List (SnapEvent P S M)) = [] := rfl

@[simp]
theorem eraseTrace_append {P S M : Type*} (xl₁ xl₂ : List (SnapEvent P S M)) :
    eraseTrace (xl₁ ++ xl₂) = eraseTrace xl₁ ++ eraseTrace xl₂ :=
  List.filterMap_append

/-- Apply an application event `e` to an augmented state `S_aug`: updates `appState`, pops `.app m`
if receiving, appends outgoing `.app` messages, and appends `m` to `chanRec src` if `dest` has
already recorded its local state and `chanRec src` is still `.recording`. -/
@[expose] def SnapGlobalState.applyApp {P S M : Type*} [DecidableEq P]
    (S_aug : SnapGlobalState P S M) (e : Event P S M) : SnapGlobalState P S M :=
  match e with
  | .internal p st' sent =>
    { proc r :=
        if r = p then { S_aug.proc p with appState := st' } else S_aug.proc r
      chan u v :=
        if u = p then S_aug.chan u v ++ (outgoingTo sent v).map .app else S_aug.chan u v }
  | .recv src dest msg st' sent =>
    let cur := S_aug.proc dest
    let newChanRec : P → ChannelRec M :=
      if cur.snapState.isSome then
        fun q => if q = src then (cur.chanRec src).recordApp msg else cur.chanRec q
      else cur.chanRec
    let popped u v := if u = src ∧ v = dest then (S_aug.chan u v).tail else S_aug.chan u v
    { proc r :=
        if r = dest then ⟨st', cur.snapState, newChanRec⟩ else S_aug.proc r
      chan u v :=
        if u = dest then popped u v ++ (outgoingTo sent v).map .app else popped u v }

/-- Applying an application event leaves every process's recorded `snapState` unchanged. -/
theorem applyApp_snapState {P S M : Type*} [DecidableEq P]
    (S₁ : SnapGlobalState P S M) (e : Event P S M) (r : P) :
    ((S₁.applyApp e).proc r).snapState = (S₁.proc r).snapState := by
  cases e with
  | internal p _ _ | recv _ p _ _ _ =>
    by_cases hr : r = p <;> simp only [SnapGlobalState.applyApp, hr, ↓reduceIte]

/-- Channel transition equation for `SnapGlobalState.applyApp`: pops the head when `e.popsFrom u v`
and appends outgoing `.app` messages when `u = e.actor`. -/
theorem applyApp_chan {P S M : Type*} [DecidableEq P]
    (S₁ : SnapGlobalState P S M) (e : Event P S M) (u v : P) :
    (S₁.applyApp e).chan u v =
      (if e.popsFrom u v then (S₁.chan u v).tail else S₁.chan u v) ++
        if u = e.actor then (outgoingTo e.sent v).map WireMsg.app else [] := by
  cases e with
  | internal p _ sent =>
    simp only [SnapGlobalState.applyApp, Event.popsFrom, ↓reduceIte, Event.actor, Event.sent]
    by_cases hu : u = p <;> simp [hu]
  | recv src dest _ _ sent =>
    simp only [SnapGlobalState.applyApp, Event.popsFrom, Event.actor, Event.sent]
    by_cases hp : u = src ∧ v = dest <;> simp only [hp, ↓reduceIte] <;>
      by_cases hu : u = dest <;> simp_all

namespace System

variable {P S M : Type*} (sys : System P S M)

/-- Apply spontaneous snapshot initiation at process `p` (Chandy–Lamport marker-sending rule):
records `appState`, sets `chanRec q := .recording []` on incoming edges (and `.done []` on
non-edges), and appends `.marker` to every outgoing edge `(p, r)`. -/
@[expose] def applyInitiate [DecidableEq P] [DecidableRel sys.graph.Adj]
    (S_aug : SnapGlobalState P S M) (p : P) : SnapGlobalState P S M where
  proc r :=
    if r = p then
      let cur := S_aug.proc p
      ⟨cur.appState, some cur.appState,
        fun q => if sys.graph.Adj q p then .recording [] else .done []⟩
    else S_aug.proc r
  chan u v :=
    if u = p ∧ sys.graph.Adj p v then S_aug.chan u v ++ [.marker] else S_aug.chan u v

/-- Apply `.marker` receipt on channel `(src, dest)` (marker-sending rule on first marker arrival;
marker-receiving rule if `dest` has already recorded). -/
@[expose] def applyRecvMarker [DecidableEq P] [DecidableRel sys.graph.Adj]
    (S_aug : SnapGlobalState P S M) (src dest : P) : SnapGlobalState P S M :=
  let popped u v := if u = src ∧ v = dest then (S_aug.chan u v).tail else S_aug.chan u v
  let cur := S_aug.proc dest
  match cur.snapState with
  | none =>
    { proc r :=
        if r = dest then
          ⟨cur.appState, some cur.appState,
            fun q => if q = src ∨ ¬ sys.graph.Adj q dest then .done [] else .recording []⟩
        else S_aug.proc r
      chan u v :=
        if u = dest ∧ sys.graph.Adj dest v then popped u v ++ [.marker] else popped u v }
  | some s_d =>
    { proc r :=
        if r = dest then
          ⟨cur.appState, some s_d,
            fun q => if q = src then .done (cur.chanRec src).msgs else cur.chanRec q⟩
        else S_aug.proc r
      chan := popped }

/-- Whether augmented event `a` is enabled in `S_aug`. -/
@[expose] def EnabledSnap (S_aug : SnapGlobalState P S M) : SnapEvent P S M → Prop
  | .app (.internal p st' sent) =>
    sys.internal p (S_aug.proc p).appState st' sent ∧
    ∀ rm ∈ sent, sys.graph.Adj p rm.1
  | .app (.recv src dest msg st' sent) =>
    sys.graph.Adj src dest ∧
    (S_aug.chan src dest).head? = some (.app msg) ∧
    sys.recv src dest (S_aug.proc dest).appState msg st' sent ∧
    ∀ rm ∈ sent, sys.graph.Adj dest rm.1
  | .initiateSnapshot p =>
    (S_aug.proc p).snapState = none
  | .recvMarker src dest =>
    sys.graph.Adj src dest ∧
    (S_aug.chan src dest).head? = some .marker
  | .stutter => True

instance instDecidableEnabledSnap [DecidableEq M] [DecidableRel sys.graph.Adj]
    [∀ p st st' sent, Decidable (sys.internal p st st' sent)]
    [∀ src dest st msg st' sent, Decidable (sys.recv src dest st msg st' sent)]
    (S_aug : SnapGlobalState P S M) (a : SnapEvent P S M) :
    Decidable (sys.EnabledSnap S_aug a) :=
  match a with
  | .app (.internal _ _ _) => inferInstanceAs (Decidable (_ ∧ _))
  | .app (.recv _ _ _ _ _) => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
  | .initiateSnapshot _ => inferInstanceAs (Decidable (_ = none))
  | .recvMarker _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .stutter => isTrue trivial

/-- Next augmented state reached from `S_aug` under `a`. -/
@[expose] def stepSnap [DecidableEq P] [DecidableRel sys.graph.Adj]
    (S_aug : SnapGlobalState P S M) : SnapEvent P S M → SnapGlobalState P S M
  | .app e => S_aug.applyApp e
  | .initiateSnapshot p => sys.applyInitiate S_aug p
  | .recvMarker src dest => sys.applyRecvMarker S_aug src dest
  | .stutter => S_aug

/-- Labelled transition system of the Chandy–Lamport snapshot-augmented network. -/
@[expose] def snapLts [DecidableEq P] [DecidableRel sys.graph.Adj] :
    LTS (SnapGlobalState P S M) (SnapEvent P S M) where
  Tr S_aug a S_aug' := sys.EnabledSnap S_aug a ∧ S_aug' = sys.stepSnap S_aug a

/-- `sys.snapLts` is deterministic. -/
instance snapLts_deterministic [DecidableEq P] [DecidableRel sys.graph.Adj] :
    sys.snapLts.Deterministic where
  deterministic _ _ _ _ h₁ h₂ := h₁.2.trans h₂.2.symm

/-- Augmented state reached from `S_aug` by applying each event in `xl` sequentially. -/
@[expose] def runSnapEvents [DecidableEq P] [DecidableRel sys.graph.Adj]
    (S_aug : SnapGlobalState P S M) : List (SnapEvent P S M) → SnapGlobalState P S M
  | [] => S_aug
  | a :: xl => runSnapEvents (sys.stepSnap S_aug a) xl

/-- Sequence of augmented states `(S_0, S_1, ..., S_k)` visited when executing `xl` from `S_aug`
(including both endpoints `S_aug` and `sys.runSnapEvents S_aug xl`). -/
@[expose] def snapStates [DecidableEq P] [DecidableRel sys.graph.Adj]
    (S_aug : SnapGlobalState P S M) : List (SnapEvent P S M) → List (SnapGlobalState P S M)
  | [] => [S_aug]
  | a :: xl => S_aug :: snapStates (sys.stepSnap S_aug a) xl

/-- Executable trace-validity predicate checking that each augmented event in `xl` is enabled when
reached from `S_aug`. -/
@[expose] def validSnapTrace [DecidableEq P] [DecidableRel sys.graph.Adj]
    (S_aug : SnapGlobalState P S M) : List (SnapEvent P S M) → Prop
  | [] => True
  | a :: xl => sys.EnabledSnap S_aug a ∧ validSnapTrace (sys.stepSnap S_aug a) xl

instance instDecidableValidSnapTrace [DecidableEq P] [DecidableEq M]
    [DecidableRel sys.graph.Adj]
    [∀ p st st' sent, Decidable (sys.internal p st st' sent)]
    [∀ src dest st msg st' sent, Decidable (sys.recv src dest st msg st' sent)]
    (S_aug : SnapGlobalState P S M) :
    (xl : List (SnapEvent P S M)) → Decidable (sys.validSnapTrace S_aug xl)
  | [] => isTrue trivial
  | a :: xl =>
    letI := instDecidableValidSnapTrace (sys.stepSnap S_aug a) xl
    inferInstanceAs (Decidable (_ ∧ _))

/-- Because `sys.snapLts` is deterministic, `sys.snapLts.MTr S₁ xl S₂` holds if and only if `xl` is
a valid augmented trace from `S₁` and `S₂ = sys.runSnapEvents S₁ xl`. -/
theorem snapMTr_iff_validSnapTrace [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {xl : List (SnapEvent P S M)} :
    sys.snapLts.MTr S₁ xl S₂ ↔ sys.validSnapTrace S₁ xl ∧ S₂ = sys.runSnapEvents S₁ xl := by
  induction xl generalizing S₁ with
  | nil =>
    exact ⟨fun | .refl => ⟨trivial, rfl⟩, fun ⟨_, h⟩ => h ▸ .refl⟩
  | cons a xl ih =>
    refine ⟨?_, fun ⟨⟨hen, hv⟩, h⟩ => .stepL ⟨hen, rfl⟩ (ih.mpr ⟨hv, h⟩)⟩
    rintro (_ | ⟨⟨hen, rfl⟩, hrest⟩)
    exact ⟨⟨hen, (ih.mp hrest).1⟩, (ih.mp hrest).2⟩

instance instDecidableSnapMTr [Fintype P] [DecidableEq P] [DecidableEq S] [DecidableEq M]
    [DecidableRel sys.graph.Adj]
    [∀ p st st' sent, Decidable (sys.internal p st st' sent)]
    [∀ src dest st msg st' sent, Decidable (sys.recv src dest st msg st' sent)]
    (S₁ S₂ : SnapGlobalState P S M) (xl : List (SnapEvent P S M)) :
    Decidable (sys.snapLts.MTr S₁ xl S₂) :=
  decidable_of_iff (sys.validSnapTrace S₁ xl ∧ S₂ = sys.runSnapEvents S₁ xl)
    sys.snapMTr_iff_validSnapTrace.symm

/-- Along any valid execution `S_init →*[xl] S_final` of `sys.snapLts`, `sys.snapStates S_init xl`
is the exact set of intermediate augmented states `S_k` reached by splitting `xl = xl₁ ++ xl₂`. -/
theorem mem_snapStates_iff_split [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S_init S_final S_k : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hmtr : sys.snapLts.MTr S_init xl S_final) :
    S_k ∈ sys.snapStates S_init xl ↔
      ∃ xl₁ xl₂, xl = xl₁ ++ xl₂ ∧
        sys.snapLts.MTr S_init xl₁ S_k ∧ sys.snapLts.MTr S_k xl₂ S_final := by
  induction hmtr with
  | @refl S₀ =>
    simp only [snapStates, List.mem_singleton]
    refine ⟨fun h => h ▸ ⟨[], [], rfl, .refl, .refl⟩, fun ⟨xl₁, _, heq, hm₁, _⟩ => ?_⟩
    obtain rfl := (List.append_eq_nil_iff.mp heq.symm).1
    cases hm₁
    rfl
  | @stepL S₀ a S₁ rest S_end htr hrest ih =>
    rcases htr with ⟨hen, rfl⟩
    simp only [snapStates, List.mem_cons]
    constructor
    · rintro (rfl | hmem)
      · exact ⟨[], a :: rest, rfl, .refl, .stepL ⟨hen, rfl⟩ hrest⟩
      · obtain ⟨xl₁, xl₂, rfl, hm₁, hm₂⟩ := ih.mp hmem
        exact ⟨a :: xl₁, xl₂, rfl, .stepL ⟨hen, rfl⟩ hm₁, hm₂⟩
    · rintro ⟨_ | ⟨b, xl₁'⟩, xl₂, heq, hm₁, hm₂⟩
      · cases hm₁
        exact Or.inl rfl
      · obtain ⟨rfl, hrest_eq⟩ := List.cons.inj heq
        rcases hm₁ with _ | ⟨⟨-, rfl⟩, hm₁'⟩
        exact Or.inr (ih.mpr ⟨xl₁', xl₂, hrest_eq, hm₁', hm₂⟩)

end System

end Cslib.Distributed.ChandyLamport
