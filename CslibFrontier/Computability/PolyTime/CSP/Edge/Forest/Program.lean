/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.CSP.Edge.Forest.Code

/-!
# Finite chronological forest-search program

The work representation uses the existing positional occurrence records: unary constraint and
port positions, binary original names. Only final result positions are converted to binary
global indices. Every loop traverses an actual list or its length. The stopped event occupies a
separate small field: the completed log stays in the same encoding throughout the iteration.
-/

public section

namespace Cslib.Complexity.CSP.EdgeForest

open Cslib.Logic.PL Cslib.Logic.PL.CSP Turing.MultiTapeTM
open EdgeAugmenting (Record encRecord)

/-- One work expansion: its positional input record and ordered positional output records. -/
structure WorkExpansion where
  /-- Positional input record. -/
  input : Record
  /-- Ordered positional output records. -/
  outputs : List Record
  deriving Repr

/-- A unary-position input record is framed; its framed output list follows. Names stay binary. -/
enc_structure encWorkExpansion : WorkExpansion where
  input : encRecord, outputs : (encList encRecord)

@[expose] section
deriving instance DecidableEq for WorkExpansion
end

/-- Completed work expansions, newest first. -/
abbrev WorkLog := List WorkExpansion

/-- A framed list of the documented work expansions. -/
abbrev encWorkLog := encList encWorkExpansion

/-- Work scan state: ordered children and the optional first meeting port. -/
structure ScanState where
  /-- Ordered discovered child records. -/
  outputs : List Record
  /-- First meeting output record, once found. -/
  meeting : Option Record
  deriving Repr

/-- The child list is framed, followed by an option tag and a positional meeting record. -/
enc_structure encScanState : ScanState where
  outputs : (encList encRecord), meeting : (encSilentOption encRecord)

@[expose] section
deriving instance DecidableEq for ScanState
end

/-- Small terminal data: current input, current children, and meeting output. -/
structure Event where
  /-- Input record of the partial current expansion. -/
  input : Record
  /-- Ordered child records discovered before the meeting. -/
  outputs : List Record
  /-- Meeting output record. -/
  meeting : Record
  deriving Repr

/-- Input and children are framed in order, followed by the meeting record. -/
enc_structure encEvent : Event where
  input : encRecord, outputs : (encList encRecord), meeting : encRecord

@[expose] section
deriving instance DecidableEq for Event
end

/-- Log and remaining ports, followed by running / exhausted / meeting status. -/
structure State where
  /-- Completed work expansions, newest first. -/
  log : WorkLog
  /-- Remaining unused positional records. -/
  remaining : List Record
  /-- `none` while running, `some none` when exhausted, `some (some e)` on a meeting. -/
  status : Option (Option Event)
  deriving Repr

/-- Log and remaining list stay in fixed framed fields. The two option tags distinguish running,
exhausted and meeting; event data never duplicate or reframe the completed log. -/
enc_structure encState : State where
  log : encWorkLog, remaining : (encList encRecord),
  status : (encSilentOption (encSilentOption encEvent))

@[expose] section
deriving instance DecidableEq for State
end

/-- Original roots, retaining first positional occurrence order. -/
@[expose] def roots (input : Input) : List ℕ :=
  (((CSP.occurrences input.body).filter fun (_, _, vertex) =>
    EdgeAugmenting.inconsistent input.body input.labels vertex).map
      fun (_, _, vertex) => vertex).eraseDups

/-- Used positional records in the source log's order. -/
@[expose] def used (es : WorkLog) : List Record := es.flatMap fun e => e.input :: e.outputs

/-- Discovered variables in the source log's order. -/
@[expose] def children (es : WorkLog) : List ℕ :=
  es.flatMap fun e => e.outputs.map fun (_, _, vertex) => vertex

/-- Root/discovery membership, including children already inserted at the current copy. -/
@[expose] def visited (rs : List ℕ) (es : WorkLog) (v : ℕ) : Bool :=
  decide (v ∈ rs ∨ v ∈ children es)

/-- First actual parent output's original constraint position; timestamps are irrelevant here. -/
@[expose] def parentConstraint (es : WorkLog) (v : ℕ) : Option ℕ :=
  ((es.flatMap WorkExpansion.outputs).find? fun (_, _, vertex) => vertex == v).map Prod.fst

/-- Follow parents through older records, computing just the root of the actual ancestry walk. -/
@[expose] def root (es : WorkLog) (v : ℕ) : ℕ :=
  es.foldl (fun current e =>
    let (_, _, parentVariable) := e.input
    if (e.outputs.find? (fun (_, _, vertex) => vertex == current)).isSome
      then parentVariable else current) v

/-- Feasible same-constraint, distinct-variable partners in actual incidence order. The validity
check is global, including on invalid inputs and malformed explicit relation tables. -/
@[expose] def partners (input : Input) (a : Record) : List Record :=
  let (constraint, _, vertex) := a
  (CSP.occurrences input.body).filter fun b =>
    let (otherConstraint, _, otherVariable) := b
    decide (constraint = otherConstraint) && decide (vertex ≠ otherVariable) &&
      EdgeAugmenting.valid input.body (EdgeAugmenting.flip input.labels
        [(CSP.occurrences input.body).idxOf a, (CSP.occurrences input.body).idxOf b])

/-- One scan step. A meeting freezes both ordered children and the first meeting output. -/
@[expose] def scanStep (rs : List ℕ) (es : WorkLog) (a : Record)
    (s : ScanState) (b : Record) : ScanState :=
  let (constraint, _, _) := a
  let (_, _, vertex) := b
  if s.meeting.isSome then s else
    let current := ⟨a, s.outputs⟩ :: es
    if !visited rs current vertex then ⟨s.outputs ++ [b], none⟩
    else if parentConstraint current vertex = some constraint then s
    else ⟨s.outputs, some b⟩

/-- Scan actual partners using a finite left fold. -/
@[expose] def scan (rs : List ℕ) (es : WorkLog) (a : Record)
    (outputs bs : List Record) : ScanState :=
  bs.foldl (scanStep rs es a) ⟨outputs, none⟩

/-- One outer step. Noncanonical external states whose chosen port is not an actual occurrence
stop immediately; this guard gives uniform growth on every state, without scanning its index. -/
@[expose] def step (input : Input) (s : State) : State :=
  if s.status.isSome then s else
    ((s.remaining.find? fun (_, _, vertex) => visited (roots input) s.log vertex)).elim
      ⟨s.log, s.remaining, some none⟩ fun a =>
        if a ∈ CSP.occurrences input.body then
          let scanned := scan (roots input) s.log a [] (partners input a)
          scanned.meeting.elim
            (let next := ⟨a, scanned.outputs⟩ :: s.log
             ⟨next, s.remaining.filter (fun b => decide (b ∉ used next)), none⟩)
            (fun b => ⟨s.log, s.remaining, some (some ⟨a, scanned.outputs, b⟩)⟩)
        else ⟨s.log, s.remaining, some none⟩

/-- Convert a work expansion's positional records into binary global occurrence positions. -/
@[expose] def finishExpansion (F : CSP Table ℕ) (e : WorkExpansion) : ExpansionCode :=
  ⟨(CSP.occurrences F).idxOf e.input, e.outputs.map (CSP.occurrences F).idxOf⟩

/-- Finalize once, after the loop. Classification uses roots of the actual older ancestries. -/
@[expose] def finish (input : Input) (s : State) : Option ResultCode :=
  s.status.elim none fun event =>
    event.elim (some (.inl (s.log.map (finishExpansion input.body)))) fun e =>
      let (_, _, leftVariable) := e.input
      let (_, _, rightVariable) := e.meeting
      let m : MeetingCode := ⟨roots input, s.log.map (finishExpansion input.body),
        finishExpansion input.body ⟨e.input, e.outputs⟩,
        (CSP.occurrences input.body).idxOf e.meeting⟩
      some (if root s.log leftVariable = root s.log rightVariable
        then .inr (.inr m) else .inr (.inl m))

/-- Total native forest search. Exactly the actual occurrence width is accepted. The outer
clock is one more than the actual occurrence count, so the final exhaustion check is paid for. -/
@[expose] def run (input : Input) : Option ResultCode :=
  if input.labels.length = (CSP.occurrences input.body).length then
    finish input ((step input)^[(CSP.occurrences input.body).length + 1]
      ⟨[], CSP.occurrences input.body, none⟩)
  else none

/-- Reject either short or long occurrence buffers. -/
theorem run_eq_none_of_length (input : Input)
    (h : input.labels.length ≠ (incidenceList input.body).length) : run input = none := by
  simp [run, occurrences_eq_map_incidenceList, h]

end Cslib.Complexity.CSP.EdgeForest
