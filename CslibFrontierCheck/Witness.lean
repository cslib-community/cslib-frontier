/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (standalone zero-TCB explicit-state checker)

public import CslibFrontierCheck.BFS

/-!
# Counterexample witness extraction, replay validation, and Lean snippet export

Converts `CheckVerdict` counterexamples into structured finite-trace and lasso witnesses,
validates every step (including exact action labels) against `ExecSpec.actions`, and
renders paste-ready Lean declarations for `TryThis` suggestions in
`CslibFrontierCheck.Commands` and `--witness` output in `cslib-frontier-check`.

Exported action lists can be replayed directly in the Lean kernel via `List.foldlM` and
`Cslib.LTS.foldlM_eq_some_iff_mTr` with `decide +kernel`, keeping the BFS/SCC search
completely outside the trusted computing base.

## Main definitions

* `CslibFrontierCheck.TraceWitness`: finite counterexample `(init, steps)` with `actions`,
  `finalState`, and `valid`.
* `CslibFrontierCheck.LassoWitness`: liveness counterexample `(init, stem, triggerIdx,
  loop, isStutter)` with `stemActions`, `loopActions`, `loopEntry`, `toTraceArray`, and
  `valid`.
* `CslibFrontierCheck.Witness`: sum of finite-trace and lasso witnesses.
* `CslibFrontierCheck.CheckVerdict.toWitness?`: extract a structured witness from a
  violating verdict.
* `CslibFrontierCheck.formatActionList`, `CslibFrontierCheck.formatWitnessSnippet`: render
  paste-ready Lean definitions from `[Repr Act]`.
* `CslibFrontierCheck.evalCheck`, `CslibFrontierCheck.evalCheckWitness`: `IO` entrypoints
  shared with the interactive `#check_spec` command.
-/

public section

namespace CslibFrontierCheck

/-- Structured finite-trace counterexample witness starting at `init`. -/
structure TraceWitness (σ Act : Type) where
  /-- Initial state of the trace. -/
  init : σ
  /-- Sequence of `(action, nextState)` transitions from `init`. -/
  steps : List (Act × σ)
  deriving @[expose] DecidableEq, Repr

namespace TraceWitness

variable {σ Act : Type}

/-- Action-label sequence of the trace, suitable for `List.foldlM step? w.init`. -/
@[expose] def actions (w : TraceWitness σ Act) : List Act :=
  w.steps.map Prod.fst

/-- Final state reached by the trace. -/
@[expose] def finalState (w : TraceWitness σ Act) : σ :=
  ExecSpec.traceEnd w.init w.steps

/-- Check that `w.init` is in `E.inits` and every `(a, s')` step is in `E.actions`. -/
@[expose] def valid [BEq σ] [BEq Act] (E : ExecSpec σ Act) (w : TraceWitness σ Act) : Bool :=
  E.inits.contains w.init && E.validTrace w.init w.steps

end TraceWitness

/-- Structured lasso counterexample witness for a violated `P ~> Q` property. -/
structure LassoWitness (σ Act : Type) where
  /-- Initial state of the stem. -/
  init : σ
  /-- Finite stem transitions from `init` to the loop entry state. -/
  stem : List (Act × σ)
  /-- 0-indexed state offset along `init :: stem` where `P` holds (`triggerIdx ≤ stem.length`). -/
  triggerIdx : Nat
  /-- Loop transitions returning from `loopEntry` to `loopEntry` (empty when `isStutter`). -/
  loop : List (Act × σ)
  /-- `true` iff the counterexample stutters forever at `loopEntry`. -/
  isStutter : Bool
  deriving @[expose] DecidableEq, Repr

namespace LassoWitness

variable {σ Act : Type}

/-- Action-label sequence of the stem. -/
@[expose] def stemActions (w : LassoWitness σ Act) : List Act :=
  w.stem.map Prod.fst

/-- Action-label sequence of the repeating cycle (empty when `isStutter`). -/
@[expose] def loopActions (w : LassoWitness σ Act) : List Act :=
  w.loop.map Prod.fst

/-- State at which the repeating cycle (or infinite stutter) begins. -/
@[expose] def loopEntry (w : LassoWitness σ Act) : σ :=
  ExecSpec.traceEnd w.init w.stem

/-- Flatten `w` back into the `Array (Option Act × σ)` format expected by `verifyLasso`. -/
@[expose] def toTraceArray (w : LassoWitness σ Act) : Array (Option Act × σ) :=
  ((none, w.init) :: (w.stem ++ w.loop).map fun (a, s) => (some a, s)).toArray

/-- Check exact `(action, nextState)` membership for `stem ++ loop` plus full `verifyLasso`
trigger, avoidance, closure, and `WF`/`SF` fairness conditions. -/
@[expose] def valid [BEq σ] [BEq Act] (E : ExecSpec σ Act) (prop : ExecLeadsTo σ)
    (w : LassoWitness σ Act) : Bool :=
  E.inits.contains w.init &&
    E.validTrace w.init (w.stem ++ w.loop) &&
    verifyLasso E prop w.toTraceArray w.triggerIdx w.stem.length w.isStutter

end LassoWitness

/-- A counterexample witness extracted from a violating `CheckVerdict`. -/
inductive Witness (σ Act : Type) where
  /-- Finite safety or deadlock counterexample with a short kind label. -/
  | trace (kind : String) (w : TraceWitness σ Act)
  /-- Fair lasso (or stuttering) liveness counterexample for `propName`. -/
  | lasso (propName : String) (w : LassoWitness σ Act)
  deriving @[expose] DecidableEq, Repr

private def extractSteps {σ Act : Type} :
    List (Option Act × σ) → Option (List (Act × σ))
  | [] => some []
  | (some a, s) :: rest => (extractSteps rest).map fun tl => (a, s) :: tl
  | (none, _) :: _ => none

/-- Extract a structured `Witness` from a violating `CheckVerdict`, returning `none` on
`ok`, `budgetExceeded`, `configError`, or malformed traces missing an action label. -/
def CheckVerdict.toWitness? {σ Act : Type} : CheckVerdict σ Act → Option (Witness σ Act)
  | .invariantViolation name tr =>
    match tr.toList with
    | (none, s0) :: rest => (extractSteps rest).map fun steps => .trace s!"inv:{name}" ⟨s0, steps⟩
    | _ => none
  | .actionViolation name tr =>
    match tr.toList with
    | (none, s0) :: rest => (extractSteps rest).map fun steps => .trace s!"act:{name}" ⟨s0, steps⟩
    | _ => none
  | .deadlock tr =>
    match tr.toList with
    | (none, s0) :: rest => (extractSteps rest).map fun steps => .trace "deadlock" ⟨s0, steps⟩
    | _ => none
  | .livenessLasso name tr trig ls isSt _ =>
    match tr.toList with
    | (none, s0) :: rest =>
      if ls ≤ rest.length && trig ≤ ls then
        (extractSteps rest).map fun steps =>
          .lasso name {
            init := s0
            stem := steps.take ls
            triggerIdx := trig
            loop := steps.drop ls
            isStutter := isSt
          }
      else none
    | _ => none
  | .ok | .budgetExceeded | .configError _ => none

/-- Render a list of actions as a Lean list literal using `Repr`. -/
def formatActionList {Act : Type} [Repr Act] (acts : List Act) : String :=
  if acts.isEmpty then "[]"
  else
    let items := acts.map fun a => s!"  {reprStr a}"
    "[\n" ++ String.intercalate ",\n" items ++ "\n]"

/-- Render a `Witness` as a paste-ready Lean declaration of its action list (for finite
traces) or `(stem, loop)` action-list pair (for lassos). -/
def formatWitnessSnippet {σ Act : Type} [Repr Act]
    (declName : String) (w : Witness σ Act) (actType : String := "_") : String :=
  match w with
  | .trace kind tw =>
    let body := formatActionList tw.actions
    s!"/-- Counterexample action trace ({kind}, {tw.steps.length} steps). -/\n\
      def {declName} : List {actType} :=\n{body}"
  | .lasso propName lw =>
    let kind := if lw.isStutter then "stutter" else "lasso"
    let stemStr := formatActionList lw.stemActions
    let loopStr := formatActionList lw.loopActions
    s!"/-- Counterexample {kind} for `{propName}` \
      (triggerIdx := {lw.triggerIdx}, stem := {lw.stem.length}, loop := {lw.loop.length}). -/\n\
      def {declName} :\n    List {actType} × List {actType} :=\n  ({stemStr}, {loopStr})"

/-- Run `checkSpec` and return the formatted report string. -/
def evalCheck {σ Act : Type} [BEq σ] [Hashable σ]
    (label : String) (E : ExecSpec σ Act)
    (cfg : CheckConfig σ Act := {}) (showTrace : Bool := true) : IO String := do
  let res ← checkSpec E cfg
  return formatResult label E res showTrace

/-- Run `checkSpec` and return `(formattedReport, optionalWitnessSnippet)`. -/
def evalCheckWitness {σ Act : Type} [BEq σ] [Hashable σ] [Repr Act]
    (label declName actType : String) (E : ExecSpec σ Act)
    (cfg : CheckConfig σ Act := {}) (showTrace : Bool := true) : IO (String × Option String) := do
  let res ← checkSpec E cfg
  let report := formatResult label E res showTrace
  let snippet? := res.verdict.toWitness?.map fun w => formatWitnessSnippet declName w actType
  return (report, snippet?)

end CslibFrontierCheck

end
