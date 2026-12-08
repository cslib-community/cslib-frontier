/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleCounter
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases

/-!
# Sequential native search over movement schedules

The caller retains a binary schedule counter and one optional decision. Each candidate invokes
a fixed schedule evaluator on the same original input. A candidate with an outcome ends the
search; one without an outcome advances the counter. The streamed range guard constructs
neither a list of schedules nor the exponential range bound. Runtime arguments enter through
`initial`.

The search is generic over its `Evaluator`: a query machine with a state encoding, an entry
state for each schedule number, and an outcome read from a halted state, all with native
component certificates. Williams's initialized concrete evaluator is one instance
(`InitializedEvaluator.scheduleEvaluator`).

## Main definitions

* `ScheduleSearch.Evaluator`: a per-schedule evaluator with native certificates.
* `ScheduleSearch.machine`: the fixed search machine calling an evaluator once per schedule.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.ScheduleSearch

open MultiTapeTM MultiTapeTM.ComputableInSpace

/-- Runtime input length, block width and schedule horizon. -/
structure Args where
  /-- Original input length. -/
  inputLength : ℕ
  /-- Simulation block width. -/
  blockWidth : ℕ
  /-- Number of block intervals. -/
  horizon : ℕ
  deriving @[expose] DecidableEq

/-- Runtime input length, block width, schedule number and horizon of one candidate. -/
structure StartArgs where
  /-- Original input length. -/
  inputLength : ℕ
  /-- Simulation block width. -/
  blockWidth : ℕ
  /-- Enumerated schedule number. -/
  schedule : ℕ
  /-- Number of block intervals. -/
  horizon : ℕ
  deriving @[expose] DecidableEq

/-- Actual arguments, schedule cursor and optional halted-root decision. -/
structure CallerState where
  /-- Retained search arguments. -/
  args : Args
  /-- Numeric schedule currently retained by the caller. -/
  cursor : ℕ
  /-- Optional halted-root decision once found. -/
  result : Option Bool
  deriving @[expose] DecidableEq

/-- Right-nested binary encoding of `inputLength`, `blockWidth`, and `horizon`. -/
enc_structure encArgs : Args where
  inputLength : encNat, blockWidth : encNat, horizon : encNat

/-- Right-nested binary encoding of `inputLength`, `blockWidth`, `schedule`, and `horizon`. -/
enc_structure encStartArgs : StartArgs where
  inputLength : encNat, blockWidth : encNat, schedule : encNat, horizon : encNat

/-- Right-nested binary encoding of `args`, `cursor`, and `result` (silent-option tag). -/
enc_structure encCaller : CallerState where
  args : encArgs, cursor : encNat, result : (encSilentOption encBool)

/-- A fixed query machine evaluating one numeric movement schedule on the original input.
`start ⟨N, b, σ, q⟩` enters schedule `σ`; `outcome (⟨N, b, q⟩, s)` reads an optional decision
from a returned state `s`. Each component has a native certificate charging only its actual
encoded argument. -/
structure Evaluator where
  /-- Evaluator states. -/
  State : Type
  /-- Physical encoding of evaluator states. -/
  encState : State ↪ List Bool
  /-- The fixed evaluator machine, run on the original read-only input. -/
  machine : QueryMachine State
  /-- Entry state from the input length, block width, schedule number and horizon. -/
  start : StartArgs → State
  /-- Optional decision read from a returned state and the search arguments. -/
  outcome : Args × State → Option Bool
  /-- Native evaluator queries. -/
  machine_query_inSpace : ComputableInSpace machine.query encState encNat
    (fun a => (encState a).length)
  /-- Native evaluator transitions. -/
  machine_next_inSpace : ComputableInSpace machine.next (encProd encState (encSilentOption encBool))
    encState (fun a => (encProd encState (encSilentOption encBool) a).length)
  /-- Native evaluator halting test. -/
  machine_halted_inSpace : ComputableInSpace machine.halted encState encBool
    (fun a => (encState a).length)
  /-- Native entry from the actual binary arguments. -/
  start_inSpace : ComputableInSpace start encStartArgs encState
    (fun a => (encStartArgs a).length)
  /-- Native outcome extraction from the returned state. -/
  outcome_inSpace : ComputableInSpace outcome (encProd encArgs encState) (encSilentOption encBool)
    (fun a => (encProd encArgs encState a).length)

variable (E : Evaluator)

/-- Active search or one suspended search with its evaluator. -/
abbrev State := CallerState ⊕ (CallerState × E.State)

/-- The caller continues only before finding a decision and while its schedule is in range. -/
@[expose] def pending (k : ℕ) (state : CallerState) : Bool :=
  !state.result.isSome && ScheduleCounter.valid k (state.cursor, state.args.horizon)

/-- Start the first numeric schedule with no decision. -/
@[expose] def initial (args : Args) : State E := .inl ⟨args, 0, none⟩

/-- Request one evaluator run for the current schedule. -/
@[expose] def request (k : ℕ) (state : CallerState) : Option E.State :=
  if pending k state then
    some (E.start ⟨state.args.inputLength, state.args.blockWidth, state.cursor, state.args.horizon⟩)
  else none

/-- Preserve a returned decision or advance to the next schedule after a candidate without one. -/
@[expose] def resume (state : CallerState) (returned : E.State) : CallerState :=
  match E.outcome (state.args, returned) with
  | some result => ⟨state.args, state.cursor, some result⟩
  | none => ⟨state.args, state.cursor + 1, none⟩

/-- The fixed caller template is already halted. -/
@[expose] def caller (k : ℕ) : QueryMachine CallerState where
  init := ⟨⟨0, 0, 0⟩, 0, some false⟩
  query _ := 0
  next := Prod.fst
  emit _ := []
  halted := fun state => !pending k state
  finish _ := []

/-- One fixed search machine calls the evaluator on the original read-only input. -/
@[expose] def machine (k : ℕ) : QueryMachine (State E) :=
  (caller k).withCalls E.machine (request E k) (resume E)

variable {E} in
/-- Only a returned caller state exposes a decision. -/
@[expose] def answer : State E → Option Bool :=
  Sum.elim CallerState.result (fun _ => none)

/-- Actual search payloads and suspended evaluator states are charged explicitly. -/
@[expose] noncomputable def encState : State E ↪ List Bool :=
  encSum encCaller (encProd encCaller E.encState)

/-- Native initialization stores only arguments, a zero counter and no decision. -/
theorem initial_inSpace : ComputableInSpace (initial E) encArgs (encState E)
    (fun a => (encArgs a).length) :=
  (budget_comp_linear (of_inO (ComputableInO.inl encCaller
    (encProd encCaller E.encState)))
    (encCaller_mk_budget (budget_id (.refl _))
      (budget_const (encB := encNat) 0)
      (budget_const (encB := encSilentOption encBool) none))).of_enc_eq fun _ => rfl

/-- The native guard tests only actual counters and the stored decision. -/
theorem pending_inSpace (k : ℕ) : ComputableInSpace (pending k) encCaller encBool
    (fun a => (encCaller a).length) := by
  have hid := budget_id (enc := encCaller) (.refl _)
  have hvalid := budget_comp_linear (ScheduleCounter.valid_inSpace k)
    (budget_prod (encCaller_cursor_budget hid)
      (encArgs_horizon_budget (encCaller_args_budget hid)))
  have hsome := budget_finite (encC := encBool) (Option.isSome : Option Bool → Bool)
    (encCaller_result_budget hid)
  exact (budget_finite (encC := encBool) (fun q : Bool × Bool => !q.1 && q.2)
    (budget_prod hsome hvalid)).of_enc_eq fun _ => rfl

/-- The request charges the complete actual runtime arguments. -/
theorem request_inSpace (k : ℕ) : ComputableInSpace (request E k) encCaller
    (encSilentOption E.encState) (fun a => (encCaller a).length) := by
  have hid := budget_id (enc := encCaller) (.refl _)
  have ha := encCaller_args_budget hid
  have hstart := budget_comp_linear E.start_inSpace
    (encStartArgs_mk_budget (encArgs_inputLength_budget ha) (encArgs_blockWidth_budget ha)
      (encCaller_cursor_budget hid) (encArgs_horizon_budget ha))
  exact (budget_ite (pending_inSpace k) (budget_optionSome hstart)
    (budget_const (encB := encSilentOption E.encState) none)).of_enc_eq fun _ => rfl

/-- Native resumption retains arguments and either a decision or the incremented counter. -/
theorem resume_inSpace : ComputableInSpace (fun a : CallerState × E.State => resume E a.1 a.2)
    (encProd encCaller E.encState) encCaller
    (fun a => (encProd encCaller E.encState a).length) := by
  have hc := fst encCaller E.encState
  have ha := encCaller_args_budget hc
  have hσ := encCaller_cursor_budget hc
  have hout := budget_comp_linear E.outcome_inSpace
    (budget_prod ha (snd encCaller E.encState))
  have hσ' := budget_ite
    (budget_finite (encC := encBool) (Option.isSome : Option Bool → Bool) hout)
    hσ (budget_natSucc hσ)
  refine (encCaller_mk_budget ha hσ' hout).of_enc_eq ?_
  rintro ⟨⟨args, σ, result⟩, returned⟩
  cases ho : E.outcome (args, returned) <;> simp [resume, ho]

/-- Extract the stored caller decision without constructing an output word. -/
theorem answer_inSpace : ComputableInSpace (answer (E := E)) (encState E)
    (encSilentOption encBool) (fun a => (encState E a).length) :=
  sumElim (encCaller_result_budget (budget_id (.refl _)))
    (budget_const (encIn := encProd encCaller E.encState) none)

private theorem caller_query_inSpace (k : ℕ) : ComputableInSpace (caller k).query encCaller
    encNat (fun a => (encCaller a).length) := budget_const 0
private theorem caller_next_inSpace (k : ℕ) : ComputableInSpace (caller k).next
    (encProd encCaller (encSilentOption encBool)) encCaller
    (fun a => (encProd encCaller (encSilentOption encBool) a).length) := fst _ _
private theorem caller_emit_inSpace (k : ℕ) : ComputableInSpace (caller k).emit
    (encProd encCaller (encSilentOption encBool)) encBits
    (fun a => (encProd encCaller (encSilentOption encBool) a).length) := budget_const []
private theorem caller_halted_inSpace (k : ℕ) : ComputableInSpace (caller k).halted encCaller
    encBool (fun a => (encCaller a).length) :=
  budget_finite Bool.not (pending_inSpace k)
private theorem caller_finish_inSpace (k : ℕ) : ComputableInSpace (caller k).finish encCaller
    encBits (fun a => (encCaller a).length) := budget_const []

/-- Native query component of the sequential search. -/
theorem machine_query_inSpace (k : ℕ) : ComputableInSpace (machine E k).query (encState E)
    encNat (fun a => (encState E a).length) :=
  QueryMachine.withCalls_query_inSpace (caller k) E.machine (request E k) (resume E) encCaller
    E.encState (caller_query_inSpace k) E.machine_query_inSpace (request_inSpace E k)

/-- Native transitions cover actual candidate execution and resumption. -/
theorem machine_next_inSpace (k : ℕ) : ComputableInSpace (machine E k).next
    (encProd (encState E) (encSilentOption encBool)) (encState E)
    (fun a => (encProd (encState E) (encSilentOption encBool) a).length) :=
  QueryMachine.withCalls_next_inSpace (caller k) E.machine (request E k) (resume E) encCaller
    E.encState (caller_next_inSpace k) E.machine_next_inSpace E.machine_halted_inSpace
    (request_inSpace E k) (resume_inSpace E)

/-- Candidate output streams are discarded. -/
theorem machine_emit_inSpace (k : ℕ) : ComputableInSpace (machine E k).emit
    (encProd (encState E) (encSilentOption encBool)) encBits
    (fun a => (encProd (encState E) (encSilentOption encBool) a).length) :=
  QueryMachine.withCalls_emit_inSpace (caller k) E.machine (request E k) (resume E) encCaller
    E.encState (caller_emit_inSpace k) (request_inSpace E k)

/-- Search completion uses only the native stored-decision/range guard. -/
theorem machine_halted_inSpace (k : ℕ) : ComputableInSpace (machine E k).halted (encState E)
    encBool (fun a => (encState E a).length) :=
  QueryMachine.withCalls_halted_inSpace (caller k) E.machine (request E k) (resume E) encCaller
    E.encState (caller_halted_inSpace k)

/-- The final decision remains stored in the returned caller state. -/
theorem machine_finish_inSpace (k : ℕ) : ComputableInSpace (machine E k).finish (encState E)
    encBits (fun a => (encState E a).length) :=
  QueryMachine.withCalls_finish_inSpace (caller k) E.machine (request E k) (resume E) encCaller
    E.encState (caller_finish_inSpace k)

end Turing.MultiTapePTM.BlockComputation.ScheduleSearch
