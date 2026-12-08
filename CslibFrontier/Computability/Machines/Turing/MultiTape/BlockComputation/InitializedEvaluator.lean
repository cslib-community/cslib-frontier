/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Initializer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ConcreteEvaluator
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleSearch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.RootDecision
public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerOutput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Sum

/-!
# A native evaluator with streamed runtime initialization

One fixed machine first builds the selected metadata and padded bank, then enters the concrete
evaluator on the same original read-only input. Actual binary arguments enter through `start`;
the fixed template contains neither runtime parameters nor an input word. Native component
certificates cover both phases and their handoff. This construction does not assert a complexity
class inclusion or initialize an outer schedule/time search.

`outcome` classifies the root of a returned bank, and `scheduleEvaluator` packages the machine
as the schedule-search evaluator of Williams's simulation.

## Main definitions

* `InitializedEvaluator.machine`: the fixed initialize-then-evaluate machine.
* `InitializedEvaluator.scheduleEvaluator`: the machine as a `ScheduleSearch.Evaluator`.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.InitializedEvaluator

open MultiTapeTM MultiTapeTM.ComputableInSpace

variable {k s : ℕ} {Q : Type}

/-- A streamed initializer or the concrete evaluator with its actual bank and supplier state. -/
abbrev State (k : ℕ) (Q : Type) := Initializer.State ⊕ ConcreteEvaluator.State k Q

/-- Runtime arguments enter a fresh streamed initializer. -/
@[expose] def start (k s : ℕ) (args : ScheduleSearch.StartArgs) : State k Q :=
  .inl (Initializer.prepare k s args)

/-- Enter the concrete evaluator using only the actual completed initializer state. -/
@[expose] def resume (k : ℕ) (state : Initializer.State) : ConcreteEvaluator.State k Q :=
  .inl (Initializer.result k state)

/-- Fixed same-input initialization followed by concrete evaluation. -/
@[expose] noncomputable def machine (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    QueryMachine (State k Q) where
  init := .inr (ConcreteEvaluator.machine M e).init
  query := Sum.elim (fun _ => 0) (ConcreteEvaluator.machine M e).query
  next := fun (state, symbol) => state.elim
    (fun initial => if (Initializer.machine k).halted initial then .inr (resume k initial)
      else .inl (Initializer.step k initial))
    (fun active => .inr ((ConcreteEvaluator.machine M e).next (active, symbol)))
  emit _ := []
  halted := Sum.elim (fun _ => false) (ConcreteEvaluator.machine M e).halted
  finish _ := []

variable [Finite Q]

/-- Each phase retains and charges its actual payload. -/
@[expose] noncomputable def encState : State k Q ↪ List Bool :=
  encSum Initializer.encState (ConcreteEvaluator.encState (k := k) (Q := Q))

/-- The handoff charges the actual selected header and constructed bank. -/
theorem resume_inSpace : ComputableInSpace (resume (k := k) (Q := Q)) Initializer.encState
    ConcreteEvaluator.encState (fun a => (Initializer.encState a).length) := by
  have hinl := of_inO (ComputableInO.inl
    (Cslib.TreeEval.Ary.Packed.RawController.Query.encContext ConcreteSupplier.encContext)
    (encProd
      (Cslib.TreeEval.Ary.Packed.RawController.Query.encContext ConcreteSupplier.encContext)
      (QueryReplay.GateReply.encState (k := k) (Q := Q))))
  exact (budget_comp_linear hinl (Initializer.result_inSpace k)).of_enc_eq fun _ => rfl

/-- Native entry computes selected metadata from actual binary arguments. -/
theorem start_inSpace : ComputableInSpace (start (Q := Q) k s)
    ScheduleSearch.encStartArgs encState (fun a => (ScheduleSearch.encStartArgs a).length) := by
  have hinl := of_inO (ComputableInO.inl Initializer.encState
    (ConcreteEvaluator.encState (k := k) (Q := Q)))
  exact (budget_comp_linear hinl (Initializer.prepare_inSpace k s)).of_enc_eq fun _ => rfl

/-- Native linear-space certificates for both phases and their handoff. -/
theorem machine_linearSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    (machine M e).LinearSpace encState :=
  have hinit := Initializer.machine_linearSpace k
  have heval := ConcreteEvaluator.machine_linearSpace M e
  .sumHandoff _ hinit.query hinit.next hinit.halted heval.query heval.next heval.halted
    resume_inSpace (budget_const [])

omit [Finite Q] in
/-- Decode only returned active evaluator banks; incomplete or suspended states give no decision. -/
@[expose] def outcome (e : Q ≃ Fin s) : ScheduleSearch.Args × State k Q → Option Bool
  | (args, .inr (.inl ((_, _, _, _, m, _, _), (p, _, r), bank, _, _))) =>
    RootDecision.classify k e (args.blockWidth,
      Cslib.TreeEval.Ary.Packed.RawController.Output.decode
        ⟨⟨Encoding.width k s args.blockWidth, m, p, r, 0⟩, bank⟩)
  | _ => none

open Cslib.TreeEval.Ary.Packed in
/-- Returned-bank extraction and header-only root classification are native. -/
theorem outcome_inSpace (e : Q ≃ Fin s) : ComputableInSpace (outcome (k := k) e)
    (encProd ScheduleSearch.encArgs encState) (encSilentOption encBool)
    (fun a => (encProd ScheduleSearch.encArgs encState a).length) := by
  let encC := RawController.Query.encContext ConcreteSupplier.encContext
  have ha := fst ScheduleSearch.encArgs encC
  have hc := snd ScheduleSearch.encArgs encC
  have hb := ScheduleSearch.encArgs_blockWidth_budget ha
  have hcontext := hc.fst'
  have hfull := hc.snd'
  have hpar := hfull.fst'
  have hraw := hfull.snd'
  have hm := hcontext.snd'.snd'.snd'.snd'.fst'
  have hp := hpar.fst'
  have hr := hpar.snd'.snd'
  have hbank := hraw.fst'
  have hwidth := budget_comp_linear (Encoding.width_inSpace k s) hb
  have hdecodeArgs := RawController.Output.encArgs_mk_budget
    (RawController.Output.encParams_mk_budget hwidth hm hp hr
      (budget_const (encB := encNat) 0)) hbank
  have hword := budget_comp_linear listToBits
    (budget_comp_linear RawController.Output.decode_inSpace hdecodeArgs)
  have hroot := budget_comp_linear (RootDecision.classify_inSpace (k := k) e)
    (budget_prod hb hword)
  have hsuspended := budget_const (encIn := encProd ScheduleSearch.encArgs
    (encProd encC (QueryReplay.GateReply.encState (k := k) (Q := Q))))
    (Bs := fun a => (encProd ScheduleSearch.encArgs
      (encProd encC (QueryReplay.GateReply.encState (k := k) (Q := Q))) a).length)
    (encB := encSilentOption encBool) none
  have hinitial :=
    budget_const (Bs := fun a => (encProd ScheduleSearch.encArgs Initializer.encState a).length)
      (encIn := encProd ScheduleSearch.encArgs Initializer.encState)
    (encB := encSilentOption encBool) none
  exact (sumElimSnd hinitial (sumElimSnd hroot hsuspended)).of_enc_eq fun a => by
    rcases a with ⟨args, initial | (active | suspended)⟩ <;> rfl

/-- The initialized concrete evaluator as a schedule-search evaluator: schedule `σ` enters
through `start`, and a returned bank's root is classified by `outcome`. -/
@[expose] noncomputable def scheduleEvaluator (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ScheduleSearch.Evaluator where
  State := State k Q
  encState := encState
  machine := machine M e
  start := start k s
  outcome := outcome e
  machine_query_inSpace := (machine_linearSpace M e).query
  machine_next_inSpace := (machine_linearSpace M e).next
  machine_halted_inSpace := (machine_linearSpace M e).halted
  start_inSpace := start_inSpace
  outcome_inSpace := outcome_inSpace e

end Turing.MultiTapePTM.BlockComputation.InitializedEvaluator
