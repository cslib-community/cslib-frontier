/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.GateVectorBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.NodeReply
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.NormalizePoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Tactic.Space

/-!
# Native gate replies at implicit addresses

An actual implicit address selects either a paid initial-source vector or the complete native
interpolation machine. Invalid and nongate addresses return an empty reply. Interpolation uses
the schedule and interval resolved from the address, with the actual stored point reduced modulo
its retained modulus. All branches use the raw evaluator's existing reply format.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay.GateReply

open MultiTapeTM MultiTapeTM.ComputableInSpace Cslib.TreeEval.Ary.Packed

variable {k s : ℕ} {Q : Type}

/-- An actual implicit address and actual interpolation parameters with output count. -/
abbrev Args := ImplicitPath.WalkArgs × GateVector.Params

/-- A completed immediate reply or the complete active interpolation-vector state. -/
abbrev State (k : ℕ) (Q : Type) := RawController.Reply ⊕ GateVector.State k Q

/-- Resolve interval metadata and normalize the retained field point. -/
@[expose] def prepare (k : ℕ) : Args → GateVector.Params :=
  fun (address, params, count) =>
    let (σ, _, _) := address
    ({ params with
      context := { params.context with
        schedule := σ
        interval := ImplicitPath.walk k address - 1
        chunk := 0 }
      point := NormalizePoint.normalize params.grid.modulus params.point }, count)

/-- Immediate nongate rejection, paid source padding, or a fresh positive-interval vector. -/
@[expose] def initial (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) : Args → State k Q :=
  fun (address, params) =>
    let (gateParams, count) := params
    if ImplicitNode.classify k address = 2 then
      if ImplicitPath.walk k address = 0 then
        .inl (0, InitialVector.values M e (gateParams.limit, gateParams.context.chunkWidth, count))
      else .inr (GateVector.initial (prepare k (address, params)))
    else .inl (0, [])

/-- The immediate branch halts; the active branch runs on the same original input. -/
@[expose] noncomputable def machine (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    QueryMachine (State k Q) where
  init := .inl (0, [])
  query := Sum.elim (fun _ => 0) (GateVector.machine M e).query
  next := fun (q, symbol) => q.elim (fun reply => .inl reply)
    (fun active => .inr ((GateVector.machine M e).next (active, symbol)))
  emit _ := []
  halted := Sum.elim (fun _ => true) (GateVector.machine M e).halted
  finish _ := []

/-- Read the retained completed vector without constructing an uncharged return word. -/
@[expose] def answer : State k Q → RawController.Reply :=
  Sum.elim id (Sum.elim (fun st => (0, st.values)) (fun _ => (0, [])))

/-- Both address storage and retained vector parameters are charged. -/
@[expose] noncomputable def encArgs : Args ↪ List Bool :=
  encProd ImplicitPath.encWalkArgs GateVector.encParams

variable [Finite Q]

/-- Immediate replies and active states each retain their actual payload. -/
@[expose] noncomputable def encState : State k Q ↪ List Bool :=
  encSum RawController.encReply (GateVector.encState (k := k) (Q := Q))

attribute [local fun_prop] QueryGate.encParams_context_budget QueryGate.encParams_grid_budget
  QueryGate.encParams_point_budget QueryGate.encParams_limit_budget QueryGate.encParams_mk_budget
  QueryGate.encGridParams_modulus_budget Interpolation.encContext_inputLength_budget
  Interpolation.encContext_blockWidth_budget Interpolation.encContext_chunkWidth_budget
  Interpolation.encContext_stride_budget Interpolation.encContext_mk_budget
  GateVector.encCaller_values_budget NormalizePoint.encArgs_mk_budget

/-- Preparing the actual point and resolved interval uses native linear local space. -/
theorem prepare_inSpace : ComputableInSpace (prepare k) encArgs GateVector.encParams
    (fun a => (encArgs a).length) := by
  have := ImplicitPath.walk_inSpace k
  have : ComputableInSpace (fun a : Args =>
      NormalizePoint.normalize a.2.1.grid.modulus a.2.1.point)
      encArgs (encList encNat) (fun a => (encArgs a).length) :=
    budget_comp_linear (f := fun a : Args => ⟨a.2.1.grid.modulus, a.2.1.point⟩)
      NormalizePoint.normalize_inSpace (by unfold encArgs GateVector.encParams; space)
  refine (?_ : ComputableInSpace (fun a : Args =>
      (({ context := { a.2.1.context with
            schedule := a.1.1, interval := ImplicitPath.walk k a.1 - 1, chunk := 0 }
          grid := a.2.1.grid
          point := NormalizePoint.normalize a.2.1.grid.modulus a.2.1.point
          limit := a.2.1.limit } : QueryGate.Params Interpolation.Context), a.2.2))
      encArgs GateVector.encParams (fun a => (encArgs a).length)).of_enc_eq fun _ => rfl
  unfold encArgs GateVector.encParams
  space

/-- Dispatch and paid source construction use the actual encoded arguments. -/
theorem initial_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpace (initial M e) encArgs encState (fun a => (encArgs a).length) := by
  have := ImplicitNode.classify_inSpace k
  have := ImplicitPath.walk_inSpace k
  have := InitialVector.values_inSpace M e
  have := GateVector.initial_inSpace (k := k) (Q := Q)
  have := prepare_inSpace (k := k)
  refine (?_ : ComputableInSpace (fun a : Args =>
      if ImplicitNode.classify k a.1 = 2 then
        if ImplicitPath.walk k a.1 = 0 then
          (Sum.inl (0, InitialVector.values M e (a.2.1.limit, a.2.1.context.chunkWidth, a.2.2)) :
            State k Q)
        else Sum.inr (GateVector.initial (prepare k a))
      else Sum.inl (0, [])) encArgs encState (fun a => (encArgs a).length)).of_enc_eq fun _ => rfl
  unfold encArgs encState GateVector.encParams RawController.encReply
  space

/-- Reading a reply retains the existing raw-controller encoding. -/
theorem answer_inSpace : ComputableInSpace (answer (k := k) (Q := Q)) encState
    RawController.encReply (fun a => (encState a).length) := by
  unfold answer encState RawController.encReply
  refine sumElim (by space) (sumElim (by space) (by space))

/-- Native linear-space certificates for all five components of `machine`, covering immediate
replies and active gate-vector execution. -/
theorem machine_linearSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    (machine M e).LinearSpace encState := by
  have hvec := GateVector.machine_linearSpace M e
  have := hvec.next
  refine
    { query := sumElim (budget_const 0) hvec.query
      next := ?_
      emit := budget_const []
      halted := sumElim (budget_const true) hvec.halted
      finish := budget_const [] }
  dsimp only [machine, encState]
  refine (sumElimFst
    (f := fun p : RawController.Reply × Option Bool => (Sum.inl p.1 : State k Q))
    (g := fun p => (Sum.inr ((GateVector.machine M e).next p) : State k Q))
    (by space) (by space)).of_enc_eq fun _ => rfl

end Turing.MultiTapePTM.BlockComputation.QueryReplay.GateReply
