/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.GateInterpolation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Sum

/-!
# Streaming complete packed gate vectors

The caller retains interpolation parameters, an output-coordinate cursor and one accumulated
output prefix. Each coordinate invokes the same native interpolation machine on the original
query input. Returned values are reduced modulo the retained modulus before one element is
appended. No runtime-length vector is allocated by initialization.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay.GateVector

open MultiTapeTM MultiTapeTM.ComputableInSpace
open Cslib.TreeEval.Ary.Packed

variable {k s : ℕ} {Q : Type}

/-- Actual interpolation parameters and the number of requested output coordinates. -/
abbrev Params := QueryGate.Params Interpolation.Context × ℕ

/-- Parameters, the next coordinate and the already returned coordinate prefix. -/
structure CallerState where
  /-- Interpolation parameters and requested coordinate count. -/
  params : Params
  /-- Next output coordinate cursor. -/
  chunk : ℕ
  /-- Already returned coordinate prefix. -/
  values : List ℕ

/-- A vector caller, or one suspended vector caller beside its interpolation callee. -/
abbrev State (k : ℕ) (Q : Type) :=
  CallerState ⊕ (CallerState × Interpolation.State k Q)

/-- Change only the output-coordinate field of actual interpolation metadata. -/
@[expose] def setChunk (params : QueryGate.Params Interpolation.Context) (chunk : ℕ) :
    QueryGate.Params Interpolation.Context :=
  { params with context := { params.context with chunk := chunk } }

/-- Initialize one coordinate's interpolation from the caller's actual stored parameters. -/
@[expose] def start : CallerState → Interpolation.State k Q :=
  fun ⟨(params, _), chunk, _⟩ => Interpolation.initial (setChunk params chunk)

/-- Read a completed interpolation accumulator; suspended states have no returned answer. -/
@[expose] def answer : Interpolation.State k Q → ℕ :=
  Sum.elim (fun st => st.acc) (fun _ => 0)

/-- Return one reduced coordinate and advance without retaining the callee. -/
@[expose] def resume : CallerState → Interpolation.State k Q → CallerState :=
  fun ⟨params, chunk, values⟩ returned =>
    ⟨params, chunk + 1, values ++ [answer returned % params.1.grid.modulus]⟩

/-- Request another coordinate exactly while the output cursor is below the runtime count. -/
@[expose] def request : CallerState → Option (Interpolation.State k Q) :=
  fun ⟨(params, count), chunk, values⟩ =>
    if chunk < count then some (start ⟨(params, count), chunk, values⟩) else none

/-- The default caller is halted; actual states are supplied through `initial`. -/
@[expose] def caller : QueryMachine CallerState where
  init := ⟨(Interpolation.template, 0), 0, []⟩
  query _ := 0
  next := Prod.fst
  emit _ := []
  halted := fun ⟨(_, count), chunk, _⟩ => decide (count ≤ chunk)
  finish _ := []

/-- One fixed vector machine reuses one interpolation callee at a time. -/
@[expose] noncomputable def machine (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    QueryMachine (State k Q) :=
  caller.withCalls (Interpolation.machine M e) request resume

/-- Actual parameters start with an empty prefix and zero cursor. -/
@[expose] def initial (params : Params) : State k Q := .inl ⟨params, 0, []⟩

/-- All parameters are explicitly retained beside the runtime output count. -/
@[expose] def encParams : Params ↪ List Bool :=
  encProd (QueryGate.encParams Interpolation.encContext) encNat

/-- Binary encoding of `(params, (chunk, values))`: retained parameters (`encParams`), binary
coordinate cursor (`encNat`), and framed natural-number prefix (`encList encNat`). -/
enc_structure encCaller : CallerState where
  params : encParams, chunk : encNat, values : (encList encNat)

variable [Finite Q]

/-- A suspended caller pays for its complete interpolation state. -/
@[expose] noncomputable def encState : State k Q ↪ List Bool :=
  encSum encCaller (encProd encCaller Interpolation.encState)

/-- Replacing the requested chunk retains the actual point and assignment limit. -/
theorem setChunk_inSpace : ComputableInSpace (fun a => setChunk a.1 a.2)
    (encProd (QueryGate.encParams Interpolation.encContext) encNat)
    (QueryGate.encParams Interpolation.encContext)
    (fun a => (encProd (QueryGate.encParams Interpolation.encContext) encNat a).length) := by
  have hpar := fst (QueryGate.encParams Interpolation.encContext) encNat
  have hchunk := snd (QueryGate.encParams Interpolation.encContext) encNat
  have hctx := QueryGate.encParams_context_budget Interpolation.encContext hpar
  have hgrid := QueryGate.encParams_grid_budget Interpolation.encContext hpar
  have hpoint := QueryGate.encParams_point_budget Interpolation.encContext hpar
  have hlimit := QueryGate.encParams_limit_budget Interpolation.encContext hpar
  have hN := Interpolation.encContext_inputLength_budget hctx
  have hb := Interpolation.encContext_blockWidth_budget hctx
  have hσ := Interpolation.encContext_schedule_budget hctx
  have hi := Interpolation.encContext_interval_budget hctx
  have hm := Interpolation.encContext_chunkWidth_budget hctx
  have hstride := Interpolation.encContext_stride_budget hctx
  exact QueryGate.encParams_mk_budget Interpolation.encContext
    (Interpolation.encContext_mk_budget hN hb hσ hi hm hchunk hstride)
    hgrid hpoint hlimit

/-- Preparing one coordinate is native in the actual caller-state storage. -/
theorem start_inSpace : ComputableInSpace (start (k := k) (Q := Q)) encCaller
    Interpolation.encState (fun a => (encCaller a).length) := by
  have hid := budget_id (enc := encCaller) (.refl _)
  have hparams := encCaller_params_budget hid
  have hchunk := encCaller_chunk_budget hid
  have hchunked := budget_comp_linear setChunk_inSpace (budget_prod hparams.fst' hchunk)
  exact (budget_comp_linear (Interpolation.initial_inSpace (k := k) (Q := Q)) hchunked).of_enc_eq
    fun _ => rfl

/-- Reading a completed accumulator needs no output stream. -/
theorem answer_inSpace : ComputableInSpace (answer (k := k) (Q := Q))
    Interpolation.encState encNat (fun a => (Interpolation.encState a).length) := by
  have hleft := QueryGate.encState_acc_budget Interpolation.encContext (budget_id (.refl _))
  exact sumElim hleft
    (budget_const (encIn := encProd (QueryGate.encState Interpolation.encContext)
      (SupplierChunk.encState (k := k) (Q := Q))) (encB := encNat) 0)

/-- Resumption charges the appended returned coordinate and the retained output prefix. -/
theorem resume_inSpace : ComputableInSpace
    (fun a : CallerState × Interpolation.State k Q => resume a.1 a.2)
    (encProd encCaller Interpolation.encState) encCaller
    (fun a => (encProd encCaller Interpolation.encState a).length) := by
  have hc := fst encCaller (Interpolation.encState (k := k) (Q := Q))
  have ht := snd encCaller (Interpolation.encState (k := k) (Q := Q))
  have hparams := encCaller_params_budget hc
  have hchunk := encCaller_chunk_budget hc
  have hvalues := encCaller_values_budget hc
  have hp := QueryGate.encGridParams_modulus_budget
    (QueryGate.encParams_grid_budget Interpolation.encContext hparams.fst')
  have hv := budget_natMod (budget_comp_linear answer_inSpace ht) hp
  exact (encCaller_mk_budget hparams (budget_natSucc hchunk)
    (budget_snoc hvalues hv)).of_enc_eq fun _ => rfl

/-- A call is requested only while a coordinate remains. -/
theorem request_inSpace : ComputableInSpace (request (k := k) (Q := Q)) encCaller
    (encSilentOption Interpolation.encState) (fun a => (encCaller a).length) := by
  have hid := budget_id (enc := encCaller) (.refl _)
  have hcount := (encCaller_params_budget hid).snd'
  have hchunk := encCaller_chunk_budget hid
  refine (budget_ite (budget_natLt hchunk hcount)
    (budget_optionSome (start_inSpace (k := k) (Q := Q)))
    (budget_const (encB := encSilentOption Interpolation.encState) none)).of_enc_eq ?_
  rintro ⟨⟨params, count⟩, chunk, values⟩
  by_cases h : chunk < count <;> simp [request, h]

/-- Runtime vector parameters initialize only fresh small counters and an empty prefix. -/
theorem initial_inSpace : ComputableInSpace (initial (k := k) (Q := Q)) encParams encState
    (fun a => (encParams a).length) := by
  have hcaller := encCaller_mk_budget (budget_id (enc := encParams) (.refl _))
    (budget_const (encB := encNat) 0) (budget_const (encB := encList encNat) [])
  exact (budget_comp_linear
    (of_inO (ComputableInO.inl encCaller
      (encProd encCaller (Interpolation.encState (k := k) (Q := Q))))) hcaller).of_enc_eq
        fun _ => rfl

/-- Native linear-space certificates for all five components of `machine`, covering entry,
coordinate interpolation calls, resumption and completion. -/
theorem machine_linearSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    (machine M e).LinearSpace encState := by
  have hcaller : caller.LinearSpace encCaller :=
    { query := budget_const 0
      next := fst encCaller (encSilentOption encBool)
      emit := budget_const []
      halted := by
        have hid := budget_id (enc := encCaller) (.refl _)
        have hcount := (encCaller_params_budget hid).snd'
        have hchunk := encCaller_chunk_budget hid
        exact (budget_finite (encC := encBool) Bool.not (budget_natLt hchunk hcount)).of_enc_eq
          fun ⟨⟨_, count⟩, chunk, _⟩ => by simp [caller, ← decide_not]
      finish := budget_const [] }
  have hinterp := Interpolation.machine_linearSpace M e
  exact hcaller.withCalls hinterp.query hinterp.next hinterp.halted request_inSpace resume_inSpace

end Turing.MultiTapePTM.BlockComputation.QueryReplay.GateVector
