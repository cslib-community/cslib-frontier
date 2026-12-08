/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ConcreteEvaluator
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleSearch
public import CslibFrontier.Computability.TreeEval.Ary.Packed.ParametersSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding.WidthSpace

/-!
# Streamed native initialization of the concrete evaluator

Runtime input length, block width, schedule and horizon determine the selected packed parameters.
Each subsequent clock appends one padded zero field cell. The assignment capacity grows by one
alphabet factor during each child-coordinate clock, so no binary length expands into a bank or
power in a single transition. The final state supplies the existing raw evaluator's initial call.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.Initializer

open MultiTapeTM MultiTapeTM.ComputableInSpace Cslib.TreeEval.Ary.Packed

/-- Actual runtime arguments and selected chunk width/count, alphabet and field modulus. -/
structure Metadata where
  /-- Runtime input length, block width, schedule number and horizon. -/
  args : ScheduleSearch.StartArgs
  /-- Selected packed parameters `(chunkWidth, chunkCount, alphabet, fieldModulus)`. -/
  parameters : ℕ × ℕ × ℕ × ℕ
  deriving @[expose] DecidableEq

/-- Retained metadata, cursor, accumulated padded bank and assignment capacity. -/
structure State where
  /-- Selected runtime arguments and packed parameters. -/
  metadata : Metadata
  /-- Number of padded bank cells allocated so far. -/
  cursor : ℕ
  /-- Accumulated padded zero-cell bank prefix. -/
  bank : List ℕ
  /-- Accumulated assignment capacity across child-coordinate clocks. -/
  limit : ℕ
  deriving @[expose] DecidableEq

/-- Binary pair encoding of runtime `args` followed by packed `parameters`. -/
enc_structure encMetadata : Metadata where
  args : ScheduleSearch.encStartArgs, parameters : encParameters

/-- Right-nested binary encoding of `metadata`, `cursor`, `bank`, and `limit`. -/
enc_structure encState : State where
  metadata : encMetadata, cursor : encNat, bank : (encList encNat), limit : encNat

/-- Compute selected packing metadata without allocating the bank or assignment capacity. -/
@[expose] def prepare (k s : ℕ) (args : ScheduleSearch.StartArgs) : State :=
  ⟨⟨args, parameters (k * 3 + 1) (Encoding.width k s args.blockWidth)⟩, 0, [], 1⟩

/-- Append one padded zero cell and grow capacity only during actual child-coordinate clocks. -/
@[expose] def step (k : ℕ) (state : State) : State :=
  let (_, r, alphabet, p) := state.metadata.parameters
  let d := k * 3 + 1
  if state.cursor < (d + 1) * r then
    ⟨state.metadata, state.cursor + 1, state.bank ++ [p],
      if state.cursor < d * r then state.limit * alphabet else state.limit⟩
  else state

/-- Fixed empty halted template; actual runtime initialization starts through `runFrom`. -/
@[expose] def template : State := ⟨⟨⟨0, 0, 0, 0⟩, (0, 0, 0, 0)⟩, 0, [], 1⟩

/-- Silent streamed bank construction with one cell appended per physical clock. -/
@[expose] def machine (k : ℕ) : QueryMachine State where
  init := template
  query _ := 0
  next := fun (state, _) => step k state
  emit _ := []
  halted := fun state =>
    let (_, r, _, _) := state.metadata.parameters
    decide (((k * 3 + 1) + 1) * r ≤ state.cursor)
  finish _ := []

/-- Read the concrete evaluator's actual runtime initial caller from the completed bank. -/
@[expose] def result (k : ℕ) (state : State) :
    RawController.Query.Context ConcreteSupplier.Context :=
  let args := state.metadata.args
  let (m, r, alphabet, p) := state.metadata.parameters
  ((args.inputLength, args.blockWidth, args.schedule, args.horizon, m, alphabet, state.limit),
    (p, k * 3 + 1, r), state.bank, [], some (1, 0))

/-- Preparing selected runtime metadata is linear in actual binary argument storage. -/
theorem prepare_inSpace (k s : ℕ) :
    ComputableInSpace (prepare k s) ScheduleSearch.encStartArgs encState
      (fun a => (ScheduleSearch.encStartArgs a).length) := by
  have hid := budget_id (enc := ScheduleSearch.encStartArgs) (.refl _)
  have hwidth := budget_comp_linear (Encoding.width_inSpace k s)
    (ScheduleSearch.encStartArgs_blockWidth_budget hid)
  have hparams := budget_comp_linear parameters_inSpace
    (budget_prod (budget_const (encB := encNat) (k * 3 + 1)) hwidth)
  exact encState_mk_budget (encMetadata_mk_budget hid hparams)
    (budget_const (encB := encNat) 0)
    (budget_const (encB := encList encNat) [])
    (budget_const (encB := encNat) 1)

/-- Each streamed update uses space linear in its actual accumulated state. -/
theorem step_inSpace (k : ℕ) : ComputableInSpace (step k) encState encState
    (fun a => (encState a).length) := by
  have hid := budget_id (enc := encState) (.refl _)
  have hmeta := encState_metadata_budget hid
  have hparams := encMetadata_parameters_budget hmeta
  have hr := hparams.snd'.fst'
  have halphabet := hparams.snd'.snd'.fst'
  have hp := hparams.snd'.snd'.snd'
  have hcursor := encState_cursor_budget hid
  have hbank := encState_bank_budget hid
  have hlimit := encState_limit_budget hid
  have hd :=
    budget_const (Bs := fun a => (encState a).length) (encIn := encState) (encB := encNat)
      (k * 3 + 1)
  have htotal := budget_natMul (budget_natSucc hd) hr
  have hchildren := budget_natMul hd hr
  have hlimit' := budget_ite (budget_natLt hcursor hchildren)
    (budget_natMul hlimit halphabet) hlimit
  have hnext := encState_mk_budget hmeta (budget_natSucc hcursor)
    (budget_snoc hbank hp) hlimit'
  refine (budget_ite (budget_natLt hcursor htotal) hnext hid).of_enc_eq ?_
  rintro ⟨⟨args, m, r, alphabet, p⟩, cursor, bank, limit⟩
  by_cases ht : cursor < (k * 3 + 1 + 1) * r <;>
    by_cases hc : cursor < (k * 3 + 1) * r <;>
      simp [step, ht, hc]

/-- Extract the actual evaluator header, padded bank and initial call mode natively. -/
theorem result_inSpace (k : ℕ) : ComputableInSpace (result k) encState
    (RawController.Query.encContext ConcreteSupplier.encContext)
    (fun a => (encState a).length) := by
  have hid := budget_id (enc := encState) (.refl _)
  have hmeta := encState_metadata_budget hid
  have hargs := encMetadata_args_budget hmeta
  have hparams := encMetadata_parameters_budget hmeta
  have hN := ScheduleSearch.encStartArgs_inputLength_budget hargs
  have hb := ScheduleSearch.encStartArgs_blockWidth_budget hargs
  have hσ := ScheduleSearch.encStartArgs_schedule_budget hargs
  have hq := ScheduleSearch.encStartArgs_horizon_budget hargs
  have hm := hparams.fst'
  have hr := hparams.snd'.fst'
  have halphabet := hparams.snd'.snd'.fst'
  have hp := hparams.snd'.snd'.snd'
  have hbank := encState_bank_budget hid
  have hlimit := encState_limit_budget hid
  have hcontext := budget_prod hN (budget_prod hb (budget_prod hσ (budget_prod hq
    (budget_prod hm (budget_prod halphabet hlimit)))))
  have hheader := budget_prod hp (budget_prod
    (budget_const (encB := encNat) (k * 3 + 1)) hr)
  have hstack :=
    budget_const (Bs := fun a => (encState a).length) (encIn := encState)
      (encB := encList RawController.encFrame)
    []
  have hmode := budget_const (Bs := fun a => (encState a).length) (encIn := encState)
    (encB := encSilentOption (encProd encNat encNat)) (some (1, 0))
  exact (budget_prod hcontext (budget_prod hheader
    (budget_prod hbank (budget_prod hstack hmode)))).of_enc_eq fun _ => rfl

/-- Native linear-space certificates for all five components of `machine`. -/
theorem machine_linearSpace (k : ℕ) : (machine k).LinearSpace encState where
  query := budget_const 0
  next := (budget_comp_linear (step_inSpace k)
    (fst encState (encSilentOption encBool))).of_enc_eq fun _ => rfl
  emit := budget_const []
  halted := by
    have hid := budget_id (enc := encState) (.refl _)
    have hr := (encMetadata_parameters_budget (encState_metadata_budget hid)).snd'.fst'
    have htotal := budget_natMul
      (budget_const (encIn := encState) (encB := encNat) (k * 3 + 1 + 1)) hr
    exact (budget_finite (encC := encBool) Bool.not
      (budget_natLt (encState_cursor_budget hid) htotal)).of_enc_eq
      fun ⟨⟨_, _, _, _, _⟩, _, _, _⟩ => by simp [machine]; grind
  finish := budget_const []

end Turing.MultiTapePTM.BlockComputation.Initializer
