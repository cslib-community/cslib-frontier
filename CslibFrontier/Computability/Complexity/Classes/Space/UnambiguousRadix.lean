/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.Unambiguous
public import CslibFrontier.Computability.Complexity.Classes.Space.Nondeterministic
import CslibFrontier.Computability.Complexity.Problems.STCON.JustesenSourceLoop.Scheduler
import CslibFrontier.Computability.Complexity.Problems.STCON.SeedScheduler.Replay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.JustesenBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.RadixRounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Routines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InductiveCounting.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.BranchReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.CallReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.Compiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.CountingView
import CslibFrontier.Foundations.Data.Fin.Prod
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen

/-!
# Unambiguous space equals nondeterministic space without constructibility

This module proves `NSPACE(s) = USPACE(s)` for every space bound `s : ℕ → ℕ` satisfying
`∀ n, Nat.log2 n ≤ s n`, without assuming space-constructibility of `s`, for native multi-tape
Turing machines and arbitrary injective binary instance encodings.

Naive lifting of Immerman–Szelepcsényi's nondeterministic radix-doubling search fails inside
`USPACE`, because multiple overflow witnesses at each round multiply accepting occurrence counts
across rounds. Instead, an internal radix-doubling scheduler augments the layered configuration
graph with a 1-bit sink selector (overflow vs accepting) and runs Hoza's Justesen seed scheduler
[Hoza2026NLUL] on each radix round `roundRadix State n j` in overflow mode first. Every failing
branch rejects immediately without advancing the radix, while a unique first-halting choice trace
determines whether the current radix is closed, advancing `B ↦ 4 * B` on overflow and switching to
accept mode at the least closed round `jStar`.

## Main results

* `Cslib.Complexity.mem_USPACE_of_recognizesInSpace`: every possibly non-halting recognizer in
  space `O(s)` yields an all-branches-halting unambiguous decider in `USPACE enc s`.
* `Cslib.Complexity.NSPACE_eq_USPACE`: `NSPACE enc s = USPACE enc s` for all `s ≥ log₂ n`.
* `Cslib.Complexity.compl_mem_USPACE`: closure of `USPACE enc s` under complement.

## References

* [W. M. Hoza, *NL = UL*, Theorem 1.1][Hoza2026NLUL]
* [N. Immerman, *Nondeterministic Space Is Closed under Complementation*, Theorem 1][Immerman1988]
* [K. Reinhardt and E. Allender, *Making Nondeterminism Unambiguous*][ReinhardtAllender2000]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
open _root_.Turing.MultiTapeNTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open _root_.Turing.DoubleCounting _root_.Turing.QueryMachine.Subdivision
open Cslib.Code.JustesenFamily Cslib.DoubleCounting Cslib.LayeredDigraph.Subdivision
open Cslib.Reachability.Hoza

/-! ### Sink mode and mode-parameterized layered queries -/

/-- Target sink selector for a radix-parameterized layered configuration graph. -/
private inductive TargetMode where
  /-- Connect overflowing configurations (leaving the current radix) to the sink. -/
  | overflow
  /-- Connect accepting halted configurations to the sink. -/
  | accept
  deriving DecidableEq

/-- Encode `TargetMode` as a single Boolean bit (`false` for `overflow`, `true` for `accept`). -/
private def encTargetMode : TargetMode ↪ List Bool :=
  ⟨fun m => encBool (match m with | .overflow => false | .accept => true), by
    intro a b h
    have hb := encBool.injective h
    cases a <;> cases b <;> simp_all⟩

/-- Binary query parameters for a radix-parameterized layered configuration graph with
overflow-or-accept sink selection. -/
private structure ModeLayeredQuery where
  /-- Configuration-register radix. -/
  radix : ℕ
  /-- Length of the read-only source input. -/
  inputLength : ℕ
  /-- Sink predicate selector (`overflow` or `accept`). -/
  mode : TargetMode
  /-- Source layer. -/
  fromLayer : ℕ
  /-- Original source ID, or `vertexBound radix` for the sink. -/
  fromLabel : ℕ
  /-- Target layer. -/
  toLayer : ℕ
  /-- Original target ID, or `vertexBound radix` for the sink. -/
  toLabel : ℕ
  /-- The externally read source-input symbol. -/
  symbol : Option Bool

/-- Framed binary encoding of `ModeLayeredQuery` in field order. -/
private enc_structure encModeLayeredQuery : ModeLayeredQuery where
  radix : encNat, inputLength : encNat, mode : encTargetMode,
  fromLayer : encNat, fromLabel : encNat, toLayer : encNat,
  toLabel : encNat, symbol : (encOption encBool)

/-- Mode-parameterized local layered adjacency test. -/
private noncomputable def modeLayeredEdgeQuery {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (q : ModeLayeredQuery) : Bool :=
  let N := vertexBound (k := k) q.radix
  decide (q.toLayer = q.fromLayer + 1) && decide (q.fromLayer < N) &&
    decide (q.fromLabel ≤ N) && decide (q.toLabel ≤ N) &&
    (decide (q.fromLabel = q.toLabel) ||
      if q.fromLabel = N then false
      else if q.toLabel = N then
        match q.mode with
        | .overflow => overflow ntm q.radix q.inputLength q.fromLabel q.symbol
        | .accept => bad (k := k) (State := State) q.radix q.inputLength q.fromLabel
      else edgeWithSymbol ntm q.radix q.inputLength q.fromLabel q.toLabel q.symbol)

/-! ### Private mode-parameterized Hoza subdivision and seed-scheduler stack -/

private noncomputable def modeLayeredCallback {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    QueryMachine (STCON.LayeredQuery ⊕ Bool) where
  init := .inr false
  query := Sum.elim (STCON.layeredQueryIndex (k := k)) (fun _ => 0)
  next p := p.1.elim
    (fun q => .inr (modeLayeredEdgeQuery ntm
      ⟨q.radix, q.inputLength, mode, q.fromLayer, q.fromLabel, q.toLayer, q.toLabel, p.2⟩))
    Sum.inr
  emit _ := []
  halted := Sum.elim (fun _ => false) (fun _ => true)
  finish _ := []

private def modeSubdivisionSeedWidth (ctx : STCON.JustesenSubdivisionContext) : ℕ :=
  ctx.parameters.search.seedLimit.size - 1

private def modeSubdivisionCodeBit (p : STCON.JustesenSubdivisionContext × ℕ) (index : ℕ) : Bool :=
  p.1.field.indexedBit p.2 index

private noncomputable def modeWeightedSubdivisionCallback {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    QueryMachine STCON.JustesenSubdivisionState :=
  QueryMachine.Subdivision.callback (modeLayeredCallback ntm mode)
    (STCON.subdivisionLayeredCall (fun ctx : STCON.JustesenSubdivisionContext =>
      ctx.parameters.graph))
    (QueryMachine.Subdivision.sourceWeight
      (fun ctx : STCON.JustesenSubdivisionContext => ctx.parameters.graph.width)
      STCON.JustesenSubdivisionContext.rank
      modeSubdivisionSeedWidth modeSubdivisionCodeBit)
    (Sum.elim (fun _ => false) id)

private def dummySubdivisionContext : STCON.JustesenSubdivisionContext :=
  ⟨STCON.seedSearchParameters ⟨0, 0, 0, 0⟩, ⟨0, 0, []⟩, 0⟩

private def dummyWalkInitial :
    BoundedWalk.Runtime.State STCON.JustesenSubdivisionContext STCON.JustesenSubdivisionState :=
  ⟨dummySubdivisionContext, 1, Nat.zero_lt_one, .done none⟩

private noncomputable def modeMembershipTally {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (ctx : STCON.JustesenSubdivisionContext) (params : MembershipTally.Context) :
    NondeterministicQueryMachine
      (MembershipTally.RetainedState STCON.JustesenSubdivisionContext
        STCON.JustesenSubdivisionState) :=
  MembershipTally.retainedMachine (modeWeightedSubdivisionCallback ntm mode)
    (fun c u v => STCON.justesenSubdivisionEdgeStart (c, u, v)) callbackVerdict 3
    dummyWalkInitial ctx params

private noncomputable def modeSourceMembershipMachine {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    NondeterministicQueryMachine
      (MembershipTally.RetainedState STCON.JustesenSubdivisionContext
        STCON.JustesenSubdivisionState) :=
  modeMembershipTally ntm mode dummySubdivisionContext ⟨0, 0, 0, 0, ⟨0, 0⟩⟩

private noncomputable def modeRoundCallback {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    NondeterministicQueryMachine STCON.JustesenRoundCallbackState :=
  (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice.dispatch
    (modeSourceMembershipMachine ntm mode)

private noncomputable def modeRetainedSourceRound {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (r : SourceRoundLoop.Registers STCON.JustesenSourceContext) :
    NondeterministicQueryMachine STCON.JustesenRetainedSourceRoundState :=
  SourceRoundLoop.retainedRound STCON.JustesenSourceContext.size
    STCON.JustesenSourceContext.sourceID
    (modeRoundCallback ntm mode)
    (fun ctx => STCON.justesenRoundCallbackStart ctx.adjacency)
    STCON.justesenRoundCallbackReply r

private def dummySourceContext : STCON.JustesenSourceContext :=
  ⟨dummySubdivisionContext, 0, 0⟩

private noncomputable def modeSourceLoop {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (context : STCON.JustesenSourceContext) (limit : ℕ) :
    NondeterministicQueryMachine STCON.JustesenSourceLoopState :=
  let initial := SourceRoundLoop.start context limit
  let round := modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0)
  SourceRoundLoop.machine initial round
    STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    (modeSourceMembershipMachine ntm mode) STCON.justesenSourceMembershipStart
    MembershipTally.retainedReply

private noncomputable def modeSeedSchedulerScan {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    NondeterministicQueryMachine STCON.JustesenSourceLoopState :=
  modeSourceLoop ntm mode dummySourceContext 0

private noncomputable def modeSeedSchedulerFor {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (setup : STCON.SeedSearchSetup) (field : FieldContext) :
    NondeterministicQueryMachine
      (STCON.SeedSchedulerMachine.State STCON.JustesenSourceLoopState) :=
  STCON.SeedSchedulerMachine.machine setup (modeSeedSchedulerScan ntm mode)
    (fun req => STCON.justesenSourceLoopEntryOfRequest req field) SourceRoundLoop.reply

private def dummySetup : STCON.SeedSearchSetup :=
  ⟨STCON.seedSearchParameters ⟨0, 0, 0, 0⟩, 0, 0⟩

private noncomputable def radixLayeredParameters {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (n B : ℕ) : STCON.LayeredParameters :=
  ⟨n, B, vertexBound (k := k) B + 1, startID ntm B⟩

private def radixEndpointIDs (p : STCON.LayeredParameters × ℕ) : ℕ × ℕ :=
  let last := p.1.width - 1
  (rootID p.1.source p.2, rootID (last + p.1.width * last) p.2)

private theorem radixEndpointIDs_inSpace :
    ComputableInSpace radixEndpointIDs (encProd STCON.encLayeredParameters encNat)
      (encProd encNat encNat)
      (fun p => (encProd STCON.encLayeredParameters encNat p).length) := by
  have hp := fst STCON.encLayeredParameters encNat
  have hb := snd STCON.encLayeredParameters encNat
  have hw := STCON.encLayeredParameters_width_budget hp
  have hl := budget_natPred hw
  have hs := budget_comp_linear rootID_inSpace
    (budget_prod (STCON.encLayeredParameters_source_budget hp) hb)
  have ht := budget_comp_linear rootID_inSpace
    (budget_prod (budget_natAdd hl (budget_natMul hw hl)) hb)
  exact budget_prod hs ht

private def radixSetupOfParameters (p : STCON.SeedSearchParameters) : STCON.SeedSearchSetup :=
  let ids := radixEndpointIDs (p.graph, p.search.subdivision.chainBound)
  ⟨p, ids.1, ids.2⟩

private noncomputable def radixSeedSearchSetup {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (n B : ℕ) : STCON.SeedSearchSetup :=
  radixSetupOfParameters (STCON.seedSearchParameters (radixLayeredParameters ntm n B))

private def radixFieldContext (k B : ℕ) : FieldContext :=
  let N := vertexBound (k := k) B
  fieldContext (N + 1) N

/-! ### Outer unambiguous radix-doubling scheduler -/

/-- Outer state of the non-constructible unambiguous radix scheduler:
bootstrap length-counting, live overflow/accept Justesen seed-search round on `radix`,
or halted terminal verdict. -/
private structure UnambiguousRadixState where
  /-- Counted binary input length (or next read index during bootstrap). -/
  inputLength : ℕ
  /-- Current configuration-graph radix `B`. -/
  radix : ℕ
  /-- Active target sink mode (`overflow` or `accept`). -/
  mode : TargetMode
  /-- Prepared Justesen field context for the current radix. -/
  field : Cslib.Code.JustesenFamily.FieldContext
  /-- Inner Justesen seed-scheduler state for the current radix and mode. -/
  scheduler : STCON.SeedSchedulerMachine.State STCON.JustesenSourceLoopState
  /-- Whether the initial input-length bootstrap scan has completed. -/
  countingDone : Bool
  /-- Whether the outer scheduler has halted. -/
  done : Bool
  /-- Terminal acceptance verdict (valid when `done = true`). -/
  accepted : Bool

/-- Framed binary encoding of `UnambiguousRadixState` in field order. -/
private enc_structure encUnambiguousRadixState : UnambiguousRadixState where
  inputLength : encNat, radix : encNat, mode : encTargetMode,
  field : encFieldContext,
  scheduler : (STCON.SeedSchedulerMachine.encState STCON.encJustesenSourceLoopState),
  countingDone : encBool, done : encBool, accepted : encBool

private def rejectRadixState : UnambiguousRadixState :=
  ⟨0, 0, .overflow, ⟨0, 0, []⟩, .inr none, true, true, false⟩

private def acceptRadixState : UnambiguousRadixState :=
  ⟨0, 0, .accept, ⟨0, 0, []⟩, .inr none, true, true, true⟩

private noncomputable def enterRadixRound {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (n B : ℕ) (mode : TargetMode) : UnambiguousRadixState :=
  let field := radixFieldContext k B
  let setup := radixSeedSearchSetup ntm n B
  let sched := (modeSeedSchedulerFor ntm mode setup field).init
  ⟨n, B, mode, field, sched, true, false, false⟩

/-- The non-constructible unambiguous radix-doubling query machine.
During bootstrap (`countingDone = false`), only the `false` choice bit advances the input-length
counter; on end-of-input it initializes round `0` (`startRadix State n`) in `.overflow` mode.
During each round, it forwards queries and choices to Hoza's Justesen seed scheduler for the active
mode. When the inner scheduler halts, only `choice = false` on a valid answer transitions:
an overflow hit advances `radix ↦ 4 * radix` in `.overflow` mode, no overflow switches to `.accept`
mode on the same radix, and `.accept` mode halts with the reachability verdict. Every failing or
mismatched branch halts immediately in `rejectRadixState` without advancing the radix. -/
private noncomputable def unambiguousRadixScheduler {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) : NondeterministicQueryMachine UnambiguousRadixState where
  init := ⟨0, 0, .overflow, ⟨0, 0, []⟩, .inr none, false, false, false⟩
  query st :=
    if st.done then 0
    else if !st.countingDone then st.inputLength
    else match st.mode with
      | .overflow => (modeSeedSchedulerFor ntm .overflow dummySetup st.field).query st.scheduler
      | .accept => (modeSeedSchedulerFor ntm .accept dummySetup st.field).query st.scheduler
  next
    | (st, sym, choice) =>
      if st.done then st
      else if !st.countingDone then
        if choice then rejectRadixState
        else if sym.isSome then
          { st with inputLength := st.inputLength + 1 }
        else
          enterRadixRound ntm st.inputLength (startRadix State st.inputLength) .overflow
      else
        let inner := modeSeedSchedulerFor ntm st.mode dummySetup st.field
        if inner.halted st.scheduler then
          if choice then rejectRadixState
          else match (STCON.SeedSchedulerMachine.reply st.scheduler).join with
            | none => rejectRadixState
            | some ans =>
              match st.mode with
              | .overflow =>
                if ans.reachable then
                  enterRadixRound ntm st.inputLength (4 * st.radix) .overflow
                else
                  enterRadixRound ntm st.inputLength st.radix .accept
              | .accept =>
                if ans.reachable then acceptRadixState else rejectRadixState
        else
          { st with scheduler := inner.next (st.scheduler, sym, choice) }
  halted st := st.done
  accept st := st.accepted

/-! ### Clock and state-length bounds -/

private def radixSeedSchedulerClock (k B : ℕ) : ℕ :=
  let N := vertexBound (k := k) B
  let size := seedSearchSize (N + 1) N
  let subN := size.subdivision.vertexCount
  let walkClock := subN * (subN.size + 6) + (subN.size + 2)
  let tallyClock := subN * (walkClock + 2) + 1
  let roundCbClock := max 3 tallyClock
  let sourceRoundClock := SourceRound.roundClock subN roundCbClock
  let sourceLoopClock := subN * (sourceRoundClock + 1) + tallyClock + 1
  size.seedLimit * ((1 + size.subdivision.originalCount) * (sourceLoopClock + 1))

private noncomputable def radixClock (k : ℕ) (State : Type) [Fintype State]
    (n jStar : ℕ) : ℕ :=
  (n + 1) +
    (∑ j ∈ Finset.range (jStar + 1),
      (radixSeedSchedulerClock k (roundRadix State n j) + 1)) +
    (radixSeedSchedulerClock k (roundRadix State n jStar) + 1)

private noncomputable def coeffSeedSearchParams : ℕ :=
  Classical.choose STCON.seedSearchParameters_inSpace.length_le

private noncomputable def coeffEndpointIDs : ℕ :=
  Classical.choose radixEndpointIDs_inSpace.length_le

private noncomputable def coeffFieldContext : ℕ :=
  Classical.choose Cslib.Code.JustesenFamily.fieldContext_inSpace.length_le

private noncomputable def coeffDecodeFlatQuery : ℕ :=
  Classical.choose
    (QueryMachine.Subdivision.decodeFlatQuery_inSpace STCON.encJustesenSubdivisionContext).length_le

private noncomputable def cN (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  Fintype.card (Register k) * (Fintype.card (Option State) + 6) + 2

private noncomputable def cLP (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  16 * cN k State + 16

private noncomputable def cSP (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  coeffSeedSearchParams * (cLP k State + 1)

private noncomputable def cEP (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  coeffEndpointIDs * (2 * cLP k State + cSP k State + 4)

private noncomputable def cSetup (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  2 * cSP k State + 4 * cEP k State + 6

private noncomputable def cField (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  coeffFieldContext * (4 * cN k State + 8)

private noncomputable def cCtx (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  3 * cSetup k State + 2 * cField k State + 2

private noncomputable def cEdgeRaw (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  2 * (coeffDecodeFlatQuery + 1) * (5 * cSetup k State + 2 * cCtx k State + 12) +
    12 * cN k State + 24

private noncomputable def cEdge (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  cEdgeRaw k State + 1

private noncomputable def cWalk (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  2 * cCtx k State + 22 * cSetup k State + 31

private noncomputable def cTally (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  2 * cCtx k State + 80 * cSetup k State + cWalk k State + 68 + cEdgeRaw k State

private noncomputable def cRoundCb (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  max (cEdge k State) (cTally k State) + 1

private noncomputable def cSrcCtx (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  2 * cCtx k State + 3 * cSetup k State + 2

private noncomputable def cEnv (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  2 * cSrcCtx k State + 432 * cSetup k State + 420

private noncomputable def cLoop (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  3 * cEnv k State + cRoundCb k State + cTally k State + cSetup k State + 4

private noncomputable def cSched (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  24 * cSetup k State + cLoop k State + 21

private noncomputable def radixStateCoeff (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  4 * cN k State + 2 * cField k State + 2 * cSched k State +
    2 * (STCON.SeedSchedulerMachine.encState STCON.encJustesenSourceLoopState (.inr none)).length +
    64

/-! ### Section 1: Native linear-space callbacks (`unambiguousRadixScheduler_parts_inSpace`) -/

private theorem modeIsAccept_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {m : α → TargetMode} (hm : ComputableInSpace m enc encTargetMode S) :
    ComputableInSpace (fun a => m a == .accept) enc encBool S :=
  hm.of_enc_eq fun a => by cases m a <;> rfl

private theorem modeLayeredEdgeQuery_inSpace {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) :
    ComputableInSpace (modeLayeredEdgeQuery ntm) encModeLayeredQuery encBool
      (fun q => (encModeLayeredQuery q).length) := by
  have hi := budget_id (enc := encModeLayeredQuery)
    (S := fun q => (encModeLayeredQuery q).length) (.refl _)
  have hB := encModeLayeredQuery_radix_budget hi
  have hn := encModeLayeredQuery_inputLength_budget hi
  have hm := modeIsAccept_budget (encModeLayeredQuery_mode_budget hi)
  have hi₀ := encModeLayeredQuery_fromLayer_budget hi
  have hu := encModeLayeredQuery_fromLabel_budget hi
  have hi₁ := encModeLayeredQuery_toLayer_budget hi
  have hv := encModeLayeredQuery_toLabel_budget hi
  have hs := encModeLayeredQuery_symbol_budget hi
  have hN := vertexBound_budget (k := k) hB
  have he := edgeWithSymbol_budget ntm hB hn hu hv hs
  have hb := bad_budget (k := k) (State := State) hB hn hu
  have ho := overflow_budget ntm hB hn hu hs
  have hsink : ComputableInSpace
      (fun q : ModeLayeredQuery =>
        match q.mode with
        | .overflow => overflow ntm q.radix q.inputLength q.fromLabel q.symbol
        | .accept => bad (k := k) (State := State) q.radix q.inputLength q.fromLabel)
      encModeLayeredQuery encBool (fun q => (encModeLayeredQuery q).length) :=
    (budget_ite hm hb ho).of_enc_eq fun q => by
      cases q.mode <;> rfl
  have hlocal := budget_boolOr (budget_natEq hu hv)
    (budget_iteProp (budget_natEq hu hN) (budget_const false)
      (budget_iteProp (budget_natEq hv hN) hsink he))
  exact budget_boolAnd (budget_boolAnd (budget_boolAnd (budget_boolAnd
    (budget_natEq hi₁ (budget_natSucc hi₀)) (budget_natLt hi₀ hN))
    (budget_natLe hu hN)) (budget_natLe hv hN)) hlocal

private theorem modeLayeredCallback_parts_inSpace {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    let M := modeLayeredCallback ntm mode
    ComputableInSpace M.query STCON.encLayeredCallback encNat
      (fun s => (STCON.encLayeredCallback s).length) ∧
    ComputableInSpace M.next (QueryMachine.encStateRead STCON.encLayeredCallback)
      STCON.encLayeredCallback
      (fun p => (QueryMachine.encStateRead STCON.encLayeredCallback p).length) ∧
    ComputableInSpace M.halted STCON.encLayeredCallback encBool
      (fun s => (STCON.encLayeredCallback s).length) := by
  have hquery := sumElim (STCON.layeredQueryIndex_inSpace (k := k))
    (budget_const (encIn := encBool) 0)
  have hhalt := sumElim
    (budget_const (encIn := STCON.encLayeredQuery) (encB := encBool) false)
    (budget_const (encIn := encBool) true)
  have hq := fst STCON.encLayeredQuery (encOption encBool)
  have hs := snd STCON.encLayeredQuery (encOption encBool)
  have hmq := encModeLayeredQuery_mk_budget
    (STCON.encLayeredQuery_radix_budget hq)
    (STCON.encLayeredQuery_inputLength_budget hq)
    (budget_const mode)
    (STCON.encLayeredQuery_fromLayer_budget hq)
    (STCON.encLayeredQuery_fromLabel_budget hq)
    (STCON.encLayeredQuery_toLayer_budget hq)
    (STCON.encLayeredQuery_toLabel_budget hq) hs
  have hinr := of_inO (ComputableInO.inr STCON.encLayeredQuery encBool)
  have hleft := budget_comp_linear hinr
    (budget_comp_linear (modeLayeredEdgeQuery_inSpace ntm) hmq)
  have hright := budget_comp_linear hinr (fst encBool (encOption encBool))
  exact ⟨hquery, sumElimFst hleft hright, hhalt⟩

private theorem modeWeightedSubdivisionCallback_parts_inSpace {k : ℕ} {State : Type}
    [Fintype State] (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    let M := modeWeightedSubdivisionCallback ntm mode
    let enc := STCON.encJustesenSubdivisionState
    ComputableInSpace M.query enc encNat (fun s => (enc s).length) ∧
    ComputableInSpace M.next (QueryMachine.encStateRead enc) enc
      (fun p => (QueryMachine.encStateRead enc p).length) ∧
    ComputableInSpace M.halted enc encBool (fun s => (enc s).length) := by
  let : Inhabited STCON.JustesenSubdivisionContext := ⟨dummySubdivisionContext⟩
  let enc := STCON.encJustesenSubdivisionContext
  have hid := budget_id (enc := enc) (.refl _)
  have hp := STCON.encJustesenSubdivisionContext_parameters_budget hid
  obtain ⟨hq, hn, hh⟩ := modeLayeredCallback_parts_inSpace ntm mode
  have ha := sumElim (budget_const (encIn := STCON.encLayeredQuery) (encB := encBool) false)
    (budget_id (enc := encBool) (.refl _))
  have hsize : modeSubdivisionSeedWidth ≼ fun ctx => (enc ctx).length := .of_le fun ctx => by
    rw [modeSubdivisionSeedWidth, ← length_encNat_eq_size]
    exact (Nat.sub_le _ _).trans ((encSeedSearchSize_seedLimit_length_le _).trans
      ((STCON.encSeedSearchParameters_search_length_le _).trans
        (STCON.encJustesenSubdivisionContext_parameters_length_le ctx)))
  have hwidth := budget_natPred (budget_comp_linear natSize
    (encSeedSearchSize_seedLimit_budget (STCON.encSeedSearchParameters_search_budget hp)))
  have hctxLabel := fst (encProd enc encNat) encNat
  have hbit := budget_comp_linear fieldContext_indexedBit_inSpace (budget_prod
    (budget_prod (STCON.encJustesenSubdivisionContext_field_budget
      (budget_comp_linear (fst enc encNat) hctxLabel))
      (budget_comp_linear (snd enc encNat) hctxLabel))
    (snd (encProd enc encNat) encNat))
  have hcb := QueryMachine.Subdivision.callback_parts_inSpace enc STCON.encLayeredCallback
    (modeLayeredCallback ntm mode)
    (STCON.subdivisionLayeredCall (fun ctx => ctx.parameters.graph))
    (sourceWeight (fun ctx => ctx.parameters.graph.width)
      STCON.JustesenSubdivisionContext.rank
      modeSubdivisionSeedWidth modeSubdivisionCodeBit)
    (Sum.elim (fun _ => false) id)
    (STCON.subdivisionLayeredCall_inSpace enc _ (STCON.encSeedSearchParameters_graph_budget hp))
    (sourceWeight_inSpace enc _ _
      modeSubdivisionSeedWidth modeSubdivisionCodeBit
      (STCON.encLayeredParameters_width_budget (STCON.encSeedSearchParameters_graph_budget hp))
      (STCON.encJustesenSubdivisionContext_rank_budget hid)
      hwidth hsize hbit) ha hq hn hh
  exact ⟨hcb.1, hcb.2.1, hcb.2.2.1⟩

private theorem modeWeightedSubdivisionChoice_parts_inSpace {k : ℕ} {State : Type}
    [Fintype State] (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    let M := (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice
    let enc := encOption STCON.encJustesenSubdivisionState
    let encNext := encProd enc NondeterministicQueryMachine.encReadChoice
    ComputableInSpace M.query enc encNat (fun s => (enc s).length) ∧
    ComputableInSpace M.next encNext enc (fun p => (encNext p).length) ∧
    ComputableInSpace M.halted enc encBool (fun s => (enc s).length) ∧
    ComputableInSpace (fun s => s.map callbackVerdict) enc (encOption encBool)
      (fun s => (enc s).length) := by
  obtain ⟨hq, hn, hh⟩ := modeWeightedSubdivisionCallback_parts_inSpace ntm mode
  obtain ⟨hq', hn', hh'⟩ := QueryMachine.withRejectingChoice_parts_inSpace _ _ hq hn hh
  exact ⟨hq', hn', hh', (optionElim none (budget_optionSome
    (callbackVerdict_inSpace _ _))).of_enc_eq fun s => by cases s <;> rfl⟩

private theorem modeSourceMembershipMachine_parts_inSpace {k : ℕ} {State : Type}
    [Fintype State] (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    let M := modeSourceMembershipMachine ntm mode
    let E := MembershipTally.encRetainedState STCON.encJustesenSubdivisionContext
      STCON.encJustesenSubdivisionState
    let encStep := encProd E NondeterministicQueryMachine.encReadChoice
    ComputableInSpace M.query E encNat (fun s => (E s).length) ∧
    ComputableInSpace M.next encStep E (fun p => (encStep p).length) ∧
    ComputableInSpace M.halted E encBool (fun s => (E s).length) ∧
    ComputableInSpace MembershipTally.retainedReply E (encOption encBool)
      (fun s => (E s).length) := by
  intro M E encStep
  let edge := modeWeightedSubdivisionCallback ntm mode
  let start := fun ctx u v => STCON.justesenSubdivisionEdgeStart (ctx, u, v)
  obtain ⟨hq, hn, hh⟩ := modeWeightedSubdivisionCallback_parts_inSpace ntm mode
  exact ⟨MembershipTally.retainedMachine_query_inSpace edge start callbackVerdict 3
      dummyWalkInitial dummySubdivisionContext STCON.encJustesenSubdivisionContext
      STCON.encJustesenSubdivisionState _ hq,
    MembershipTally.retainedMachine_next_inSpace edge start callbackVerdict 3
      dummyWalkInitial dummySubdivisionContext STCON.encJustesenSubdivisionContext
      STCON.encJustesenSubdivisionState _ STCON.justesenSubdivisionEdgeStart_inSpace
      hn hh (callbackVerdict_inSpace _ _),
    MembershipTally.retainedMachine_halted_inSpace edge start callbackVerdict 3
      dummyWalkInitial dummySubdivisionContext STCON.encJustesenSubdivisionContext
      STCON.encJustesenSubdivisionState _,
    MembershipTally.retainedReply_inSpace STCON.encJustesenSubdivisionContext
      STCON.encJustesenSubdivisionState⟩

private theorem modeRoundCallback_parts_inSpace {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    let M := modeRoundCallback ntm mode
    let E := STCON.encJustesenRoundCallbackState
    let encStep := encProd E NondeterministicQueryMachine.encReadChoice
    ComputableInSpace M.query E encNat (fun s => (E s).length) ∧
    ComputableInSpace M.next encStep E (fun p => (encStep p).length) ∧
    ComputableInSpace M.halted E encBool (fun s => (E s).length) ∧
    ComputableInSpace STCON.justesenRoundCallbackReply E (encOption encBool)
      (fun s => (E s).length) := by
  intro M E encStep
  obtain ⟨heq, hen, heh, her⟩ := modeWeightedSubdivisionChoice_parts_inSpace ntm mode
  obtain ⟨hmq, hmn, hmh, hmr⟩ := modeSourceMembershipMachine_parts_inSpace ntm mode
  have hnext := NondeterministicQueryMachine.dispatch_next_inSpace
    (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice
    (modeSourceMembershipMachine ntm mode) _ _ hen hmn
  exact ⟨sumElim heq hmq, hnext, sumElim heh hmh, sumElim her hmr⟩

private theorem modeRetainedSourceRound_parts_inSpace {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (r : SourceRoundLoop.Registers STCON.JustesenSourceContext) :
    let M := modeRetainedSourceRound ntm mode r
    let E := STCON.encJustesenRetainedSourceRoundState
    let encStep := encProd E NondeterministicQueryMachine.encReadChoice
    ComputableInSpace M.query E encNat (fun q => (E q).length) ∧
    ComputableInSpace M.next encStep E (fun p => (encStep p).length) ∧
    ComputableInSpace M.halted E encBool (fun q => (E q).length) ∧
    ComputableInSpace STCON.justesenRetainedSourceRoundReply E (encOption encRoundUpdate)
      (fun q => (E q).length) := by
  intro M E encStep
  let C := STCON.encJustesenRoundCallbackState
  let N := modeRoundCallback ntm mode
  let ctx := SourceRoundLoop.roundContext STCON.JustesenSourceContext.size
    STCON.JustesenSourceContext.sourceID r
  let start := STCON.justesenRoundCallbackStart r.context.adjacency
  obtain ⟨hq, hn, hh, hf⟩ := modeRoundCallback_parts_inSpace ntm mode
  have hsnd := snd STCON.encJustesenSourceContext (SourceRound.encMachineState _ C)
  have hentry := budget_comp_linear STCON.justesenRoundCallbackStart_inSpace
    (budget_prod (STCON.encJustesenSourceContext_adjacency_budget
      (fst STCON.encJustesenSourceContext SourceRound.encState))
      (snd STCON.encJustesenSourceContext SourceRound.encState))
  exact ⟨(budget_comp_linear
      (SourceRound.machine_query_inSpace C ctx N start STCON.justesenRoundCallbackReply hq)
      hsnd).of_enc_eq fun _ => rfl,
    (SourceRoundLoop.retainedRound_next_inSpace STCON.JustesenSourceContext.size
      STCON.JustesenSourceContext.sourceID N (fun x => STCON.justesenRoundCallbackStart x.adjacency)
      STCON.justesenRoundCallbackReply r STCON.encJustesenSourceContext C hentry hf hh hn),
    (budget_comp_linear
      (SourceRound.machine_halted_inSpace C ctx N start STCON.justesenRoundCallbackReply)
      hsnd).of_enc_eq fun _ => rfl,
    (budget_comp_linear (SourceRound.answer_inSpace C) hsnd).of_enc_eq fun _ => rfl⟩

private theorem modeSourceLoop_parts_inSpace {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    let E := STCON.encJustesenSourceLoopState
    let encStep := encProd E NondeterministicQueryMachine.encReadChoice
    let M := modeSeedSchedulerScan ntm mode
    ComputableInSpace M.query E encNat (fun s => (E s).length) ∧
    ComputableInSpace M.next encStep E (fun p => (encStep p).length) ∧
    ComputableInSpace M.halted E encBool (fun s => (E s).length) ∧
    ComputableInSpace SourceRoundLoop.reply E (encOption SourceRoundLoop.encVerdict)
      (fun s => (E s).length) := by
  intro E encStep M
  let initial := SourceRoundLoop.start dummySourceContext 0
  obtain ⟨hrq, hrn, hrh, hrr⟩ := modeRetainedSourceRound_parts_inSpace ntm mode initial
  obtain ⟨hq, hn, hh, hr⟩ := modeSourceMembershipMachine_parts_inSpace ntm mode
  exact SourceRoundLoop.parts_inSpace STCON.encJustesenSourceContext
    STCON.encJustesenRetainedSourceRoundState
    (MembershipTally.encRetainedState STCON.encJustesenSubdivisionContext
      STCON.encJustesenSubdivisionState)
    initial (modeRetainedSourceRound ntm mode initial)
    STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    (modeSourceMembershipMachine ntm mode) STCON.justesenSourceMembershipStart
    MembershipTally.retainedReply STCON.justesenRetainedSourceRoundEntry_inSpace
    STCON.justesenSourceMembershipStart_inSpace hrr hr hrq hq hrh hh hrn hn

private theorem radixSetupOfParameters_inSpace :
    ComputableInSpace radixSetupOfParameters STCON.encSeedSearchParameters
      STCON.encSeedSearchSetup (fun p => (STCON.encSeedSearchParameters p).length) := by
  have hid := budget_id (enc := STCON.encSeedSearchParameters) (.refl _)
  have hids := budget_comp_linear radixEndpointIDs_inSpace (budget_prod
    (STCON.encSeedSearchParameters_graph_budget hid)
    (encSubdivisionSize_chainBound_budget (encSeedSearchSize_subdivision_budget
      (STCON.encSeedSearchParameters_search_budget hid))))
  have he := snd STCON.encSeedSearchParameters (encProd encNat encNat)
  have h := budget_comp_linear (STCON.encSeedSearchSetup_mk_budget
    (fst STCON.encSeedSearchParameters (encProd encNat encNat))
    (budget_comp_linear (fst encNat encNat) he)
    (budget_comp_linear (snd encNat encNat) he)) (budget_prod hid hids)
  exact h

private theorem enterRadixRound_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {k : ℕ} {State : Type} [Fintype State] (ntm : MultiTapeNTM k Bool State)
    {n B : α → ℕ} (mode : TargetMode)
    (hn : ComputableInSpace n enc encNat S) (hB : ComputableInSpace B enc encNat S) :
    ComputableInSpace (fun a => enterRadixRound ntm (n a) (B a) mode)
      enc encUnambiguousRadixState S := by
  have hN := vertexBound_budget (k := k) hB
  have hW := budget_natSucc hN
  have hstartID := startID_budget ntm hB
  have hlp := STCON.encLayeredParameters_mk_budget hn hB hW hstartID
  have hsp := budget_comp_linear STCON.seedSearchParameters_inSpace hlp
  have hsetup := budget_comp_linear radixSetupOfParameters_inSpace hsp
  have hfield := budget_comp_linear fieldContext_inSpace (budget_prod hW hN)
  have hloopStart := STCON.justesenSourceLoopEntryOfRequest_budget
    (fst STCON.encSeedScanRequest encFieldContext)
    (snd STCON.encSeedScanRequest encFieldContext)
  have hsched := STCON.SeedSchedulerMachine.init_withContext_budget encFieldContext
    STCON.encJustesenSourceLoopState (modeSeedSchedulerScan ntm mode)
    (fun p => STCON.justesenSourceLoopEntryOfRequest p.fst p.snd) SourceRoundLoop.reply
    hloopStart hsetup hfield
  exact (encUnambiguousRadixState_mk_budget hn hB (budget_const mode) hfield hsched
    (budget_const true) (budget_const false) (budget_const false)).of_enc_eq fun _ => rfl

private theorem unambiguousRadixScheduler_query_inSpace
    {k : ℕ} {State : Type} [Fintype State] (ntm : MultiTapeNTM k Bool State) :
    ComputableInSpace (unambiguousRadixScheduler ntm).query encUnambiguousRadixState encNat
      (fun st => (encUnambiguousRadixState st).length) := by
  let E := encUnambiguousRadixState
  have hid := budget_id (enc := E) (.refl _)
  have hdone := encUnambiguousRadixState_done_budget hid
  have hcnt := encUnambiguousRadixState_countingDone_budget hid
  have hlen := encUnambiguousRadixState_inputLength_budget hid
  have hmode := modeIsAccept_budget (encUnambiguousRadixState_mode_budget hid)
  have hsched := encUnambiguousRadixState_scheduler_budget hid
  obtain ⟨hqOv, _, _, _⟩ := modeSourceLoop_parts_inSpace ntm .overflow
  obtain ⟨hqAc, _, _, _⟩ := modeSourceLoop_parts_inSpace ntm .accept
  obtain ⟨hschedQOv, _, _, _⟩ :=
    STCON.SeedSchedulerMachine.observations_inSpace STCON.encJustesenSourceLoopState
      dummySetup (modeSeedSchedulerScan ntm .overflow)
      (fun r => STCON.justesenSourceLoopEntryOfRequest r ⟨0, 0, []⟩) SourceRoundLoop.reply hqOv
  obtain ⟨hschedQAc, _, _, _⟩ :=
    STCON.SeedSchedulerMachine.observations_inSpace STCON.encJustesenSourceLoopState
      dummySetup (modeSeedSchedulerScan ntm .accept)
      (fun r => STCON.justesenSourceLoopEntryOfRequest r ⟨0, 0, []⟩) SourceRoundLoop.reply hqAc
  have hmodeQ := budget_ite hmode
    (budget_comp_linear hschedQAc hsched) (budget_comp_linear hschedQOv hsched)
  exact (budget_ite hdone (budget_const 0)
    (budget_ite hcnt hmodeQ hlen)).of_enc_eq fun st => by
    dsimp only [unambiguousRadixScheduler]
    cases st.done
    · cases st.countingDone
      · simp
      · cases st.mode with
        | overflow =>
          exact congrArg encNat (congrFun (STCON.SeedSchedulerMachine.observations_eq
            dummySetup dummySetup (modeSeedSchedulerScan ntm .overflow)
            (fun r => STCON.justesenSourceLoopEntryOfRequest r st.field)
            (fun r => STCON.justesenSourceLoopEntryOfRequest r ⟨0, 0, []⟩)
            SourceRoundLoop.reply).1 st.scheduler)
        | accept =>
          exact congrArg encNat (congrFun (STCON.SeedSchedulerMachine.observations_eq
            dummySetup dummySetup (modeSeedSchedulerScan ntm .accept)
            (fun r => STCON.justesenSourceLoopEntryOfRequest r st.field)
            (fun r => STCON.justesenSourceLoopEntryOfRequest r ⟨0, 0, []⟩)
            SourceRoundLoop.reply).1 st.scheduler)
    · simp

private theorem unambiguousRadixScheduler_haltedTrans_inSpace
    {k : ℕ} {State : Type} [Fintype State] (ntm : MultiTapeNTM k Bool State) :
    let E := encUnambiguousRadixState
    let encStep := encProd E NondeterministicQueryMachine.encReadChoice
    ComputableInSpace (fun p : UnambiguousRadixState × Option Bool × Bool =>
        if p.snd.snd then rejectRadixState
        else match (STCON.SeedSchedulerMachine.reply p.fst.scheduler).join with
          | none => rejectRadixState
          | some ans => match p.fst.mode with
            | .overflow =>
              if ans.reachable then
                enterRadixRound ntm p.fst.inputLength (4 * p.fst.radix) .overflow
              else enterRadixRound ntm p.fst.inputLength p.fst.radix .accept
            | .accept => if ans.reachable then acceptRadixState else rejectRadixState)
      encStep E (fun p => (encStep p).length) := by
  let E := encUnambiguousRadixState
  let encStep := encProd E NondeterministicQueryMachine.encReadChoice
  obtain ⟨hqOv, _, _, _⟩ := modeSourceLoop_parts_inSpace ntm .overflow
  obtain ⟨_, _, hschedReply, _⟩ :=
    STCON.SeedSchedulerMachine.observations_inSpace STCON.encJustesenSourceLoopState
      dummySetup (modeSeedSchedulerScan ntm .overflow)
      (fun r => STCON.justesenSourceLoopEntryOfRequest r ⟨0, 0, []⟩) SourceRoundLoop.reply hqOv
  have hst := fst E NondeterministicQueryMachine.encReadChoice
  have hchoice := snd' (snd E NondeterministicQueryMachine.encReadChoice)
  have hstLen := encUnambiguousRadixState_inputLength_budget hst
  have hstRad := encUnambiguousRadixState_radix_budget hst
  have hstModeAc := modeIsAccept_budget (encUnambiguousRadixState_mode_budget hst)
  have hstSched := encUnambiguousRadixState_scheduler_budget hst
  have hjoin : ComputableInSpace
      (fun p => (STCON.SeedSchedulerMachine.reply p.fst.scheduler).join)
      encStep (encOption STCON.SeedSchedulerMachine.encAnswer) (fun p => (encStep p).length) :=
    (budget_comp_linear
      (optionElim (none : Option STCON.SeedSchedulerMachine.Answer)
        (budget_id (enc := encOption STCON.SeedSchedulerMachine.encAnswer) (.refl _)))
      (budget_comp_linear hschedReply hstSched)).of_enc_eq fun p => by
        cases STCON.SeedSchedulerMachine.reply p.fst.scheduler <;> rfl
  have hansReach := budget_comp_linear
    (optionElim false
      (STCON.SeedSchedulerMachine.encAnswer_reachable_budget
        (budget_id (enc := STCON.SeedSchedulerMachine.encAnswer) (.refl _)))) hjoin
  have hovTrans := budget_ite hansReach
    (enterRadixRound_budget ntm .overflow hstLen (budget_natMul (budget_const 4) hstRad))
    (enterRadixRound_budget ntm .accept hstLen hstRad)
  have hacTrans : ComputableInSpace
      (fun x => if ((STCON.SeedSchedulerMachine.reply x.fst.scheduler).join.elim false
        fun c => c.reachable) then acceptRadixState else rejectRadixState)
      encStep E (fun p => (encStep p).length) :=
    budget_ite hansReach (budget_const acceptRadixState) (budget_const rejectRadixState)
  refine (budget_ite hchoice (budget_const rejectRadixState)
    (budget_ite (budget_optionIsSome hjoin) (budget_ite hstModeAc hacTrans hovTrans)
      (budget_const rejectRadixState))).of_enc_eq ?_
  rintro ⟨st, _, choice⟩
  refine congrArg encUnambiguousRadixState ?_
  cases choice
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (STCON.SeedSchedulerMachine.reply st.scheduler).join with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    | some _ =>
      cases st.mode <;> simp only [Option.isSome_some, Option.elim_some, ↓reduceIte] <;> rfl
  · simp only [↓reduceIte]

private theorem unambiguousRadixScheduler_next_inSpace
    {k : ℕ} {State : Type} [Fintype State] (ntm : MultiTapeNTM k Bool State) :
    ComputableInSpace (unambiguousRadixScheduler ntm).next
      (encProd encUnambiguousRadixState NondeterministicQueryMachine.encReadChoice)
      encUnambiguousRadixState
      (fun p => (encProd encUnambiguousRadixState
        NondeterministicQueryMachine.encReadChoice p).length) := by
  let E := encUnambiguousRadixState
  have hloopStart := STCON.justesenSourceLoopEntryOfRequest_budget
    (fst STCON.encSeedScanRequest encFieldContext)
    (snd STCON.encSeedScanRequest encFieldContext)
  obtain ⟨hqOv, hnOv, hhOv, hrOv⟩ := modeSourceLoop_parts_inSpace ntm .overflow
  obtain ⟨_, hnAc, hhAc, hrAc⟩ := modeSourceLoop_parts_inSpace ntm .accept
  obtain ⟨_, hschedHOv, _, _⟩ :=
    STCON.SeedSchedulerMachine.observations_inSpace STCON.encJustesenSourceLoopState
      dummySetup (modeSeedSchedulerScan ntm .overflow)
      (fun r => STCON.justesenSourceLoopEntryOfRequest r ⟨0, 0, []⟩) SourceRoundLoop.reply hqOv
  have hst := fst E NondeterministicQueryMachine.encReadChoice
  have hrc := snd E NondeterministicQueryMachine.encReadChoice
  have hsym := fst' hrc
  have hchoice := snd' hrc
  have hstLen := encUnambiguousRadixState_inputLength_budget hst
  have hstRad := encUnambiguousRadixState_radix_budget hst
  have hstMode := encUnambiguousRadixState_mode_budget hst
  have hstModeAc := modeIsAccept_budget hstMode
  have hstField := encUnambiguousRadixState_field_budget hst
  have hstSched := encUnambiguousRadixState_scheduler_budget hst
  have hstCnt := encUnambiguousRadixState_countingDone_budget hst
  have hstDone := encUnambiguousRadixState_done_budget hst
  have hstAcc := encUnambiguousRadixState_accepted_budget hst
  have hstartRad := budget_natMul (budget_natAdd hstLen (budget_const 2))
    (budget_const (2 ^ (Fintype.card (Option State) + 2)))
  have hboot := budget_ite hchoice (budget_const rejectRadixState)
    (budget_ite (budget_optionIsSome hsym)
      (encUnambiguousRadixState_mk_budget (budget_natSucc hstLen) hstRad hstMode hstField hstSched
        hstCnt hstDone hstAcc)
      (enterRadixRound_budget ntm .overflow hstLen hstartRad))
  have hstepOv := STCON.SeedSchedulerMachine.next_withContext_inSpace encFieldContext
    STCON.encJustesenSourceLoopState dummySetup (modeSeedSchedulerScan ntm .overflow)
    (fun p => STCON.justesenSourceLoopEntryOfRequest p.fst p.snd) SourceRoundLoop.reply
    hloopStart hhOv hrOv hnOv
  have hstepAc := STCON.SeedSchedulerMachine.next_withContext_inSpace encFieldContext
    STCON.encJustesenSourceLoopState dummySetup (modeSeedSchedulerScan ntm .accept)
    (fun p => STCON.justesenSourceLoopEntryOfRequest p.fst p.snd) SourceRoundLoop.reply
    hloopStart hhAc hrAc hnAc
  have hstepIn := budget_prod hstSched (budget_prod hstField hrc)
  have hliveStep := encUnambiguousRadixState_mk_budget hstLen hstRad hstMode hstField
    (budget_ite hstModeAc (budget_comp_linear hstepAc hstepIn) (budget_comp_linear hstepOv hstepIn))
    hstCnt hstDone hstAcc
  have hround := budget_ite (budget_comp_linear hschedHOv hstSched)
    (unambiguousRadixScheduler_haltedTrans_inSpace ntm) hliveStep
  refine (budget_ite hstDone hst (budget_ite hstCnt hround hboot)).of_enc_eq ?_
  rintro ⟨st, sym, choice⟩
  refine congrArg encUnambiguousRadixState ?_
  dsimp only [unambiguousRadixScheduler]
  cases hd : st.done
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hc : st.countingDone
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      cases choice
      · cases sym <;> rfl
      · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hhEq : (modeSeedSchedulerFor ntm st.mode dummySetup st.field).halted st.scheduler =
          (STCON.SeedSchedulerMachine.machine dummySetup (modeSeedSchedulerScan ntm .overflow)
            (fun r => STCON.justesenSourceLoopEntryOfRequest r ⟨0, 0, []⟩)
            SourceRoundLoop.reply).halted st.scheduler := by
        dsimp only [modeSeedSchedulerFor]
        rw [STCON.SeedSchedulerMachine.machine_halted, STCON.SeedSchedulerMachine.machine_halted]
      rw [hhEq]
      cases hh : (STCON.SeedSchedulerMachine.machine dummySetup
          (modeSeedSchedulerScan ntm .overflow)
          (fun r => STCON.justesenSourceLoopEntryOfRequest r ⟨0, 0, []⟩)
          SourceRoundLoop.reply).halted st.scheduler
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases st.mode <;> simp [modeSeedSchedulerFor]
      · simp only [↓reduceIte]
  · simp

private theorem unambiguousRadixScheduler_parts_inSpace
    {k : ℕ} {State : Type} [Fintype State] (ntm : MultiTapeNTM k Bool State) :
    let M := unambiguousRadixScheduler ntm
    ComputableInSpace M.query encUnambiguousRadixState encNat
      (fun st => (encUnambiguousRadixState st).length) ∧
    ComputableInSpace M.next
      (encProd encUnambiguousRadixState NondeterministicQueryMachine.encReadChoice)
      encUnambiguousRadixState
      (fun p => (encProd encUnambiguousRadixState
        NondeterministicQueryMachine.encReadChoice p).length) ∧
    ComputableInSpace M.halted encUnambiguousRadixState encBool
      (fun st => (encUnambiguousRadixState st).length) ∧
    ComputableInSpace M.accept encUnambiguousRadixState encBool
      (fun st => (encUnambiguousRadixState st).length) :=
  let hid := budget_id (enc := encUnambiguousRadixState) (.refl _)
  ⟨unambiguousRadixScheduler_query_inSpace ntm,
    unambiguousRadixScheduler_next_inSpace ntm,
    encUnambiguousRadixState_done_budget hid,
    encUnambiguousRadixState_accepted_budget hid⟩

/-! ### Section 2: Mode-parameterized STCON instance and graph semantics -/

private noncomputable def modeSinkTest {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (u : ℕ) : Bool :=
  match mode with
  | .overflow => Turing.InductiveCounting.graphOverflow ntm B w u
  | .accept => Turing.InductiveCounting.graphAccepting k State B w u

private noncomputable def modeSinkAdj {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (u v : ℕ) : Bool :=
  if v < vertexBound (k := k) B then
    Turing.InductiveCounting.graphEdge ntm B w u v
  else modeSinkTest ntm B w mode u

private noncomputable def modeConfigurationInstance {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) : STCONInstance where
  n := vertexBound (k := k) B + 1
  adj u v := modeSinkAdj ntm B w mode u.val v.val
  s := ⟨startID ntm B, (startID_lt hB).trans (Nat.lt_succ_self _)⟩
  t := ⟨vertexBound (k := k) B, Nat.lt_succ_self _⟩

private theorem modeConfigurationInstance_mem_iff {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    modeConfigurationInstance ntm B w mode hB ∈ STCON ↔
      ∃ u, Relation.ReflTransGen (Edge ntm B w) (startID ntm B) u ∧
        modeSinkTest ntm B w mode u = true := by
  let I := modeConfigurationInstance ntm B w mode hB
  have hstart : startID ntm B < vertexBound (k := k) B := startID_lt hB
  constructor
  · intro hmem
    have key : ∀ x : Fin I.n, Relation.ReflTransGen I.Adj I.s x →
        (x.val < vertexBound (k := k) B →
          Relation.ReflTransGen (Edge ntm B w) (startID ntm B) x.val) ∧
        (x.val = vertexBound (k := k) B →
          ∃ u, Relation.ReflTransGen (Edge ntm B w) (startID ntm B) u ∧
            modeSinkTest ntm B w mode u = true) := by
      intro x hx
      induction hx with
      | refl => exact ⟨fun _ => .refl, fun h => absurd h (Nat.ne_of_lt hstart)⟩
      | @tail y z _ hyz ih =>
        dsimp only [STCONInstance.Adj, I, modeConfigurationInstance, modeSinkAdj] at hyz
        split_ifs at hyz with hz
        · have hy := (lt_vertexBound_of_edgeWithSymbol (ntm := ntm) hyz).1
          exact ⟨fun _ => (ih.1 hy).tail hyz, fun h => absurd h (Nat.ne_of_lt hz)⟩
        · have hy : y.val < vertexBound (k := k) B := by
            cases mode with
            | overflow =>
              simp only [modeSinkTest, Turing.InductiveCounting.graphOverflow, overflow,
                Bool.and_eq_true] at hyz
              exact lt_vertexBound_of_valid (k := k) (State := State) hyz.1
            | accept =>
              simp only [modeSinkTest, Turing.InductiveCounting.graphAccepting, bad,
                Bool.and_eq_true] at hyz
              exact lt_vertexBound_of_valid (k := k) (State := State) hyz.1.1
          exact ⟨fun h => absurd h hz, fun _ => ⟨y.val, ih.1 hy, hyz⟩⟩
    exact (key I.t hmem).2 rfl
  · rintro ⟨u, hu, hsink⟩
    rw [mem_STCON]
    suffices h : ∃ hx : u < I.n, Relation.ReflTransGen I.Adj I.s ⟨u, hx⟩ by
      obtain ⟨_, hpath⟩ := h
      exact hpath.tail (by
        simp only [STCONInstance.Adj, I, modeConfigurationInstance, modeSinkAdj, lt_irrefl,
          ↓reduceIte]
        exact hsink)
    clear hsink
    induction hu with
    | refl => exact ⟨I.s.isLt, .refl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨_, hpath⟩ := ih
      have hz := (lt_vertexBound_of_edgeWithSymbol (ntm := ntm) hyz).2
      exact ⟨hz.trans (Nat.lt_succ_self _), hpath.tail (by
        simp only [STCONInstance.Adj, I, modeConfigurationInstance, modeSinkAdj, hz, ↓reduceIte]
        exact hyz)⟩

private theorem modeConfigurationInstance_mem_overflow_iff {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool)
    (hB : Fintype.card (Option State) + 1 < B) :
    modeConfigurationInstance ntm B w .overflow hB ∈ STCON ↔
      ¬ Turing.InductiveCounting.Closed ntm B w := by
  rw [modeConfigurationInstance_mem_iff, Turing.InductiveCounting.Closed,
    Cslib.InductiveCounting.Safe, Turing.InductiveCounting.boundedGraph_eq]
  simp only [modeSinkTest, Turing.InductiveCounting.graphOverflow, not_forall, Bool.not_eq_false,
    exists_prop]

private theorem modeConfigurationInstance_mem_accept_iff {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool)
    (hB : Fintype.card (Option State) + 1 < B)
    (hclosed : Turing.InductiveCounting.Closed ntm B w) :
    modeConfigurationInstance ntm B w .accept hB ∈ STCON ↔ ntm.Accepts w := by
  rw [modeConfigurationInstance_mem_iff,
    accepts_iff_reachable_bad ((Turing.InductiveCounting.closed_iff_fits hB).mp hclosed)]
  rfl

private def modeLayeredQueryRequest {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (a b : STCON.LayeredGraphVertex (modeConfigurationInstance ntm B w mode hB)) :
    STCON.LayeredQuery :=
  ⟨B, w.length, a.val.layer, a.val.vertex.val, b.val.layer, b.val.vertex.val, none⟩

private theorem modeLayeredCallback_runFrom {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) (w : List Bool)
    (q : STCON.LayeredQuery) (t : ℕ) :
    (modeLayeredCallback ntm mode).runFrom w (.inl q) (t + 1) =
      .inr (modeLayeredEdgeQuery ntm ⟨q.radix, q.inputLength, mode, q.fromLayer, q.fromLabel,
        q.toLayer, q.toLabel, w[STCON.layeredQueryIndex (k := k) q]?⟩) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [QueryMachine.runFrom_succ, ih]; rfl

private theorem modeLayeredCallback_first_halt {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) (w : List Bool)
    (q : STCON.LayeredQuery) :
    (∀ t < 1, (modeLayeredCallback ntm mode).halted
      ((modeLayeredCallback ntm mode).runFrom w (.inl q) t) = false) ∧
    (modeLayeredCallback ntm mode).halted
      ((modeLayeredCallback ntm mode).runFrom w (.inl q) 1) = true := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [Nat.lt_one_iff.mp ht]; rfl
  · rw [show (1 : ℕ) = 0 + 1 from rfl, modeLayeredCallback_runFrom]; rfl

private theorem modeLayeredCallback_agrees {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (a b : STCON.LayeredGraphVertex (modeConfigurationInstance ntm B w mode hB)) :
    ∃ answer, (modeLayeredCallback ntm mode).runFrom w
        (.inl (modeLayeredQueryRequest ntm B w mode hB a b)) 1 = .inr answer ∧
      (answer = true ↔ STCON.layeredRelation (modeConfigurationInstance ntm B w mode hB) a b) := by
  refine ⟨_, modeLayeredCallback_runFrom ntm mode w _ 0, ?_⟩
  let N := vertexBound (k := k) B
  have hu : a.val.vertex.val ≤ N := Nat.le_of_lt_succ a.val.vertex.isLt
  have hv : b.val.vertex.val ≤ N := Nat.le_of_lt_succ b.val.vertex.isLt
  have hvalid : valid (k := k) (State := State) B w.length N = false := by simp [valid, N]
  have he (v : ℕ) (sym : Option Bool) : edgeWithSymbol ntm B w.length N v sym = false := by
    simp [edgeWithSymbol, hvalid]
  have huLt : a.val.vertex.val < N ↔ a.val.vertex.val ≠ N := by omega
  have hvLt : b.val.vertex.val < N ↔ b.val.vertex.val ≠ N := by omega
  have hswap (u v : ℕ) : u = v ↔ v = u := eq_comm
  dsimp only [modeLayeredEdgeQuery, modeLayeredQueryRequest, STCON.layeredQueryIndex,
    STCON.layeredRelation, Relation.LayeredVertex.Step, STCONInstance.Adj,
    modeConfigurationInstance, modeSinkAdj, modeSinkTest,
    Turing.InductiveCounting.graphEdge, Turing.InductiveCounting.graphOverflow,
    Turing.InductiveCounting.graphAccepting]
  simp only [Relation.reflGen_iff, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Nat.add_sub_cancel, Fin.ext_iff, and_assoc]
  by_cases hu' : a.val.vertex.val = N <;> by_cases hv' : b.val.vertex.val = N
  · simp [hu', hv', N]
  · cases mode <;> simp [STCONInstance.Adj, hv, hu', hv', hvLt, he, N, hswap]
  · cases mode <;> simp [STCONInstance.Adj, hu, hu', hv', huLt, N, hswap]
  · simp [STCONInstance.Adj, hu, hv, hu', hv', huLt, hvLt, N, hswap]

private theorem modeLayeredCallback_states_le {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) (w : List Bool)
    (q : STCON.LayeredQuery) (t : ℕ) :
    (STCON.encLayeredCallback ((modeLayeredCallback ntm mode).runFrom w (.inl q) t)).length ≤
      (STCON.encLayeredQuery q).length + 2 := by
  cases t with
  | zero => change (STCON.encLayeredQuery q).length + 1 ≤ _; omega
  | succ t => rw [modeLayeredCallback_runFrom]; change 2 ≤ _; omega

/-! ### Section 3: Single-radix Hoza seed-scheduler correctness, clock, and state bounds -/

private theorem radixSetup_vertexCount {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let size := (radixSeedSearchSetup ntm w.length B).parameters.search.subdivision
    size.vertexCount = (((I.n - 1) + 1) * I.n) * (size.chainBound + 1) := by
  have h := subdivisionSize_vertexCount (modeConfigurationInstance ntm B w mode hB).n
    ((modeConfigurationInstance ntm B w mode hB).n - 1)
  rw [card_vertex, Nat.card_prod, Nat.card_fin, Nat.card_fin] at h
  exact h

private noncomputable def modeSubdivisionIndex {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let size := (radixSeedSearchSetup ntm w.length B).parameters.search.subdivision
    Vertex (Fin ((I.n - 1) + 1) × Fin I.n) size.chainBound ≃ Fin size.vertexCount :=
  (STCON.subdivisionIndex _ _).trans (finCongr (radixSetup_vertexCount ntm B w mode hB).symm)

private theorem modeSubdivisionIndex_val {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let size := (radixSeedSearchSetup ntm w.length B).parameters.search.subdivision
    ∀ a : Vertex (Fin ((I.n - 1) + 1) × Fin I.n) size.chainBound,
      (modeSubdivisionIndex ntm B w mode hB a).val =
        (STCON.subdivisionIndex I size.chainBound a).val :=
  fun _ => rfl

private theorem radixSetup_endpoints {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let s := radixSeedSearchSetup ntm w.length B
    let bound := s.parameters.search.subdivision.chainBound
    let index := STCON.subdivisionIndex I bound
    (s.sourceID, s.targetID) =
      ((index (root bound (STCON.layeredCoordinates I (STCON.layeredStart I)))).val,
        (index (root bound (STCON.layeredCoordinates I (STCON.layeredTarget I)))).val) := by
  let I := modeConfigurationInstance ntm B w mode hB
  let s := radixSeedSearchSetup ntm w.length B
  let bound := s.parameters.search.subdivision.chainBound
  change radixEndpointIDs (radixLayeredParameters ntm w.length B, bound) = _
  rw [STCON.subdivisionIndex_root_val, STCON.subdivisionIndex_root_val]
  change (rootID _ _, rootID _ _) = (rootID (I.s.val + I.n * 0) _,
    rootID (I.t.val + I.n * (I.n - 1)) _)
  simp only [radixLayeredParameters, I, modeConfigurationInstance, Nat.mul_zero, Nat.add_zero,
    Nat.add_sub_cancel]
  rfl

private theorem radixSetup_endpoints_lt {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let s := radixSeedSearchSetup ntm w.length B
    let n := s.parameters.search.subdivision.vertexCount
    s.sourceID < n ∧ s.targetID < n := by
  have hids := radixSetup_endpoints ntm B w mode hB
  dsimp only
  rw [radixSetup_vertexCount ntm B w mode hB, (Prod.mk.inj hids).1, (Prod.mk.inj hids).2]
  exact ⟨(STCON.subdivisionIndex _ _ _).isLt, (STCON.subdivisionIndex _ _ _).isLt⟩

private theorem radixSetup_originalCount {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    (radixSeedSearchSetup ntm w.length B).parameters.search.subdivision.originalCount =
      ((I.n - 1) + 1) * I.n :=
  Nat.mul_comm _ _

private theorem radixSetup_originalSourceID_eq {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let s := radixSeedSearchSetup ntm w.length B
    let index := STCON.subdivisionIndex I s.parameters.search.subdivision.chainBound
    ∀ position : Fin (((I.n - 1) + 1) * I.n),
      s.originalSourceID position.val = (originalRootID index position).val := by
  intro I s index position
  rw [STCON.SeedSearchSetup.originalSourceID, originalRootID, STCON.subdivisionIndex_root_val,
    Equiv.apply_symm_apply]

private theorem radixSetup_originalSourceID_lt {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (n B : ℕ) :
    let s := radixSeedSearchSetup ntm n B
    ∀ {position : ℕ}, position < s.parameters.search.subdivision.originalCount →
      s.originalSourceID position < s.parameters.search.subdivision.vertexCount := by
  intro s position hpos
  rw [STCON.SeedSearchSetup.originalSourceID, rootID]
  exact (Nat.mul_lt_mul_of_pos_left hpos (Nat.succ_pos _)).trans_eq (Nat.mul_comm _ _)

private theorem radixSetup_seedLimit {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (n B : ℕ) :
    let size := (radixSeedSearchSetup ntm n B).parameters.search
    size.seedLimit = 2 ^ size.seedWidth := rfl

private theorem modeSubdivisionLayeredCall_eq {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (a b : STCON.LayeredGraphVertex (modeConfigurationInstance ntm B w mode hB))
    (fromOffset toOffset : ℕ) (ctx : STCON.JustesenSubdivisionContext)
    (hgraph : ctx.parameters.graph = radixLayeredParameters ntm w.length B) :
    STCON.subdivisionLayeredCall (fun c : STCON.JustesenSubdivisionContext => c.parameters.graph)
      ⟨ctx,
        (finProdFinEquiv (STCON.layeredCoordinates _ a)).val,
        (finProdFinEquiv (STCON.layeredCoordinates _ b)).val, fromOffset, toOffset⟩ =
      .inl (modeLayeredQueryRequest ntm B w mode hB a b) := by
  simp only [STCON.subdivisionLayeredCall, modeLayeredQueryRequest, hgraph]
  congr 2
  · exact finProdFinEquiv_val_div _
  · exact finProdFinEquiv_val_mod _
  · exact finProdFinEquiv_val_div _
  · exact finProdFinEquiv_val_mod _

private theorem modeSubdivisionLayeredCall_vertex_eq {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (2 ^ codeLength (modeConfigurationInstance ntm B w mode hB).n
      ((modeConfigurationInstance ntm B w mode hB).n - 1)))
    (u v : Fin (radixSeedSearchSetup ntm w.length B).parameters.search.subdivision.vertexCount) :
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let size := setup.parameters.search.subdivision
    let index := modeSubdivisionIndex ntm B w mode hB
    let a := index.symm u
    let b := index.symm v
    let au := (STCON.layeredCoordinates I).symm a.vertex
    let bv := (STCON.layeredCoordinates I).symm b.vertex
    let ctx : STCON.JustesenSubdivisionContext :=
      ⟨setup.parameters, radixFieldContext k B, seed.val⟩
    let q : Query STCON.JustesenSubdivisionContext :=
      ⟨ctx, (finProdFinEquiv a.vertex).val, (finProdFinEquiv b.vertex).val,
        a.offset.val, b.offset.val⟩
    decodeFlatQuery ⟨ctx, size.chainBound, u.val, v.val⟩ = q ∧
      STCON.subdivisionLayeredCall
        (fun c : STCON.JustesenSubdivisionContext => c.parameters.graph) q =
        .inl (modeLayeredQueryRequest ntm B w mode hB au bv) := by
  intro I setup size index a b au bv ctx q
  have huval : (STCON.subdivisionIndex I size.chainBound a).val = u.val := by
    rw [← modeSubdivisionIndex_val ntm B w mode hB, Equiv.apply_symm_apply]
  have hvval : (STCON.subdivisionIndex I size.chainBound b).val = v.val := by
    rw [← modeSubdivisionIndex_val ntm B w mode hB, Equiv.apply_symm_apply]
  refine ⟨?_, ?_⟩
  · rw [← huval, ← hvval, STCON.subdivisionIndex_apply, STCON.subdivisionIndex_apply,
      decodeFlatQuery_flatIndex]
  · have h := modeSubdivisionLayeredCall_eq ntm B w mode hB au bv a.offset.val b.offset.val ctx rfl
    rwa [(STCON.layeredCoordinates I).apply_symm_apply a.vertex,
      (STCON.layeredCoordinates I).apply_symm_apply b.vertex] at h

private theorem modeWeightedSubdivisionCallback_agrees {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let size := setup.parameters.search.subdivision
    let index := modeSubdivisionIndex ntm B w mode hB
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (u v : Fin size.vertexCount),
      let ctx : STCON.JustesenSubdivisionContext :=
        ⟨setup.parameters, radixFieldContext k B, seed.val⟩
      let M := modeWeightedSubdivisionCallback ntm mode
      let start := STCON.justesenSubdivisionEdgeStart (ctx, u.val, v.val)
      (∀ t < 3, M.halted (M.runFrom w start t) = false) ∧
      ∃ answer, M.runFrom w start 3 = .inl (.inr answer) ∧
        M.halted (M.runFrom w start 3) = true ∧
        (answer = true ↔ (graph (STCON.layeredDigraph I)
          (generatedWeight ((BitString.equivFin _).symm seed)) size.chainBound).Adj
            (index.symm u) (index.symm v)) := by
  intro I setup size index seed u v ctx M start
  let a := index.symm u
  let b := index.symm v
  let au := (STCON.layeredCoordinates I).symm a.vertex
  let bv := (STCON.layeredCoordinates I).symm b.vertex
  let q : Query STCON.JustesenSubdivisionContext :=
    ⟨ctx, (finProdFinEquiv a.vertex).val, (finProdFinEquiv b.vertex).val,
      a.offset.val, b.offset.val⟩
  let weight := sourceWeight (fun c : STCON.JustesenSubdivisionContext => c.parameters.graph.width)
    STCON.JustesenSubdivisionContext.rank
    modeSubdivisionSeedWidth modeSubdivisionCodeBit
  obtain ⟨hdec, hreq⟩ := modeSubdivisionLayeredCall_vertex_eq ntm B w mode hB seed u v
  obtain ⟨edge, hrun, hedge⟩ := modeLayeredCallback_agrees ntm B w mode hB au bv
  have hwidth : modeSubdivisionSeedWidth ctx = codeLength I.n (I.n - 1) := by
    change (2 ^ codeLength I.n (I.n - 1) : ℕ).size - 1 = _
    rw [Nat.size_pow, Nat.add_sub_cancel]
  have hw : weight q = generatedWeight ((BitString.equivFin _).symm seed) a.vertex :=
    sourceWeight_eq_generatedWeight _ _ _ _ ctx seed a.vertex _ _ _ rfl rfl hwidth
      (fieldContext_indexedBit_eq a.vertex.2)
  have htime := modeLayeredCallback_first_halt ntm mode w
    (modeLayeredQueryRequest ntm B w mode hB au bv)
  rw [← hreq] at htime
  have hstartEq : start = .inl (.inl q) := by
    change flatCallbackStart ⟨ctx, size.chainBound, u.val, v.val⟩ = .inl (.inl q)
    rw [flatCallbackStart, hdec]
  rw [hstartEq]
  have hfinal : M.runFrom w (.inl (.inl q)) 3 = .inl (.inr (edgeQuery q (weight q) edge)) := by
    dsimp only [M, modeWeightedSubdivisionCallback]
    rw [callback_runFrom _ _ _ _ _ _ 1 htime.1 htime.2, hreq, hrun]
    rfl
  obtain ⟨hbefore, hafter⟩ := callback_first_halt _ _ weight (Sum.elim (fun _ => false) id)
    w q 1 htime.1 htime.2
  refine ⟨hbefore, _, hfinal, hafter, ?_⟩
  rw [hw]
  exact edgeQuery_agrees (STCON.layeredDigraph I)
    (finProdFinEquiv.toEmbedding.trans Fin.valEmbedding) _ size.chainBound ctx a b edge hedge

private noncomputable def modeSubdivisionAdjacent {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let size := (radixSeedSearchSetup ntm w.length B).parameters.search.subdivision
    Fin (2 ^ codeLength I.n (I.n - 1)) → Fin size.vertexCount → Fin size.vertexCount → Bool :=
  fun seed u v =>
    let I := modeConfigurationInstance ntm B w mode hB
    let size := (radixSeedSearchSetup ntm w.length B).parameters.search.subdivision
    let index := modeSubdivisionIndex ntm B w mode hB
    let G := graph (STCON.layeredDigraph I) (generatedWeight ((BitString.equivFin _).symm seed))
      size.chainBound
    @decide (G.Adj (index.symm u) (index.symm v)) (Classical.propDecidable _)

private theorem modeSubdivisionEdge_halts_and_agrees {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let size := setup.parameters.search.subdivision
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (u v : Fin size.vertexCount),
      let ctx : STCON.JustesenSubdivisionContext :=
        ⟨setup.parameters, radixFieldContext k B, seed.val⟩
      let M := modeWeightedSubdivisionCallback ntm mode
      let final := M.runFrom w (STCON.justesenSubdivisionEdgeStart (ctx, u.val, v.val)) 3
      M.halted final = true ∧
        callbackVerdict final = modeSubdivisionAdjacent ntm B w mode hB seed u v := by
  intro I setup size seed u v ctx M final
  obtain ⟨_, answer, hrun, hhalt, hadj⟩ :=
    modeWeightedSubdivisionCallback_agrees ntm B w mode hB seed u v
  refine ⟨hhalt, Bool.eq_iff_iff.mpr ?_⟩
  have hv : callbackVerdict final = answer := by
    change callbackVerdict (M.runFrom w _ 3) = answer
    rw [hrun]; rfl
  simpa only [hv, modeSubdivisionAdjacent, decide_eq_true_eq] using hadj

/-! #### Bit-length bounds for round `j` -/

private theorem length_encNat_vertexBound_roundRadix {k : ℕ} {State : Type} [Fintype State]
    (n j : ℕ) :
    (encNat (vertexBound (k := k) (roundRadix State n j))).length ≤
      cN k State * (j + Nat.log2 n + 1) := by
  rw [length_encNat_eq_size]
  have h := vertexWidth_roundRadix_le k State n j
  rw [vertexWidth] at h
  have hb : 1 ≤ j + Nat.log2 n + 1 := Nat.succ_le_succ (Nat.zero_le _)
  dsimp only [cN]
  have h1 : 2 * j + Nat.log2 n + Fintype.card (Option State) + 4 ≤
      (Fintype.card (Option State) + 6) * (j + Nat.log2 n + 1) := by
    nlinarith
  have h2 := Nat.mul_le_mul_left (Fintype.card (Register k)) h1
  nlinarith

private theorem length_radix_setup_of_lp {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ)
    (hLP : (STCON.encLayeredParameters
      (radixLayeredParameters ntm w.length (roundRadix State w.length j))).length ≤
        cLP k State * (j + Nat.log2 w.length + 1)) :
    (STCON.encSeedSearchSetup
      (radixSeedSearchSetup ntm w.length (roundRadix State w.length j))).length ≤
      cSetup k State * (j + Nat.log2 w.length + 1) := by
  let B := roundRadix State w.length j
  let b := j + Nat.log2 w.length + 1
  let lp := radixLayeredParameters ntm w.length B
  let sp := STCON.seedSearchParameters lp
  change (STCON.encLayeredParameters lp).length ≤ cLP k State * b at hLP
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hSP : (STCON.encSeedSearchParameters sp).length ≤ cSP k State * b := by
    have h1 := Classical.choose_spec STCON.seedSearchParameters_inSpace.length_le lp
    have h2 : (STCON.encLayeredParameters lp).length + 1 ≤ (cLP k State + 1) * b := by
      linarith only [hLP, hb]
    simpa only [cSP, Nat.mul_assoc] using h1.trans (Nat.mul_le_mul_left coeffSeedSearchParams h2)
  have hchain : (encNat sp.search.subdivision.chainBound).length ≤
      (STCON.encSeedSearchParameters sp).length :=
    (encSubdivisionSize_chainBound_length_le _).trans
      ((encSeedSearchSize_subdivision_length_le _).trans
        (STCON.encSeedSearchParameters_search_length_le _))
  have hEP : (encProd encNat encNat (radixEndpointIDs
      (lp, sp.search.subdivision.chainBound))).length ≤ cEP k State * b := by
    have h1 := Classical.choose_spec radixEndpointIDs_inSpace.length_le
      (lp, sp.search.subdivision.chainBound)
    have h2 : (encProd STCON.encLayeredParameters encNat
        (lp, sp.search.subdivision.chainBound)).length + 1 ≤
        (2 * cLP k State + cSP k State + 4) * b := by
      simp only [length_encProd]
      linarith only [hLP, hchain, hSP, hb]
    simpa only [cEP, Nat.mul_assoc] using h1.trans (Nat.mul_le_mul_left coeffEndpointIDs h2)
  have hfst : (encNat (radixEndpointIDs (lp, sp.search.subdivision.chainBound)).fst).length ≤
      cEP k State * b := by rw [length_encProd] at hEP; omega
  have hsnd : (encNat (radixEndpointIDs (lp, sp.search.subdivision.chainBound)).snd).length ≤
      cEP k State * b := by rw [length_encProd] at hEP; omega
  have h1 : (STCON.encSeedSearchSetup (radixSeedSearchSetup ntm w.length B)).length ≤
      2 * (STCON.encSeedSearchParameters sp).length +
        2 * (encNat (radixEndpointIDs (lp, sp.search.subdivision.chainBound)).fst).length +
        (encNat (radixEndpointIDs (lp, sp.search.subdivision.chainBound)).snd).length + 4 := by
    simp only [STCON.encSeedSearchSetup_apply, STCON.encSeedSearchSetupFields,
      radixSeedSearchSetup, radixSetupOfParameters, length_encProd]
    change 2 * (STCON.encSeedSearchParameters sp).length + 1 +
      (2 * (encNat (radixEndpointIDs (lp, sp.search.subdivision.chainBound)).fst).length + 1 +
        (encNat (radixEndpointIDs (lp, sp.search.subdivision.chainBound)).snd).length) ≤ _
    omega
  change (STCON.encSeedSearchSetup (radixSeedSearchSetup ntm w.length B)).length ≤
    cSetup k State * b
  dsimp only [cSetup]
  linarith only [h1, hSP, hfst, hsnd, hb]

private theorem length_radix_components {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) :
    let B := roundRadix State w.length j
    let b := j + Nat.log2 w.length + 1
    let N := vertexBound (k := k) B
    let lp := radixLayeredParameters ntm w.length B
    let setup := radixSeedSearchSetup ntm w.length B
    let field := radixFieldContext k B
    (encNat N).length ≤ cN k State * b ∧
    (encNat B).length ≤ cN k State * b ∧
    (encNat w.length).length ≤ cN k State * b ∧
    (STCON.encLayeredParameters lp).length ≤ cLP k State * b ∧
    (STCON.encSeedSearchSetup setup).length ≤ cSetup k State * b ∧
    (encFieldContext field).length ≤ cField k State * b := by
  intro B b N lp setup field
  have hcard : 0 < Fintype.card (Register k) := Fintype.card_pos_iff.mpr ⟨.inputPos⟩
  have hN : (encNat N).length ≤ cN k State * b := length_encNat_vertexBound_roundRadix w.length j
  have hBlen : (encNat B).length ≤ cN k State * b :=
    (length_encNat_mono (Nat.le_self_pow (Nat.ne_of_gt hcard) _)).trans hN
  have hwlen : (encNat w.length).length ≤ cN k State * b :=
    (length_encNat_mono ((Nat.le_add_right w.length 2).trans
      ((le_startRadix w.length).trans (startRadix_le_roundRadix _ _)))).trans hBlen
  have hsLen : (encNat (startID ntm B)).length ≤ cN k State * b :=
    (length_encNat_mono (startID_lt (card_lt_roundRadix w.length j)).le).trans hN
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hWlen : (encNat (N + 1)).length ≤ cN k State * b + 2 := by
    have hadd := length_encNat_add_le_add N 1
    simp only [show (encNat 1).length = 1 from rfl] at hadd
    omega
  have hLP : (STCON.encLayeredParameters lp).length ≤ cLP k State * b := by
    have h1 : (STCON.encLayeredParameters lp).length ≤
        2 * (encNat w.length).length + 2 * (encNat B).length + 2 * (encNat (N + 1)).length +
          (encNat (startID ntm B)).length + 6 := by
      simp only [STCON.encLayeredParameters_apply, STCON.encLayeredParametersFields, lp,
        radixLayeredParameters, length_encProd, N]
      omega
    dsimp only [cLP]
    linarith only [h1, hwlen, hBlen, hWlen, hsLen, hb]
  have hField : (encFieldContext field).length ≤ cField k State * b := by
    have h1 := Classical.choose_spec Cslib.Code.JustesenFamily.fieldContext_inSpace.length_le
      (N + 1, N)
    have h2 : (encProd encNat encNat (N + 1, N)).length + 1 ≤ (4 * cN k State + 8) * b := by
      simp only [length_encProd]
      linarith only [hWlen, hN, hb]
    dsimp only [field, radixFieldContext]
    simpa only [cField, Nat.mul_assoc] using h1.trans (Nat.mul_le_mul_left coeffFieldContext h2)
  exact ⟨hN, hBlen, hwlen, hLP, length_radix_setup_of_lp ntm w j hLP, hField⟩

private theorem length_radixSubdivision_vertexCount_le {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) :
    (encNat (radixSeedSearchSetup ntm w.length
      (roundRadix State w.length j)).parameters.search.subdivision.vertexCount).length ≤
      cSetup k State * (j + Nat.log2 w.length + 1) :=
  ((encSubdivisionSize_vertexCount_length_le _).trans
    (STCON.encSeedSearchSetup_subdivision_length_le _)).trans
    (length_radix_components ntm w j).2.2.2.2.1

private theorem length_radixSubdivisionContext {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j rank : ℕ)
    (hrank : let setup := radixSeedSearchSetup ntm w.length (roundRadix State w.length j)
      rank < setup.parameters.search.seedLimit) :
    let B := roundRadix State w.length j
    let setup := radixSeedSearchSetup ntm w.length B
    let ctx : STCON.JustesenSubdivisionContext := ⟨setup.parameters, radixFieldContext k B, rank⟩
    (STCON.encJustesenSubdivisionContext ctx).length ≤
      cCtx k State * (j + Nat.log2 w.length + 1) := by
  intro B setup ctx
  have ⟨_, _, _, _, hSetup, hField⟩ := length_radix_components ntm w j
  have hp : (STCON.encSeedSearchParameters setup.parameters).length ≤
      (STCON.encSeedSearchSetup setup).length :=
    STCON.encSeedSearchSetup_parameters_length_le setup
  have hr : (encNat rank).length ≤ (STCON.encSeedSearchSetup setup).length :=
    (length_encNat_mono hrank.le).trans
      ((encSeedSearchSize_seedLimit_length_le _).trans
        ((STCON.encSeedSearchParameters_search_length_le _).trans hp))
  have hb : 1 ≤ j + Nat.log2 w.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
  simp only [ctx, STCON.encJustesenSubdivisionContext_apply,
    STCON.encJustesenSubdivisionContextFields, length_encProd]
  dsimp only [cCtx]
  nlinarith

private theorem length_decodeFlatQuery_radix_le {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    let B := roundRadix State w.length j
    let hB := card_lt_roundRadix (State := State) w.length j
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let size := setup.parameters.search.subdivision
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (u v : Fin size.vertexCount),
      let ctx : STCON.JustesenSubdivisionContext :=
        ⟨setup.parameters, radixFieldContext k B, seed.val⟩
      let flat : FlatQuery STCON.JustesenSubdivisionContext := ⟨ctx, size.chainBound, u.val, v.val⟩
      (encQuery STCON.encJustesenSubdivisionContext (decodeFlatQuery flat)).length ≤
        (coeffDecodeFlatQuery + 1) * (5 * cSetup k State + 2 * cCtx k State + 12) *
          (j + Nat.log2 w.length + 1) := by
  intro B hB I setup size seed u v ctx flat
  let b := j + Nat.log2 w.length + 1
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hSetup := (length_radix_components ntm w j).2.2.2.2.1
  have hctx : (STCON.encJustesenSubdivisionContext ctx).length ≤ cCtx k State * b :=
    length_radixSubdivisionContext ntm w j seed.val seed.isLt
  have hn := length_radixSubdivision_vertexCount_le ntm w j
  have hcbLen : (encNat size.chainBound).length ≤ cSetup k State * b :=
    ((encSubdivisionSize_chainBound_length_le size).trans
      (STCON.encSeedSearchSetup_subdivision_length_le setup)).trans hSetup
  have huLen : (encNat u.val).length ≤ cSetup k State * b := (length_encNat_mono u.isLt.le).trans hn
  have hvLen : (encNat v.val).length ≤ cSetup k State * b := (length_encNat_mono v.isLt.le).trans hn
  have hflatLen : (encFlatQuery STCON.encJustesenSubdivisionContext flat).length + 1 ≤
      (5 * cSetup k State + 2 * cCtx k State + 12) * b := by
    have h1 : (encFlatQuery STCON.encJustesenSubdivisionContext flat).length ≤
        2 * (STCON.encJustesenSubdivisionContext ctx).length +
        2 * (encNat size.chainBound).length + 2 * (encNat u.val).length +
        (encNat v.val).length + 6 := by
      simp only [encFlatQuery_apply, encFlatQueryFields, flat, length_encProd]
      omega
    linarith only [h1, hctx, hcbLen, huLen, hvLen, hb]
  have hdecSpec := Classical.choose_spec
    (QueryMachine.Subdivision.decodeFlatQuery_inSpace
      STCON.encJustesenSubdivisionContext).length_le flat
  rw [Nat.mul_assoc]
  exact (hdecSpec.trans (Nat.mul_le_mul_left coeffDecodeFlatQuery hflatLen)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ coeffDecodeFlatQuery))

private theorem modeSubdivisionEdge_states_le {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    let B := roundRadix State w.length j
    let hB := card_lt_roundRadix (State := State) w.length j
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let size := setup.parameters.search.subdivision
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (u v : Fin size.vertexCount),
      let ctx : STCON.JustesenSubdivisionContext :=
        ⟨setup.parameters, radixFieldContext k B, seed.val⟩
      let M := modeWeightedSubdivisionCallback ntm mode
      let start := STCON.justesenSubdivisionEdgeStart (ctx, u.val, v.val)
      ∀ t ≤ 3, (STCON.encJustesenSubdivisionState (M.runFrom w start t)).length ≤
        cEdgeRaw k State * (j + Nat.log2 w.length + 1) := by
  intro B hB I setup size seed u v ctx M start t ht
  let b := j + Nat.log2 w.length + 1
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have ⟨hN, hBlen, hwlen, _, _, _⟩ := length_radix_components ntm w j
  change (encNat (vertexBound (k := k) B)).length ≤ cN k State * b at hN
  change (encNat B).length ≤ cN k State * b at hBlen
  change (encNat w.length).length ≤ cN k State * b at hwlen
  let index := modeSubdivisionIndex ntm B w mode hB
  let au := (STCON.layeredCoordinates I).symm (index.symm u).vertex
  let bu := (STCON.layeredCoordinates I).symm (index.symm v).vertex
  let req := modeLayeredQueryRequest ntm B w mode hB au bu
  let flat : FlatQuery STCON.JustesenSubdivisionContext := ⟨ctx, size.chainBound, u.val, v.val⟩
  obtain ⟨hdec, hreqBase⟩ := modeSubdivisionLayeredCall_vertex_eq ntm B w mode hB seed u v
  have hreqEq : STCON.subdivisionLayeredCall
      (fun c : STCON.JustesenSubdivisionContext => c.parameters.graph)
      (decodeFlatQuery flat) = .inl req := by rwa [hdec]
  have htime := modeLayeredCallback_first_halt ntm mode w req
  have hcb (i : ℕ) : (STCON.encLayeredCallback
      ((modeLayeredCallback ntm mode).runFrom w (.inl req) i)).length ≤
      12 * (cN k State * b) + 16 := by
    refine (modeLayeredCallback_states_le ntm mode w req i).trans ?_
    have hL (m : ℕ) (hm : m ≤ vertexBound (k := k) B) :
        (encNat m).length ≤ cN k State * b := (length_encNat_mono hm).trans hN
    have hqlen : (STCON.encLayeredQuery req).length ≤ 12 * (cN k State * b) + 14 := by
      have h1 : (STCON.encLayeredQuery req).length ≤
          2 * (encNat B).length + 2 * (encNat w.length).length +
          2 * (encNat au.val.layer).length + 2 * (encNat au.val.vertex.val).length +
          2 * (encNat bu.val.layer).length + 2 * (encNat bu.val.vertex.val).length + 14 := by
        simp only [STCON.encLayeredQuery_apply, STCON.encLayeredQueryFields, req,
          modeLayeredQueryRequest, length_encProd, encOption_none, List.length_nil]
        omega
      have := hL _ au.property
      have := hL _ (Nat.le_of_lt_succ au.val.vertex.isLt)
      have := hL _ bu.property
      have := hL _ (Nat.le_of_lt_succ bu.val.vertex.isLt)
      omega
    omega
  rw [← hreqEq] at htime hcb
  have hst := QueryMachine.Subdivision.callback_states_le STCON.encJustesenSubdivisionContext
    STCON.encLayeredCallback (modeLayeredCallback ntm mode)
    (STCON.subdivisionLayeredCall (fun c : STCON.JustesenSubdivisionContext => c.parameters.graph))
    (sourceWeight (fun c : STCON.JustesenSubdivisionContext => c.parameters.graph.width)
      STCON.JustesenSubdivisionContext.rank
      modeSubdivisionSeedWidth modeSubdivisionCodeBit)
    (Sum.elim (fun _ => false) id) w (decodeFlatQuery flat) 1 _ _
    htime.1 htime.2 le_rfl (fun i _ => hcb i) t ht
  have hdecLen := length_decodeFlatQuery_radix_le ntm w j mode seed u v
  change (encQuery STCON.encJustesenSubdivisionContext (decodeFlatQuery flat)).length ≤
    (coeffDecodeFlatQuery + 1) * (5 * cSetup k State + 2 * cCtx k State + 12) * b at hdecLen
  have h24 : 22 ≤ 24 * b := by omega
  calc
    (STCON.encJustesenSubdivisionState (M.runFrom w start t)).length
      ≤ 2 * (encQuery STCON.encJustesenSubdivisionContext (decodeFlatQuery flat)).length +
          (12 * (cN k State * b) + 16) + 6 := hst
    _ ≤ 2 * ((coeffDecodeFlatQuery + 1) * (5 * cSetup k State + 2 * cCtx k State + 12) * b) +
          12 * (cN k State * b) + 24 * b := by linarith only [hdecLen, h24]
    _ = cEdgeRaw k State * b := by dsimp only [cEdgeRaw]; ring

/-! #### Single-radix double-counting & seed-scheduler chain -/

private theorem modeSubdivisionEdge_choice_firstHalting_iff {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let size := setup.parameters.search.subdivision
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (u v : Fin size.vertexCount)
      (bits : List Bool),
      let ctx : STCON.JustesenSubdivisionContext :=
        ⟨setup.parameters, radixFieldContext k B, seed.val⟩
      let entry := some (STCON.justesenSubdivisionEdgeStart (ctx, u.val, v.val))
      let M := (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice
      M.FirstHalting w bits entry ∧ (M.replay w bits entry).isSome ↔
        bits = [false, false, false] := by
  intro I setup size seed u v bits ctx entry M
  obtain ⟨hbefore, _, _, hhalt, _⟩ :=
    modeWeightedSubdivisionCallback_agrees ntm B w mode hB seed u v
  exact (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice_firstHalting_iff
    w _ 3 hbefore hhalt bits

private theorem modeSubdivisionEdge_readReply_iff {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let size := setup.parameters.search.subdivision
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (u v : Fin size.vertexCount)
      (bits rest : List Bool) (hit : Bool),
      let ctx : STCON.JustesenSubdivisionContext :=
        ⟨setup.parameters, radixFieldContext k B, seed.val⟩
      let entry := some (STCON.justesenSubdivisionEdgeStart (ctx, u.val, v.val))
      let M := (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice
      M.readReply (Option.map callbackVerdict) w entry bits = some (hit, rest) ↔
        bits = [false, false, false, false] ++ rest ∧
          hit = modeSubdivisionAdjacent ntm B w mode hB seed u v := by
  intro I setup size seed u v bits rest hit ctx entry M
  let D := modeWeightedSubdivisionCallback ntm mode
  let start := STCON.justesenSubdivisionEdgeStart (ctx, u.val, v.val)
  have hcall := modeSubdivisionEdge_halts_and_agrees ntm B w mode hB seed u v
  have hcanonical : M.replay w [false, false, false] entry = some (D.runFrom w start 3) :=
    D.withRejectingChoice_replay_false w start 3
  rw [M.readReply_iff]
  constructor
  · rintro ⟨callBits, hbits, hfirst, hret⟩
    have hsome : (M.replay w callBits entry).isSome := by
      simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome hret
    obtain rfl := (modeSubdivisionEdge_choice_firstHalting_iff
      ntm B w mode hB seed u v callBits).mp ⟨hfirst, hsome⟩
    rw [hcanonical] at hret
    exact ⟨hbits, (Option.some.inj hret).symm.trans hcall.2⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨[false, false, false], rfl, ((modeSubdivisionEdge_choice_firstHalting_iff
      ntm B w mode hB seed u v [false, false, false]).mpr rfl).1, ?_⟩
    rw [hcanonical]
    exact congrArg some hcall.2

private theorem modeSubdivisionEdge_choice_bounds {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    let B := roundRadix State w.length j
    let hB := card_lt_roundRadix (State := State) w.length j
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let size := setup.parameters.search.subdivision
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (u v : Fin size.vertexCount),
      let ctx : STCON.JustesenSubdivisionContext :=
        ⟨setup.parameters, radixFieldContext k B, seed.val⟩
      let start := some (STCON.justesenSubdivisionEdgeStart (ctx, u.val, v.val))
      let M := (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice
      M.HaltsFrom w start 3 ∧ ∀ bits,
        (encOption STCON.encJustesenSubdivisionState (M.replay w bits start)).length ≤
          cEdge k State * (j + Nat.log2 w.length + 1) := by
  intro B hB I setup size seed u v ctx start M
  let D := modeWeightedSubdivisionCallback ntm mode
  let s0 := STCON.justesenSubdivisionEdgeStart (ctx, u.val, v.val)
  have hhalt := (modeSubdivisionEdge_halts_and_agrees ntm B w mode hB seed u v).1
  have hstate := modeSubdivisionEdge_states_le ntm w j mode seed u v
  have hclock : M.HaltsFrom w (some s0) 3 := fun bits hlen => by
    rcases D.withRejectingChoice_replay_eq_none_or_runFrom w s0 bits with hr | hr
    · rw [hr]; rfl
    · rw [hr, hlen]; exact hhalt
  refine ⟨hclock, fun bits => ?_⟩
  rw [show M.replay w bits start = M.replay w (bits.take 3) (some s0) from
    ((M.withInit (some s0)).run_take_of_haltsWithin w hclock bits).symm]
  rcases D.withRejectingChoice_replay_eq_none_or_runFrom w s0 (bits.take 3) with hr | hr
  · rw [hr, encOption_none]
    exact Nat.zero_le _
  · rw [hr, encOption_some, List.length_cons]
    have hbound := hstate _ (List.length_take .. ▸ Nat.min_le_left 3 bits.length)
    have hb : 1 ≤ j + Nat.log2 w.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
    dsimp only [cEdge]
    nlinarith only [hbound, hb]

private theorem modeSourceMembershipMachine_withInit {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (ctx : STCON.JustesenSubdivisionContext) (params : MembershipTally.Context) :
    (modeSourceMembershipMachine ntm mode).withInit (MembershipTally.retainedInitial ctx params) =
      modeMembershipTally ntm mode ctx params :=
  MembershipTally.retainedMachine_withInit (modeWeightedSubdivisionCallback ntm mode)
    (fun c u v => STCON.justesenSubdivisionEdgeStart (c, u, v)) callbackVerdict 3
    dummyWalkInitial dummySubdivisionContext ⟨0, 0, 0, 0, ⟨0, 0⟩⟩ params ctx

private theorem modeMembershipTally_firstHalting_iff {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let size := setup.parameters.search.subdivision
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (source target : Fin size.vertexCount)
      (radius : ℕ) (expected : Tally) (bits : List Bool) (hit : Bool),
      let ctx : STCON.JustesenSubdivisionContext :=
        ⟨setup.parameters, radixFieldContext k B, seed.val⟩
      let M := modeMembershipTally ntm mode ctx
        ⟨size.vertexCount, source.val, target.val, radius, expected⟩
      M.FirstHalting w bits M.init ∧ MembershipTally.retainedReply (M.run w bits) = some hit ↔
        ∃! branch, bits = MembershipTally.selectors (BoundedWalk.selectors 3) branch ∧
          Scan.run (modeSubdivisionAdjacent ntm B w mode hB seed)
            source target radius expected branch = some hit := by
  intro I setup size seed source target radius expected bits hit ctx M
  have hcall := modeSubdivisionEdge_halts_and_agrees ntm B w mode hB seed
  exact (MembershipTally.retainedMachine_firstHalting_reply_iff
      (modeWeightedSubdivisionCallback ntm mode)
      (fun c u v => STCON.justesenSubdivisionEdgeStart (c, u, v)) callbackVerdict 3
      dummyWalkInitial ctx ⟨size.vertexCount, source.val, target.val, radius, expected⟩
      w bits hit).trans
    (MembershipTally.withRuntimeWalk_firstHalting_iff
      (modeWeightedSubdivisionCallback ntm mode)
      (fun c u v => STCON.justesenSubdivisionEdgeStart (c, u, v)) callbackVerdict 3
      dummyWalkInitial ctx w (modeSubdivisionAdjacent ntm B w mode hB seed)
      source target radius expected (fun u v => (hcall u v).1) (fun u v => (hcall u v).2) bits hit)

private theorem modeMembershipTally_existsUnique_firstHalting {k : ℕ} {State : Type}
    [Fintype State] (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let size := setup.parameters.search.subdivision
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (source target : Fin size.vertexCount)
      (radius : ℕ),
      let adjacent := modeSubdivisionAdjacent ntm B w mode hB seed
      let edge := fun u v => adjacent u v = true
      (∃! transcript, Passes edge source radius transcript) →
      let ctx : STCON.JustesenSubdivisionContext :=
        ⟨setup.parameters, radixFieldContext k B, seed.val⟩
      let M := modeMembershipTally ntm mode ctx
        ⟨size.vertexCount, source.val, target.val, radius, expected edge source radius⟩
      ∃! bits, M.FirstHalting w bits M.init ∧
        (MembershipTally.retainedReply (M.run w bits)).isSome := by
  intro I setup size seed source target radius adjacent edge hpass ctx M
  have hcall := modeSubdivisionEdge_halts_and_agrees ntm B w mode hB seed
  exact MembershipTally.retainedMachine_existsUnique_firstHalting
    (modeWeightedSubdivisionCallback ntm mode)
    (fun c u v => STCON.justesenSubdivisionEdgeStart (c, u, v)) callbackVerdict 3
    dummyWalkInitial ctx w adjacent source target radius
    (fun u v => (hcall u v).1) (fun u v => (hcall u v).2) hpass

private theorem modeMembershipTally_readReply_correct {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let size := setup.parameters.search.subdivision
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (source target : Fin size.vertexCount)
      (radius : ℕ) (bits : List Bool) (hit : Bool) (suffix : List Bool),
      let adjacent := modeSubdivisionAdjacent ntm B w mode hB seed
      let edge := fun u v => adjacent u v = true
      let adjCtx : STCON.JustesenSubdivisionContext :=
        ⟨setup.parameters, radixFieldContext k B, seed.val⟩
      let rctx : SourceRound.Context :=
        ⟨size.vertexCount, source.val, radius, expected edge source radius⟩
      let entry := STCON.justesenRoundMembershipStart adjCtx rctx target.val
      (modeSourceMembershipMachine ntm mode).readReply MembershipTally.retainedReply
        w entry bits = some (hit, suffix) →
      (hit ↔ target ∈ Relation.reachableWithin edge source radius) := by
  intro I setup size seed source target radius bits hit suffix adjacent edge adjCtx rctx entry hr
  rw [NondeterministicQueryMachine.readReply_iff] at hr
  obtain ⟨callBits, _, hfirst, hret⟩ := hr
  let M := modeSourceMembershipMachine ntm mode
  have hmt : (M.withInit entry).FirstHalting w callBits (M.withInit entry).init ∧
      MembershipTally.retainedReply ((M.withInit entry).run w callBits) = some hit :=
    ⟨hfirst, hret⟩
  dsimp only [M, entry, STCON.justesenRoundMembershipStart, rctx] at hmt
  rw [modeSourceMembershipMachine_withInit] at hmt
  obtain ⟨branch, ⟨_, hscan⟩, _⟩ :=
    (modeMembershipTally_firstHalting_iff ntm B w mode hB seed source target radius
      (expected edge source radius) callBits hit).mp hmt
  exact Scan.hit_iff_reachable adjacent source target radius branch hit (by
    rw [Scan.runM_replay]; exact hscan)

private theorem modeMembershipTally_bounds {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    let B := roundRadix State w.length j
    let hB := card_lt_roundRadix (State := State) w.length j
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let size := setup.parameters.search.subdivision
    let subN := size.vertexCount
    let walkClock := subN * (subN.size + 6) + (subN.size + 2)
    let tallyClock := subN * (walkClock + 2) + 1
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (source target : Fin subN)
      (radius : ℕ) (expected : Tally),
      radius ≤ subN → expected.count ≤ 1 + subN * subN →
      expected.lengthSum ≤ subN * subN * subN →
      let ctx : STCON.JustesenSubdivisionContext :=
        ⟨setup.parameters, radixFieldContext k B, seed.val⟩
      let params : MembershipTally.Context := ⟨subN, source.val, target.val, radius, expected⟩
      let M := modeMembershipTally ntm mode ctx params
      M.HaltsWithin w tallyClock ∧
        ∀ bits, (MembershipTally.encRetainedState STCON.encJustesenSubdivisionContext
          STCON.encJustesenSubdivisionState (M.run w bits)).length ≤
            cTally k State * (j + Nat.log2 w.length + 1) := by
  intro B hB I setup size subN walkClock tallyClock seed source target radius expected
    hr hc hs ctx params M
  let b := j + Nat.log2 w.length + 1
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hctx : (STCON.encJustesenSubdivisionContext ctx).length ≤ cCtx k State * b :=
    length_radixSubdivisionContext ntm w j seed.val seed.isLt
  have hn : (encNat subN).length ≤ cSetup k State * b :=
    length_radixSubdivision_vertexCount_le ntm w j
  refine ⟨?_, fun bits => ?_⟩
  · refine NondeterministicQueryMachine.HaltsWithin.mono _ _
      (MembershipTally.retainedMachine_haltsWithin (modeWeightedSubdivisionCallback ntm mode)
        (fun c u v => STCON.justesenSubdivisionEdgeStart (c, u, v)) callbackVerdict 3
        dummyWalkInitial ctx params source.isLt w) ?_
    simp only [MembershipTally.runtimeWalkClock, params, tallyClock, walkClock,
      Nat.add_assoc, Nat.reduceAdd]
    gcongr
  · have hcallee (u v : Fin subN) (t : ℕ) (ht : t ≤ 3) :
        (STCON.encJustesenSubdivisionState
          ((modeWeightedSubdivisionCallback ntm mode).runFrom w
            (STCON.justesenSubdivisionEdgeStart (ctx, u.val, v.val)) t)).length ≤
          cEdgeRaw k State * b :=
      modeSubdivisionEdge_states_le ntm w j mode seed u v t ht
    refine (MembershipTally.retainedMachine_length_run_le
      (modeWeightedSubdivisionCallback ntm mode)
      (fun c u v => STCON.justesenSubdivisionEdgeStart (c, u, v)) callbackVerdict 3
      dummyWalkInitial ctx STCON.encJustesenSubdivisionContext STCON.encJustesenSubdivisionState
      params source.isLt w (cEdgeRaw k State * b) hcallee bits).trans ?_
    have hwidth : Nat.log2 subN.size ≤ (encNat subN).length :=
      length_encNat_eq_size _ ▸ Nat.log2_le_self _
    have hradLen : (encNat radius).length ≤ (encNat subN).length := length_encNat_mono hr
    have hW : BoundedWalk.Runtime.stateBound subN radius 3
        (STCON.encJustesenSubdivisionContext ctx).length (cEdgeRaw k State * b) ≤
        cWalk k State * b + cEdgeRaw k State * b := by
      simp only [BoundedWalk.Runtime.stateBound, show (encNat 3).length = 2 from rfl]
      dsimp only [cWalk]
      nlinarith
    have hparams : (MembershipTally.encContext params).length ≤ 15 * (encNat subN).length + 9 := by
      have hsrc := length_encNat_mono source.isLt.le
      have htgt := length_encNat_mono target.isLt.le
      have ⟨hcount, hsum⟩ := length_encTally_fields_le_of_caps le_rfl hc hs
      simp only [params, MembershipTally.encContext_apply, MembershipTally.encContextFields,
        encTally_apply, encTallyFields, length_encProd]
      linarith only [hsrc, htgt, hradLen, hcount, hsum]
    have hlogN : Nat.log2 subN ≤ (encNat subN).length :=
      (Nat.log2_le_size _).trans_eq (length_encNat_eq_size _).symm
    have hlogSum : Nat.log2 (subN * radius) ≤ 2 * (encNat subN).length := by
      have hlen := length_encNat_mul_le subN radius
      have hlog := (Nat.log2_le_size (subN * radius)).trans_eq (length_encNat_eq_size _).symm
      omega
    simp only [MembershipTally.retainedStateBound, MembershipTally.runtimeWalkStateBound,
      MembershipTally.stateBound]
    change 2 * (STCON.encJustesenSubdivisionContext ctx).length + 1 +
      (4 * (MembershipTally.encContext params).length + 12 * (Nat.log2 subN + 1) +
        4 * (Nat.log2 (subN * radius) + 1) +
        BoundedWalk.Runtime.stateBound subN radius 3
          (STCON.encJustesenSubdivisionContext ctx).length (cEdgeRaw k State * b) + 15) ≤
      cTally k State * b
    dsimp only [cTally]
    nlinarith

private theorem modeRoundCallback_readReply {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (adjacency : STCON.JustesenSubdivisionContext)
    (ctx : SourceRound.Context) (request : SourceRound.Request) (input bits : List Bool) :
    (modeRoundCallback ntm mode).readReply STCON.justesenRoundCallbackReply input
      (STCON.justesenRoundCallbackStart adjacency ctx request) bits =
      match request with
      | .edge u v => (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice.readReply
          (Option.map callbackVerdict) input
          (some (STCON.justesenSubdivisionEdgeStart (adjacency, u, v))) bits
      | .member v => (modeSourceMembershipMachine ntm mode).readReply
          MembershipTally.retainedReply input
          (STCON.justesenRoundMembershipStart adjacency ctx v) bits := by
  cases request <;> apply Option.ext <;> rintro ⟨hit, suffix⟩ <;>
    simp only [STCON.justesenRoundCallbackStart, modeRoundCallback,
      NondeterministicQueryMachine.readReply_iff,
      NondeterministicQueryMachine.firstHalting_dispatch_inl,
      NondeterministicQueryMachine.firstHalting_dispatch_inr,
      NondeterministicQueryMachine.replay_dispatch, Sum.map_inl, Sum.map_inr,
      STCON.justesenRoundCallbackReply, Sum.elim_inl, Sum.elim_inr]

private theorem modeRoundCallback_existsUnique_firstHalting {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let n := setup.parameters.search.subdivision.vertexCount
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (source : Fin n) (radius : ℕ),
      let adjacent := modeSubdivisionAdjacent ntm B w mode hB seed
      let edge := fun u v => adjacent u v = true
      (∃! transcript, Passes edge source radius transcript) →
      let adjacency : STCON.JustesenSubdivisionContext :=
        ⟨setup.parameters, radixFieldContext k B, seed.val⟩
      let ctx : SourceRound.Context := ⟨n, source.val, radius, expected edge source radius⟩
      let M := modeRoundCallback ntm mode
      ∀ req : SourceRound.Request, req.InRange n →
        let entry := STCON.justesenRoundCallbackStart adjacency ctx req
        ∃! bits, M.FirstHalting w bits entry ∧
          (STCON.justesenRoundCallbackReply (M.replay w bits entry)).isSome := by
  intro I setup n seed source radius adjacent edge hpass adjacency ctx M req hr entry
  cases req with
  | edge u v =>
    obtain ⟨hu, hv⟩ := hr
    simp only [M, entry, modeRoundCallback, STCON.justesenRoundCallbackStart,
      NondeterministicQueryMachine.firstHalting_dispatch_inl,
      NondeterministicQueryMachine.replay_dispatch, Sum.map_inl,
      STCON.justesenRoundCallbackReply, Sum.elim_inl, Option.isSome_map]
    have hspec := modeSubdivisionEdge_choice_firstHalting_iff ntm B w mode hB
      seed ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨[false, false, false], (hspec _).mpr rfl, fun bits h => (hspec bits).mp h⟩
  | member v =>
    simp only [M, entry, modeRoundCallback, STCON.justesenRoundCallbackStart,
      NondeterministicQueryMachine.firstHalting_dispatch_inr,
      NondeterministicQueryMachine.replay_dispatch, Sum.map_inr,
      STCON.justesenRoundCallbackReply, Sum.elim_inr]
    let entered := (modeSourceMembershipMachine ntm mode).withInit
      (STCON.justesenRoundMembershipStart adjacency ctx v)
    change ∃! bits, entered.FirstHalting w bits entered.init ∧
      (MembershipTally.retainedReply (entered.run w bits)).isSome
    dsimp only [entered, STCON.justesenRoundMembershipStart, adjacency, ctx]
    rw [modeSourceMembershipMachine_withInit]
    exact modeMembershipTally_existsUnique_firstHalting ntm B w mode hB
      seed source ⟨v, hr⟩ radius hpass

private theorem modeRoundCallback_readReply_correct {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let n := setup.parameters.search.subdivision.vertexCount
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (source : Fin n) (radius : ℕ),
      let adjacent := modeSubdivisionAdjacent ntm B w mode hB seed
      let edge := fun u v => adjacent u v = true
      let adjacency : STCON.JustesenSubdivisionContext :=
        ⟨setup.parameters, radixFieldContext k B, seed.val⟩
      let ctx : SourceRound.Context := ⟨n, source.val, radius, expected edge source radius⟩
      ∀ (req : SourceRound.Request) (hr : req.InRange n) (bits : List Bool)
        (hit : Bool) (suffix : List Bool),
        (modeRoundCallback ntm mode).readReply STCON.justesenRoundCallbackReply w
          (STCON.justesenRoundCallbackStart adjacency ctx req) bits = some (hit, suffix) →
        match req, hr with
        | .edge u v, ⟨hu, hv⟩ => hit = adjacent ⟨u, hu⟩ ⟨v, hv⟩
        | .member v, hv =>
          hit ↔ (⟨v, hv⟩ : Fin n) ∈ Relation.reachableWithin edge source radius := by
  intro I setup n seed source radius adjacent edge adjacency ctx req hr bits hit suffix hreply
  rw [modeRoundCallback_readReply] at hreply
  cases req with
  | edge u v =>
    rcases hr with ⟨hu, hv⟩
    exact ((modeSubdivisionEdge_readReply_iff ntm B w mode hB seed ⟨u, hu⟩ ⟨v, hv⟩
      bits suffix hit).mp hreply).2
  | member v =>
    exact modeMembershipTally_readReply_correct ntm B w mode hB seed source ⟨v, hr⟩
      radius bits hit suffix hreply

private theorem modeRoundCallback_bounds {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    let B := roundRadix State w.length j
    let hB := card_lt_roundRadix (State := State) w.length j
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let n := setup.parameters.search.subdivision.vertexCount
    let walkClock := n * (n.size + 6) + (n.size + 2)
    let tallyClock := n * (walkClock + 2) + 1
    let roundCbClock := max 3 tallyClock
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (source : Fin n)
      (radius : ℕ) (expected : Tally),
      radius ≤ n → expected.count ≤ 1 + n * n → expected.lengthSum ≤ n * n * n →
      ∀ request : SourceRound.Request, request.InRange n →
        let adjacency : STCON.JustesenSubdivisionContext :=
          ⟨setup.parameters, radixFieldContext k B, seed.val⟩
        let ctx : SourceRound.Context := ⟨n, source.val, radius, expected⟩
        let M := modeRoundCallback ntm mode
        let entry := STCON.justesenRoundCallbackStart adjacency ctx request
        M.HaltsFrom w entry roundCbClock ∧
          ∀ bits, (STCON.encJustesenRoundCallbackState (M.replay w bits entry)).length ≤
            cRoundCb k State * (j + Nat.log2 w.length + 1) := by
  intro B hB I setup n walkClock tallyClock roundCbClock seed source radius expected
    hrad hcount hsum request hr adjacency ctx M entry
  let b := j + Nat.log2 w.length + 1
  have htag {D length : ℕ} (hD : D ≤ max (cEdge k State) (cTally k State))
      (hlength : length ≤ D * b) :
      length + 1 ≤ cRoundCb k State * b := by
    dsimp only [cRoundCb]
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (hlength.trans (Nat.mul_le_mul_right _ hD))
      (Nat.succ_le_succ (Nat.zero_le _))
  cases request with
  | edge u v =>
    obtain ⟨hu, hv⟩ := hr
    obtain ⟨hclock, hlength⟩ := modeSubdivisionEdge_choice_bounds ntm w j mode seed ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨fun bits hlen => ?_, fun bits => ?_⟩
    · simp only [M, entry, modeRoundCallback, STCON.justesenRoundCallbackStart,
        NondeterministicQueryMachine.replay_dispatch, Sum.map_inl]
      have hclock' : ((modeWeightedSubdivisionCallback ntm mode).withRejectingChoice.withInit
          (some (STCON.justesenSubdivisionEdgeStart (adjacency, u, v)))).HaltsWithin w 3 := hclock
      exact NondeterministicQueryMachine.HaltsWithin.mono _ w hclock'
        (Nat.le_max_left _ _) bits hlen
    · simp only [M, entry, modeRoundCallback, STCON.justesenRoundCallbackStart,
        NondeterministicQueryMachine.replay_dispatch, Sum.map_inl,
        STCON.encJustesenRoundCallbackState, encSum_inl, List.length_cons]
      exact htag (Nat.le_max_left _ _) (hlength bits)
  | member v =>
    obtain ⟨hclock, hlength⟩ := modeMembershipTally_bounds ntm w j mode seed source ⟨v, hr⟩
      radius expected hrad hcount hsum
    refine ⟨fun bits hlen => ?_, fun bits => ?_⟩
    · simp only [M, entry, modeRoundCallback, STCON.justesenRoundCallbackStart,
        NondeterministicQueryMachine.replay_dispatch, Sum.map_inr]
      have hhh : ((modeSourceMembershipMachine ntm mode).withInit
          (STCON.justesenRoundMembershipStart adjacency ctx v)).HaltsWithin w tallyClock := by
        dsimp only [STCON.justesenRoundMembershipStart, adjacency, ctx]
        rw [modeSourceMembershipMachine_withInit]
        exact hclock
      exact NondeterministicQueryMachine.HaltsWithin.mono _ w hhh (Nat.le_max_right _ _) bits hlen
    · simp only [M, entry, modeRoundCallback, STCON.justesenRoundCallbackStart,
        NondeterministicQueryMachine.replay_dispatch, Sum.map_inr,
        STCON.encJustesenRoundCallbackState, encSum_inr, List.length_cons]
      rw [← NondeterministicQueryMachine.run_withInit]
      dsimp only [STCON.justesenRoundMembershipStart, adjacency, ctx]
      rw [modeSourceMembershipMachine_withInit]
      exact htag (Nat.le_max_right _ _) (hlength bits)

private theorem modeRetainedSourceRound_withInit {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (r : SourceRoundLoop.Registers STCON.JustesenSourceContext) :
    (modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0)).withInit
      (STCON.justesenRetainedSourceRoundEntry r) = modeRetainedSourceRound ntm mode r :=
  SourceRoundLoop.retainedRound_withInit STCON.JustesenSourceContext.size
    STCON.JustesenSourceContext.sourceID (modeRoundCallback ntm mode)
    (fun ctx => STCON.justesenRoundCallbackStart ctx.adjacency)
    STCON.justesenRoundCallbackReply (SourceRoundLoop.start dummySourceContext 0) r

private theorem modeRetainedSourceRound_correct {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let n := setup.parameters.search.subdivision.vertexCount
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (source target : Fin n) (fuel radius : ℕ),
      let edge := fun u v => modeSubdivisionAdjacent ntm B w mode hB seed u v = true
      let context : STCON.JustesenSourceContext :=
        ⟨⟨setup.parameters, radixFieldContext k B, seed.val⟩, source.val, target.val⟩
      (∃! transcript, Passes edge source radius transcript) →
      ∀ (bits : List Bool) (update : RoundUpdate),
        let R := modeRetainedSourceRound ntm mode
          ⟨context, fuel, radius, expected edge source radius⟩
        R.FirstHalting w bits R.init →
        STCON.justesenRetainedSourceRoundReply (R.run w bits) = some update →
        update.tally = expected edge source (radius + 1) ∧
          (update.bad = false ↔ ∃! transcript, Passes edge source (radius + 1) transcript) := by
  intro I setup n seed source target fuel radius edge context hpass bits update R hfirst hreply
  let r : SourceRoundLoop.Registers STCON.JustesenSourceContext :=
    ⟨context, fuel, radius, expected edge source radius⟩
  have hscan := ((and_congr
    (SourceRoundLoop.retainedRound_firstHalting _ _ _ _ _ r w bits)
    (congrArg (STCON.justesenRetainedSourceRoundReply · = some update)
      (SourceRoundLoop.retainedRound_run _ _ _ _ _ r w bits)).to_iff).trans
    (SourceRound.firstHalting_iff_replayScan _ _ _ _ w bits update)).mp ⟨hfirst, hreply⟩
  refine SourceRound.replayScan_correct ⟨n, source.val, radius, expected edge source radius⟩
    source edge (modeRoundCallback ntm mode)
    (STCON.justesenRoundCallbackStart context.adjacency) STCON.justesenRoundCallbackReply w
    rfl hpass
    (fun u v call hit rest hcall => (congrArg (· = true)
      (modeRoundCallback_readReply_correct ntm B w mode hB seed source radius
        (.edge u.val v.val) ⟨u.isLt, v.isLt⟩ call hit rest hcall)).to_iff)
    (fun v call hit rest hcall =>
      (modeRoundCallback_readReply_correct ntm B w mode hB seed source radius
        (.member v.val) v.isLt call hit rest hcall).trans mem_round.symm) hscan

private theorem modeRetainedSourceRound_unique {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let n := setup.parameters.search.subdivision.vertexCount
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (source target : Fin n) (fuel radius : ℕ),
      let edge := fun u v => modeSubdivisionAdjacent ntm B w mode hB seed u v = true
      let context : STCON.JustesenSourceContext :=
        ⟨⟨setup.parameters, radixFieldContext k B, seed.val⟩, source.val, target.val⟩
      (∃! transcript, Passes edge source radius transcript) →
      let R := modeRetainedSourceRound ntm mode ⟨context, fuel, radius, expected edge source radius⟩
      ∃! bits, ∃ update, R.FirstHalting w bits R.init ∧
        STCON.justesenRetainedSourceRoundReply (R.run w bits) = some update := by
  intro I setup n seed source target fuel radius edge context hpass R
  let r : SourceRoundLoop.Registers STCON.JustesenSourceContext :=
    ⟨context, fuel, radius, expected edge source radius⟩
  let ctx : SourceRound.Context := ⟨n, source.val, radius, expected edge source radius⟩
  let N := modeRoundCallback ntm mode
  let start := STCON.justesenRoundCallbackStart context.adjacency
  let scalar := SourceRound.machine ctx N start STCON.justesenRoundCallbackReply
  have hreq (req : SourceRound.Request) (hv : req.InRange ctx.size) :
      ∃! bits, N.FirstHalting w bits (start ctx req) ∧
        (STCON.justesenRoundCallbackReply (N.replay w bits (start ctx req))).isSome :=
    modeRoundCallback_existsUnique_firstHalting ntm B w mode hB seed source radius hpass req hv
  have hunique := SourceRound.subsingleton_successful_firstHalting ctx N start
    STCON.justesenRoundCallbackReply w (fun req hv _ hl _ hr => (hreq req hv).unique hl hr)
  obtain ⟨bits, update, hfirst, hanswer⟩ := SourceRound.exists_successful_firstHalting ctx N start
    STCON.justesenRoundCallbackReply w fun req hv =>
      let ⟨choices, ⟨hf, hsome⟩, _⟩ := hreq req hv
      let ⟨hit, hhit⟩ := Option.isSome_iff_exists.mp hsome
      ⟨choices, hit, hf, hhit⟩
  have htransfer (s : List Bool) (res : RoundUpdate) : R.FirstHalting w s R.init ∧
      STCON.justesenRetainedSourceRoundReply (R.run w s) = some res ↔
      scalar.FirstHalting w s scalar.init ∧ SourceRound.answer (scalar.run w s) = some res :=
    and_congr (SourceRoundLoop.retainedRound_firstHalting _ _ _ _ _ r w s)
      (congrArg (STCON.justesenRetainedSourceRoundReply · = some res)
        (SourceRoundLoop.retainedRound_run _ _ _ _ _ r w s)).to_iff
  refine ⟨bits, ⟨update, (htransfer bits update).mpr ⟨hfirst, hanswer⟩⟩,
    fun other ⟨result, hresult⟩ => ?_⟩
  obtain ⟨hfirst', hanswer'⟩ := (htransfer other result).mp hresult
  exact hunique ⟨hfirst', Option.isSome_iff_exists.mpr ⟨_, hanswer'⟩⟩
    ⟨hfirst, Option.isSome_iff_exists.mpr ⟨_, hanswer⟩⟩

private theorem modeSourceLoop_correct {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let n := setup.parameters.search.subdivision.vertexCount
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (source target : Fin n),
      let edge := fun u v => modeSubdivisionAdjacent ntm B w mode hB seed u v = true
      let context : STCON.JustesenSourceContext :=
        ⟨⟨setup.parameters, radixFieldContext k B, seed.val⟩, source.val, target.val⟩
      let M := modeSourceLoop ntm mode context n
      ∀ (bits : List Bool) (verdict : ControllerVerdict), M.FirstHalting w bits M.init →
        M.run w bits = .inr (some verdict) → verdict.Correct edge source target := by
  intro I setup n seed source target edge context M bits verdict hfirst hresult
  let initial := SourceRoundLoop.start context n
  let round := modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0)
  let member := modeSourceMembershipMachine ntm mode
  have hscan := (SourceRoundLoop.firstHalting_iff_replayRounds initial round
    STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    member STCON.justesenSourceMembershipStart MembershipTally.retainedReply
    w bits verdict).mp ⟨hfirst, hresult⟩
  exact SourceRoundLoop.replayRounds_correct round STCON.justesenRetainedSourceRoundEntry
    STCON.justesenRetainedSourceRoundReply member STCON.justesenSourceMembershipStart
    MembershipTally.retainedReply w (r := edge) (source := source) (target := target) context
    (fun fuel radius hpass selectors update rest hreply => by
      let r : SourceRoundLoop.Registers STCON.JustesenSourceContext :=
        ⟨context, fuel, radius, expected edge source radius⟩
      obtain ⟨callBits, _, hhalt, hret⟩ :=
        (round.readReply_iff STCON.justesenRetainedSourceRoundReply w selectors
          (STCON.justesenRetainedSourceRoundEntry r) update rest).mp hreply
      rw [← NondeterministicQueryMachine.firstHalting_withInit,
        modeRetainedSourceRound_withInit] at hhalt
      rw [← NondeterministicQueryMachine.run_withInit,
        modeRetainedSourceRound_withInit] at hret
      exact modeRetainedSourceRound_correct ntm B w mode hB seed source target fuel radius hpass
        callBits update hhalt hret)
    (fun fuel radius _ selectors hit rest hreply =>
      (modeMembershipTally_readReply_correct ntm B w mode hB seed source target
        radius selectors hit rest hreply).trans mem_round.symm)
    hscan

private theorem modeSourceLoop_correct_and_unique {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) :
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let n := setup.parameters.search.subdivision.vertexCount
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (source target : Fin n),
      let edge := fun u v => modeSubdivisionAdjacent ntm B w mode hB seed u v = true
      let context : STCON.JustesenSourceContext :=
        ⟨⟨setup.parameters, radixFieldContext k B, seed.val⟩, source.val, target.val⟩
      let M := modeSourceLoop ntm mode context n
      (∃! bits, ∃ verdict, M.FirstHalting w bits M.init ∧ M.run w bits = .inr (some verdict)) ∧
      (∀ (bits : List Bool) (verdict : ControllerVerdict), M.FirstHalting w bits M.init →
        M.run w bits = .inr (some verdict) → verdict.Correct edge source target) := by
  intro I setup n seed source target edge context M
  refine ⟨?_, modeSourceLoop_correct ntm B w mode hB seed source target⟩
  let initial := SourceRoundLoop.start context n
  let round := modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0)
  let member := modeSourceMembershipMachine ntm mode
  let P := STCON.JustesenSourceRoundExact context edge source
  have hnormalized (r : SourceRoundLoop.Registers STCON.JustesenSourceContext) (hr : P r) :
      r = ⟨context, r.fuel, r.radius, expected edge source r.radius⟩ :=
    hr.1 ▸ hr.2.2.2.1 ▸ rfl
  have hclosed : SourceRoundLoop.Closed round STCON.justesenRetainedSourceRoundEntry
      STCON.justesenRetainedSourceRoundReply w P := by
    intro r hr _ bits update hfirst hreply hbad hcount
    rcases r with ⟨actual, fuel, radius, tally⟩
    dsimp only [P, STCON.JustesenSourceRoundExact] at hr
    obtain ⟨rfl, hfuel, hpos, rfl, hgood⟩ := hr
    dsimp only [round] at hfirst hreply
    rw [← NondeterministicQueryMachine.firstHalting_withInit,
      modeRetainedSourceRound_withInit] at hfirst
    rw [← NondeterministicQueryMachine.run_withInit,
      modeRetainedSourceRound_withInit] at hreply
    obtain ⟨hnext, hpass⟩ := modeRetainedSourceRound_correct ntm B w mode hB seed source target
      fuel radius (hgood radius le_rfl) bits update hfirst hreply
    have hradius : radius + 1 < n := radius_succ_lt_of_expected_count_ne (hnext ▸ hcount)
    have hfuel' : fuel + radius = n := hfuel
    exact ⟨rfl, by dsimp only [SourceRoundLoop.Registers.advance]; omega,
      by dsimp only [SourceRoundLoop.Registers.advance]; omega, hnext, fun j hj =>
        (Nat.eq_or_lt_of_le hj).elim (fun h => h ▸ hpass.mp hbad)
          (fun h => hgood j (Nat.lt_succ_iff.mp h))⟩
  have hround (r : SourceRoundLoop.Registers STCON.JustesenSourceContext) (hr : P r) :
      ∃! bits, ∃ update, round.FirstHalting w bits (STCON.justesenRetainedSourceRoundEntry r) ∧
        STCON.justesenRetainedSourceRoundReply
          (round.replay w bits (STCON.justesenRetainedSourceRoundEntry r)) = some update := by
    have h := modeRetainedSourceRound_unique ntm B w mode hB seed source target r.fuel r.radius
      (hr.2.2.2.2 r.radius le_rfl)
    dsimp only at h
    rw [← hnormalized r hr, ← modeRetainedSourceRound_withInit] at h
    simpa only [NondeterministicQueryMachine.firstHalting_withInit,
      NondeterministicQueryMachine.run_withInit,
      NondeterministicQueryMachine.init_withInit] using h
  have hmember (r : SourceRoundLoop.Registers STCON.JustesenSourceContext) (hr : P r) :
      ∃! bits, member.FirstHalting w bits (STCON.justesenSourceMembershipStart r) ∧
        (MembershipTally.retainedReply
          (member.replay w bits (STCON.justesenSourceMembershipStart r))).isSome := by
    have h := modeMembershipTally_existsUnique_firstHalting ntm B w mode hB
      seed source target r.radius (hr.2.2.2.2 r.radius le_rfl)
    rw [hnormalized r hr]
    let entry := STCON.justesenSourceMembershipStart
      ⟨context, r.fuel, r.radius, expected edge source r.radius⟩
    change ∃! bits, (member.withInit entry).FirstHalting w bits (member.withInit entry).init ∧
      (MembershipTally.retainedReply ((member.withInit entry).run w bits)).isSome
    dsimp only [member, entry, STCON.justesenSourceMembershipStart,
      STCON.justesenRoundMembershipStart, SourceRoundLoop.roundContext,
      STCON.JustesenSourceContext.size, context]
    rw [modeSourceMembershipMachine_withInit]
    exact h
  have hp : P initial := STCON.justesenSourceRoundExact_start context edge source
  obtain ⟨bits, verdict, hfirst, hreply⟩ := SourceRoundLoop.exists_successful_firstHalting
    initial round STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    member STCON.justesenSourceMembershipStart MembershipTally.retainedReply w P hp
    (fun _ hr => hr.2.2.1) hclosed (fun r hr => (hround r hr).exists) (fun r hr => by
      obtain ⟨choices, hfirst, hsome⟩ := (hmember r hr).exists
      exact ⟨choices, (Option.isSome_iff_exists.mp hsome).imp fun _ => And.intro hfirst⟩)
  have hunique := SourceRoundLoop.subsingleton_successful_firstHalting
    initial round STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    member STCON.justesenSourceMembershipStart MembershipTally.retainedReply w P hp hclosed
    (fun r hr _ _ hl _ hr' => (hround r hr).unique
      ((Option.isSome_iff_exists.mp hl.2).imp fun _ => And.intro hl.1)
      ((Option.isSome_iff_exists.mp hr'.2).imp fun _ => And.intro hr'.1))
    (fun r hr _ _ hl _ hr' => (hmember r hr).unique hl hr')
  refine ⟨bits, ⟨verdict, hfirst, hreply⟩, fun other ⟨result, hother, hret⟩ => ?_⟩
  have haccept := SourceRoundLoop.machine_accept_iff initial round
    STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    member STCON.justesenSourceMembershipStart MembershipTally.retainedReply
  exact hunique ⟨hother, (haccept _).mpr ⟨result, hret⟩⟩
    ⟨hfirst, (haccept _).mpr ⟨verdict, hreply⟩⟩

private theorem modeSourceLoop_env_bounds {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    let B := roundRadix State w.length j
    let hB := card_lt_roundRadix (State := State) w.length j
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let n := setup.parameters.search.subdivision.vertexCount
    let b := j + Nat.log2 w.length + 1
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (source target : Fin n),
      let context : STCON.JustesenSourceContext :=
        ⟨⟨setup.parameters, radixFieldContext k B, seed.val⟩, source.val, target.val⟩
      SourceRoundLoop.registerStateBound STCON.encJustesenSourceContext context n n ≤
        cEnv k State * b ∧
      2 * (STCON.encJustesenSourceContext context).length + 1 +
        SourceRound.roundStateBound ⟨n, source.val, n, ⟨1 + n * n, n * n * n⟩⟩
          (cRoundCb k State * b) ≤ cEnv k State * b + cRoundCb k State * b := by
  intro B hB I setup n b seed source target context
  have hctx : (STCON.encJustesenSubdivisionContext context.adjacency).length ≤ cCtx k State * b :=
    length_radixSubdivisionContext ntm w j seed.val seed.isLt
  have hn : (encNat n).length ≤ cSetup k State * b :=
    length_radixSubdivision_vertexCount_le ntm w j
  have hsrcCtx : (STCON.encJustesenSourceContext context).length ≤ cSrcCtx k State * b := by
    have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
    have hs := (length_encNat_mono source.isLt.le).trans hn
    have ht := (length_encNat_mono target.isLt.le).trans hn
    simp only [context, STCON.encJustesenSourceContext_apply,
      STCON.encJustesenSourceContextFields, length_encProd]
    dsimp only [cSrcCtx]
    nlinarith
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hs := length_encNat_mono source.isLt.le
  obtain ⟨hcountLen, hsumLen⟩ : (encNat (1 + n * n)).length ≤ 2 * (encNat n).length + 2 ∧
      (encNat (n * n * n)).length ≤ 3 * (encNat n).length :=
    length_encTally_fields_le_of_caps (tally := ⟨_, _⟩) le_rfl le_rfl le_rfl
  refine ⟨?_, ?_⟩
  · rw [SourceRoundLoop.registerStateBound]
    have hone : (encNat 1).length = 1 := rfl
    dsimp only [cEnv]
    nlinarith
  · let roundCtx : SourceRound.Context := ⟨n, source.val, n, ⟨1 + n * n, n * n * n⟩⟩
    have hroundCtx : (SourceRound.encContext roundCtx).length ≤ 13 * (encNat n).length + 8 := by
      simp only [roundCtx, SourceRound.encContext_apply, SourceRound.encContextFields,
        encTally_apply, encTallyFields, length_encProd]
      omega
    let count := 1 + n * n + n
    let total := n * n * n + n * (n + 1)
    let V := max count total
    have hcountWidth : (encNat count).length ≤ 3 * (encNat n).length + 3 :=
      (length_encNat_add_le_add (1 + n * n) n).trans (by omega)
    have htotalWidth : (encNat total).length ≤ 5 * (encNat n).length + 4 := by
      have hadd := length_encNat_add_le_add n 1
      have hmul := length_encNat_mul_le n (n + 1)
      have htotal := length_encNat_add_le_add (n * n * n) (n * (n + 1))
      have h1 : (encNat 1).length = 1 := rfl
      dsimp only [total]
      omega
    have hV : (encNat V).length ≤ 5 * (encNat n).length + 4 := by
      rcases max_choice count total with h | h <;> simp only [V, h] <;> omega
    have hlogN : Nat.log2 n ≤ (encNat n).length :=
      (Nat.log2_le_size n).trans_eq (length_encNat_eq_size n).symm
    have hlogV : Nat.log2 (V * V) ≤ 10 * (encNat n).length + 8 :=
      ((Nat.log2_le_size (V * V)).trans_eq (length_encNat_eq_size _).symm).trans
        ((length_encNat_mul_le V V).trans (by omega))
    change 2 * (STCON.encJustesenSourceContext context).length + 1 +
      (2 * (6 * (SourceRound.encContext roundCtx).length + 18 * (Nat.log2 n + 1) +
        12 * (Nat.log2 (V * V) + 1) + 33) + cRoundCb k State * b + 2) ≤ _
    dsimp only [cEnv]
    linarith only [hsrcCtx, hroundCtx, hlogN, hlogV, hn, hb]

private theorem modeSourceLoop_round_bounds {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    let B := roundRadix State w.length j
    let hB := card_lt_roundRadix (State := State) w.length j
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let n := setup.parameters.search.subdivision.vertexCount
    let walkClock := n * (n.size + 6) + (n.size + 2)
    let tallyClock := n * (walkClock + 2) + 1
    let sourceRoundClock := SourceRound.roundClock n (max 3 tallyClock)
    let b := j + Nat.log2 w.length + 1
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (source target : Fin n),
      let context : STCON.JustesenSourceContext :=
        ⟨⟨setup.parameters, radixFieldContext k B, seed.val⟩, source.val, target.val⟩
      let round := modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0)
      ∀ r, SourceRoundLoop.Admissible context context.size n r →
        (round.withInit (STCON.justesenRetainedSourceRoundEntry r)).HaltsWithin w sourceRoundClock ∧
        ∀ choices, (STCON.encJustesenRetainedSourceRoundState
          (round.replay w choices (STCON.justesenRetainedSourceRoundEntry r))).length ≤
            2 * (STCON.encJustesenSourceContext context).length + 1 +
              SourceRound.roundStateBound ⟨n, source.val, n, ⟨1 + n * n, n * n * n⟩⟩
                (cRoundCb k State * b) := by
  intro B hB I setup n walkClock tallyClock sourceRoundClock b seed source target context round r hr
  let roundCbClock := max 3 tallyClock
  obtain ⟨_, hrad, hcount, hsum⟩ := SourceRoundLoop.admissible_caps_le hr le_rfl
  have hcall (req : SourceRound.Request) (hv : req.InRange r.context.size) :
      let entry := STCON.justesenRoundCallbackStart r.context.adjacency
        (SourceRoundLoop.roundContext STCON.JustesenSourceContext.size
          STCON.JustesenSourceContext.sourceID r) req
      (modeRoundCallback ntm mode).HaltsFrom w entry roundCbClock ∧
        ∀ bits, (STCON.encJustesenRoundCallbackState
          ((modeRoundCallback ntm mode).replay w bits entry)).length ≤
            cRoundCb k State * b := by
    simp only [SourceRoundLoop.roundContext, hr.1] at hv ⊢
    exact modeRoundCallback_bounds ntm w j mode seed source r.radius r.tally
      hrad hcount hsum req hv
  refine ⟨?_, fun choices => ?_⟩
  · rw [modeRetainedSourceRound_withInit]
    simpa only [modeRetainedSourceRound, sourceRoundClock, hr.1,
      STCON.JustesenSourceContext.size, context] using
      SourceRoundLoop.retainedRound_haltsWithin STCON.JustesenSourceContext.size
        STCON.JustesenSourceContext.sourceID (modeRoundCallback ntm mode)
        (fun ctx => STCON.justesenRoundCallbackStart ctx.adjacency)
        STCON.justesenRoundCallbackReply r w roundCbClock fun req hv => (hcall req hv).1
  · rw [← NondeterministicQueryMachine.run_withInit, modeRetainedSourceRound_withInit]
    refine (SourceRoundLoop.retainedRound_length_run_le STCON.JustesenSourceContext.size
      STCON.JustesenSourceContext.sourceID (modeRoundCallback ntm mode)
      (fun ctx => STCON.justesenRoundCallbackStart ctx.adjacency)
      STCON.justesenRoundCallbackReply r STCON.encJustesenSourceContext
      STCON.encJustesenRoundCallbackState w choices (cRoundCb k State * b)
      (fun req hv => (hcall req hv).2)).trans ?_
    simpa only [SourceRoundLoop.retainedRoundStateBound, hr.1,
      STCON.JustesenSourceContext.size, context] using
      Nat.add_le_add_left (SourceRoundLoop.roundStateBound_le STCON.JustesenSourceContext.size
        STCON.JustesenSourceContext.sourceID context n r hr (cRoundCb k State * b))
        (2 * (STCON.encJustesenSourceContext context).length + 1)

private theorem modeSourceLoop_bounds {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    let B := roundRadix State w.length j
    let hB := card_lt_roundRadix (State := State) w.length j
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let n := setup.parameters.search.subdivision.vertexCount
    let walkClock := n * (n.size + 6) + (n.size + 2)
    let tallyClock := n * (walkClock + 2) + 1
    let roundCbClock := max 3 tallyClock
    let sourceRoundClock := SourceRound.roundClock n roundCbClock
    let sourceLoopClock := n * (sourceRoundClock + 1) + tallyClock + 1
    ∀ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (source target : Fin n),
      let context : STCON.JustesenSourceContext :=
        ⟨⟨setup.parameters, radixFieldContext k B, seed.val⟩, source.val, target.val⟩
      let M := modeSourceLoop ntm mode context n
      M.HaltsWithin w sourceLoopClock ∧
        ∀ bits, (STCON.encJustesenSourceLoopState (M.run w bits)).length ≤
          cLoop k State * (j + Nat.log2 w.length + 1) := by
  intro B hB I setup n walkClock tallyClock roundCbClock sourceRoundClock sourceLoopClock
    seed source target context M
  let b := j + Nat.log2 w.length + 1
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  let initial := SourceRoundLoop.start context n
  let round := modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0)
  let member := modeSourceMembershipMachine ntm mode
  have hclosed : SourceRoundLoop.Closed round STCON.justesenRetainedSourceRoundEntry
      STCON.justesenRetainedSourceRoundReply w
      (SourceRoundLoop.Admissible context context.size n) :=
    SourceRoundLoop.retainedRound_admissible_closed STCON.JustesenSourceContext.size
      STCON.JustesenSourceContext.sourceID (modeRoundCallback ntm mode)
      (fun ctx => STCON.justesenRoundCallbackStart ctx.adjacency)
      STCON.justesenRoundCallbackReply context n w
  have hround := modeSourceLoop_round_bounds ntm w j mode seed source target
  have hmember (r : SourceRoundLoop.Registers STCON.JustesenSourceContext)
      (hr : SourceRoundLoop.Admissible context context.size n r) :
      (member.withInit (STCON.justesenSourceMembershipStart r)).HaltsWithin w tallyClock ∧
        ∀ choices, (MembershipTally.encRetainedState STCON.encJustesenSubdivisionContext
          STCON.encJustesenSubdivisionState
          (member.replay w choices (STCON.justesenSourceMembershipStart r))).length ≤
            cTally k State * b := by
    obtain ⟨_, hrad, hcount, hsum⟩ := SourceRoundLoop.admissible_caps_le hr le_rfl
    rcases r with ⟨actual, fuel, radius, tally⟩
    obtain rfl : actual = context := hr.1
    have h := modeMembershipTally_bounds ntm w j mode seed source target radius tally
      hrad hcount hsum
    refine ⟨?_, fun choices => ?_⟩
    · dsimp only [member, STCON.justesenSourceMembershipStart,
        STCON.justesenRoundMembershipStart, SourceRoundLoop.roundContext,
        STCON.JustesenSourceContext.size, context]
      rw [modeSourceMembershipMachine_withInit]
      exact h.1
    · rw [← NondeterministicQueryMachine.run_withInit]
      dsimp only [member, STCON.justesenSourceMembershipStart,
        STCON.justesenRoundMembershipStart, SourceRoundLoop.roundContext,
        STCON.JustesenSourceContext.size, context]
      rw [modeSourceMembershipMachine_withInit]
      exact h.2 choices
  refine ⟨SourceRoundLoop.haltsWithin initial round STCON.justesenRetainedSourceRoundEntry
      STCON.justesenRetainedSourceRoundReply member STCON.justesenSourceMembershipStart
      MembershipTally.retainedReply w _ (SourceRoundLoop.start_admissible context context.size n)
      hclosed sourceRoundClock tallyClock (fun r hr => (hround r hr).1)
      (fun r hr => (hmember r hr).1), fun bits => ?_⟩
  obtain ⟨hreg, hroundEnv⟩ := modeSourceLoop_env_bounds ntm w j mode seed source target
  have hn := length_radixSubdivision_vertexCount_le ntm w j
  change (encNat n).length ≤ cSetup k State * b at hn
  have hlength := SourceRoundLoop.length_run_le initial round
    STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    member STCON.justesenSourceMembershipStart MembershipTally.retainedReply w
    STCON.encJustesenSourceContext STCON.encJustesenRetainedSourceRoundState
    (MembershipTally.encRetainedState STCON.encJustesenSubdivisionContext
      STCON.encJustesenSubdivisionState) _
    (SourceRoundLoop.start_admissible context context.size n) hclosed
    (cEnv k State * b) (cEnv k State * b + cRoundCb k State * b) (cTally k State * b)
    (fun r hr => (SourceRoundLoop.length_encRegisters_le STCON.encJustesenSourceContext hr).trans
      hreg)
    (fun r hr choices => ((hround r hr).2 choices).trans hroundEnv)
    (fun r hr => (hmember r hr).2) bits
  refine hlength.trans ?_
  simp only [initial, SourceRoundLoop.start, Nat.add_zero]
  change 2 * (cEnv k State * b) + max (cEnv k State * b + cRoundCb k State * b)
    (cTally k State * b) + (encNat n).length + 4 ≤ cLoop k State * b
  dsimp only [cLoop]
  have hmax : max (cEnv k State * b + cRoundCb k State * b) (cTally k State * b) ≤
      cEnv k State * b + cRoundCb k State * b + cTally k State * b :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  linarith only [hmax, hn, hb]

private theorem modeSeedScheduler_reenter {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode)
    (f : STCON.SeedSchedulerFrame)
    (hs : f.request.setup = radixSeedSearchSetup ntm w.length (roundRadix State w.length j))
    (hv : f.Valid) :
    let B := roundRadix State w.length j
    let hB := card_lt_roundRadix (State := State) w.length j
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let n := setup.parameters.search.subdivision.vertexCount
    ∃ (seed : Fin (2 ^ codeLength I.n (I.n - 1))) (source : Fin n),
      seed.val = f.request.seed ∧ source.val = f.request.sourceID ∧
      (modeSeedSchedulerScan ntm mode).withInit
        (STCON.justesenSourceLoopEntryOfRequest f.request (radixFieldContext k B)) =
        modeSourceLoop ntm mode
          ⟨⟨setup.parameters, radixFieldContext k B, seed.val⟩, source.val, setup.targetID⟩ n := by
  intro B hB I setup n
  have hends := radixSetup_endpoints_lt ntm B w mode hB
  have hroot (pos : ℕ) (hpos : pos < setup.parameters.search.subdivision.originalCount) :=
    radixSetup_originalSourceID_lt ntm w.length B hpos
  rcases f with ⟨⟨saved, rank, src⟩, cursor, ans⟩
  obtain rfl : saved = setup := hs
  refine ⟨⟨rank, hv.seed_lt⟩, ⟨src, hv.source_lt hends.1 hroot⟩, rfl, rfl, ?_⟩
  exact SourceRoundLoop.machine_withInit
    (SourceRoundLoop.start dummySourceContext 0)
    (SourceRoundLoop.start ⟨⟨setup.parameters, radixFieldContext k B, rank⟩, src, setup.targetID⟩ n)
    (modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0))
    STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    (modeSourceMembershipMachine ntm mode) STCON.justesenSourceMembershipStart
    MembershipTally.retainedReply

private theorem modeSeedScheduler_bounds {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    let B := roundRadix State w.length j
    let M := modeSeedSchedulerFor ntm mode (radixSeedSearchSetup ntm w.length B)
      (radixFieldContext k B)
    M.HaltsWithin w (radixSeedSchedulerClock k B) ∧
    (∀ bits, (STCON.SeedSchedulerMachine.encState STCON.encJustesenSourceLoopState
      (M.run w bits)).length ≤ cSched k State * (j + Nat.log2 w.length + 1)) := by
  intro B M
  let hB := card_lt_roundRadix (State := State) w.length j
  let setup := radixSeedSearchSetup ntm w.length B
  let field := radixFieldContext k B
  let n := setup.parameters.search.subdivision.vertexCount
  let scan := modeSeedSchedulerScan ntm mode
  let start := fun r => STCON.justesenSourceLoopEntryOfRequest r field
  have hends := radixSetup_endpoints_lt ntm B w mode hB
  have hroot (pos : ℕ) (hpos : pos < setup.parameters.search.subdivision.originalCount) :=
    radixSetup_originalSourceID_lt ntm w.length B hpos
  have hbounds := modeSourceLoop_bounds ntm w j mode
  let walkClock := n * (n.size + 6) + (n.size + 2)
  let tallyClock := n * (walkClock + 2) + 1
  let sourceLoopClock := n * (SourceRound.roundClock n (max 3 tallyClock) + 1) + tallyClock + 1
  refine ⟨?_, fun bits => ?_⟩
  · exact STCON.SeedSchedulerMachine.haltsWithin setup scan start SourceRoundLoop.reply
      w sourceLoopClock fun f hs hv _ => by
        obtain ⟨seed, source, _, _, hre⟩ := modeSeedScheduler_reenter ntm w j mode f hs hv
        rw [hre]
        exact (hbounds seed source ⟨setup.targetID, hends.2⟩).1
  · let b := j + Nat.log2 w.length + 1
    have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
    have hSetup := (length_radix_components ntm w j).2.2.2.2.1
    change (STCON.encSeedSearchSetup setup).length ≤ cSetup k State * b at hSetup
    have hcap (f : STCON.SeedSchedulerFrame) (hs : f.request.setup = setup) (hv : f.Valid)
        (_ : f.needsScan = true) (choices : List Bool) :
        (STCON.encJustesenSourceLoopState (scan.replay w choices (start f.request))).length ≤
          cLoop k State * b := by
      obtain ⟨seed, source, _, _, hre⟩ := modeSeedScheduler_reenter ntm w j mode f hs hv
      rw [← NondeterministicQueryMachine.run_withInit, hre]
      exact (hbounds seed source ⟨setup.targetID, hends.2⟩).2 choices
    have hml := STCON.SeedSchedulerMachine.length_run_le setup scan start SourceRoundLoop.reply
      STCON.encJustesenSourceLoopState w (cLoop k State * b) hends.1 hroot hcap bits
    refine hml.trans ?_
    change 24 * (STCON.encSeedSearchSetup setup).length + cLoop k State * b + 21 ≤
      cSched k State * b
    dsimp only [cSched]
    linarith only [hSetup, hb]

private noncomputable def modeRefScan {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) (req : STCON.SeedScanRequest) :
    Option ControllerVerdict :=
  let I := modeConfigurationInstance ntm B w mode hB
  let setup := radixSeedSearchSetup ntm w.length B
  let n := setup.parameters.search.subdivision.vertexCount
  let index := modeSubdivisionIndex ntm B w mode hB
  let edge := generatedSubdivisionAdj (STCON.layeredDigraph I) index
    (fun i => req.seed.testBit i.val)
  if h : req.sourceID < n then
    @runController Id _ n (fun u v => @decide (edge u v) (Classical.propDecidable _))
      (fun rad _ v => @decide (v ∈ round edge ⟨req.sourceID, h⟩ rad) (Classical.propDecidable _))
      ⟨setup.targetID, (radixSetup_endpoints_lt ntm B w mode hB).2⟩
  else none

private theorem modeRefScan_correct {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) (req : STCON.SeedScanRequest)
    (hsrc : req.sourceID <
      (radixSeedSearchSetup ntm w.length B).parameters.search.subdivision.vertexCount) :
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let index := modeSubdivisionIndex ntm B w mode hB
    let edge := generatedSubdivisionAdj (STCON.layeredDigraph I) index
      (fun i => req.seed.testBit i.val)
    ∃ verdict, modeRefScan ntm B w mode hB req = some verdict ∧
      verdict.Correct edge ⟨req.sourceID, hsrc⟩
        ⟨setup.targetID, (radixSetup_endpoints_lt ntm B w mode hB).2⟩ := by
  intro I setup index edge
  dsimp only [modeRefScan]
  rw [dite_eq_left hsrc]
  exact @runController_correct Id _ _ _ edge ⟨req.sourceID, hsrc⟩
    ⟨setup.targetID, (radixSetup_endpoints_lt ntm B w mode hB).2⟩
    (fun u v => @decide (edge u v) (Classical.propDecidable _))
    (fun rad _ v => @decide (v ∈ round edge ⟨req.sourceID, hsrc⟩ rad) (Classical.propDecidable _))
    (fun _ _ => rfl) (fun _ _ _ => decide_eq_decide.mpr Iff.rfl)

private theorem modeSeedScheduler_math_spec {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    let B := roundRadix State w.length j
    let hB := card_lt_roundRadix (State := State) w.length j
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let hends := radixSetup_endpoints_lt ntm B w mode hB
    let hroot := fun pos hpos =>
      radixSetup_originalSourceID_lt ntm w.length B (position := pos) hpos
    ∃ result : SeedAnswer setup.parameters.search.seedWidth,
      STCON.runSeedSchedulerFor setup hends.1 hroot
        (fun f => [modeRefScan ntm B w mode hB f.request]) = [some result] ∧
      (result.reachable = true ↔ I ∈ STCON) := by
  intro B hB I setup hends hroot
  let size := setup.parameters.search
  let n := size.subdivision.vertexCount
  let index := modeSubdivisionIndex ntm B w mode hB
  let srcCoord := STCON.layeredCoordinates I (STCON.layeredStart I)
  let tgtCoord := STCON.layeredCoordinates I (STCON.layeredTarget I)
  have hids := radixSetup_endpoints ntm B w mode hB
  have hsourceEq : (⟨setup.sourceID, hends.1⟩ : Fin n) =
      index (root size.subdivision.chainBound srcCoord) :=
    Fin.ext (Prod.mk.inj hids).1
  have htargetEq : (⟨setup.targetID, hends.2⟩ : Fin n) =
      index (root size.subdivision.chainBound tgtCoord) :=
    Fin.ext (Prod.mk.inj hids).2
  have hroots : List.ofFn (fun pos : Fin size.subdivision.originalCount =>
      (⟨setup.originalSourceID pos.val, hroot _ pos.isLt⟩ : Fin n)) =
      List.ofFn (originalRootID index) := by
    refine List.ext_getElem ?_ fun i _ hi => Fin.ext ?_
    · simpa only [List.length_ofFn] using radixSetup_originalCount ntm B w mode hB
    · simpa [originalRootID, index, setup, modeSubdivisionIndex_val] using
        radixSetup_originalSourceID_eq ntm B w mode hB
          ⟨i, by simpa only [List.length_ofFn] using hi⟩
  let controller (sbits : Fin (codeLength I.n (I.n - 1)) → Bool) (u : Fin n) :=
    [modeRefScan ntm B w mode hB ⟨setup, (BitString.equivFin _ sbits).val, u.val⟩]
  have hb (sbits : Fin (codeLength I.n (I.n - 1)) → Bool)
      (v : Fin ((I.n - 1) + 1) × Fin I.n) :
      generatedWeight sbits v ≤ size.subdivision.chainBound :=
    (generatedWeight_lt_bound sbits v).le
  obtain ⟨result, hrun, _, _, hreach⟩ :=
    runGeneratedSeedSearch_correct (STCON.layeredDigraph I) (fun _ => rfl) index hb
      srcCoord tgtCoord controller fun sbits u => by
        obtain ⟨verdict, hscan, hcorr⟩ := modeRefScan_correct ntm B w mode hB
          ⟨setup, (BitString.equivFin _ sbits).val, u.val⟩ u.isLt
        have hbits : (fun i : Fin (codeLength I.n (I.n - 1)) =>
            (BitString.equivFin _ sbits).val.testBit i.val) = sbits :=
          funext fun _ => BitString.testBit_equivFin ..
        rw [hbits, htargetEq] at hcorr
        refine ⟨verdict, congrArg (· :: []) hscan, ?_⟩
        cases verdict with
        | bad _ => exact hcorr.2
        | decided _ => exact hcorr
  rw [runSeedSearchIndexed_eq] at hrun
  refine ⟨result, ?_, hreach.trans (STCON.layeredDigraph_reachable_iff I)⟩
  have hsched := STCON.runSeedSchedulerFor_eq setup hends.1 hroot
    (fun r => [modeRefScan ntm B w mode hB r])
  rw [hsched, runSeedSearchIndexed_eq, hroots, hsourceEq]
  exact hrun

private theorem modeSeedScheduler_single_round {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    let B := roundRadix State w.length j
    let hB := card_lt_roundRadix (State := State) w.length j
    let I := modeConfigurationInstance ntm B w mode hB
    let setup := radixSeedSearchSetup ntm w.length B
    let field := radixFieldContext k B
    let M := modeSeedSchedulerFor ntm mode setup field
    M.HaltsWithin w (radixSeedSchedulerClock k B) ∧
    (∀ bits, (STCON.SeedSchedulerMachine.encState STCON.encJustesenSourceLoopState
      (M.run w bits)).length ≤ cSched k State * (j + Nat.log2 w.length + 1)) ∧
    (∃ (answer : STCON.SeedSchedulerMachine.Answer) (bits : List Bool),
      (answer.reachable = true ↔ I ∈ STCON) ∧
      M.FirstHalting w bits M.init ∧
      STCON.SeedSchedulerMachine.reply (M.run w bits) = some (some answer) ∧
      ∀ other, M.FirstHalting w other M.init →
        (STCON.SeedSchedulerMachine.reply (M.run w other)).isSome → other = bits) := by
  intro B hB I setup field M
  obtain ⟨hscanHalt, hscanLen⟩ := modeSeedScheduler_bounds ntm w j mode
  refine ⟨hscanHalt, hscanLen, ?_⟩
  let n := setup.parameters.search.subdivision.vertexCount
  let index := modeSubdivisionIndex ntm B w mode hB
  let scan := modeSeedSchedulerScan ntm mode
  let start := fun r => STCON.justesenSourceLoopEntryOfRequest r field
  have hends := radixSetup_endpoints_lt ntm B w mode hB
  have hroot (pos : ℕ) (hpos : pos < setup.parameters.search.subdivision.originalCount) :=
    radixSetup_originalSourceID_lt ntm w.length B hpos
  have hspec (f : STCON.SeedSchedulerFrame) (hs : f.request.setup = setup) (hv : f.Valid) :
      ∃! bits, scan.FirstHalting w bits (start f.request) ∧
        (SourceRoundLoop.reply (scan.replay w bits (start f.request))).isSome := by
    obtain ⟨seed, source, _, _, hre⟩ := modeSeedScheduler_reenter ntm w j mode f hs hv
    change ∃! bits, (scan.withInit (start f.request)).FirstHalting w bits
        (scan.withInit (start f.request)).init ∧
      (SourceRoundLoop.reply ((scan.withInit (start f.request)).run w bits)).isSome
    rw [hre]
    have haccept := SourceRoundLoop.machine_accept_iff
      (SourceRoundLoop.start ⟨⟨setup.parameters, field, seed.val⟩, source.val, setup.targetID⟩ n)
      (modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0))
      STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
      (modeSourceMembershipMachine ntm mode) STCON.justesenSourceMembershipStart
      MembershipTally.retainedReply
    refine (existsUnique_congr fun bits => ?_).mpr
      (modeSourceLoop_correct_and_unique ntm B w mode hB seed source
        ⟨setup.targetID, hends.2⟩).1
    exact (and_congr_right fun _ => haccept _).trans exists_and_left.symm
  have hscanEqRef (f : STCON.SeedSchedulerFrame) (hs : f.request.setup = setup) (hv : f.Valid)
      (bits : List Bool) (verdict : ControllerVerdict)
      (hfirst : scan.FirstHalting w bits (start f.request))
      (hret : SourceRoundLoop.reply (scan.replay w bits (start f.request)) = some verdict) :
      modeRefScan ntm B w mode hB f.request = some verdict := by
    obtain ⟨seed, source, hseed, hsource, hre⟩ := modeSeedScheduler_reenter ntm w j mode f hs hv
    have hrun : (scan.withInit (start f.request)).run w bits = .inr (some verdict) := by
      rw [NondeterministicQueryMachine.run_withInit]
      revert hret
      cases scan.replay w bits (start f.request) <;> simp [SourceRoundLoop.reply]
    change (scan.withInit (start f.request)).FirstHalting w bits
      (scan.withInit (start f.request)).init at hfirst
    rw [hre] at hfirst hrun
    have hcorr := (modeSourceLoop_correct_and_unique ntm B w mode hB seed source
      ⟨setup.targetID, hends.2⟩).2 bits verdict hfirst hrun
    have hbits : (BitString.equivFin _).symm seed = fun i => f.request.seed.testBit i.val :=
      funext fun i => by rw [BitString.equivFin_symm_apply, hseed]
    have hedgeEq : (fun u v => modeSubdivisionAdjacent ntm B w mode hB seed u v = true) =
        generatedSubdivisionAdj (STCON.layeredDigraph I) index
          (fun i => f.request.seed.testBit i.val) := by
      ext u v
      simp only [modeSubdivisionAdjacent, decide_eq_true_eq]
      rw [hbits]
    have hcorr' : verdict.Correct
        (generatedSubdivisionAdj (STCON.layeredDigraph I) index
          (fun i => f.request.seed.testBit i.val))
        source ⟨setup.targetID, hends.2⟩ := hedgeEq ▸ hcorr
    obtain ⟨ref, hscan, href⟩ := modeRefScan_correct ntm B w mode hB f.request
      (hsource ▸ source.isLt)
    have heq : source = ⟨f.request.sourceID, hsource ▸ source.isLt⟩ := Fin.ext hsource
    rw [hscan, href.eq (heq ▸ hcorr')]
  obtain ⟨bits, hfirst, hresult⟩ :=
    STCON.SeedSchedulerMachine.exists_successful_firstHalting setup scan start SourceRoundLoop.reply
      w (fun f hs hv _ => (hspec f hs hv).exists)
  have hunique :=
    STCON.SeedSchedulerMachine.subsingleton_successful_firstHalting setup scan start
      SourceRoundLoop.reply w fun f hs hv _ _ hl _ hr => (hspec f hs hv).unique hl hr
  obtain ⟨answer, hanswer⟩ := Option.isSome_iff_exists.mp hresult
  obtain ⟨actual, hactual, hpack⟩ :=
    STCON.SeedSchedulerMachine.runSeedSchedulerFor_eq_of_firstHalting
      setup hends.1 hroot (radixSetup_seedLimit ntm w.length B) scan start SourceRoundLoop.reply w
      (fun r => [modeRefScan ntm B w mode hB r])
      (fun f hs hv _ trace value hhalt hret =>
        congrArg (fun x => [x]) (hscanEqRef f hs hv trace value hhalt hret))
      bits answer hfirst hanswer
  obtain ⟨result, hmathEq, hreach⟩ := modeSeedScheduler_math_spec ntm w j mode
  obtain rfl : actual = some result := List.singleton_inj.mp (hactual.symm.trans hmathEq)
  let selected : STCON.SeedSchedulerMachine.Answer := ⟨result.seed.val, result.reachable⟩
  obtain rfl : answer = some selected := hpack.symm
  exact ⟨selected, bits, hreach, hfirst, hanswer,
    fun other hother hr => hunique ⟨hother, hr⟩ ⟨hfirst, hresult⟩⟩

/-! ### Section 4: Outer radix-doubling scheduler trace uniqueness, clock, and space -/

private def bootRadixState (i : ℕ) : UnambiguousRadixState :=
  ⟨i, 0, .overflow, ⟨0, 0, []⟩, .inr none, false, false, false⟩

private def wrapRadixRound (k n B : ℕ) (mode : TargetMode)
    (s : STCON.SeedSchedulerMachine.State STCON.JustesenSourceLoopState) : UnambiguousRadixState :=
  ⟨n, B, mode, radixFieldContext k B, s, true, false, false⟩

private theorem modeSeedSchedulerFor_step_eq {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (s₁ s₂ : STCON.SeedSearchSetup) (field : FieldContext) :
    (modeSeedSchedulerFor ntm mode s₁ field).step =
      (modeSeedSchedulerFor ntm mode s₂ field).step := by
  have h := STCON.SeedSchedulerMachine.machine_withInit s₁ s₂ (modeSeedSchedulerScan ntm mode)
    (fun req => STCON.justesenSourceLoopEntryOfRequest req field) SourceRoundLoop.reply
  exact (NondeterministicQueryMachine.step_withInit _ _).symm.trans
    (congrArg NondeterministicQueryMachine.step h)

private theorem unambiguousRadixScheduler_step_boot_lt {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {i : ℕ} (hi : i < w.length) (choice : Bool) :
    (unambiguousRadixScheduler ntm).step w (bootRadixState i) choice =
      if choice then rejectRadixState else bootRadixState (i + 1) := by
  cases choice <;>
    simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read,
      unambiguousRadixScheduler, bootRadixState, List.getElem?_eq_getElem hi]

private theorem unambiguousRadixScheduler_step_boot_end {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (choice : Bool) :
    (unambiguousRadixScheduler ntm).step w (bootRadixState w.length) choice =
      if choice then rejectRadixState
      else enterRadixRound ntm w.length (roundRadix State w.length 0) .overflow := by
  rw [roundRadix_zero]
  cases choice <;>
    simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read,
      unambiguousRadixScheduler, bootRadixState]

private theorem modeSeedSchedulerFor_halted_dummy {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) (setup : STCON.SeedSearchSetup)
    (field : FieldContext)
    (s : STCON.SeedSchedulerMachine.State STCON.JustesenSourceLoopState) :
    (modeSeedSchedulerFor ntm mode dummySetup field).halted s =
      (modeSeedSchedulerFor ntm mode setup field).halted s :=
  congrFun (STCON.SeedSchedulerMachine.observations_eq dummySetup setup
    (modeSeedSchedulerScan ntm mode)
    (fun req => STCON.justesenSourceLoopEntryOfRequest req field)
    (fun req => STCON.justesenSourceLoopEntryOfRequest req field)
    SourceRoundLoop.reply).2.1 s

private theorem unambiguousRadixScheduler_step_wrap_live {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (B : ℕ) (mode : TargetMode)
    (setup : STCON.SeedSearchSetup)
    (s : STCON.SeedSchedulerMachine.State STCON.JustesenSourceLoopState) (choice : Bool)
    (hlive : (modeSeedSchedulerFor ntm mode setup (radixFieldContext k B)).halted s = false) :
    (unambiguousRadixScheduler ntm).step w (wrapRadixRound k w.length B mode s) choice =
      wrapRadixRound k w.length B mode
        ((modeSeedSchedulerFor ntm mode setup (radixFieldContext k B)).step w s choice) := by
  have hlive' := (modeSeedSchedulerFor_halted_dummy ntm mode setup (radixFieldContext k B) s).trans
    hlive
  rw [← modeSeedSchedulerFor_step_eq ntm mode dummySetup setup (radixFieldContext k B)]
  simp only [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read,
    unambiguousRadixScheduler, wrapRadixRound, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
    hlive']
  cases mode <;> rfl

private noncomputable def radixRoundResume {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (n B : ℕ) (mode : TargetMode)
    (ans : STCON.SeedSchedulerMachine.Answer) : UnambiguousRadixState :=
  match mode with
  | .overflow =>
    if ans.reachable then enterRadixRound ntm n (4 * B) .overflow
    else enterRadixRound ntm n B .accept
  | .accept => if ans.reachable then acceptRadixState else rejectRadixState

private theorem unambiguousRadixScheduler_step_wrap_halted {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (B : ℕ) (mode : TargetMode)
    (setup : STCON.SeedSearchSetup)
    (s : STCON.SeedSchedulerMachine.State STCON.JustesenSourceLoopState) (choice : Bool)
    (hhalt : (modeSeedSchedulerFor ntm mode setup (radixFieldContext k B)).halted s = true) :
    (unambiguousRadixScheduler ntm).step w (wrapRadixRound k w.length B mode s) choice =
      if choice then rejectRadixState
      else (STCON.SeedSchedulerMachine.reply s).join.elim rejectRadixState
        (radixRoundResume ntm w.length B mode) := by
  have hhalt' := (modeSeedSchedulerFor_halted_dummy ntm mode setup (radixFieldContext k B) s).trans
    hhalt
  simp only [NondeterministicQueryMachine.step, unambiguousRadixScheduler, wrapRadixRound,
    Bool.false_eq_true, ↓reduceIte, Bool.not_true, hhalt']
  cases choice
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (STCON.SeedSchedulerMachine.reply s).join with
    | none => rfl
    | some ans => cases mode <;> rfl
  · simp

private theorem reply_join_isSome {α : Type} {s : STCON.SeedSchedulerMachine.State α}
    {ans : STCON.SeedSchedulerMachine.Answer}
    (h : (STCON.SeedSchedulerMachine.reply s).join = some ans) :
    (STCON.SeedSchedulerMachine.reply s).isSome = true := by
  cases hrep : STCON.SeedSchedulerMachine.reply s with
  | none => simp [hrep] at h
  | some _ => rfl

private theorem modeSeedScheduler_reply_of_halted {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode)
    (choices : List Bool) (ans : STCON.SeedSchedulerMachine.Answer)
    (hreply : (STCON.SeedSchedulerMachine.reply
      ((modeSeedSchedulerFor ntm mode (radixSeedSearchSetup ntm w.length
        (roundRadix State w.length j)) (radixFieldContext k (roundRadix State w.length j))).run
          w choices)).join = some ans) :
    ans.reachable = true ↔
      modeConfigurationInstance ntm (roundRadix State w.length j) w mode
        (card_lt_roundRadix w.length j) ∈ STCON := by
  let B := roundRadix State w.length j
  let setup := radixSeedSearchSetup ntm w.length B
  let inner := modeSeedSchedulerFor ntm mode setup (radixFieldContext k B)
  have hhalted : inner.halted (inner.run w choices) = true := by
    have hr := reply_join_isSome (s := inner.run w choices) hreply
    cases hs : inner.run w choices with
    | inl _ => simp [hs, STCON.SeedSchedulerMachine.reply] at hr
    | inr _ => exact STCON.SeedSchedulerMachine.machine_halted setup _ _ _ _
  obtain ⟨prefixBits, ⟨_, hfirst, hsame⟩, _⟩ := inner.existsUnique_firstHalting_prefix w hhalted
  obtain ⟨_, _, answer, bits, hreach, _, hbitsReply, hunique⟩ :=
    modeSeedScheduler_single_round ntm w j mode
  have hprefReply :
      (STCON.SeedSchedulerMachine.reply (inner.run w prefixBits)).join = some ans := by
    rwa [NondeterministicQueryMachine.run, hsame]
  obtain rfl : prefixBits = bits := hunique prefixBits hfirst (reply_join_isSome hprefReply)
  rw [hbitsReply] at hprefReply
  obtain rfl : answer = ans := Option.some.inj hprefReply
  exact hreach

private theorem modeSeedScheduler_readReply_unique {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    let B := roundRadix State w.length j
    let inner := modeSeedSchedulerFor ntm mode (radixSeedSearchSetup ntm w.length B)
      (radixFieldContext k B)
    ∃ (answer : STCON.SeedSchedulerMachine.Answer) (callBits : List Bool),
      (answer.reachable = true ↔
        modeConfigurationInstance ntm B w mode (card_lt_roundRadix w.length j) ∈ STCON) ∧
      ∀ bits ans rest,
        inner.readReply (fun s => (STCON.SeedSchedulerMachine.reply s).join) w inner.init bits =
          some (ans, rest) ↔
        bits = callBits ++ false :: rest ∧ ans = answer := by
  intro B inner
  obtain ⟨_, _, answer, callBits, hreach, hfirst, hrep, hunique⟩ :=
    modeSeedScheduler_single_round ntm w j mode
  refine ⟨answer, callBits, hreach, fun bits ans rest => ?_⟩
  rw [inner.readReply_iff]
  constructor
  · rintro ⟨cb, rfl, hf, hr⟩
    have hcb : cb = callBits := hunique cb hf (reply_join_isSome hr)
    rw [hcb] at hr ⊢
    have hr' : (STCON.SeedSchedulerMachine.reply (inner.run w callBits)).join = some ans := hr
    rw [hrep] at hr'
    exact ⟨rfl, (Option.some.inj hr').symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨callBits, rfl, hfirst, by
      rw [← NondeterministicQueryMachine.run, hrep]
      rfl⟩

private theorem encUnambiguousRadixState_length_le_of_round {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {j jStar : ℕ} (hj : j ≤ jStar)
    (mode : TargetMode) (choices : List Bool) :
    let B := roundRadix State w.length j
    let s := (modeSeedSchedulerFor ntm mode (radixSeedSearchSetup ntm w.length B)
      (radixFieldContext k B)).run w choices
    (encUnambiguousRadixState (wrapRadixRound k w.length B mode s)).length ≤
      radixStateCoeff k State * (jStar + Nat.log2 w.length + 1) := by
  intro B s
  let b := jStar + Nat.log2 w.length + 1
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hble : j + Nat.log2 w.length + 1 ≤ b := by omega
  have ⟨_, hBlen, hwlen, _, _, hField⟩ := length_radix_components ntm w j
  have hSched := (modeSeedScheduler_single_round ntm w j mode).2.1 choices
  have hBlen' : (encNat B).length ≤ cN k State * b :=
    hBlen.trans (Nat.mul_le_mul_left _ hble)
  have hwlen' : (encNat w.length).length ≤ cN k State * b :=
    hwlen.trans (Nat.mul_le_mul_left _ hble)
  have hField' : (encFieldContext (radixFieldContext k B)).length ≤ cField k State * b :=
    hField.trans (Nat.mul_le_mul_left _ hble)
  have hSched' : (STCON.SeedSchedulerMachine.encState STCON.encJustesenSourceLoopState s).length ≤
      cSched k State * b :=
    hSched.trans (Nat.mul_le_mul_left _ hble)
  have hmodeLen : (encTargetMode mode).length = 1 := by cases mode <;> decide
  have hlen : (encUnambiguousRadixState (wrapRadixRound k w.length B mode s)).length ≤
      2 * (encNat w.length).length + 2 * (encNat B).length +
        2 * (encFieldContext (radixFieldContext k B)).length +
        2 * (STCON.SeedSchedulerMachine.encState STCON.encJustesenSourceLoopState s).length +
        24 := by
    simp only [encUnambiguousRadixState_apply, encUnambiguousRadixStateFields, wrapRadixRound,
      length_encProd, hmodeLen, encBool_apply, List.length_cons, List.length_nil]
    omega
  change (encUnambiguousRadixState (wrapRadixRound k w.length B mode s)).length ≤
    radixStateCoeff k State * b
  dsimp only [radixStateCoeff]
  nlinarith only [hlen, hwlen', hBlen', hField', hSched', hb]

private theorem unambiguousRadixScheduler_replay_wrap_step {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode)
    (callBits rest : List Bool) (selector : Bool)
    (hfirst : (modeSeedSchedulerFor ntm mode
      (radixSeedSearchSetup ntm w.length (roundRadix State w.length j))
      (radixFieldContext k (roundRadix State w.length j))).FirstHalting w callBits
        (modeSeedSchedulerFor ntm mode
          (radixSeedSearchSetup ntm w.length (roundRadix State w.length j))
          (radixFieldContext k (roundRadix State w.length j))).init) :
    let M := unambiguousRadixScheduler ntm
    let B := roundRadix State w.length j
    let inner := modeSeedSchedulerFor ntm mode (radixSeedSearchSetup ntm w.length B)
      (radixFieldContext k B)
    M.replay w (callBits ++ selector :: rest) (enterRadixRound ntm w.length B mode) =
      M.replay w rest (if selector then rejectRadixState
        else (STCON.SeedSchedulerMachine.reply (inner.run w callBits)).join.elim
          rejectRadixState (radixRoundResume ntm w.length B mode)) := by
  intro M B inner
  let setup := radixSeedSearchSetup ntm w.length B
  change M.replay w (callBits ++ selector :: rest) (wrapRadixRound k w.length B mode inner.init) = _
  rw [M.replay_append,
    M.replay_map_of_live w inner (wrapRadixRound k w.length B mode)
      (fun s bit hl => unambiguousRadixScheduler_step_wrap_live ntm w B mode setup s bit hl)
      callBits inner.init hfirst.2,
    M.replay_cons,
    unambiguousRadixScheduler_step_wrap_halted ntm w B mode setup _ selector hfirst.1]
  rfl

private theorem unambiguousRadixScheduler_haltsWithin_accept {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (jStar : ℕ) (bits : List Bool)
    (hlen : radixSeedSchedulerClock k (roundRadix State w.length jStar) + 1 ≤ bits.length) :
    (unambiguousRadixScheduler ntm).halted ((unambiguousRadixScheduler ntm).replay w bits
      (enterRadixRound ntm w.length (roundRadix State w.length jStar) .accept)) = true := by
  let M := unambiguousRadixScheduler ntm
  let B := roundRadix State w.length jStar
  let inner := modeSeedSchedulerFor ntm .accept (radixSeedSearchSetup ntm w.length B)
    (radixFieldContext k B)
  have hclock := (modeSeedScheduler_single_round ntm w jStar .accept).1
  obtain ⟨callBits, selector, rest, rfl, _, hfirst⟩ :=
    NondeterministicQueryMachine.exists_firstHalting_prefix_with_next inner w bits inner.init
      (radixSeedSchedulerClock k B) hclock (by dsimp only [B]; omega)
  rw [unambiguousRadixScheduler_replay_wrap_step ntm w jStar .accept callBits rest selector hfirst]
  cases selector
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (STCON.SeedSchedulerMachine.reply (inner.run w callBits)).join with
    | none => rw [M.replay_of_halted w (by rfl)]; rfl
    | some ans =>
      cases hans : ans.reachable
      · simp only [Option.elim_some, radixRoundResume, hans, Bool.false_eq_true, ↓reduceIte]
        rw [M.replay_of_halted w (by rfl)]
        rfl
      · simp only [Option.elim_some, radixRoundResume, hans, ↓reduceIte]
        rw [M.replay_of_halted w (by rfl)]
        rfl
  · rw [M.replay_of_halted w (by rfl)]
    rfl

private theorem unambiguousRadixScheduler_haltsWithin_overflow
    {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {jStar : ℕ}
    (hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w)
    (hnotClosed : ∀ j < jStar,
      ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w) :
    ∀ m j, jStar - j = m → j ≤ jStar → ∀ bits : List Bool,
      (∑ i ∈ Finset.Ico j (jStar + 1),
          (radixSeedSchedulerClock k (roundRadix State w.length i) + 1)) +
        (radixSeedSchedulerClock k (roundRadix State w.length jStar) + 1) ≤ bits.length →
      (unambiguousRadixScheduler ntm).halted ((unambiguousRadixScheduler ntm).replay w bits
        (enterRadixRound ntm w.length (roundRadix State w.length j) .overflow)) = true := by
  let M := unambiguousRadixScheduler ntm
  have hstep (j : ℕ) (bits : List Bool) (T : ℕ)
      (hlen : radixSeedSchedulerClock k (roundRadix State w.length j) + 1 + T ≤ bits.length)
      (hcont : ∀ (ans : STCON.SeedSchedulerMachine.Answer) (rest : List Bool),
        (ans.reachable = true ↔
          ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w) →
        T ≤ rest.length →
        M.halted (M.replay w rest
          (radixRoundResume ntm w.length (roundRadix State w.length j) .overflow ans)) = true) :
      M.halted (M.replay w bits
        (enterRadixRound ntm w.length (roundRadix State w.length j) .overflow)) = true := by
    let B := roundRadix State w.length j
    let inner := modeSeedSchedulerFor ntm .overflow (radixSeedSearchSetup ntm w.length B)
      (radixFieldContext k B)
    obtain ⟨callBits, selector, rest, rfl, hclen, hfirst⟩ :=
      NondeterministicQueryMachine.exists_firstHalting_prefix_with_next inner w bits inner.init
        (radixSeedSchedulerClock k B) (modeSeedScheduler_single_round ntm w j .overflow).1
        (by dsimp only [B]; omega)
    rw [unambiguousRadixScheduler_replay_wrap_step ntm w j .overflow callBits rest selector hfirst]
    cases selector
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hrep : (STCON.SeedSchedulerMachine.reply (inner.run w callBits)).join with
      | none => rw [M.replay_of_halted w (by rfl)]; rfl
      | some ans =>
        have hreach := (modeSeedScheduler_reply_of_halted ntm w j .overflow callBits ans
          hrep).trans (modeConfigurationInstance_mem_overflow_iff ntm B w _)
        simp only [Option.elim_some]
        simp only [List.length_append, List.length_cons] at hlen
        exact hcont ans rest hreach (by dsimp only [B] at hclen; omega)
    · rw [M.replay_of_halted w (by rfl)]
      rfl
  intro m
  induction m with
  | zero =>
    intro j hm hj bits hlen
    have hjEq : j = jStar := by omega
    subst j
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at hlen
    refine hstep jStar bits _ hlen fun ans rest hreach hrest => ?_
    have hfalse : ans.reachable = false :=
      Bool.eq_false_iff.mpr fun ht => hreach.mp ht hclosedStar
    simp only [radixRoundResume, hfalse, Bool.false_eq_true, ↓reduceIte]
    exact unambiguousRadixScheduler_haltsWithin_accept ntm w jStar rest hrest
  | succ m ih =>
    intro j hm hj bits hlen
    have hjlt : j < jStar := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < jStar + 1)] at hlen
    refine hstep j bits
      ((∑ r ∈ Finset.Ico (j + 1) (jStar + 1),
          (radixSeedSchedulerClock k (roundRadix State w.length r) + 1)) +
        (radixSeedSchedulerClock k (roundRadix State w.length jStar) + 1))
      (by omega) fun ans rest hreach hrest => ?_
    have htrue : ans.reachable = true := hreach.mpr (hnotClosed j hjlt)
    simp only [radixRoundResume, htrue, ↓reduceIte]
    rw [← roundRadix_succ]
    exact ih (j + 1) (by omega) (by omega) rest hrest

private theorem unambiguousRadixScheduler_haltsWithin {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {jStar : ℕ}
    (hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w)
    (hnotClosed : ∀ j < jStar,
      ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w) :
    (unambiguousRadixScheduler ntm).HaltsWithin w (radixClock k State w.length jStar) := by
  let M := unambiguousRadixScheduler ntm
  have hHaltBoot : ∀ m i, w.length - i = m → i ≤ w.length → ∀ bits : List Bool,
      (w.length + 1 - i) +
        (∑ r ∈ Finset.range (jStar + 1),
          (radixSeedSchedulerClock k (roundRadix State w.length r) + 1)) +
        (radixSeedSchedulerClock k (roundRadix State w.length jStar) + 1) ≤ bits.length →
      M.halted (M.replay w bits (bootRadixState i)) = true := by
    intro m
    induction m with
    | zero =>
      intro i hm hi bits hlen
      obtain rfl : i = w.length := by omega
      cases bits with
      | nil => simp at hlen
      | cons b rest =>
        rw [M.replay_cons, unambiguousRadixScheduler_step_boot_end ntm w b]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [List.length_cons] at hlen
          have hIco : Finset.Ico 0 (jStar + 1) = Finset.range (jStar + 1) := Nat.Ico_zero_eq_range _
          exact unambiguousRadixScheduler_haltsWithin_overflow ntm w hclosedStar hnotClosed
            jStar 0 (Nat.sub_zero _) (Nat.zero_le _) rest (by rw [hIco]; omega)
        · rw [M.replay_of_halted w (by rfl)]
          rfl
    | succ m ih =>
      intro i hm hi bits hlen
      cases bits with
      | nil => simp at hlen
      | cons b rest =>
        rw [M.replay_cons, unambiguousRadixScheduler_step_boot_lt ntm w (by omega) b]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [List.length_cons] at hlen
          exact ih (i + 1) (by omega) (by omega) rest (by omega)
        · rw [M.replay_of_halted w (by rfl)]
          rfl
  intro bits hlen
  exact hHaltBoot w.length 0 (Nat.sub_zero _) (Nat.zero_le _) bits
    (by simp only [radixClock, Nat.sub_zero] at hlen ⊢; omega)

private def UnambiguousRadixInv {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (jStar : ℕ)
    (st : UnambiguousRadixState) : Prop :=
  (∃ i ≤ w.length, st = bootRadixState i) ∨
  (∃ j ≤ jStar, ∃ cs,
    let B := roundRadix State w.length j
    st = wrapRadixRound k w.length B .overflow
      ((modeSeedSchedulerFor ntm .overflow (radixSeedSearchSetup ntm w.length B)
        (radixFieldContext k B)).run w cs)) ∨
  (∃ cs,
    let B := roundRadix State w.length jStar
    st = wrapRadixRound k w.length B .accept
      ((modeSeedSchedulerFor ntm .accept (radixSeedSearchSetup ntm w.length B)
        (radixFieldContext k B)).run w cs)) ∨
  st = rejectRadixState ∨
  st = acceptRadixState

private theorem unambiguousRadixScheduler_inv_wrap_step {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {jStar : ℕ}
    (hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w)
    (hnotClosed : ∀ j < jStar,
      ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w)
    (j : ℕ) (hj : j ≤ jStar) (mode : TargetMode) (hmode : mode = .accept → j = jStar)
    (cs : List Bool) (choice : Bool) :
    let B := roundRadix State w.length j
    let inner := modeSeedSchedulerFor ntm mode (radixSeedSearchSetup ntm w.length B)
      (radixFieldContext k B)
    UnambiguousRadixInv ntm w jStar
      ((unambiguousRadixScheduler ntm).step w (wrapRadixRound k w.length B mode (inner.run w cs))
        choice) := by
  intro B inner
  let setup := radixSeedSearchSetup ntm w.length B
  cases hh : inner.halted (inner.run w cs)
  · have hlive : (unambiguousRadixScheduler ntm).step w
        (wrapRadixRound k w.length B mode (inner.run w cs)) choice =
        wrapRadixRound k w.length B mode (inner.run w (cs ++ [choice])) := by
      rw [unambiguousRadixScheduler_step_wrap_live ntm w B mode setup _ choice hh,
        NondeterministicQueryMachine.run_append]
      rfl
    cases mode
    · exact Or.inr (Or.inl ⟨j, hj, cs ++ [choice], hlive⟩)
    · obtain rfl := hmode rfl
      exact Or.inr (Or.inr (Or.inl ⟨cs ++ [choice], hlive⟩))
  · rw [unambiguousRadixScheduler_step_wrap_halted ntm w B mode setup _ choice hh]
    cases choice
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hrep : (STCON.SeedSchedulerMachine.reply (inner.run w cs)).join with
      | none => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | some ans =>
        cases mode
        · have hreach := (modeSeedScheduler_reply_of_halted ntm w j .overflow cs ans
            hrep).trans (modeConfigurationInstance_mem_overflow_iff ntm B w _)
          cases hans : ans.reachable
          · have hcl : Turing.InductiveCounting.Closed ntm B w := by
              by_contra hn
              exact absurd (hans.symm.trans (hreach.mpr hn)) (by decide)
            have hjEq : j = jStar := by
              rcases Nat.lt_or_eq_of_le hj with hlt | rfl
              · exact absurd hcl (hnotClosed j hlt)
              · rfl
            subst hjEq
            exact Or.inr (Or.inr (Or.inl ⟨[], by
              simp only [Option.elim_some, radixRoundResume, hans, Bool.false_eq_true, ↓reduceIte]
              rfl⟩))
          · have hjlt : j < jStar := by
              rcases Nat.lt_or_eq_of_le hj with hlt | rfl
              · exact hlt
              · exact absurd hclosedStar (hreach.mp hans)
            exact Or.inr (Or.inl ⟨j + 1, by omega, [], by
              simp only [Option.elim_some, radixRoundResume, hans, ↓reduceIte]
              rw [roundRadix_succ]
              rfl⟩)
        · cases hans : ans.reachable
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by
              simp only [Option.elim_some, radixRoundResume, hans, Bool.false_eq_true,
                ↓reduceIte]))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by
              simp only [Option.elim_some, radixRoundResume, hans, ↓reduceIte]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

private theorem unambiguousRadixScheduler_inv_run {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {jStar : ℕ}
    (hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w)
    (hnotClosed : ∀ j < jStar,
      ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w)
    (choices : List Bool) :
    UnambiguousRadixInv ntm w jStar ((unambiguousRadixScheduler ntm).run w choices) := by
  let M := unambiguousRadixScheduler ntm
  have hstep (st : UnambiguousRadixState) (h : UnambiguousRadixInv ntm w jStar st) (choice : Bool) :
      UnambiguousRadixInv ntm w jStar (M.step w st choice) := by
    rcases h with ⟨i, hi, rfl⟩ | ⟨j, hj, cs, rfl⟩ | ⟨cs, rfl⟩ | rfl | rfl
    · rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · rw [unambiguousRadixScheduler_step_boot_lt ntm w hlt choice]
        cases choice
        · exact Or.inl ⟨i + 1, by omega, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [unambiguousRadixScheduler_step_boot_end ntm w choice]
        cases choice
        · exact Or.inr (Or.inl ⟨0, Nat.zero_le _, [], rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact unambiguousRadixScheduler_inv_wrap_step ntm w hclosedStar hnotClosed j hj .overflow
        (by intro h; cases h) cs choice
    · exact unambiguousRadixScheduler_inv_wrap_step ntm w hclosedStar hnotClosed jStar le_rfl
        .accept (fun _ => rfl) cs choice
    · rw [M.step_of_halted w (by rfl)]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [M.step_of_halted w (by rfl)]
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  induction choices using List.reverseRecOn with
  | nil => exact Or.inl ⟨0, Nat.zero_le _, rfl⟩
  | append_singleton cs bit ih =>
    rw [M.run_append]
    exact hstep _ ih bit

private theorem unambiguousRadixScheduler_length_run_le {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {jStar : ℕ}
    (hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w)
    (hnotClosed : ∀ j < jStar,
      ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w)
    (choices : List Bool) :
    (encUnambiguousRadixState ((unambiguousRadixScheduler ntm).run w choices)).length ≤
      radixStateCoeff k State * (jStar + Nat.log2 w.length + 1) := by
  let b := jStar + Nat.log2 w.length + 1
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have h0 : (encNat 0).length = 0 := rfl
  have hmOv : (encTargetMode .overflow).length = 1 := rfl
  have hmAc : (encTargetMode .accept).length = 1 := rfl
  have hf0 : (encFieldContext ⟨0, 0, []⟩).length = 2 := by
    simp [encFieldContext_apply, encFieldContextFields]
  let cNone :=
    (STCON.SeedSchedulerMachine.encState STCON.encJustesenSourceLoopState (.inr none)).length
  have hterm {st : UnambiguousRadixState}
      (h1 : (encUnambiguousRadixState st).length ≤ 2 * cNone + 32) :
      (encUnambiguousRadixState st).length ≤ radixStateCoeff k State * b := by
    dsimp only [radixStateCoeff, cNone] at h1 ⊢
    nlinarith only [h1, hb]
  rcases unambiguousRadixScheduler_inv_run ntm w hclosedStar hnotClosed choices with
    ⟨i, hi, heq⟩ | ⟨j, hj, cs, heq⟩ | ⟨cs, heq⟩ | heq | heq
  · rw [heq]
    have hilen : (encNat i).length ≤ cN k State * b := by
      have hw := (length_radix_components ntm w 0).2.2.1
      have hle : 0 + Nat.log2 w.length + 1 ≤ b := by omega
      exact (length_encNat_mono hi).trans (hw.trans (Nat.mul_le_mul_left _ hle))
    have h1 : (encUnambiguousRadixState (bootRadixState i)).length ≤
        2 * (encNat i).length + 2 * cNone + 32 := by
      simp only [encUnambiguousRadixState_apply, encUnambiguousRadixStateFields, bootRadixState,
        length_encProd, h0, hmOv, hf0, encBool_apply, List.length_cons, List.length_nil]
      change 2 * (encNat i).length + 1 + (2 * 0 + 1 + (2 * 1 + 1 + (2 * 2 + 1 +
        (2 * cNone + 1 + (2 * 1 + 1 + (2 * 1 + 1 + 1)))))) ≤ _
      omega
    change (encUnambiguousRadixState (bootRadixState i)).length ≤ radixStateCoeff k State * b
    dsimp only [radixStateCoeff, cNone] at h1 ⊢
    nlinarith only [h1, hilen, hb]
  · rw [heq]
    exact encUnambiguousRadixState_length_le_of_round ntm w hj .overflow cs
  · rw [heq]
    exact encUnambiguousRadixState_length_le_of_round ntm w le_rfl .accept cs
  · rw [heq]
    refine hterm ?_
    simp only [encUnambiguousRadixState_apply, encUnambiguousRadixStateFields,
      rejectRadixState, length_encProd, h0, hmOv, hf0, encBool_apply, List.length_cons,
      List.length_nil]
    change 2 * 0 + 1 + (2 * 0 + 1 + (2 * 1 + 1 + (2 * 2 + 1 +
      (2 * cNone + 1 + (2 * 1 + 1 + (2 * 1 + 1 + 1)))))) ≤ _
    omega
  · rw [heq]
    refine hterm ?_
    simp only [encUnambiguousRadixState_apply, encUnambiguousRadixStateFields,
      acceptRadixState, length_encProd, h0, hmAc, hf0, encBool_apply, List.length_cons,
      List.length_nil]
    change 2 * 0 + 1 + (2 * 0 + 1 + (2 * 1 + 1 + (2 * 2 + 1 +
      (2 * cNone + 1 + (2 * 1 + 1 + (2 * 1 + 1 + 1)))))) ≤ _
    omega

private theorem unambiguousRadixScheduler_wrap_call_iff {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode)
    (bits : List Bool) :
    ((unambiguousRadixScheduler ntm).FirstHalting w bits
        (enterRadixRound ntm w.length (roundRadix State w.length j) mode) ∧
      (unambiguousRadixScheduler ntm).replay w bits
        (enterRadixRound ntm w.length (roundRadix State w.length j) mode) = acceptRadixState) ↔
    ∃ ans rest,
      (modeSeedSchedulerFor ntm mode
          (radixSeedSearchSetup ntm w.length (roundRadix State w.length j))
          (radixFieldContext k (roundRadix State w.length j))).readReply
        (fun s => (STCON.SeedSchedulerMachine.reply s).join) w
        (modeSeedSchedulerFor ntm mode
          (radixSeedSearchSetup ntm w.length (roundRadix State w.length j))
          (radixFieldContext k (roundRadix State w.length j))).init bits = some (ans, rest) ∧
      (unambiguousRadixScheduler ntm).FirstHalting w rest
        (radixRoundResume ntm w.length (roundRadix State w.length j) mode ans) ∧
      (unambiguousRadixScheduler ntm).replay w rest
        (radixRoundResume ntm w.length (roundRadix State w.length j) mode ans) =
        acceptRadixState := by
  let M := unambiguousRadixScheduler ntm
  let B := roundRadix State w.length j
  let inner := modeSeedSchedulerFor ntm mode (radixSeedSearchSetup ntm w.length B)
    (radixFieldContext k B)
  have hne : rejectRadixState ≠ acceptRadixState :=
    fun h => Bool.noConfusion (congrArg UnambiguousRadixState.accepted h)
  exact M.successful_call_iff inner w (wrapRadixRound k w.length B mode)
    (fun s => (STCON.SeedSchedulerMachine.reply s).join)
    (radixRoundResume ntm w.length B mode)
    rejectRadixState acceptRadixState rfl hne rfl (fun _ => rfl)
    (fun s bit hl => unambiguousRadixScheduler_step_wrap_live ntm w B mode _ s bit hl)
    (fun s bit hh => unambiguousRadixScheduler_step_wrap_halted ntm w B mode _ s bit hh)
    inner.init bits

private theorem unambiguousRadixScheduler_acceptRound_trace {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {jStar : ℕ}
    (hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w) :
    let M := unambiguousRadixScheduler ntm
    let st := enterRadixRound ntm w.length (roundRadix State w.length jStar) .accept
    (ntm.Accepts w → ∃! bits, M.FirstHalting w bits st ∧ M.replay w bits st = acceptRadixState) ∧
    (¬ ntm.Accepts w →
      ∀ bits, M.FirstHalting w bits st → M.replay w bits st ≠ acceptRadixState) := by
  intro M st
  let B := roundRadix State w.length jStar
  obtain ⟨answer, callBits, hreachSTCON, hinnerIff⟩ :=
    modeSeedScheduler_readReply_unique ntm w jStar .accept
  have hreach : answer.reachable = true ↔ ntm.Accepts w :=
    hreachSTCON.trans (modeConfigurationInstance_mem_accept_iff ntm B w _ hclosedStar)
  have hne : rejectRadixState ≠ acceptRadixState :=
    fun h => Bool.noConfusion (congrArg UnambiguousRadixState.accepted h)
  constructor
  · intro hacc
    have hansT : answer.reachable = true := hreach.mpr hacc
    refine ⟨callBits ++ [false], ?_, ?_⟩
    · dsimp only [M, st]
      rw [unambiguousRadixScheduler_wrap_call_iff]
      refine ⟨answer, [], (hinnerIff _ _ _).mpr ⟨rfl, rfl⟩, ?_, ?_⟩
      · simp only [radixRoundResume, hansT, ↓reduceIte]
        exact (M.firstHalting_iff_nil_of_halted w [] acceptRadixState rfl).mpr rfl
      · simp only [radixRoundResume, hansT, ↓reduceIte, NondeterministicQueryMachine.replay_nil]
    · intro other hother
      dsimp only [M, st] at hother
      rw [unambiguousRadixScheduler_wrap_call_iff] at hother
      obtain ⟨ans, rest, hread, hf, _⟩ := hother
      obtain ⟨rfl, hEq⟩ := (hinnerIff other ans rest).mp hread
      rw [hEq] at hf
      simp only [radixRoundResume, hansT, ↓reduceIte] at hf
      obtain rfl : rest = [] :=
        (M.firstHalting_iff_nil_of_halted w rest acceptRadixState rfl).mp hf
      rfl
  · intro hnacc bits hf hfin
    obtain ⟨ans, rest, hread, _, hfin'⟩ :=
      (unambiguousRadixScheduler_wrap_call_iff ntm w jStar .accept bits).mp ⟨hf, hfin⟩
    obtain ⟨_, hEq⟩ := (hinnerIff bits ans rest).mp hread
    rw [hEq] at hfin'
    have hansF : answer.reachable = false := Bool.eq_false_iff.mpr fun ht => hnacc (hreach.mp ht)
    simp only [radixRoundResume, hansF, Bool.false_eq_true, ↓reduceIte,
      (unambiguousRadixScheduler ntm).replay_of_halted w (s := rejectRadixState) rfl] at hfin'
    exact hne hfin'

private theorem unambiguousRadixScheduler_overflowRound_trace {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {jStar : ℕ}
    (hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w)
    (hnotClosed : ∀ j < jStar,
      ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w) :
    let M := unambiguousRadixScheduler ntm
    ∀ m j, jStar - j = m → j ≤ jStar →
      ∃ pref : List Bool, ∀ bits : List Bool,
        (M.FirstHalting w bits (enterRadixRound ntm w.length
            (roundRadix State w.length j) .overflow) ∧
          M.replay w bits (enterRadixRound ntm w.length
            (roundRadix State w.length j) .overflow) = acceptRadixState) ↔
        ∃ rest, bits = pref ++ rest ∧
          M.FirstHalting w rest (enterRadixRound ntm w.length
            (roundRadix State w.length jStar) .accept) ∧
          M.replay w rest (enterRadixRound ntm w.length
            (roundRadix State w.length jStar) .accept) = acceptRadixState := by
  intro M m
  induction m with
  | zero =>
    intro j hm hj
    have hjEq : j = jStar := by omega
    subst j
    let B := roundRadix State w.length jStar
    obtain ⟨answer, callBits, hreachSTCON, hinnerIff⟩ :=
      modeSeedScheduler_readReply_unique ntm w jStar .overflow
    have hfalse : answer.reachable = false :=
      Bool.eq_false_iff.mpr fun ht =>
        ((modeConfigurationInstance_mem_overflow_iff ntm B w _).mp (hreachSTCON.mp ht)) hclosedStar
    refine ⟨callBits ++ [false], fun bits => ?_⟩
    dsimp only [M]
    rw [unambiguousRadixScheduler_wrap_call_iff]
    constructor
    · rintro ⟨ans, rest, hread, hf, hfin⟩
      obtain ⟨rfl, hEq⟩ := (hinnerIff bits ans rest).mp hread
      rw [hEq] at hf hfin
      simp only [radixRoundResume, hfalse, Bool.false_eq_true, ↓reduceIte] at hf hfin
      exact ⟨rest, by simp [List.append_assoc], hf, hfin⟩
    · rintro ⟨rest, rfl, hf, hfin⟩
      refine ⟨answer, rest, (hinnerIff _ _ _).mpr ⟨by simp [List.append_assoc], rfl⟩,
        by simpa [radixRoundResume, hfalse] using hf,
        by simpa [radixRoundResume, hfalse] using hfin⟩
  | succ m ih =>
    intro j hm hj
    have hjlt : j < jStar := by omega
    obtain ⟨prefNext, hnext⟩ := ih (j + 1) (by omega) (by omega)
    let B := roundRadix State w.length j
    obtain ⟨answer, callBits, hreachSTCON, hinnerIff⟩ :=
      modeSeedScheduler_readReply_unique ntm w j .overflow
    have htrue : answer.reachable = true :=
      hreachSTCON.mpr ((modeConfigurationInstance_mem_overflow_iff ntm B w _).mpr
        (hnotClosed j hjlt))
    have h4B : 4 * roundRadix State w.length j = roundRadix State w.length (j + 1) :=
      (roundRadix_succ w.length j).symm
    refine ⟨callBits ++ false :: prefNext, fun bits => ?_⟩
    dsimp only [M]
    rw [unambiguousRadixScheduler_wrap_call_iff]
    constructor
    · rintro ⟨ans, rest, hread, hf, hfin⟩
      obtain ⟨rfl, hEq⟩ := (hinnerIff bits ans rest).mp hread
      rw [hEq] at hf hfin
      simp only [radixRoundResume, htrue, ↓reduceIte, h4B] at hf hfin
      obtain ⟨tail, rfl, htf, htfin⟩ := (hnext rest).mp ⟨hf, hfin⟩
      exact ⟨tail, by simp [List.append_assoc], htf, htfin⟩
    · rintro ⟨tail, rfl, htf, htfin⟩
      have hstep := (hnext (prefNext ++ tail)).mpr ⟨tail, rfl, htf, htfin⟩
      refine ⟨answer, prefNext ++ tail,
        (hinnerIff _ _ _).mpr ⟨by simp [List.append_assoc], rfl⟩,
        by simpa [radixRoundResume, htrue, h4B] using hstep.1,
        by simpa [radixRoundResume, htrue, h4B] using hstep.2⟩

private theorem unambiguousRadixScheduler_boot_trace {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) :
    let M := unambiguousRadixScheduler ntm
    ∀ m i, w.length - i = m → i ≤ w.length →
      ∃ pref : List Bool, ∀ bits : List Bool,
        (M.FirstHalting w bits (bootRadixState i) ∧
          M.replay w bits (bootRadixState i) = acceptRadixState) ↔
        ∃ rest, bits = pref ++ rest ∧
          M.FirstHalting w rest (enterRadixRound ntm w.length
            (roundRadix State w.length 0) .overflow) ∧
          M.replay w rest (enterRadixRound ntm w.length
            (roundRadix State w.length 0) .overflow) = acceptRadixState := by
  intro M m
  induction m with
  | zero =>
    intro i hm hi
    obtain rfl : i = w.length := by omega
    refine ⟨[false], fun bits => ?_⟩
    cases bits with
    | nil => simp [M, unambiguousRadixScheduler, bootRadixState, acceptRadixState]
    | cons b rest =>
      rw [M.firstHalting_cons_iff, M.replay_cons, unambiguousRadixScheduler_step_boot_end ntm w b]
      cases b
      · simp [M, unambiguousRadixScheduler, bootRadixState]
      · simp only [ite_true]
        rw [M.replay_of_halted w (s := rejectRadixState) rfl]
        simp [rejectRadixState, acceptRadixState]
  | succ m ih =>
    intro i hm hi
    obtain ⟨prefNext, hnext⟩ := ih (i + 1) (by omega) (by omega)
    refine ⟨false :: prefNext, fun bits => ?_⟩
    cases bits with
    | nil => simp [M, unambiguousRadixScheduler, bootRadixState, acceptRadixState]
    | cons b rest =>
      rw [M.firstHalting_cons_iff, M.replay_cons,
        unambiguousRadixScheduler_step_boot_lt ntm w (by omega) b]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte,
          show M.halted (bootRadixState i) = false from rfl, true_and]
        rw [hnext rest]
        simp [List.cons_append]
      · simp only [ite_true]
        rw [M.replay_of_halted w (s := rejectRadixState) rfl]
        simp [rejectRadixState, acceptRadixState]

private theorem unambiguousRadixScheduler_exact_trace
    {k : ℕ} {State : Type} [Fintype State] (ntm : MultiTapeNTM k Bool State) :
    ∃ C, ∀ (w : List Bool) {j₀ : ℕ}
      (hclosed : Turing.InductiveCounting.Closed ntm (roundRadix State w.length j₀) w),
      let jStar := @Nat.find
        (fun j => Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w)
        (Classical.decPred _) ⟨j₀, hclosed⟩
      (∃ T, (unambiguousRadixScheduler ntm).HaltsWithin w T) ∧
      (∀ choices, (encUnambiguousRadixState
        ((unambiguousRadixScheduler ntm).run w choices)).length ≤
          C * (jStar + Nat.log2 w.length + 1)) ∧
      (ntm.Accepts w → ∃! bits,
        (unambiguousRadixScheduler ntm).FirstHalting w bits
          (unambiguousRadixScheduler ntm).init ∧
        (unambiguousRadixScheduler ntm).accept
          ((unambiguousRadixScheduler ntm).run w bits) = true) ∧
      (¬ ntm.Accepts w → ∀ bits,
        (unambiguousRadixScheduler ntm).FirstHalting w bits
          (unambiguousRadixScheduler ntm).init →
        (unambiguousRadixScheduler ntm).accept
          ((unambiguousRadixScheduler ntm).run w bits) = false) := by
  refine ⟨radixStateCoeff k State, fun w j₀ hclosed => ?_⟩
  intro jStar
  let M := unambiguousRadixScheduler ntm
  have hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w :=
    @Nat.find_spec (fun j => Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w)
      (Classical.decPred _) ⟨j₀, hclosed⟩
  have hnotClosed (j : ℕ) (hj : j < jStar) :
      ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w :=
    @Nat.find_min (fun j => Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w)
      (Classical.decPred _) ⟨j₀, hclosed⟩ j hj
  have hAcceptEq (choices : List Bool) :
      M.accept (M.run w choices) = true ↔ M.run w choices = acceptRadixState := by
    constructor
    · intro ha
      rcases unambiguousRadixScheduler_inv_run ntm w hclosedStar hnotClosed choices with
        ⟨_, _, heq⟩ | ⟨_, _, _, heq⟩ | ⟨_, heq⟩ | heq | heq
      · rw [heq] at ha
        cases ha
      · rw [heq] at ha
        cases ha
      · rw [heq] at ha
        cases ha
      · rw [heq] at ha
        cases ha
      · exact heq
    · intro heq
      rw [heq]
      rfl
  obtain ⟨prefBoot, hboot⟩ := unambiguousRadixScheduler_boot_trace ntm w w.length 0
    (Nat.sub_zero _) (Nat.zero_le _)
  obtain ⟨prefOv, hov⟩ := unambiguousRadixScheduler_overflowRound_trace ntm w hclosedStar
    hnotClosed jStar 0 (Nat.sub_zero _) (Nat.zero_le _)
  have hAcceptRound := unambiguousRadixScheduler_acceptRound_trace ntm w hclosedStar
  have hTotalIff (bits : List Bool) :
      (M.FirstHalting w bits M.init ∧ M.accept (M.run w bits) = true) ↔
      ∃ rest, bits = (prefBoot ++ prefOv) ++ rest ∧
        M.FirstHalting w rest (enterRadixRound ntm w.length
          (roundRadix State w.length jStar) .accept) ∧
        M.replay w rest (enterRadixRound ntm w.length
          (roundRadix State w.length jStar) .accept) = acceptRadixState := by
    rw [hAcceptEq bits]
    change (M.FirstHalting w bits (bootRadixState 0) ∧
      M.replay w bits (bootRadixState 0) = acceptRadixState) ↔ _
    rw [hboot bits]
    constructor
    · rintro ⟨mid, rfl, hm⟩
      obtain ⟨rest, rfl, hr⟩ := (hov mid).mp hm
      exact ⟨rest, by simp [List.append_assoc], hr⟩
    · rintro ⟨rest, rfl, hr⟩
      exact ⟨prefOv ++ rest, by simp [List.append_assoc], (hov _).mpr ⟨rest, rfl, hr⟩⟩
  refine ⟨⟨radixClock k State w.length jStar,
      unambiguousRadixScheduler_haltsWithin ntm w hclosedStar hnotClosed⟩,
    unambiguousRadixScheduler_length_run_le ntm w hclosedStar hnotClosed, ?_, ?_⟩
  · intro hacc
    obtain ⟨tail, htail, hunique⟩ := hAcceptRound.1 hacc
    refine ⟨(prefBoot ++ prefOv) ++ tail, (hTotalIff _).mpr ⟨tail, rfl, htail⟩, ?_⟩
    intro other hother
    obtain ⟨rest, rfl, hrest⟩ := (hTotalIff other).mp hother
    rw [hunique rest hrest]
  · intro hnacc bits hf
    refine Bool.eq_false_iff.mpr fun htr => ?_
    obtain ⟨rest, _, hrf, hrfin⟩ := (hTotalIff bits).mp ⟨hf, htr⟩
    exact hAcceptRound.2 hnacc rest hrf hrfin

/-- **Recognizer-to-unambiguous-decider lifting without space-constructibility:**
Every problem recognized by a (possibly non-halting) native `MultiTapeNTM` within space
`c₁ * s n + c₂`, for any `s` with `∀ n, Nat.log2 n ≤ s n` (constructible or not),
belongs to `USPACE enc s` with an all-branches-halting native `MultiTapeCTM`. -/
theorem mem_USPACE_of_recognizesInSpace
    {α : Type} {enc : α ↪ List Bool} {A : Set α} {s : ℕ → ℕ}
    (hs : ∀ n, Nat.log2 n ≤ s n) {k c₁ c₂ : ℕ} {State : Type} [Finite State]
    {ntm : MultiTapeNTM k Bool State}
    (h : ntm.RecognizesInSpace enc A fun a => c₁ * s (enc a).length + c₂) :
    A ∈ USPACE enc s := by
  classical
  let : Fintype State := Fintype.ofFinite State
  let M := unambiguousRadixScheduler ntm
  let J₀ : α → ℕ := fun a => 4 * (c₁ * s (enc a).length + c₂) + 1
  have hJ₀ (a : α) :
      Turing.InductiveCounting.Closed ntm (roundRadix State (enc a).length (J₀ a)) (enc a) :=
    (Turing.InductiveCounting.closed_iff_fits (card_lt_roundRadix _ _)).mpr fun _ hv =>
      fits_roundRadix_of_runsInSpace (h a).1 le_rfl hv
  let S : α → ℕ := fun a => s (enc a).length + 1
  obtain ⟨hq, hnext, hhalt, hacc⟩ := unambiguousRadixScheduler_parts_inSpace ntm
  obtain ⟨C, hexact⟩ := unambiguousRadixScheduler_exact_trace ntm
  have hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a := fun a =>
    Nat.add_le_add_right (hs (enc a).length) 1
  have hsize : ∃ c, ∀ a choices,
      (encUnambiguousRadixState ((M.withInit M.init).run (enc a) choices)).length ≤ c * S a := by
    refine ⟨C * (4 * c₁ + 4 * c₂ + 3), fun a choices => ?_⟩
    have hex := hexact (enc a) (hJ₀ a)
    let jStar := @Nat.find
      (fun j => Turing.InductiveCounting.Closed ntm (roundRadix State (enc a).length j) (enc a))
      (Classical.decPred _) ⟨J₀ a, hJ₀ a⟩
    have hjle : jStar ≤ J₀ a := Nat.find_min' ⟨J₀ a, hJ₀ a⟩ (hJ₀ a)
    have hprefix : (encUnambiguousRadixState (M.run (enc a) choices)).length ≤
        C * (jStar + Nat.log2 (enc a).length + 1) := hex.2.1 choices
    have hlogA : Nat.log2 (enc a).length ≤ s (enc a).length := hs (enc a).length
    have hsum : jStar + Nat.log2 (enc a).length + 1 ≤ (4 * c₁ + 4 * c₂ + 3) * S a := by
      dsimp only [J₀, S] at hjle ⊢
      have h1 : 4 * (c₁ * s (enc a).length + c₂) + 1 + s (enc a).length + 1 ≤
          (4 * c₁ + 4 * c₂ + 3) * (s (enc a).length + 1) := by
        nlinarith
      omega
    exact hprefix.trans (by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hsum)
  obtain ⟨R⟩ : Nonempty (NondeterministicQueryMachine.Routines M (fun _ => M.init) enc S) :=
    M.exists_routines hq hnext hhalt hacc (fun _ => M.init) S hlog (budget_const M.init) hsize
  let : Finite R.SF := R.finiteF
  let f : α → ℕ := fun a => if a ∈ A then 1 else 0
  let : Finite R.SI := R.finiteI
  let : ∀ b, Finite (R.SP b) := R.finiteP
  let CTM := NondeterministicQueryMachine.Native.countingMachine R.I R.P R.F R.C
  let L := R.k * (2 * R.c + 1)
  refine ⟨R.k, _, inferInstance, CTM, L, L, f, fun a => ?_,
    fun a => by by_cases ha : a ∈ A <;> simp [f, ha],
    fun a => by by_cases ha : a ∈ A <;> simp [f, ha]⟩
  have hex := hexact (enc a) (hJ₀ a)
  have hmachine : CTM.toNTM = R.machine :=
    NondeterministicQueryMachine.Native.toNTM_countingMachine R.I R.P R.F R.C
  have hcfg : Cfg.init CTM.initial (enc a) = R.machine.initCfg (enc a) :=
    congrArg (·.initCfg (enc a)) hmachine
  have hspace : CTM.toNTM.RunsInSpace (enc a) (L * s (enc a).length + L) := by
    rw [hmachine, ← Nat.mul_add_one]
    have hSpos : 1 ≤ S a := Nat.succ_le_succ (Nat.zero_le _)
    exact (R.runsInSpace a).mono (calc
      R.k * (2 * (R.c * S a) + 1) ≤ R.k * ((2 * R.c + 1) * S a) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ = L * S a := by ring)
  obtain ⟨_, hT⟩ := hex.1
  obtain ⟨clock, hclock⟩ := R.exists_runsInTime a hT
  refine ⟨hspace, clock, ?_, ?_⟩
  · rw [hcfg]
    exact NondeterministicQueryMachine.Native.countingMachine_haltsWithin R.I R.P R.F R.C hclock
  · rw [hcfg, ← Nat.cast_inj (R := ℕ∞), R.acceptCount_eq_encard_firstHalting a hclock]
    by_cases ha : a ∈ A
    · have haccW : ntm.Accepts (enc a) := (h a).2.mp ha
      obtain ⟨bits, hbits, hunique⟩ := hex.2.2.1 haccW
      have hset : {trace : List Bool |
          M.FirstHalting (enc a) trace M.init ∧
          M.accept (M.replay (enc a) trace M.init) = true} = {bits} := by
        ext trace
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ht => hunique trace ht, fun ht => ht ▸ hbits⟩
      rw [hset, Set.encard_singleton]
      simp [f, ha]
    · have hnaccW : ¬ ntm.Accepts (enc a) := fun haccW => ha ((h a).2.mpr haccW)
      have hset : {trace : List Bool |
          M.FirstHalting (enc a) trace M.init ∧
          M.accept (M.replay (enc a) trace M.init) = true} = ∅ := by
        ext trace
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hf htr
        exact absurd (htr.symm.trans (hex.2.2.2 hnaccW trace hf)) (by decide)
      rw [hset, Set.encard_empty]
      simp [f, ha]

/-- **`NSPACE(s) = USPACE(s)` without space-constructibility**, for every bound `s` with
`∀ n, Nat.log2 n ≤ s n`, native multi-tape machines, and arbitrary injective binary encodings. -/
theorem NSPACE_eq_USPACE {α : Type} (enc : α ↪ List Bool) {s : ℕ → ℕ}
    (hs : ∀ n, Nat.log2 n ≤ s n) :
    NSPACE enc s = USPACE enc s := by
  refine le_antisymm ?_ USPACE_subset_NSPACE
  rintro A ⟨k, State, hfin, ntm, c₁, c₂, hdec⟩
  exact mem_USPACE_of_recognizesInSpace hs hdec.recognizesInSpace

/-- **Complement closure of unambiguous space (`USPACE(s) = coUSPACE(s)`)** for every bound `s`
with `∀ n, Nat.log2 n ≤ s n`. -/
theorem compl_mem_USPACE {α : Type} {enc : α ↪ List Bool} {A : Set α} {s : ℕ → ℕ}
    (hs : ∀ n, Nat.log2 n ≤ s n) (hA : A ∈ USPACE enc s) :
    Aᶜ ∈ USPACE enc s :=
  (NSPACE_eq_USPACE enc hs) ▸ compl_mem_NSPACE hs (USPACE_subset_NSPACE hA)

end Cslib.Complexity
