/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Universal.Interpreter.Native
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Foundations.Control.Monad.StateT

public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.BitString
import CslibFrontier.Tactic.SuppCases

/-!
# Retained stateful handlers for native universal queries

This module supplies the executable query seam needed to close a retained fixed-channel universal
interpreter against a local stateful handler. The source operation, request and suspended
configuration remain typed data. An actual supplied `NativeOracleProgram` executes the handler;
the retained continuation decodes the reply, updates the source configuration and returns the new
handler state.

The construction does not hide the handler behind a semantic callback. Its final witness contains
the composed finite-control machine, state encoding, phase accounting and generated description.
A handler with no external channels specializes the branch to a closed `MultiTapePTM` fragment.

The locally installed handler receives the selected operation, the encoded request and its
private state. Its retained compiler emits a raw reply and the next private state. The controller
copies the specified raw prefix, decodes it and updates the source and handler state together.
The finite-state instance bounds time over an enclosure of the loop states. At each query it
includes every bounded raw reply paired with every possible private state. The handler supplies
its own native artifact and a clock bound for reply installation on supported outputs.

* `run_handlerRunProgram_eq_runState` gives the source output together with the final handler
  state, including rejection of malformed operation counts.
* `runWith_artifact_machine` identifies the output distribution of the closed clocked machine.
* `time_queryBranch`, `time_handlerLoopArtifact` and `time_artifact` account for the installed
  query, the additional stopping round and the output copy. The deterministic raw-prefix
  compiler also bounds its time and workspace by the raw length and requested count. Whole-run
  independent workspace, an online polynomial clock and a concrete production handler remain open.

## References

The retained handler installation and its resource accounting are original to this module.
-/

public section

namespace Turing.MultiTapePTM.Universal.NativeHandler

open Cslib Cslib.Probability Turing.MultiTapeMachine Turing.MultiTapeTM
  Turing.MultiTapeTM.Internal Turing.MultiTapePTM.Internal
open Turing.MultiTapePTM.Universal
open Turing.MultiTapePTM.Universal.NativeInterpreter

variable {HandlerState α : Type} {r external : ℕ} {encHandlerState : HandlerState ↪ List Bool}

/-! ### Typed handler boundary -/

/-- A local stateful-handler call. -/
structure HandlerCall (r : ℕ) (HandlerState : Type) where
  /-- Source operation requested from the handler. -/
  operation : Fin r
  /-- Boolean request word supplied to the handler. -/
  request : List Bool
  /-- Current private handler state. -/
  state : HandlerState

/-- Encode operation, request and state in that order. -/
enc_structure eHandlerCall (r : ℕ) (encHandlerState : HandlerState ↪ List Bool) :
    HandlerCall r HandlerState where
  operation : (eOperation r), request : encBits, state : encHandlerState

/-- A local handler's raw reply and updated private state. -/
structure HandlerResult (HandlerState : Type) where
  /-- Raw Boolean reply word. -/
  reply : List Bool
  /-- Updated private handler state. -/
  state : HandlerState

/-- Encode reply then updated handler state. -/
enc_structure eHandlerResult (encHandlerState : HandlerState ↪ List Bool) :
    HandlerResult HandlerState where
  reply : encBits, state : encHandlerState

/-- One validated source query together with the private state of the installed handler. -/
structure QueryInput (r : ℕ) (HandlerState : Type) where
  /-- Suspended source interpreter state. -/
  source : NativeInterpreter.LoopState
  /-- Requested source operation. -/
  operation : Fin r
  /-- Unary source request. -/
  request : List ℕ
  /-- Source continuation tag. -/
  next : ℕ
  /-- Suspended source configuration. -/
  pending : ICfg
  /-- Current private handler state. -/
  handlerState : HandlerState

/-- Encode source, operation, request, continuation, configuration and handler state in order. -/
enc_structure eQueryInput (r : ℕ) (encHandlerState : HandlerState ↪ List Bool) :
    QueryInput r HandlerState where
  source : eLoopState, operation : (eOperation r), request : (encList encUnary),
  next : encUnary, pending : eICfg, handlerState : encHandlerState

/-- State retained after one installed source query. -/
structure RetainedState (HandlerState : Type) where
  /-- Updated source interpreter state. -/
  source : NativeInterpreter.LoopState
  /-- Updated private handler state. -/
  handlerState : HandlerState
deriving Inhabited

/-- Encode the source state then the handler state. -/
enc_structure eRetainedState (encHandlerState : HandlerState ↪ List Bool) :
    RetainedState HandlerState where
  source : eLoopState, handlerState : encHandlerState

/-- The updated source loop state and installed-handler state, wrapped in the nonempty option used
by the outer retained loop. -/
abbrev QueryResult (HandlerState : Type) :=
  Option (RetainedState HandlerState)

/-- Encoding of the complete result of one installed source query. -/
abbrev eQueryResult (encHandlerState : HandlerState ↪ List Bool) :
    QueryResult HandlerState ↪ List Bool :=
  encSilentOption (eRetainedState encHandlerState)

/-- Marshal the typed source request into the Boolean word consumed by a local handler. -/
@[expose] def handlerCall (input : QueryInput r HandlerState) : HandlerCall r HandlerState :=
  { operation := input.operation
    request := encList encUnary input.request
    state := input.handlerState }

/-- Copy the permitted raw handler-reply prefix, decode it and install it in the suspended source
configuration. This is definitionally the same order as the open interpreter: raw-bit prefix
first, unary-frame decoding second, and source-fuel truncation last. -/
def installReply (input : QueryInput r HandlerState)
    (result : HandlerResult HandlerState) : QueryResult HandlerState :=
  let reply := result.reply.take input.source.replyBits
  let decoded := (frames reply).map List.length |>.take input.source.fuel
  let next := input.pending.receive input.operation input.next decoded
  some { source := advance input.source next, handlerState := result.state }

/-- The exact stateful semantics executed by the retained query branch. -/
noncomputable def queryProgram
    (handler : HandlerCall r HandlerState →
      WordOracleComp (Fin external) (HandlerResult HandlerState))
    (input : QueryInput r HandlerState) :
    WordOracleComp (Fin external) (QueryResult HandlerState) :=
  NativeOracleProgram.capturedProgram
    (fun query => handler (handlerCall query))
    (fun postInput => pure (installReply postInput.1 postInput.2)) input

/-! ### Retained marshalling -/

private abbrev eQueryTail₁ (r : ℕ) (encHandlerState : HandlerState ↪ List Bool) :=
  encProd (eOperation r)
    (encProd (encList encUnary) (encProd encUnary (encProd eICfg encHandlerState)))

private def queryFields (input : QueryInput r HandlerState) :=
  (input.source,
    (input.operation, (input.request, (input.next, (input.pending, input.handlerState)))))

private noncomputable def sourceCompiler (r : ℕ) (encHandlerState : HandlerState ↪ List Bool) :
    NativeCompiler (fun input : QueryInput r HandlerState => input.source)
      (eQueryInput r encHandlerState) eLoopState :=
  (NativeCompiler.first eLoopState (eQueryTail₁ r encHandlerState)).ofInputEq
    (encIn := eQueryInput r encHandlerState) queryFields fun _ => rfl

private noncomputable def tail₁Compiler (r : ℕ) (encHandlerState : HandlerState ↪ List Bool) :=
  (NativeCompiler.second eLoopState (eQueryTail₁ r encHandlerState)).ofInputEq
    (encIn := eQueryInput r encHandlerState) queryFields fun _ => rfl

private noncomputable def operationCompiler (r : ℕ) (encHandlerState : HandlerState ↪ List Bool) :=
  pairFst (tail₁Compiler r encHandlerState)

private noncomputable def requestCompiler (r : ℕ) (encHandlerState : HandlerState ↪ List Bool) :=
  pairFst (pairSnd (tail₁Compiler r encHandlerState))

private noncomputable def nextCompiler (r : ℕ) (encHandlerState : HandlerState ↪ List Bool) :=
  pairFst (pairSnd (pairSnd (tail₁Compiler r encHandlerState)))

private noncomputable def pendingCompiler (r : ℕ) (encHandlerState : HandlerState ↪ List Bool) :=
  pairFst (pairSnd (pairSnd (pairSnd (tail₁Compiler r encHandlerState))))

private noncomputable def handlerStateCompiler (r : ℕ)
    (encHandlerState : HandlerState ↪ List Bool) :=
  pairSnd (pairSnd (pairSnd (pairSnd (tail₁Compiler r encHandlerState))))

private noncomputable def classifiedOfOutputEq {Alpha Beta Gamma : Type}
    {f : Alpha → Beta} {g : Alpha → Gamma}
    {encIn : Alpha ↪ List Bool} {encMid : Beta ↪ List Bool}
    {encOut : Gamma ↪ List Bool}
    (compiler : ClassifiedCompiler f encIn encMid)
    (henc : ∀ input, encOut (g input) = encMid (f input)) :
    ClassifiedCompiler g encIn encOut where
  compiler := compiler.compiler.ofOutputEq henc
  online := compiler.online
  time_eq := compiler.time_eq

/-- Retained operation/request/state marshalling for one local handler call. -/
private noncomputable def handlerCallCompiler (r : ℕ)
    (encHandlerState : HandlerState ↪ List Bool) :
    ClassifiedCompiler (handlerCall : QueryInput r HandlerState → HandlerCall r HandlerState)
      (eQueryInput r encHandlerState) (eHandlerCall r encHandlerState) :=
  let operation := ClassifiedCompiler.inPhase .tags (operationCompiler r encHandlerState)
  let request := ClassifiedCompiler.inPhase .marshalling
    ((requestCompiler r encHandlerState).ofOutputEq fun _ => rfl)
  let state := ClassifiedCompiler.inPhase .controller (handlerStateCompiler r encHandlerState)
  classifiedOfOutputEq (operation.pair (request.pair state)) fun _ => rfl

/-! ### Retained reply installation -/

private abbrev PostInput (r : ℕ) (HandlerState : Type) :=
  QueryInput r HandlerState × HandlerResult HandlerState
private abbrev ePostInput (r : ℕ) (encHandlerState : HandlerState ↪ List Bool) :
    PostInput r HandlerState ↪ List Bool :=
  encProd (eQueryInput r encHandlerState) (eHandlerResult encHandlerState)

private noncomputable def postResultCompiler (r : ℕ)
    (encHandlerState : HandlerState ↪ List Bool) :=
  NativeCompiler.second (eQueryInput r encHandlerState) (eHandlerResult encHandlerState)

/-- Retained raw-reply decoding, source-symbol truncation, source-state update and handler-state
threading. -/
private noncomputable def installReplyCompiler (r : ℕ)
    (encHandlerState : HandlerState ↪ List Bool) :
    ClassifiedCompiler
      (fun input : PostInput r HandlerState => installReply input.1 input.2)
      (ePostInput r encHandlerState) (eQueryResult encHandlerState) := by
  let query := ClassifiedCompiler.inPhase .marshalling
    (NativeCompiler.first (eQueryInput r encHandlerState) (eHandlerResult encHandlerState))
  let source := (ClassifiedCompiler.inPhase .controller
    (sourceCompiler r encHandlerState)).comp query
  let operation := (ClassifiedCompiler.inPhase .tags
    (operationCompiler r encHandlerState)).comp query
  let next := (ClassifiedCompiler.inPhase .tags
    (nextCompiler r encHandlerState)).comp query
  let pending := (ClassifiedCompiler.inPhase .parsing
    (pendingCompiler r encHandlerState)).comp query
  let fuel := (ClassifiedCompiler.inPhase .controller fuelCompiler).comp source
  let resultFields (res : HandlerResult HandlerState) := (res.reply, res.state)
  let reply := ClassifiedCompiler.inPhase .replyCopy
    (((NativeCompiler.first encBits encHandlerState).ofInputEq
      (encIn := eHandlerResult encHandlerState) resultFields fun _ => rfl).comp
      (postResultCompiler r encHandlerState))
  let replyBits := (ClassifiedCompiler.inPhase .replyCopy replyBitsCompiler).comp source
  let retained := (ClassifiedCompiler.inPhase .replyCopy NativeCompiler.takeBits).comp
    (reply.pair replyBits)
  let decoded := (ClassifiedCompiler.inPhase .codec
    NativeCompiler.unaryListDecoder).comp retained
  let sourceSymbols := (ClassifiedCompiler.inPhase .codec
    (NativeCompiler.takeUnary encUnary)).comp (decoded.pair fuel)
  let receiveInput := pending.pair (operation.pair (next.pair sourceSymbols))
  let received := (ClassifiedCompiler.inPhase .localStep
    (ICfg.receiveCompiler r)).comp receiveInput
  let advanced := (ClassifiedCompiler.inPhase .controller advanceCompiler).comp
    (source.pair received)
  let state := ClassifiedCompiler.inPhase .controller
    (((NativeCompiler.second encBits encHandlerState).ofInputEq
      (encIn := eHandlerResult encHandlerState) resultFields fun _ => rfl).comp
      (postResultCompiler r encHandlerState))
  let present := (ClassifiedCompiler.inPhase .controller
    (NativeCompiler.optionSome (encProd eLoopState encHandlerState))).comp (advanced.pair state)
  exact classifiedOfOutputEq present fun _ => rfl

/-- The deterministic retained continuation after a local handler returns. -/
noncomputable def installReplyArtifact (external r : ℕ)
    (encHandlerState : HandlerState ↪ List Bool) :
    NativeOracleProgram external
      (fun input : QueryInput r HandlerState × HandlerResult HandlerState =>
        pure (installReply input.1 input.2))
      (encProd (eQueryInput r encHandlerState) (eHandlerResult encHandlerState))
      (eQueryResult encHandlerState) :=
  NativeOracleProgram.ofCompiler (r := external)
    (installReplyCompiler r encHandlerState)

/-- Execute an actual retained stateful handler after retained call marshalling. -/
noncomputable def preparedHandler (r : ℕ)
    (encHandlerState : HandlerState ↪ List Bool)
    {handler : HandlerCall r HandlerState →
      WordOracleComp (Fin external) (HandlerResult HandlerState)}
    (artifact : NativeOracleProgram external handler
      (eHandlerCall r encHandlerState) (eHandlerResult encHandlerState)) :
    NativeOracleProgram external (fun input => handler (handlerCall input))
      (eQueryInput r encHandlerState) (eHandlerResult encHandlerState) :=
  NativeOracleProgram.preprocess (handlerCallCompiler r encHandlerState) artifact

/-- A phasewise bound for the retained reply installer on every result supported by the supplied
handler artifact. This is deliberately a support-local construction obligation: callers need not
bound impossible handler states or replies. -/
@[expose]
def PostBound (r : ℕ) (encHandlerState : HandlerState ↪ List Bool)
    (handler : HandlerCall r HandlerState →
      WordOracleComp (Fin external) (HandlerResult HandlerState))
    (postOnline : OnlineAccounting (QueryInput r HandlerState)) : Prop :=
  ∀ input (OracleState : Type)
    (oracle : Fin external × List Bool → StateT OracleState PMF (List Bool))
    (state : OracleState) (result : HandlerResult HandlerState) (state' : OracleState),
    (result, state') ∈
      (ProbOracleComp.runWith oracle (handler (handlerCall input)) state).support →
    ∀ phase,
      (installReplyArtifact external r encHandlerState).online.time phase (input, result) ≤
          postOnline.time phase input

section QueryBranch

variable (r : ℕ)
  (encHandlerState : HandlerState ↪ List Bool)
  {handler : HandlerCall r HandlerState →
    WordOracleComp (Fin external) (HandlerResult HandlerState)}
  (artifact : NativeOracleProgram external handler
    (eHandlerCall r encHandlerState) (eHandlerResult encHandlerState))
  (postOnline : OnlineAccounting (QueryInput r HandlerState))
  (hpost : PostBound r encHandlerState handler postOnline)

/-- Install one actual retained stateful handler in a validated source-query branch. The caller's
phasewise post bound covers continuation costs only on results in the supplied handler artifact's
support. Raw replies are always copied through the canonical retained `NativeCompiler.takeBits`;
the bound carries no reply-length assumption. The resulting witness retains the composed
finite-control machine and has no semantic handler callback beyond `artifact`'s certified program.
For `external = 0` this is a closed native query branch. -/
noncomputable def queryBranch :
    NativeOracleProgram external (queryProgram handler)
      (eQueryInput r encHandlerState) (eQueryResult encHandlerState) :=
  NativeOracleProgram.sequenceCaptured
    (preparedHandler r encHandlerState artifact)
    (installReplyArtifact external r encHandlerState) postOnline hpost

/-- Exact construction-assigned branch time: retained caller framing and handler execution,
followed by the phasewise reply-installer bound and the outer composition overhead. -/
theorem time_queryBranch (input : QueryInput r HandlerState) :
    (queryBranch r encHandlerState artifact postOnline hpost).time input =
      5 * ((NativeCompiler.encodeFrame (eQueryInput r encHandlerState)).time input +
        (preparedHandler r encHandlerState artifact).time input) +
          postOnline.totalTime input + 9 :=
  NativeOracleProgram.time_sequenceCaptured _ _ _ _ _

/-- On every supported handler result, each reply-installer phase is charged by the final branch
clock through the declared componentwise continuation ledger. -/
theorem installReplyTime_le_queryBranch
    (input : QueryInput r HandlerState) (OracleState : Type)
    (oracle : Fin external × List Bool → StateT OracleState PMF (List Bool))
    (state : OracleState) (result : HandlerResult HandlerState) (state' : OracleState)
    (hresult : (result, state') ∈
      (ProbOracleComp.runWith oracle (handler (handlerCall input)) state).support)
    (phase : OnlinePhase) :
    (installReplyArtifact external r encHandlerState).online.time phase (input, result) ≤
      (queryBranch r encHandlerState artifact postOnline hpost).time input := by
  calc
    _ ≤ postOnline.time phase input :=
      hpost input OracleState oracle state result state' hresult phase
    _ ≤ postOnline.totalTime input := postOnline.time_le_totalTime phase input
    _ ≤ (queryBranch r encHandlerState artifact postOnline hpost).time input := by
      rw [time_queryBranch]
      omega

end QueryBranch

/-- The retained branch calls the encoded operation/request/state triple, copies exactly the raw
reply prefix permitted by `replyBits`, decodes unary source symbols, truncates them to source fuel,
installs the reply and returns the handler's updated state. -/
theorem queryProgram_apply
    (handler : HandlerCall r HandlerState →
      WordOracleComp (Fin external) (HandlerResult HandlerState))
    (input : QueryInput r HandlerState) :
    queryProgram handler input = (do
      let result ← handler
        { operation := input.operation
          request := encList encUnary input.request
          state := input.handlerState }
      let reply := result.reply.take input.source.replyBits
      let decoded := (frames reply).map List.length |>.take input.source.fuel
      let next := input.pending.receive input.operation input.next decoded
      pure (some { source := advance input.source next, handlerState := result.state })) := by
  simp [queryProgram, handlerCall, installReply, NativeOracleProgram.capturedProgram]

/-! ### Closed retained handler loop -/

/-- Runtime source input together with the initial private state of an installed handler. -/
structure HandlerRunInput (HandlerState : Type) where
  /-- Runtime first-order source program, input and bounds. -/
  source : RunInput
  /-- Initial private handler state. -/
  handlerState : HandlerState

/-- Encode the runtime source input followed by the initial handler state. -/
enc_structure eHandlerRunInput (encHandlerState : HandlerState ↪ List Bool) :
    HandlerRunInput HandlerState where
  source : eRunInput, handlerState : encHandlerState

/-- Observable result of a valid closed run. -/
structure HandlerRunOutput (HandlerState : Type) where
  /-- Final source output word. -/
  output : List ℕ
  /-- Final private handler state. -/
  handlerState : HandlerState

/-- Encode the final source output followed by the final handler state. -/
enc_structure eHandlerRunOutput (encHandlerState : HandlerState ↪ List Bool) :
    HandlerRunOutput HandlerState where
  output : (encList encUnary), handlerState : encHandlerState

/-- Proof decoder for the paired retained state. It is consumed only by the typed iteration
certificate and is not installed or executed. -/
def retainedStateDecoder {encHandlerState : HandlerState ↪ List Bool}
    (handlerStateDecoder : Decoder encHandlerState) :
    Decoder (eRetainedState encHandlerState) :=
  (Decoder.pair loopStateDecoder handlerStateDecoder).map
    (fun state => { source := state.1, handlerState := state.2 })
    (fun state => (state.source, state.handlerState))
    (fun _ => rfl) fun _ => rfl

/-- Initialize the source loop and retain the caller-supplied private handler state. A malformed
runtime operation count becomes an exhausted retained state, so the source result is `[]` while
the caller's handler state remains observable. -/
@[expose] def initialHandlerState (r : ℕ) (input : HandlerRunInput HandlerState) :
    QueryResult HandlerState :=
  some
    { source := (initialState r input.source).getD default
      handlerState := input.handlerState }

/-- Runtime source-round schedule of a retained handler state. -/
@[expose] def handlerRounds : QueryResult HandlerState → ℕ
  | none => 0
  | some state => state.source.remaining

/-- Return the final source output and private handler state together. The absent case is only the
total compiler fallback: exact retained runs finish in a present state. -/
@[expose] def handlerOutput [Inhabited HandlerState] :
    QueryResult HandlerState → HandlerRunOutput HandlerState
  | none => { output := [], handlerState := default }
  | some state => { output := state.source.cfg.output, handlerState := state.handlerState }

@[simp]
theorem handlerOutput_some [Inhabited HandlerState] (state : RetainedState HandlerState) :
    handlerOutput (some state) =
      { output := state.source.cfg.output, handlerState := state.handlerState } := rfl

/-- Local source commands advance the source state and preserve private handler state. -/
@[expose] def localUpdate (input : RetainedState HandlerState × ICfg) :
    RetainedState HandlerState :=
  { source := advance input.1.source input.2
    handlerState := input.1.handlerState }

/-- Marshal a selected source query and the retained private state into the installed-handler
boundary. The total local-command fallback is never executed because `bodyWithQueryBranch`
dispatches on the command tag before entering this artifact. -/
@[expose] def handlerQueryInput (r : ℕ)
    (input : RetainedCommandInput (r + 1) (RetainedState HandlerState)) :
    QueryInput (r + 1) HandlerState :=
  let payload := retainedCommandQueryPayload (r + 1) 0 input
  { source := input.1.source
    operation := payload.operation
    request := payload.request
    next := payload.next
    pending := payload.pending
    handlerState := input.1.handlerState }

/-- On an actual query command, handler marshalling preserves every source and handler field. -/
@[simp]
theorem handlerQueryInput_query (r : ℕ) (state : RetainedState HandlerState)
    (operation : Fin (r + 1)) (request : List ℕ) (next : ℕ) (pending : ICfg) :
    handlerQueryInput r (state, .query operation request next pending) =
      { source := state.source
        operation
        request
        next
        pending
        handlerState := state.handlerState } := by
  simp [handlerQueryInput, retainedCommandQueryPayload_query]

/-- Closed query semantics installed in the generic body. -/
noncomputable def handlerCommandProgram (r : ℕ)
    (handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (input : RetainedCommandInput (r + 1) (RetainedState HandlerState)) :
    WordOracleComp (Fin 0) (QueryResult HandlerState) :=
  queryProgram handler (handlerQueryInput r input)

/-- The installed query program invokes the supplied handler, truncates and decodes its raw reply,
updates the suspended source and retains the returned private state. -/
theorem handlerCommandProgram_query (r : ℕ)
    (handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (state : RetainedState HandlerState) (operation : Fin (r + 1))
    (request : List ℕ) (next : ℕ) (pending : ICfg) :
    handlerCommandProgram r handler (state, .query operation request next pending) = (do
      let result ← handler
        { operation
          request := encList encUnary request
          state := state.handlerState }
      let reply := result.reply.take state.source.replyBits
      let decoded := (frames reply).map List.length |>.take state.source.fuel
      let cfg := pending.receive operation next decoded
      pure (some
        { source := advance state.source cfg
          handlerState := result.state })) := by
  simpa [handlerCommandProgram] using
    queryProgram_apply handler
      { source := state.source
        operation
        request
        next
        pending
        handlerState := state.handlerState }

/-! ### Stateful source semantics -/

/-- Run one installed handler call as the stateful oracle seen by the original open interpreter.
The handler's own private samples remain fresh, and its returned state becomes the next oracle
state. -/
@[expose] noncomputable def localHandlerOracle
    (handler : HandlerCall r HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (query : Fin r × List Bool) : StateT HandlerState ProbComp (List Bool) :=
  fun state => do
    let result ← (handler { operation := query.1, request := query.2, state }).run
      (fun impossible => impossible.1.elim0)
    pure (result.reply, result.state)

/-- The same handler lifted before closing its impossible external channel. This form is used to
compare the concrete retained controller with stateful interpretation of `Universal.run`.
-/
private noncomputable def localHandlerProgram
    (handler : HandlerCall r HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (query : Fin r × List Bool) :
    StateT HandlerState (WordOracleComp (Fin 0)) (List Bool) :=
  fun state => do
    let result ← handler { operation := query.1, request := query.2, state }
    pure (result.reply, result.state)

/-- Interpret an open Boolean-word program through the locally installed stateful handler, while
keeping the handler's impossible external channel in the resulting program type. -/
private noncomputable def runWithLocalHandler
    (handler : HandlerCall r HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (program : WordOracleComp (Fin r) α) (state : HandlerState) :
    WordOracleComp (Fin 0) (α × HandlerState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (localHandlerProgram handler)) program).run state

private theorem sample_run_empty (program : WordOracleComp (Fin 0) α) :
    ProbOracleComp.sample (program.run (fun impossible => impossible.1.elim0)) = program := by
  induction program using ProbOracleComp.induction with
  | pure value => simp
  | sample_bind n next ih =>
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.sample_bind]
      apply congrArg (ProbOracleComp.sample (ProbComp.unifFin n) >>= ·)
      funext value
      exact ih value
  | query_bind query next ih => exact query.1.elim0

/-- Closing the impossible channel after handler installation is exactly the ordinary
`ProbOracleComp.runState` execution, including the final private state. -/
private theorem run_runWithLocalHandler
    (handler : HandlerCall r HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (program : WordOracleComp (Fin r) α) (state : HandlerState) :
    (runWithLocalHandler handler program state).run (fun impossible => impossible.1.elim0) =
      (program.runState (localHandlerOracle handler)).run state := by
  have hsample :
      ProbOracleComp.sample
          ((program.runState (localHandlerOracle handler)).run state) =
        runWithLocalHandler handler program state := by
    rw [ProbOracleComp.runState, ProbOracleComp.sample_run_interpret]
    unfold runWithLocalHandler
    congr 2 with q t : 2
    cases q with
    | inl n => rfl
    | inr query =>
        simp [StateT.run, localHandlerOracle, localHandlerProgram,
          sample_run_empty]
  calc
    _ = (ProbOracleComp.sample (spec := fun _ : Fin 0 × List Bool => List Bool)
        ((program.runState (localHandlerOracle handler)).run state)).run
          (fun impossible => impossible.1.elim0) :=
      congrArg (fun closed : WordOracleComp (Fin 0) (α × HandlerState) =>
        closed.run (fun impossible => impossible.1.elim0)) hsample.symm
    _ = _ := ProbOracleComp.run_sample _ _

private def retainedFields (s : RetainedState HandlerState) := (s.source, s.handlerState)

private noncomputable opaque retainedHandlerStateCompiler
    (encHandlerState : HandlerState ↪ List Bool) :
    NativeCompiler RetainedState.handlerState (eRetainedState encHandlerState) encHandlerState :=
  (NativeCompiler.second eLoopState encHandlerState).ofInputEq
    (encIn := eRetainedState encHandlerState) retainedFields fun _ => rfl

private noncomputable opaque retainedSourceCompiler
    (encHandlerState : HandlerState ↪ List Bool) :
    NativeCompiler RetainedState.source (eRetainedState encHandlerState) eLoopState :=
  (NativeCompiler.first eLoopState encHandlerState).ofInputEq
    (encIn := eRetainedState encHandlerState) retainedFields fun _ => rfl

private noncomputable def localUpdateCompiler
    (encHandlerState : HandlerState ↪ List Bool) :
    NativeCompiler (localUpdate : RetainedState HandlerState × ICfg → RetainedState HandlerState)
      (encProd (eRetainedState encHandlerState) eICfg)
      (eRetainedState encHandlerState) :=
  let retained := NativeCompiler.first (eRetainedState encHandlerState) eICfg
  let advanced := advanceCompiler.comp
    (((retainedSourceCompiler encHandlerState).comp retained).pair
      (NativeCompiler.second (eRetainedState encHandlerState) eICfg))
  (advanced.pair ((retainedHandlerStateCompiler encHandlerState).comp retained)).ofOutputEq
    fun _ => rfl

private noncomputable opaque handlerQueryInputCompiler (r : ℕ)
    (encHandlerState : HandlerState ↪ List Bool) :
    NativeCompiler (handlerQueryInput r)
      (eRetainedCommandInput (r + 1) (eRetainedState encHandlerState))
      (eQueryInput (r + 1) encHandlerState) :=
  let retained := NativeCompiler.first (eRetainedState encHandlerState) (eCommand (r + 1))
  let encState := eRetainedState encHandlerState
  (((retainedSourceCompiler encHandlerState).comp retained).pair
    ((queryOperationCompiler (r + 1) 0 encState).pair
      ((queryRequestCompiler (r + 1) 0 encState).pair
        ((queryNextCompiler (r + 1) 0 encState).pair
          ((queryCfgCompiler (r + 1) 0 encState).pair
            ((retainedHandlerStateCompiler encHandlerState).comp retained)))))).ofOutputEq
    fun _ => rfl

/-- Retained closed query artifact on the narrow command boundary. The actual handler branch is
the previously certified `queryBranch`; this preprocessor only marshals the selected command. -/
noncomputable def handlerQueryArtifact (r : ℕ)
    (encHandlerState : HandlerState ↪ List Bool)
    {handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState)}
    (handlerArtifact : NativeOracleProgram 0 handler
      (eHandlerCall (r + 1) encHandlerState) (eHandlerResult encHandlerState))
    (postOnline : OnlineAccounting (QueryInput (r + 1) HandlerState))
    (hpost : PostBound (r + 1) encHandlerState handler postOnline) :
    NativeOracleProgram 0 (handlerCommandProgram r handler)
      (eRetainedCommandInput (r + 1) (eRetainedState encHandlerState))
      (eQueryResult encHandlerState) :=
  NativeOracleProgram.preprocess
    (ClassifiedCompiler.inPhase .marshalling
      (handlerQueryInputCompiler r encHandlerState))
    (queryBranch (r + 1) encHandlerState handlerArtifact postOnline hpost)

/-- Exact one-round semantics of the installed handler controller. -/
noncomputable def handlerBodyProgram [Inhabited HandlerState] (r : ℕ)
    (handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState)) :
    QueryResult HandlerState → WordOracleComp (Fin 0) (QueryResult HandlerState) :=
  bodyProgramWithQueryBranch (r + 1) RetainedState.source localUpdate
    (handlerCommandProgram r handler)

private def withDynamicHandlerState (template : LoopState) (remaining : ℕ) (cfg : ICfg)
    (handlerState : HandlerState) : RetainedState HandlerState :=
  { source := { template with remaining, cfg }
    handlerState }

private theorem handlerBodyProgram_withDynamic [Inhabited HandlerState] (r : ℕ)
    (handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (template : LoopState) (remaining : ℕ) (cfg : ICfg) (handlerState : HandlerState) :
    handlerBodyProgram r handler
        (some (withDynamicHandlerState template (remaining + 1) cfg handlerState)) =
      (fun result => some
        (withDynamicHandlerState template remaining result.1 result.2)) <$>
        runWithLocalHandler handler
          (wordStep (r + 1) template.desc template.input template.fuel template.replyBits cfg)
          handlerState := by
  have hremaining :
      (withDynamicHandlerState template (remaining + 1) cfg handlerState).source.remaining ≠ 0 := by
    simp [withDynamicHandlerState]
  cases hcontrol : cfg.control with
  | none =>
      rw [handlerBodyProgram, bodyProgramWithQueryBranch_halted _ _ _ _ _ hremaining]
      · simp [runWithLocalHandler, wordStep, hcontrol, withDynamicHandlerState, localUpdate,
          advance]
      · exact hcontrol
  | some control =>
      rw [handlerBodyProgram, bodyProgramWithQueryBranch_active _ _ _ _ _ control hremaining]
      · rw [activeProgramWithQueryBranch_apply]
        simp only [runWithLocalHandler, wordStep, hcontrol, OracleComp.interpret_bind,
          StateT.run_bind, ProbOracleComp.run_interpret_lift_sample, bind_map_left, map_bind]
        apply congrArg (ProbOracleComp.sample (ProbComp.uniform Bool) >>= ·)
        funext coin
        dsimp only [withDynamicHandlerState]
        cases hcommand : cfg.commandAt (r + 1) template.desc template.input coin with
        | «local» next => simp [localUpdate, advance]
        | query operation request next pending =>
            simp [handlerCommandProgram_query, advance, unaryListDecoder, Decoder.list,
              Decoder.unary, Cslib.StateT.map_apply, StateT.run, localHandlerProgram,
              Functor.map_map]
      · simpa [withDynamicHandlerState] using hcontrol

private theorem handlerIterate_withDynamic [Inhabited HandlerState] (r : ℕ)
    (handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (template : LoopState) (cfg : ICfg) (handlerState : HandlerState) : ∀ count,
    OracleComp.iterate count (handlerBodyProgram r handler)
        (some (withDynamicHandlerState template count cfg handlerState)) =
      (fun result => some (withDynamicHandlerState template 0 result.1 result.2)) <$>
        runWithLocalHandler handler
          (OracleComp.iterate count
            (wordStep (r + 1) template.desc template.input template.fuel template.replyBits) cfg)
          handlerState
  | 0 => by simp [withDynamicHandlerState, runWithLocalHandler]
  | count + 1 => by
      rw [OracleComp.iterate_succ_bind, OracleComp.iterate_succ_bind,
        handlerBodyProgram_withDynamic]
      simp only [runWithLocalHandler, OracleComp.interpret_bind, StateT.run_bind, map_bind,
        bind_map_left]
      apply OracleComp.bind_congr_on_support
      rintro ⟨nextCfg, nextHandlerState⟩ -
      simpa only [runWithLocalHandler] using
        handlerIterate_withDynamic r handler template nextCfg nextHandlerState count

/-- One actual retained controller round with a locally installed stateful handler. It instantiates
the single shared `bodyWithQueryBranch` coin/lookup/command pipeline. -/
noncomputable def handlerBodyArtifact [Inhabited HandlerState] (r : ℕ)
    (encHandlerState : HandlerState ↪ List Bool)
    {handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState)}
    (handlerArtifact : NativeOracleProgram 0 handler
      (eHandlerCall (r + 1) encHandlerState) (eHandlerResult encHandlerState))
    (postOnline : OnlineAccounting (QueryInput (r + 1) HandlerState))
    (hpost : PostBound (r + 1) encHandlerState handler postOnline) :
    NativeOracleProgram 0 (handlerBodyProgram r handler)
      (eQueryResult encHandlerState) (eQueryResult encHandlerState) :=
  bodyWithQueryBranch (r + 1) (eRetainedState encHandlerState) RetainedState.source
    (retainedSourceCompiler encHandlerState) localUpdate
    (localUpdateCompiler encHandlerState)
    (handlerQueryArtifact r encHandlerState handlerArtifact postOnline hpost)

/-- Public proof obligations for retaining a runtime-bounded closed handler loop. The decoder and
invariant are proof data only. Every executed round is the concrete `handlerBodyArtifact`; its
execution time is bounded phase by phase, and the final stopping round must
produce the empty option encoding required by `iterateWhile`. -/
structure LoopCertificate [Inhabited HandlerState] (r : ℕ)
    (encHandlerState : HandlerState ↪ List Bool)
    (handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (handlerArtifact : NativeOracleProgram 0 handler
      (eHandlerCall (r + 1) encHandlerState) (eHandlerResult encHandlerState))
    (postOnline : OnlineAccounting (QueryInput (r + 1) HandlerState))
    (hpost : PostBound (r + 1) encHandlerState handler postOnline) where
  /-- Retraction for the private handler-state encoding. -/
  handlerStateDecoder : Decoder encHandlerState
  /-- An upper bound for encoded loop-state length through the stopping round. -/
  lengthBound : QueryResult HandlerState → ℕ
  /-- Upper bounds on the body clock for states satisfying the invariant. -/
  roundOnline : OnlineAccounting (QueryResult HandlerState)
  /-- Reachability and progress invariant indexed by completed source rounds. -/
  invariant : QueryResult HandlerState → ℕ → QueryResult HandlerState → Prop
  /-- The initial stored state satisfies the invariant. -/
  base : ∀ initial, invariant initial 0 initial
  /-- Every reachable body phase is charged by `roundOnline`. -/
  time : ∀ initial count, count ≤ handlerRounds initial → ∀ current,
    invariant initial count current → ∀ phase,
      (handlerBodyArtifact r encHandlerState handlerArtifact postOnline hpost).online.time
          phase current ≤ roundOnline.time phase initial
  /-- One supported body result preserves the invariant and has a nonempty state encoding before
  the final stopping round. -/
  preserve : ∀ initial count, count < handlerRounds initial → ∀ current,
    invariant initial count current → ∀ (OracleState : Type)
      (oracle : Fin 0 × List Bool → StateT OracleState PMF (List Bool))
      (state state' : OracleState) (next : QueryResult HandlerState),
      (next, state') ∈
          (ProbOracleComp.runWith oracle (handlerBodyProgram r handler current) state).support →
        invariant initial (count + 1) next ∧ eQueryResult encHandlerState next ≠ []
  /-- The additional stopping round emits the empty option word. -/
  last : ∀ initial current, invariant initial (handlerRounds initial) current →
    ∀ (OracleState : Type)
      (oracle : Fin 0 × List Bool → StateT OracleState PMF (List Bool))
      (state : OracleState),
      ProbOracleComp.runWith oracle
          (eQueryResult encHandlerState <$> handlerBodyProgram r handler current) state =
        ProbOracleComp.runWith oracle (pure []) state
  /-- Every invariant-reachable encoded state fits `lengthBound`. -/
  length : ∀ initial count, count ≤ handlerRounds initial → ∀ current,
    invariant initial count current →
      (eQueryResult encHandlerState current).length ≤ lengthBound initial

/-! ### Finite handler-state certificates -/

private noncomputable def handlerQuerySuccessors [Fintype HandlerState] (r : ℕ)
    (state : RetainedState HandlerState) (operation : Fin (r + 1)) (_request : List ℕ)
    (next : ℕ) (pending : ICfg) : List (QueryResult HandlerState) :=
  (boundedReplyWords state.source.replyBits).flatMap fun reply =>
    Finset.univ.toList.map fun handlerState =>
      some
        { source := advance state.source (pending.receive operation next
            ((unaryListDecoder.decode reply).take state.source.fuel))
          handlerState }

private theorem handlerQuery_mem_successors [Fintype HandlerState] (r : ℕ)
    (handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (state : RetainedState HandlerState) (operation : Fin (r + 1))
    (request : List ℕ) (next : ℕ) (pending : ICfg) (OracleState : Type)
    (oracle : Fin 0 × List Bool → StateT OracleState PMF (List Bool))
    (s s' : OracleState) (res : QueryResult HandlerState)
    (hres : (res, s') ∈
      (ProbOracleComp.runWith oracle
        (handlerCommandProgram r handler
          (state, .query operation request next pending)) s).support) :
    res ∈ handlerQuerySuccessors r state operation request next pending := by
  classical
  rw [handlerCommandProgram_query] at hres
  supp_cases hres [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
    ⟨⟨result, _⟩, -, rfl, rfl⟩
  simp only [handlerQuerySuccessors, List.mem_flatMap, List.mem_map]
  exact ⟨result.reply.take state.source.replyBits,
    (mem_boundedReplyWords_iff _ _).2 (List.length_take_le _ _), result.state,
    Finset.mem_toList.mpr (Finset.mem_univ _), by
      simp [unaryListDecoder, Decoder.list, Decoder.unary]⟩

private theorem handlerQuery_advances [Fintype HandlerState] (r : ℕ)
    (state : RetainedState HandlerState) (operation : Fin (r + 1))
    (request : List ℕ) (next : ℕ) (pending : ICfg) (res : QueryResult HandlerState)
    (hres : res ∈ handlerQuerySuccessors r state operation request next pending) :
    ∃ nextState cfg, res = some nextState ∧ nextState.source = advance state.source cfg := by
  simp only [handlerQuerySuccessors, List.mem_flatMap, List.mem_map] at hres
  obtain ⟨reply, -, hs, -, rfl⟩ := hres
  exact ⟨_, _, rfl, rfl⟩

/-- Finite overapproximation of every one-round result when the private handler state is finite. -/
private noncomputable abbrev finiteSuccessors [Fintype HandlerState] (r : ℕ) :
    QueryResult HandlerState → List (QueryResult HandlerState) :=
  bodySuccessors (r + 1) RetainedState.source localUpdate (handlerQuerySuccessors r)

/-- States in the finite overapproximation after exactly `count` retained rounds. -/
private noncomputable abbrev finiteReachable [Fintype HandlerState] (r : ℕ) :=
  ProbOracleComp.reachableIn (finiteSuccessors r (HandlerState := HandlerState))

/-- All finitely enumerated retained states at indices used by the loop certificate. -/
private noncomputable abbrev finiteReachablePrefix [Fintype HandlerState] (r : ℕ)
    (initial : QueryResult HandlerState) : List (QueryResult HandlerState) :=
  ProbOracleComp.reachableThrough (finiteSuccessors r) initial (handlerRounds initial)

private theorem handlerRounds_eq_bodyRounds (x : QueryResult HandlerState) :
    handlerRounds x = bodyRounds RetainedState.source x := by
  cases x <;> rfl

/-- Canonical loop certificate for any finitely inhabited private handler state. It enumerates all
bounded reply prefixes and all next private states, so it applies to probabilistic handlers without
a semantic determinism assumption. -/
noncomputable def finiteLoopCertificate [Inhabited HandlerState] [Fintype HandlerState] (r : ℕ)
    (encHandlerState : HandlerState ↪ List Bool)
    (handlerStateDecoder : Decoder encHandlerState)
    {handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState)}
    (handlerArtifact : NativeOracleProgram 0 handler
      (eHandlerCall (r + 1) encHandlerState) (eHandlerResult encHandlerState))
    (postOnline : OnlineAccounting (QueryInput (r + 1) HandlerState))
    (hpost : PostBound (r + 1) encHandlerState handler postOnline) :
    LoopCertificate r encHandlerState handler handlerArtifact postOnline hpost where
  handlerStateDecoder := handlerStateDecoder
  lengthBound := fun initial =>
    listMax (fun state => (eQueryResult encHandlerState state).length)
      (finiteReachablePrefix r initial)
  roundOnline := maxOnlineOver
    (handlerBodyArtifact r encHandlerState handlerArtifact postOnline hpost).online
    (finiteReachablePrefix r)
  invariant := BodyInvariant (r + 1) RetainedState.source localUpdate (handlerQuerySuccessors r)
  base := bodyInvariant_zero (r + 1) RetainedState.source localUpdate (handlerQuerySuccessors r)
  time := fun _ _ hcount _ hinvariant phase =>
    le_maxOnlineOver _ (finiteReachablePrefix r)
      (ProbOracleComp.mem_reachableThrough hcount hinvariant.mem_reachable) phase
  preserve := fun initial _ hcount _ hinvariant OracleState oracle s s' _ hnext =>
    bodyInvariant_successor RetainedState.source localUpdate (handlerCommandProgram r handler)
      (handlerQuerySuccessors r) (fun _ _ => rfl) (handlerQuery_advances r)
      (handlerQuery_mem_successors r handler) (handlerRounds_eq_bodyRounds initial ▸ hcount)
      hinvariant OracleState oracle s s' hnext
  last := fun initial current hinvariant OracleState oracle s =>
    bodyInvariant_last (encState := eRetainedState encHandlerState) RetainedState.source localUpdate
      (handlerCommandProgram r handler) (handlerQuerySuccessors r) initial current
      (handlerRounds_eq_bodyRounds initial ▸ hinvariant) OracleState oracle s
  length := fun _ _ hcount _ hinvariant =>
    le_listMax (f := fun s => (eQueryResult encHandlerState s).length)
      (ProbOracleComp.mem_reachableThrough hcount hinvariant.mem_reachable)

/-- Exact closed loop semantics before runtime initialization and final-output projection. -/
noncomputable def handlerLoopProgram [Inhabited HandlerState] (r : ℕ)
    (handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (initial : QueryResult HandlerState) :
    WordOracleComp (Fin 0) (QueryResult HandlerState) :=
  OracleComp.iterate (handlerRounds initial) (handlerBodyProgram r handler) initial

section ClosedLoop

variable [Inhabited HandlerState] (r : ℕ)
  (encHandlerState : HandlerState ↪ List Bool)
  {handler : HandlerCall (r + 1) HandlerState →
    WordOracleComp (Fin 0) (HandlerResult HandlerState)}
  (handlerArtifact : NativeOracleProgram 0 handler
    (eHandlerCall (r + 1) encHandlerState) (eHandlerResult encHandlerState))
  (postOnline : OnlineAccounting (QueryInput (r + 1) HandlerState))
  (hpost : PostBound (r + 1) encHandlerState handler postOnline)

/-- Actual retained stateful loop. Runtime fuel changes the clock and encoded initial state, not
the installed body or loop machine. -/
noncomputable def handlerLoopArtifact
    (certificate : LoopCertificate r encHandlerState handler handlerArtifact postOnline hpost) :
    NativeOracleProgram 0 (handlerLoopProgram r handler)
      (eQueryResult encHandlerState) (eQueryResult encHandlerState) :=
  NativeOracleProgram.boundedIterationEncodedOn
    (.option (retainedStateDecoder certificate.handlerStateDecoder))
    (handlerBodyArtifact r encHandlerState handlerArtifact postOnline hpost)
    handlerRounds certificate.lengthBound certificate.roundOnline certificate.invariant
    certificate.base certificate.time certificate.preserve certificate.last
    certificate.length

/-- Exact construction-assigned loop time, including every handler body round and the final
stopping round. -/
theorem time_handlerLoopArtifact
    (certificate : LoopCertificate r encHandlerState handler handlerArtifact postOnline hpost)
    (initial : QueryResult HandlerState) :
    (handlerLoopArtifact r encHandlerState handlerArtifact postOnline hpost certificate).time
        initial =
      (handlerRounds initial + 1) *
          (certificate.roundOnline.totalTime initial +
            10 * certificate.lengthBound initial + 23) +
        8 * certificate.lengthBound initial + 17 :=
  NativeOracleProgram.time_boundedIterationEncodedOn _ _ _ _ _ _ _ _ _ _ _ _

end ClosedLoop

/-! ### Runtime preparation and final projection -/

/-- Actual retained compiler for runtime source initialization and private-state capture. -/
noncomputable def initialHandlerStateCompiler (r : ℕ)
    (encHandlerState : HandlerState ↪ List Bool) :
    NativeCompiler (initialHandlerState r)
      (eHandlerRunInput encHandlerState) (eQueryResult encHandlerState) := by
  let runFields (i : HandlerRunInput HandlerState) := (i.source, i.handlerState)
  let sourceInput := (NativeCompiler.first eRunInput encHandlerState).ofInputEq
    (encIn := eHandlerRunInput encHandlerState) runFields fun _ => rfl
  let state := (NativeCompiler.second eRunInput encHandlerState).ofInputEq
    (encIn := eHandlerRunInput encHandlerState) runFields fun _ => rfl
  let retainedSource := (NativeCompiler.optionGetD default eLoopState).comp
    ((initialCompiler r).comp sourceInput)
  let retained : NativeCompiler
      (fun input : HandlerRunInput HandlerState =>
        (⟨(initialState r input.source).getD default, input.handlerState⟩ :
          RetainedState HandlerState))
      (eHandlerRunInput encHandlerState) (eRetainedState encHandlerState) :=
    (retainedSource.pair state).ofOutputEq fun _ => rfl
  exact ((NativeCompiler.optionSome (eRetainedState encHandlerState)).comp retained).ofOutputEq
    fun input => by
      cases hsource : initialState r input.source <;>
        simp [initialHandlerState, hsource]

/-- Retained compiler for the complete output/final-handler-state projection. -/
noncomputable def handlerOutputCompiler [Inhabited HandlerState]
    (encHandlerState : HandlerState ↪ List Bool) :
    NativeCompiler handlerOutput (eQueryResult encHandlerState)
      (eHandlerRunOutput encHandlerState) := by
  let condition := NativeCompiler.optionIsSomeTest (eRetainedState encHandlerState)
  let retained := NativeCompiler.optionGetD default (eRetainedState encHandlerState)
  let output := ICfg.outputCompiler.comp
    (cfgCompiler.comp ((retainedSourceCompiler encHandlerState).comp retained))
  let state := (retainedHandlerStateCompiler encHandlerState).comp retained
  let result : NativeCompiler
      (fun input : QueryResult HandlerState =>
        (⟨(input.getD default).source.cfg.output, (input.getD default).handlerState⟩ :
          HandlerRunOutput HandlerState))
      (eQueryResult encHandlerState) (eHandlerRunOutput encHandlerState) :=
    (output.pair state).ofOutputEq fun _ => rfl
  let absent := NativeCompiler.const (eQueryResult encHandlerState)
    (eHandlerRunOutput encHandlerState)
    ({ output := [], handlerState := default } : HandlerRunOutput HandlerState)
  exact (NativeCompiler.ite condition result absent).ofOutputEq fun input => by
    cases input <;> rfl

/-- Semantics after retained runtime initialization, before final-output projection. -/
noncomputable def initializedHandlerProgram [Inhabited HandlerState] (r : ℕ)
    (handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (input : HandlerRunInput HandlerState) :
    WordOracleComp (Fin 0) (QueryResult HandlerState) :=
  handlerLoopProgram r handler (initialHandlerState (r + 1) input)

section ClosedInit

variable [Inhabited HandlerState] (r : ℕ)
  (encHandlerState : HandlerState ↪ List Bool)
  {handler : HandlerCall (r + 1) HandlerState →
    WordOracleComp (Fin 0) (HandlerResult HandlerState)}
  (handlerArtifact : NativeOracleProgram 0 handler
    (eHandlerCall (r + 1) encHandlerState) (eHandlerResult encHandlerState))
  (postOnline : OnlineAccounting (QueryInput (r + 1) HandlerState))
  (hpost : PostBound (r + 1) encHandlerState handler postOnline)

/-- Retained input initialization followed by the certified closed handler loop. -/
noncomputable def initializedHandlerArtifact
    (certificate : LoopCertificate r encHandlerState handler handlerArtifact postOnline hpost) :
    NativeOracleProgram 0 (initializedHandlerProgram r handler)
      (eHandlerRunInput encHandlerState) (eQueryResult encHandlerState) :=
  NativeOracleProgram.preprocess
    (ClassifiedCompiler.inPhase .inputCopy
      (initialHandlerStateCompiler (r + 1) encHandlerState))
    (handlerLoopArtifact r encHandlerState handlerArtifact postOnline hpost certificate)

/-- Exact initialization-plus-loop time; source input copying and the retained loop remain
separate construction-derived terms. -/
theorem time_initializedHandlerArtifact
    (certificate : LoopCertificate r encHandlerState handler handlerArtifact postOnline hpost)
    (input : HandlerRunInput HandlerState) :
    (initializedHandlerArtifact r encHandlerState handlerArtifact postOnline hpost
        certificate).time input =
      5 * (initialHandlerStateCompiler (r + 1) encHandlerState).time input +
        (handlerLoopArtifact r encHandlerState handlerArtifact postOnline hpost certificate).time
          (initialHandlerState (r + 1) input) + 9 :=
  NativeOracleProgram.time_preprocess _ _ _

end ClosedInit

/-- Exact complete closed semantics: initialize, execute every source round with the retained local
handler, then return the source output and final private handler state together. -/
noncomputable def handlerRunProgram [Inhabited HandlerState] (r : ℕ)
    (handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (input : HandlerRunInput HandlerState) :
    WordOracleComp (Fin 0) (HandlerRunOutput HandlerState) :=
  handlerOutput <$> initializedHandlerProgram r handler input

/-- The retained closed controller is extensionally the original fixed-channel interpreter run
through the installed stateful handler. This program-level equality includes the final handler
state rather than only projecting the source output. -/
private theorem handlerRunProgram_eq_runWithLocalHandler [Inhabited HandlerState] (r : ℕ)
    (handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (input : HandlerRunInput HandlerState) :
    handlerRunProgram r handler input =
      (fun result =>
        ({ output := result.1, handlerState := result.2 } : HandlerRunOutput HandlerState)) <$>
        runWithLocalHandler handler (Turing.MultiTapePTM.Universal.run (r + 1) input.source)
          input.handlerState := by
  by_cases hoperations : input.source.desc.operations = r + 1
  · let template : LoopState :=
      ⟨input.source.desc, input.source.input, input.source.fuel, input.source.replyBits,
        input.source.fuel, ICfg.init input.source.desc⟩
    simp only [Turing.MultiTapePTM.Universal.run, hoperations, ↓reduceIte]
    change handlerOutput <$> OracleComp.iterate _ (handlerBodyProgram r handler) _ = _
    have hinit : initialHandlerState (r + 1) input =
        some (withDynamicHandlerState template input.source.fuel (ICfg.init input.source.desc)
          input.handlerState) := by
      simp [initialHandlerState, initialState, hoperations, template, withDynamicHandlerState]
    rw [hinit]
    change handlerOutput <$> OracleComp.iterate input.source.fuel _ _ = _
    rw [handlerIterate_withDynamic]
    simp [runWithLocalHandler, withDynamicHandlerState, template,
      Functor.map_map, Cslib.StateT.map_apply, StateT.run]
  · simp [handlerRunProgram, initializedHandlerProgram, handlerLoopProgram, initialHandlerState,
      initialState, hoperations, handlerRounds, Turing.MultiTapePTM.Universal.run,
      runWithLocalHandler, show (default : LoopState).remaining = 0 from rfl]
    rfl

/-- **Exact retained local-handler semantics.** Closing the impossible external channel of the
constructed program gives the complete stateful interpreter computation: malformed
operation counts return `[]` and preserve the initial handler state, while valid runs return the
source output beside the handler's actual final state. -/
theorem run_handlerRunProgram_eq_runState [Inhabited HandlerState] (r : ℕ)
    (handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (input : HandlerRunInput HandlerState) :
    (handlerRunProgram r handler input).run (fun impossible => impossible.1.elim0) =
      (fun result =>
        ({ output := result.1, handlerState := result.2 } : HandlerRunOutput HandlerState)) <$>
        ((Turing.MultiTapePTM.Universal.run (r + 1) input.source).runState
          (localHandlerOracle handler)).run input.handlerState := by
  rw [handlerRunProgram_eq_runWithLocalHandler, ProbOracleComp.run_map,
    run_runWithLocalHandler]

/-- A malformed runtime operation count returns the source interpreter's empty result and keeps
the caller's handler state unchanged. -/
theorem handlerRunProgram_malformed [Inhabited HandlerState] (r : ℕ)
    (handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (input : HandlerRunInput HandlerState)
    (hoperations : input.source.desc.operations ≠ r + 1) :
    handlerRunProgram r handler input =
      pure { output := [], handlerState := input.handlerState } := by
  simp [handlerRunProgram, initializedHandlerProgram, handlerLoopProgram,
    initialHandlerState, initialState, hoperations, handlerRounds,
    show (default : LoopState).remaining = 0 from rfl]
  rfl

/-- A valid zero-clock run performs no body round and returns the initialized source output beside
the unchanged private handler state. -/
theorem handlerRunProgram_zero_fuel [Inhabited HandlerState] (r : ℕ)
    (handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (input : HandlerRunInput HandlerState)
    (hoperations : input.source.desc.operations = r + 1)
    (hfuel : input.source.fuel = 0) :
    handlerRunProgram r handler input =
      pure
        { output := (ICfg.init input.source.desc).output
          handlerState := input.handlerState } := by
  simp [handlerRunProgram, initializedHandlerProgram, handlerLoopProgram,
    initialHandlerState, initialState, hoperations, hfuel, handlerRounds, handlerOutput]

/-- Proof-carrying output-copy bound for the final retained handler artifact. The loop certificate
owns reachability and body bounds. This record adds the support-local final projection bound. -/
structure RunCertificate [Inhabited HandlerState] (r : ℕ)
    (encHandlerState : HandlerState ↪ List Bool)
    (handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState))
    (handlerArtifact : NativeOracleProgram 0 handler
      (eHandlerCall (r + 1) encHandlerState) (eHandlerResult encHandlerState))
    (postOnline : OnlineAccounting (QueryInput (r + 1) HandlerState))
    (hpost : PostBound (r + 1) encHandlerState handler postOnline) where
  /-- Complete typed-loop certificate. -/
  loop : LoopCertificate r encHandlerState handler handlerArtifact postOnline hpost
  /-- Phasewise final-output-copy bound indexed by the original runtime input. -/
  outputOnline : OnlineAccounting (HandlerRunInput HandlerState)
  /-- Every supported final loop state is charged by `outputOnline`. -/
  outputBound : ∀ input (OracleState : Type)
    (oracle : Fin 0 × List Bool → StateT OracleState PMF (List Bool))
    (state : OracleState) (current : QueryResult HandlerState) (state' : OracleState),
    (current, state') ∈
        (ProbOracleComp.runWith oracle (initializedHandlerProgram r handler input) state).support →
      ∀ phase,
        (ClassifiedCompiler.inPhase .outputCopy
            (handlerOutputCompiler encHandlerState)).online.time phase current ≤
            outputOnline.time phase input

/-- Canonical complete run certificate for a finite private handler state. -/
noncomputable def finiteRunCertificate [Inhabited HandlerState] [Fintype HandlerState] (r : ℕ)
    (encHandlerState : HandlerState ↪ List Bool)
    (handlerStateDecoder : Decoder encHandlerState)
    {handler : HandlerCall (r + 1) HandlerState →
      WordOracleComp (Fin 0) (HandlerResult HandlerState)}
    (handlerArtifact : NativeOracleProgram 0 handler
      (eHandlerCall (r + 1) encHandlerState) (eHandlerResult encHandlerState))
    (postOnline : OnlineAccounting (QueryInput (r + 1) HandlerState))
    (hpost : PostBound (r + 1) encHandlerState handler postOnline) :
    RunCertificate r encHandlerState handler handlerArtifact postOnline hpost where
  loop := finiteLoopCertificate r encHandlerState handlerStateDecoder handlerArtifact postOnline
    hpost
  outputOnline := maxOnlineOver
    (ClassifiedCompiler.inPhase .outputCopy (handlerOutputCompiler encHandlerState)).online
    fun input => finiteReachable r (initialHandlerState (r + 1) input)
      (handlerRounds (initialHandlerState (r + 1) input))
  outputBound := fun input OracleState oracle state current state' hcurrent phase =>
    le_maxOnlineOver _
      (fun input => finiteReachable r (initialHandlerState (r + 1) input)
        (handlerRounds (initialHandlerState (r + 1) input)))
      (support_mem_bodyReachable (r + 1) RetainedState.source localUpdate
        (handlerCommandProgram r handler) (handlerQuerySuccessors r)
        (handlerQuery_mem_successors r handler) (initialHandlerState (r + 1) input)
        (handlerRounds (initialHandlerState (r + 1) input)) OracleState oracle state current
        state'
        (by simpa [initializedHandlerProgram, handlerLoopProgram, handlerBodyProgram] using
          hcurrent)) phase

section ClosedArtifact

variable [Inhabited HandlerState] (r : ℕ)
  (encHandlerState : HandlerState ↪ List Bool)
  {handler : HandlerCall (r + 1) HandlerState →
    WordOracleComp (Fin 0) (HandlerResult HandlerState)}
  (handlerArtifact : NativeOracleProgram 0 handler
    (eHandlerCall (r + 1) encHandlerState) (eHandlerResult encHandlerState))
  (postOnline : OnlineAccounting (QueryInput (r + 1) HandlerState))
  (hpost : PostBound (r + 1) encHandlerState handler postOnline)
  (certificate : RunCertificate r encHandlerState handler handlerArtifact postOnline hpost)

/-- Complete actual closed retained artifact. Its operation type is `Fin 0`: every source query is
handled locally, so no validation or other external call remains. -/
noncomputable def artifact :
    NativeOracleProgram 0 (handlerRunProgram r handler)
      (eHandlerRunInput encHandlerState)
      (eHandlerRunOutput encHandlerState) :=
  NativeOracleProgram.postprocess
    (initializedHandlerArtifact r encHandlerState handlerArtifact postOnline hpost
      certificate.loop)
    (ClassifiedCompiler.inPhase .outputCopy (handlerOutputCompiler encHandlerState))
    certificate.outputOnline certificate.outputBound

/-- Installed and runtime bits for the closed controller. Its own description includes the
installed handler. The source description occurs inside the framed source input and the initial
private handler state follows that frame. -/
theorem installed_add_input_bits (input : HandlerRunInput HandlerState) :
    let installed := artifact r encHandlerState handlerArtifact postOnline hpost certificate
    installed.staticBits + (eHandlerRunInput encHandlerState input).length =
      descLen installed.description +
        (2 * (2 * suppliedDescSize input.source + 1 + runParameterSize input.source) +
          1 + (encHandlerState input.handlerState).length) := by
  simp only [eHandlerRunInput_apply, length_encProd, ← runInputSize_eq_framed, runInputSize]
  rfl

/-- Exact final composition time, with the initialized loop and support-local output copy kept as
separate coordinates. -/
theorem time_artifact (input : HandlerRunInput HandlerState) :
    (artifact r encHandlerState handlerArtifact postOnline hpost certificate).time input =
      5 * (initializedHandlerArtifact r encHandlerState handlerArtifact postOnline hpost
          certificate.loop).time input + certificate.outputOnline.totalTime input + 9 :=
  NativeOracleProgram.time_postprocess _ _ _ _ _

/-- Exact stateful distribution equality for the clocked closed machine. Running the native
clocked machine through the empty external interface yields the encoded source result and final
private handler state. The unrelated external state passes through unchanged. -/
theorem runWith_artifact_machine (input : HandlerRunInput HandlerState) (OracleState : Type)
    (oracle : Fin 0 × List Bool → StateT OracleState PMF (List Bool))
    (state : OracleState) :
    ProbOracleComp.runWith oracle
        ((artifact r encHandlerState handlerArtifact postOnline hpost certificate).machine.runOracle
          ((artifact r encHandlerState handlerArtifact postOnline hpost certificate).time input)
          (eHandlerRunInput encHandlerState input)) state =
      (ProbComp.eval (((Turing.MultiTapePTM.Universal.run (r + 1) input.source).runState
          (localHandlerOracle handler)).run input.handlerState)).map (fun result =>
        (eHandlerRunOutput encHandlerState ⟨result.1, result.2⟩, state)) := by
  rw [NativeOracleProgram.time,
    ((artifact r encHandlerState handlerArtifact postOnline hpost certificate).computes
    input).runOracle oracle state, ProbOracleComp.runWith_map,
    ← sample_run_empty (handlerRunProgram r handler input), run_handlerRunProgram_eq_runState,
    ProbOracleComp.runWith_sample, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
  rfl

end ClosedArtifact

end Turing.MultiTapePTM.Universal.NativeHandler
