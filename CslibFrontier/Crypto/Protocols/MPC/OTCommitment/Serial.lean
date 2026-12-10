/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.CompleteSender
public import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.Program.PolyTime
public import CslibFrontier.Computability.Interactive.StrategyEffect
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind

/-!
# A serial role-local OT commitment world and party adapters

An original serial adapter of the existing atomic `ot14World`. The sender submits one private
table; the receiver consumes it with one private selection. A second table or a seal while that
row remains unanswered aborts, never overwrites it. Selecting without a pending row returns
`none`. Selection also requires the pre-seal phase. Sealing and abort therefore close later
selections before any opening can be read.

Sender command semantics otherwise reuse `Session.advance`: early opening is ignored, tables
and repeated seals after sealing are ignored, and the first post-seal opening attempt is terminal
even when malformed or rejected. The receiver may read that first raw attempt, including a
rejected one; explicit abort has no opening payload. Polls and opening reads do not change state.

For complete senders in this world, the honest receiver supplies its next private selection
immediately after each submitted table, before the complete sender resumes. This scheduler is part
of the adapter; the execution equality is not a claim about arbitrary interleavings. The adversary
sees only its own empty replies.

For an honest sender and corrupted receiver, the existing receiver recursion supplies closed
receiver-local callbacks. After it chooses an index, the honest sender samples a fresh mask and
submits one table; only then is the receiver's selection delivered to the common world. The
release decision sees only the commit transcript and receiver state. Opening is sent by the honest
sender at that explicit later boundary.

This is a concrete execution world, not a security predicate or a claim about arbitrary schedules.
The complete-sender and fixed receiver bridges use explicit honest-party schedulers. In
particular, the honest receiver consumes a row before the complete sender resumes.

## Main definitions

* `ReceiverQuery`, `senderSpec`, `receiverSpec`: separate party interfaces.
* `Store`, `Store.send`: private serial storage and sender transitions.
* `handler`, `world`: actual OT execution with role-local replies.
* `senderSchedule`, `senderAdapter`: a complete sender and its honest-receiver scheduler.
* `exchange`: one serial table submission and receiver selection through the common world.
* `receiverCommitAdapter`: the existing receiver recursion with that serial backend.
* `receiverAdapter`: the complete schedule, retaining the actual raw opening read.

## Main results

* `Store.send_receipts`: sender commands cannot change the receiver's retained OT answers.
* `handler_select_closed`: selection is disabled after sealing or termination.
* `senderOnly_output`: sender-only computation learns nothing from the world's private storage.
* `eval_senderAdapter`: exact equality with the existing complete real execution.
* `eval_receiverCommitAdapter`: exact joint commit law, including internal sender masks.
* `eval_receiverAdapter`: exact existing receiver experiment with its raw opening retained.
-/

@[expose] public section

section SerialWorld

namespace Cslib.Crypto.Protocols.MPC.OTCommitment.Serial

open Probability Crypto.Protocols.Commitment

/-- Receiver operations. Selection consumes the next pending row, not an indexed old row. -/
inductive ReceiverQuery where
  | select (index : Fin 4)
  | poll
  | readOpening
  deriving DecidableEq

/-- Sender commands return no receiver information. -/
abbrev senderSpec : OracleSpec (SenderOperation × List Bool) := fun _ => Unit

/-- Polling retains both receipt history and the current observation. Only the receiver can
read an OT answer or the first submitted opening payload. -/
abbrev receiverSpec : OracleSpec ReceiverQuery
  | .select _ => Option Bool
  | .poll => Phased.Observation × Phased.Observation
  | .readOpening => Option (Bool × List Bool)

/-- Private functionality storage. Neither role receives this record. -/
structure Store where
  /-- Sender phase and immutable first opening attempt. -/
  session : Session := .initial
  /-- At most one unanswered OT row. -/
  pending : Option (Fin 4 → Bool) := none
  /-- Full receiver indices and actual OT answers, in execution order. -/
  receipts : List (Fin 4 × Bool) := []
  deriving DecidableEq

/-- Receiver-only public observations, retaining whether a receipt was issued. -/
def Store.observations (k : ℕ) (s : Store) : Phased.Observation × Phased.Observation :=
  (s.session.receipt, s.session.observation k
    (s.receipts.map fun r => (fin4ToBoolPair r.1).2) (s.receipts.map Prod.snd))

/-- A terminal attempted opening remains readable even if verification rejects it. An unopened
session or explicit abort has no opening payload. -/
def Store.readOpening (s : Store) : Option (Bool × List Bool) :=
  if s.session.stopped && s.session.sealed then s.session.submission else none

/-- Process sender commands with a single pending-row slot. Unanswered rows cannot be overwritten
or sealed. Terminal states are immutable; all other phase rules are the existing session rules. -/
def Store.send (k : ℕ) (request : SenderOperation × List Bool) (s : Store) : Store :=
  if s.session.stopped then s else
  if s.session.sealed then { s with session := s.session.advance k request, pending := none } else
  match request.1 with
  | .table values =>
      match s.pending with
      | some _ => { s with session := s.session.advance k (.abort, []), pending := none }
      | none =>
          { s with
            session := s.session.advance k request
            pending := if s.session.tables.length < k then some values else none }
  | .seal =>
      match s.pending with
      | some _ => { s with session := s.session.advance k (.abort, []), pending := none }
      | none => { s with session := s.session.advance k request }
  | .open _ => s
  | .abort => { s with session := s.session.advance k request, pending := none }

/-- Every sender command preserves a terminal store, including its first raw opening. -/
theorem Store.send_stopped (k : ℕ) (request : SenderOperation × List Bool) (s : Store)
    (h : s.session.stopped = true) : s.send k request = s := by
  simp [send, h]

/-- Sender calls never alter the receiver's retained indices or answers. -/
theorem Store.send_receipts (k : ℕ) (request : SenderOperation × List Bool) (s : Store) :
    (s.send k request).receipts = s.receipts := by
  rcases request with ⟨op, word⟩
  cases op <;> unfold send
  all_goals split <;> try rfl
  all_goals split <;> try rfl
  all_goals cases s.pending <;> rfl

/-- The role-local handler calls the existing OT world exactly when a fresh row is consumed. -/
noncomputable def handler (k : ℕ) :
    (q : (SenderOperation × List Bool) ⊕ ReceiverQuery) →
      StateT Store ProbComp ((senderSpec ⊕ₒ receiverSpec) q) :=
  OracleComp.sumHandler
    (fun request s => pure ((), s.send k request))
    (fun query s => match query with
      | .select index => do
          if s.session.stopped || s.session.sealed then return (none, s)
          match s.pending with
          | none => return (none, s)
          | some values =>
              let answer ← ot14World () (Fin.cases values (fun _ => index))
              let value : Bool := answer 1
              return (some value, { s with
                pending := none
                receipts := s.receipts ++ [(index, value)] })
      | .poll => pure (s.observations k, s)
      | .readOpening => pure (s.readOpening, s))

/-- The single serial session starts with no table, receipt, or opening. Its final private store
is discarded by `World.eval`. -/
noncomputable abbrev world (k : ℕ) : Interactive.World senderSpec receiverSpec where
  State := Store
  init := {}
  impl q s := ProbComp.eval (handler k q s)

/-- Sealing or termination structurally disables further selection, even in a malformed store
that still contains a pending row. -/
theorem handler_select_closed (k : ℕ) (index : Fin 4) (s : Store)
    (h : s.session.stopped = true ∨ s.session.sealed = true) :
    handler k (.inr (.select index)) s = pure (none, s) := by
  rcases h with h | h <;> simp [handler, OracleComp.sumHandler, h]

/-- Every sender-only program sees constant unit replies, independently of private receiver
indices, answers or pending storage. This does not assert hiding against sender-controlled timing
or against receiver observations after opening. -/
theorem senderOnly_output {Output : Type} (k : ℕ)
    (program : ProbOracleComp senderSpec Output) (s : Store) :
    (ProbOracleComp.runWith (fun q => (world k).impl (.inl q)) program s).map Prod.fst =
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fun _ => pure ()))
        program :=
  ProbOracleComp.runWith_map_fst_of_reply _ (fun _ => PMF.pure ())
    (fun _ _ => by simp [handler]) program s

end Cslib.Crypto.Protocols.MPC.OTCommitment.Serial

end SerialWorld

section SerialCompleteSender

namespace Cslib.Crypto.Protocols.MPC.OTCommitment.Serial

open Probability Crypto.Protocols.Commitment

/-- One sender command, followed by the honest receiver before the sender resumes. The private
index advances only when a pending row is actually consumed. -/
def senderSchedule (choices : List Bool) (request : SenderOperation × List Bool) :
    StateT ℕ (ProbOracleComp (senderSpec ⊕ₒ receiverSpec)) (List Bool) := fun index => do
  let _ ← Interactive.liftProver (ProbOracleComp.query (spec := senderSpec) request)
  match request.1 with
  | .table _ =>
      let value ← Interactive.liftVerifier (ProbOracleComp.query (spec := receiverSpec)
        (.select (boolPairToFin4 (false, choices.getD index false))))
      return ([], if value.isSome then index + 1 else index)
  | _ => return ([], index)

/-- The complete sender sees no receiver call or answer. The honest receiver retains its private
selection index across calls and consumes each accepted table before the sender resumes. -/
noncomputable def senderAdapter {Output : Type} (k : ℕ)
    (program : WordOracleComp SenderOperation Output) :
    ProbOracleComp (senderSpec ⊕ₒ receiverSpec)
      (Phased.Observation × Phased.Observation × Output) := do
  let choices ← ProbOracleComp.sample (BitString.sampleList k)
  let (out, _) ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (senderSchedule choices)) program).run 0
  let (received, final) ← Interactive.liftVerifier
    (ProbOracleComp.query (spec := receiverSpec) .poll)
  return (received, final, out)

private def senderReceipts (tables : List (Fin 4 → Bool)) (choices : List Bool) :
    List (Fin 4 × Bool) :=
  (tables.zip choices).map fun (t, c) =>
    (boolPairToFin4 (false, c), t (boolPairToFin4 (false, c)))

private def senderStore (choices : List Bool) (s : Session) : Store :=
  { session := s, receipts := senderReceipts s.tables choices }

private noncomputable def scheduledHandler (k : ℕ) (choices : List Bool)
    (request : SenderOperation × List Bool) (state : ℕ × Store) :
    PMF (List Bool × ℕ × Store) :=
  (ProbOracleComp.runWith (world k).impl ((senderSchedule choices request).run state.1)
    state.2).map fun ((reply, index), store) => (reply, index, store)

private theorem senderReceipts_append (tables : List (Fin 4 → Bool)) (choices : List Bool)
    (t : Fin 4 → Bool) (h : tables.length < choices.length) :
    senderReceipts (tables ++ [t]) choices = senderReceipts tables choices ++
      [(boolPairToFin4 (false, choices.getD tables.length false),
        t (boolPairToFin4 (false, choices.getD tables.length false)))] := by
  induction tables generalizing choices with
  | nil =>
      rcases choices with _ | ⟨c, cs⟩
      · simp at h
      · rfl
  | cons t' ts ih =>
      rcases choices with _ | ⟨c, cs⟩
      · simp at h
      · simpa only [List.cons_append, senderReceipts, List.zip_cons_cons, List.map_cons,
          List.length_cons, List.getD_cons_succ] using
          congrArg (List.cons _) (ih cs (by simpa using h))

private theorem scheduledHandler_step (k : ℕ) (choices : List Bool)
    (hchoices : choices.length = k) (request : SenderOperation × List Bool) (s : Session) :
    scheduledHandler k choices request (s.tables.length, senderStore choices s) =
      pure ([], (s.advance k request).tables.length,
        senderStore choices (s.advance k request)) := by
  rcases request with ⟨op, word⟩
  cases ht : s.stopped <;> cases hc : s.sealed <;> cases op <;>
    simp only [scheduledHandler, senderSchedule, StateT.run, Interactive.liftProver,
      Interactive.liftVerifier, interp_norm, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_pure, ProbOracleComp.runWith_query, world, handler, Store.send,
      senderStore, Session.advance, ht, hc, Bool.true_or, Bool.false_or, Bool.false_eq_true,
      ite_false, ite_true, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Option.isSome_none]
  all_goals try rfl
  all_goals split <;> simp_all [ot14World, ot14Answer, senderReceipts_append]
  rfl

private theorem senderStore_observations (k : ℕ) (choices : List Bool)
    (hchoices : choices.length = k) (s : Session)
    (hs : s.sealed = true → s.tables.length = k) :
    (senderStore choices s).observations k =
      (s.receipt, s.observation k choices (selectedBits s.tables choices)) := by
  have ha : (senderReceipts s.tables choices).map Prod.snd = selectedBits s.tables choices := by
    simp only [senderReceipts, selectedBits, List.map_map, Function.comp_def]
  by_cases hc : s.sealed = true
  · have hi : (senderReceipts s.tables choices).map (fun r => (fin4ToBoolPair r.1).2) =
        choices := by
      simpa only [senderReceipts, List.map_map, Function.comp_def, fin4ToBoolPair_boolPairToFin4]
        using List.map_snd_zip (by rw [hchoices, hs hc])
    simp only [Store.observations, senderStore, ha, hi]
  · simp [Store.observations, senderStore, Session.observation, hc]

private theorem run_senderSchedule {Output : Type} (k : ℕ) (choices : List Bool)
    (hchoices : choices.length = k) (program : WordOracleComp SenderOperation Output) :
    ProbOracleComp.runWith (world k).impl
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (senderSchedule choices)) program).run 0) {} =
      (ProbComp.eval (sessionProgram k program)).map (fun (out, s) =>
        ((out, s.tables.length), senderStore choices s)) := by
  have hh := congrArg (PMF.map fun (out, index, store) => ((out, index), store))
    (ProbOracleComp.runWith_map_state
      (fun request (s : Session) => PMF.pure ([], s.advance k request)) (scheduledHandler k choices)
      (fun s => (s.tables.length, senderStore choices s))
      (fun request s => by simp [scheduledHandler_step k choices hchoices]) program .initial)
  rw [PMF.map_comp] at hh
  delta scheduledHandler at hh
  rw [ProbOracleComp.runWith_run_interpret]
  simp only [sessionProgram, ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_pure,
    Function.comp_def, Session.initial, senderStore, senderReceipts,
    List.zip_nil_left, List.map_nil,
    List.length_nil] at hh ⊢
  convert hh.symm using 1

private theorem run_senderTail {Output : Type} (k : ℕ) (choices : List Bool)
    (hchoices : choices.length = k) (program : WordOracleComp SenderOperation Output) :
    (ProbOracleComp.runWith (world k).impl (do
      let (out, _) ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (senderSchedule choices)) program).run 0
      let (received, final) ← Interactive.liftVerifier
        (ProbOracleComp.query (spec := receiverSpec) .poll)
      pure (received, final, out)) {}).map Prod.fst =
      (ProbComp.eval (sessionProgram k program)).map (fun (out, s) =>
        (s.receipt, s.observation k choices (selectedBits s.tables choices), out)) := by
  rw [ProbOracleComp.runWith_bind, run_senderSchedule k choices hchoices]
  simp only [PMF.bind_map, Interactive.liftVerifier, interp_norm, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, world, handler, ProbComp.eval_pure,
    PMF.pure_bind, PMF.map_bind]
  apply PMF.bind_congr_on_support
  rintro ⟨out, s⟩ hs
  dsimp only [Function.comp_def]
  rw [senderStore_observations k choices hchoices s (sessionProgram_length k program out s hs).2]
  exact PMF.pure_map _ _

/-- The existing complete real execution is exactly the common world's execution under the
explicit honest-receiver scheduler. The equality retains receipt, final observation and arbitrary
adversary output; it does not quantify over other interleavings. -/
theorem eval_senderAdapter {Output : Type} (k : ℕ)
    (program : WordOracleComp SenderOperation Output) :
    (world k).eval (senderAdapter k program) = ProbComp.eval (completeSenderReal k program) := by
  rw [Interactive.World.eval, senderAdapter, ProbOracleComp.runWith_bind]
  simp only [pmf_norm, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
    BitString.uniformList]
  simp_rw [run_senderTail k (List.ofFn _) List.length_ofFn program]
  rw [eval_completeSenderReal]
  simp only [PMF.map, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  exact PMF.bind_comm _ _ _

end Cslib.Crypto.Protocols.MPC.OTCommitment.Serial

end SerialCompleteSender

section SerialReceiver

namespace Cslib.Crypto.Protocols.MPC.OTCommitment.Serial

open Probability Crypto.Protocols.Commitment

/-- Submit one private sender row and then consume it through the receiver interface. The
fallback is used only on rejected serial calls; the execution bridge proves it is not used on
this scheduler's supported commit runs. -/
def exchange (values : Fin 4 → Bool) (index : Fin 4) :
    ProbOracleComp (senderSpec ⊕ₒ receiverSpec) ((i : Fin 2) → ot14Spec.Answer () i) := do
  let _ ← Interactive.liftProver
    (ProbOracleComp.query (spec := senderSpec) (.table values, []))
  let value ← Interactive.liftVerifier
    (ProbOracleComp.query (spec := receiverSpec) (.select index))
  return Fin.cases () (fun _ => value.getD false)

/-- The common receiver recursion executes both party calls through the serial world. Neither
receiver callback receives the sender mask or access to a party oracle. The returned masks are
internal joint-execution data, not part of the corrupted receiver observation. -/
noncomputable def receiverCommitAdapter {State : Type}
    (choose : ℕ → State → ProbComp (Fin 4 × State))
    (receive : State → Bool → ProbComp State) (b : Bool) (n : ℕ) (st : State) :
    ProbOracleComp (senderSpec ⊕ₒ receiverSpec)
      ((Fin n → Bool) × (Fin n → Fin 4 × Bool) × State) :=
  receiverCommitWith (fun k s => ProbOracleComp.sample (choose k s))
    (fun s answer => ProbOracleComp.sample (receive s answer))
    (ProbOracleComp.sample (ProbComp.uniform Bool)) exchange b n st

/-- Complete fixed-schedule receiver execution. The release plan sees only the commit view;
the sender opens or aborts at that boundary. The continuation receives the actual observed bit,
parsed opening and receiver state. The raw opening read is retained separately in the result. -/
noncomputable def receiverAdapter {State Later Output : Type}
    (choose : ℕ → State → ProbComp (Fin 4 × State))
    (receive : State → Bool → ProbComp State) (b : Bool) (k : ℕ) (st : State)
    (plan : (Fin k → Fin 4 × Bool) → State → ProbComp (Bool × Later))
    (finish : (Fin k → Fin 4 × Bool) → State → Later → Phased.Observation →
      Option (Opening k) → ProbComp Output) :
    ProbOracleComp (senderSpec ⊕ₒ receiverSpec)
      (Phased.Observation × Phased.Observation × (Fin k → Fin 4 × Bool) ×
        State × Later × Option (Bool × List Bool) × Output) := do
  let (masks, transcript, final) ← receiverCommitAdapter choose receive b k st
  let _ ← Interactive.liftProver (ProbOracleComp.query (spec := senderSpec) (.seal, []))
  let (received, _) ← Interactive.liftVerifier (ProbOracleComp.query (spec := receiverSpec) .poll)
  let (release, later) ← ProbOracleComp.sample (plan transcript final)
  let _ ← Interactive.liftProver (ProbOracleComp.query (spec := senderSpec)
    (if release then (.open b, openingWord (opening b masks)) else (.abort, [])))
  let (_, observed) ← Interactive.liftVerifier (ProbOracleComp.query (spec := receiverSpec) .poll)
  let raw ← Interactive.liftVerifier (ProbOracleComp.query (spec := receiverSpec) .readOpening)
  let pairs := (decodeOpening k (({ submission := raw } : Session).opening k)).map Prod.snd
  let out ← ProbOracleComp.sample (finish transcript final later observed pairs)
  return (received, observed, transcript, final, later, raw, out)

private theorem run_exchange (k : ℕ) (s : Store) (values : Fin 4 → Bool) (index : Fin 4)
    (hstop : s.session.stopped = false) (hseal : s.session.sealed = false)
    (hpending : s.pending = none) (hlen : s.session.tables.length < k) :
    ProbOracleComp.runWith (world k).impl (exchange values index) s =
      pure (Fin.cases () (fun _ => values index),
        { s with
          session := { s.session with tables := s.session.tables ++ [values] }
          pending := none
          receipts := s.receipts ++ [(index, values index)] }) := by
  simp only [interp_norm, pmf_norm, Nat.reduceAdd, world, handler, Store.send, Session.advance,
    Bool.or_eq_true, ot14World, Fin.isValue, bind_pure_comp, map_pure, ot14Answer, exchange,
    Interactive.liftProver, Interactive.liftVerifier, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, hstop, Bool.false_eq_true, ite_false, hseal, hpending, hlen,
    ite_true, ProbOracleComp.runWith_map, or_self, Prod.map_apply, id_eq]
  rfl

private def extendStore {n : ℕ} (s : Store) (b : Bool) (masks : Fin n → Bool)
    (transcript : Fin n → Fin 4 × Bool) : Store :=
  { s with
    session := { s.session with
      tables := s.session.tables ++ List.ofFn (fun i => table b (masks i)) }
    pending := none
    receipts := s.receipts ++ List.ofFn transcript }

private theorem run_receiverCommitAdapter {State : Type}
    (choose : ℕ → State → ProbComp (Fin 4 × State))
    (receive : State → Bool → ProbComp State) (b : Bool) (n : ℕ) (st : State)
    (k : ℕ) (s : Store) (hstop : s.session.stopped = false)
    (hseal : s.session.sealed = false) (hpending : s.pending = none)
    (hlen : s.session.tables.length + n ≤ k) :
    ProbOracleComp.runWith (world k).impl (receiverCommitAdapter choose receive b n st) s =
      (ProbComp.eval (receiverCommitProgram choose receive b n st)).map
        (fun (masks, transcript, final) =>
          ((masks, transcript, final), extendStore s b masks transcript)) := by
  induction n generalizing st s with
  | zero =>
      simp only [receiverCommitAdapter, receiverCommitProgram, receiverCommitWith,
        ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map, extendStore,
        List.ofFn_zero, List.append_nil]
      rcases s with ⟨⟨tables, sealed, stopped, submission⟩, pending, receipts⟩
      simp_all
  | succ n ih =>
      have hbudget : s.session.tables.length < k := by omega
      simp only [pmf_norm, receiverCommitAdapter, receiverCommitWith, receiverCommitProgram,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
        ProbComp.eval_uniform, ot14World]
      congr 1 with ⟨index, next⟩ : 1
      congr 1 with mask : 1
      rw [run_exchange k s _ _ hstop hseal hpending hbudget]
      simp only [PMF.monad_pure_eq_pure, PMF.pure_bind,
        show Fin.cases (motive := ot14Spec.Answer ()) () (fun _ => table b mask index) 1 =
          table b mask index from rfl]
      congr 1 with after : 1
      let nextStore : Store :=
        { s with
          session := { s.session with tables := s.session.tables ++ [table b mask] }
          pending := none
          receipts := s.receipts ++ [(index, table b mask index)] }
      have ih' := ih after nextStore hstop hseal rfl (by simp [nextStore]; omega)
      simp only [receiverCommitAdapter, receiverCommitProgram] at ih'
      rw [ih']
      simp only [PMF.bind_map, extendStore, nextStore, List.ofFn_succ, List.append_assoc,
        List.singleton_append, Function.comp_def, ot14World]
      rfl

/-- The common serial world preserves the existing joint commit law, including the honest
sender masks used internally for the later opening. Those masks are not receiver observations. -/
theorem eval_receiverCommitAdapter {State : Type}
    (choose : ℕ → State → ProbComp (Fin 4 × State))
    (receive : State → Bool → ProbComp State) (b : Bool) (k : ℕ) (st : State) :
    (world k).eval (receiverCommitAdapter choose receive b k st) =
      ProbComp.eval (receiverCommitProgram choose receive b k st) := by
  rw [Interactive.World.eval, run_receiverCommitAdapter choose receive b k st k {} rfl rfl rfl
    (by simp [Session.initial])]
  rw [PMF.map_comp]
  exact PMF.map_id _

/-- The explicit honest-sender schedule gives the existing receiver experiment, with the raw
opening additionally retained in its output. This is an equality for this schedule, not arbitrary
interleavings of the two party interfaces. -/
theorem eval_receiverAdapter {State Later Output : Type}
    (choose : ℕ → State → ProbComp (Fin 4 × State))
    (receive : State → Bool → ProbComp State) (b : Bool) (k : ℕ) (st : State)
    (plan : (Fin k → Fin 4 × Bool) → State → ProbComp (Bool × Later))
    (finish : (Fin k → Fin 4 × Bool) → State → Later → Phased.Observation →
      Option (Opening k) → ProbComp Output) :
    (world k).eval (receiverAdapter choose receive b k st plan finish) =
      receiverReal (receiverOfPrograms choose receive) b k st
        (fun transcript final => ProbComp.eval (plan transcript final))
        (fun transcript final later observed pairs => do
          let out ← ProbComp.eval (finish transcript final later observed pairs)
          let raw := match observed, pairs with
            | .opened bit, some o => some (bit, openingWord o)
            | _, _ => none
          return (raw, out)) := by
  unfold Interactive.World.eval receiverAdapter
  rw [ProbOracleComp.runWith_bind,
    run_receiverCommitAdapter choose receive b k st k {} rfl rfl rfl
      (by simp [Session.initial]), PMF.bind_map, PMF.map_bind, eval_receiverCommitProgram]
  unfold receiverReal
  apply PMF.bind_congr_on_support
  rintro ⟨masks, transcript, final⟩ h
  have ha : Accepts (fun i => (fin4ToBoolPair (transcript i).1).2)
      (fun i => (transcript i).2) b (opening b masks) := by
    rw [opening_eq_equivocate_of_mem_support _ _ _ _ h]
    exact equivocate_accepts b transcript
  have hc : openPairs ((List.ofFn transcript).map fun r => (fin4ToBoolPair r.1).2)
      ((List.ofFn transcript).map Prod.snd)
      (({ submission := some (b, openingWord (opening b masks)) } : Session).opening k) =
      some b := by
    rw [List.map_ofFn, List.map_ofFn, openPairs_decodeOpening, decodeOpening_openingWord]
    simp [openResult, Function.comp_def, ha]
  simp only [interp_norm, pmf_norm, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    Interactive.liftProver, Interactive.liftVerifier, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_sample, world, handler]
  simp only [extendStore, Session.initial, List.nil_append, Store.send, Session.advance,
    Bool.false_eq_true, ite_false, ite_true, List.length_ofFn,
    Store.observations, Session.receipt, Session.observation]
  congr 1 with ⟨release, later⟩ : 1
  cases release with
  | false => simp [Store.readOpening, Session.opening, openPairs, decodeOpening]
  | true =>
      simp only [ite_true, Store.readOpening, Bool.true_and,
        decodeOpening_openingWord, Option.map_some]
      erw [hc]
      simp

end Cslib.Crypto.Protocols.MPC.OTCommitment.Serial

end SerialReceiver

end
