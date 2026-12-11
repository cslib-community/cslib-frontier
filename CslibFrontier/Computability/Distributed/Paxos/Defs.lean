/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Paxos.Quorums
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Crash-Stop Single-Decree Synod Operational Model and Definitions

Core operational data structures, per-role transition kernels, and `Cslib.LTS` semantics for the
**crash-stop** Single-Decree Synod protocol step (§2 of [Lamport1998]; §2 of [Lamport2001];
phase-specific quorums after [HowardMalkhiSpiegelman2017]). Safety proofs live in
`CslibFrontier.Computability.Distributed.Paxos.Safety` and are re-exported alongside this module
through `CslibFrontier.Computability.Distributed.Paxos.Basic`.

## Main definitions

* `Cslib.Distributed.Paxos.Ballot`: lexicographically ordered `(round, proposer)` ballot numbers
  uniquely owned by `proposer`.
* `Cslib.Distributed.Paxos.Vote`: `(ballot, value)` pair accepted in Phase 2b and reported in
  Phase 1b.
* `Cslib.Distributed.Paxos.Msg`: Synod protocol messages (`phase1a`, `phase1b`, `phase2a`,
  `phase2b`).
* `Cslib.Distributed.Paxos.ProposerState`, `Cslib.Distributed.Paxos.AcceptorState`,
  `Cslib.Distributed.Paxos.AcceptedVote`, `Cslib.Distributed.Paxos.LearnerState`,
  `Cslib.Distributed.Paxos.SynodState`: ghost-free local and global protocol states.
* `Cslib.Distributed.Paxos.ProposerState.prepareStep`,
  `Cslib.Distributed.Paxos.ProposerState.recvPhase1bStep`,
  `Cslib.Distributed.Paxos.AcceptorState.recvPhase1aStep`,
  `Cslib.Distributed.Paxos.AcceptorState.recvPhase2aStep`,
  `Cslib.Distributed.Paxos.LearnerState.recvPhase2bStep`: shared per-role local step helpers used by
  both `synodStepCore` and `synodQuorumProtocol`.
* `Cslib.Distributed.Paxos.initState`: initial global configuration for proposer input assignment
  `inputs`.
* `Cslib.Distributed.Paxos.SynodAction`, `Cslib.Distributed.Paxos.synodEnabled`,
  `Cslib.Distributed.Paxos.synodStepCore`, `Cslib.Distributed.Paxos.synodStep`,
  `Cslib.Distributed.Paxos.synodLts`: asynchronous crash-stop Synod transitions and `Cslib.LTS`
  semantics with reordering, duplication, `.drop`, `.crash*`, and `.stutter`.
* `Cslib.Distributed.Paxos.Reachable`, `Cslib.Distributed.Paxos.traceMsgs`: reachable states and
  packets emitted along an execution trace.
* `Cslib.Distributed.Paxos.ChosenAt`, `Cslib.Distributed.Paxos.SynodState.LearnedAt`: quorum
  acceptance in Phase 2b and quorum learning at a learner.

## Main results

* `Cslib.Distributed.Paxos.reachable_initState`, `Cslib.Distributed.Paxos.Reachable.trans`:
  reflexivity and transitivity of Synod reachability.

## References

* [L. Lamport, *The Part-Time Parliament*][Lamport1998]
* [L. Lamport, *Paxos Made Simple*][Lamport2001]
* [H. Howard, D. Malkhi, and A. Spiegelman, *Flexible Paxos*][HowardMalkhiSpiegelman2017]
-/

public section

namespace Cslib.Distributed.Paxos

open Cslib

/-! ### Proposer-owned ballots and protocol messages -/

/-- A ballot number `(round, proposer)` uniquely owned by `proposer`, ordered lexicographically
first by `round` and then by `proposer` ([Lamport1998]; [Lamport2001]). -/
@[ext]
structure Ballot (Proposer : Type*) where
  /-- Nonnegative round / sequence number. -/
  round : ℕ
  /-- Unique proposer owning this ballot. -/
  proposer : Proposer
  deriving @[expose] DecidableEq

/-- Order-embedding of `Ballot Proposer` into the lexicographic product `ℕ ×ₗ Proposer`. -/
@[expose] def Ballot.toLexProd {Proposer : Type*} (b : Ballot Proposer) : ℕ ×ₗ Proposer :=
  toLex (b.round, b.proposer)

/-- Injectivity of `Ballot.toLexProd`. -/
theorem Ballot.toLexProd_injective {Proposer : Type*} :
    Function.Injective (Ballot.toLexProd (Proposer := Proposer)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h =>
    have h' := congrArg ofLex h
    Ballot.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

instance instLinearOrderBallot {Proposer : Type*} [LinearOrder Proposer] :
    LinearOrder (Ballot Proposer) :=
  LinearOrder.lift' Ballot.toLexProd Ballot.toLexProd_injective

@[simp]
theorem Ballot.lt_iff {Proposer : Type*} [LinearOrder Proposer] (a b : Ballot Proposer) :
    a < b ↔ a.round < b.round ∨ (a.round = b.round ∧ a.proposer < b.proposer) :=
  Prod.Lex.lt_iff (x := a.toLexProd) (y := b.toLexProd)

@[simp]
theorem Ballot.le_iff {Proposer : Type*} [LinearOrder Proposer] (a b : Ballot Proposer) :
    a ≤ b ↔ a.round < b.round ∨ (a.round = b.round ∧ a.proposer ≤ b.proposer) :=
  Prod.Lex.le_iff (x := a.toLexProd) (y := b.toLexProd)

/-- A vote `(ballot, value)` cast by an acceptor in Phase 2b and reported in Phase 1b. -/
@[ext]
structure Vote (Proposer V : Type*) where
  /-- Ballot at which the vote was cast. -/
  ballot : Ballot Proposer
  /-- Decree value accepted at `ballot`. -/
  value : V
  deriving @[expose] DecidableEq

/-- Network packets of Lamport's Single-Decree Synod protocol ([Lamport1998]; [Lamport2001]). -/
inductive Msg (Proposer Acceptor V : Type*) where
  /-- Phase 1a (`prepare`): proposer requests promises for ballot `b`. -/
  | phase1a (b : Ballot Proposer)
  /-- Phase 1b (`promise`): acceptor `a` promises not to vote in ballots `< b`, reporting its
  highest-numbered prior vote `maxVoted`. -/
  | phase1b (a : Acceptor) (b : Ballot Proposer) (maxVoted : Option (Vote Proposer V))
  /-- Phase 2a (`accept`): proposer of ballot `b` proposes decree value `v`. -/
  | phase2a (b : Ballot Proposer) (v : V)
  /-- Phase 2b (`accepted`): acceptor `a` casts its vote for `(b, v)`. -/
  | phase2b (a : Acceptor) (b : Ballot Proposer) (v : V)
  deriving @[expose] DecidableEq

/-! ### Ghost-free node and global protocol states -/

/-- Operational local state of a proposer (zero ghost history). -/
@[ext]
structure ProposerState (Proposer Acceptor V : Type*) where
  /-- Proposer's initial client input value. -/
  input : V
  /-- Active ballot round owned by this proposer (`none` before its first prepare). -/
  round : Option ℕ
  /-- Whether this proposer has already emitted `Phase2a` in its current `round`. -/
  proposed : Bool
  /-- Acceptors from which this proposer has received `Phase1b` for its current `round`. -/
  promised : Finset Acceptor
  /-- Highest-ballot vote reported among `promised` acceptors in the current `round`. -/
  maxVote : Option (Vote Proposer V)
  /-- Whether this proposer has crashed. -/
  crashed : Bool
  deriving @[expose] DecidableEq

/-- Operational local state of an acceptor (zero ghost history). -/
@[ext]
structure AcceptorState (Proposer V : Type*) where
  /-- Highest ballot promised in Phase 1b or voted in Phase 2b (`none` initially). -/
  maxBal : Option (Ballot Proposer)
  /-- Highest-ballot vote cast in Phase 2b (`none` before first vote). -/
  maxVoted : Option (Vote Proposer V)
  /-- Whether this acceptor has crashed. -/
  crashed : Bool
  deriving @[expose] DecidableEq

/-- A Phase 2b vote `(acceptor, ballot, value)` recorded by a learner. -/
@[ext]
structure AcceptedVote (Proposer Acceptor V : Type*) where
  /-- Acceptor that sent `Phase2b`. -/
  acceptor : Acceptor
  /-- Ballot number of the vote. -/
  ballot : Ballot Proposer
  /-- Accepted decree value. -/
  value : V
  deriving @[expose] DecidableEq

/-- Operational local state of a learner (zero ghost history). -/
@[ext]
structure LearnerState (Proposer Acceptor V : Type*) where
  /-- Phase 2b votes received so far by this learner. -/
  received : Finset (AcceptedVote Proposer Acceptor V)
  /-- Write-once learned decree value (`none` until a quorum of matching Phase 2b votes arrives). -/
  learned : Option V
  /-- Whether this learner has crashed. -/
  crashed : Bool
  deriving @[expose] DecidableEq

/-- Ghost-free global configuration of the Single-Decree Synod protocol: live network packet set
paired with local proposer, acceptor, and learner states. -/
@[ext]
structure SynodState (Proposer Acceptor Learner V : Type*) where
  /-- Currently in-flight packets on the asynchronous network (packets may be reordered,
  redelivered/duplicated, or erased by `.drop`). -/
  msgs : Finset (Msg Proposer Acceptor V)
  /-- Local state of each proposer. -/
  proposers : Proposer → ProposerState Proposer Acceptor V
  /-- Local state of each acceptor. -/
  acceptors : Acceptor → AcceptorState Proposer V
  /-- Local state of each learner. -/
  learners : Learner → LearnerState Proposer Acceptor V

/-- Initial global state for proposer input assignment `inputs`. -/
@[expose] def initState {Proposer Acceptor Learner V : Type*} (inputs : Proposer → V) :
    SynodState Proposer Acceptor Learner V where
  msgs := ∅
  proposers p :=
    { input := inputs p
      round := none
      proposed := false
      promised := ∅
      maxVote := none
      crashed := false }
  acceptors _ := { maxBal := none, maxVoted := none, crashed := false }
  learners _ := { received := ∅, learned := none, crashed := false }

/-! ### Asynchronous transitions and `Cslib.LTS` -/

/-- Transition labels of the asynchronous Synod LTS, covering all four Paxos phases plus packet
loss (`.drop`), crash-stop failures (`.crash*`), and stuttering (`.stutter`). -/
inductive SynodAction (Proposer Acceptor Learner V : Type*) where
  /-- Proposer `p` initiates Phase 1a at a fresh strictly higher round `r`. -/
  | prepare (p : Proposer) (r : ℕ)
  /-- Acceptor `a` processes `Phase1a(b)` from the network. -/
  | recvPhase1a (a : Acceptor) (b : Ballot Proposer)
  /-- Proposer `p` processes `Phase1b(a, b, mv)` from the network (and emits `Phase2a` upon
  completing a quorum of promises). -/
  | recvPhase1b (p : Proposer) (a : Acceptor) (b : Ballot Proposer)
      (mv : Option (Vote Proposer V))
  /-- Acceptor `a` processes `Phase2a(b, v)` from the network. -/
  | recvPhase2a (a : Acceptor) (b : Ballot Proposer) (v : V)
  /-- Learner `l` processes `Phase2b(a, b, v)` from the network. -/
  | recvPhase2b (l : Learner) (a : Acceptor) (b : Ballot Proposer) (v : V)
  /-- Network drops packet `m` from `msgs`. -/
  | drop (m : Msg Proposer Acceptor V)
  /-- Proposer `p` suffers a crash-stop failure. -/
  | crashProposer (p : Proposer)
  /-- Acceptor `a` suffers a crash-stop failure. -/
  | crashAcceptor (a : Acceptor)
  /-- Learner `l` suffers a crash-stop failure. -/
  | crashLearner (l : Learner)
  /-- Dummy stuttering step leaving the global state unchanged. -/
  | stutter
  deriving @[expose] DecidableEq

/-- Combine a proposer's running highest vote with a newly reported `Phase1b` vote. -/
@[expose] def mergeVote {Proposer V : Type*} [LinearOrder Proposer]
    (cur incoming : Option (Vote Proposer V)) : Option (Vote Proposer V) :=
  match cur, incoming with
  | none, mv => mv
  | some vt, none => some vt
  | some vt₁, some vt₂ => if vt₁.ballot < vt₂.ballot then some vt₂ else some vt₁

/-- Whether ballot `b` strictly exceeds an acceptor's `maxBal` (the Phase 1b promise condition). -/
@[expose] def aboveMaxBal {Proposer : Type*} [LinearOrder Proposer]
    (maxBal : Option (Ballot Proposer)) (b : Ballot Proposer) : Bool :=
  match maxBal with
  | none => true
  | some mb => decide (mb < b)

/-- Whether ballot `b` is at least an acceptor's `maxBal` (the Phase 2b voting condition). -/
@[expose] def allowsVote {Proposer : Type*} [LinearOrder Proposer]
    (maxBal : Option (Ballot Proposer)) (b : Ballot Proposer) : Bool :=
  match maxBal with
  | none => true
  | some mb => decide (mb ≤ b)

/-- Guard predicate specifying when `act` is enabled in state `s`. -/
@[expose] def synodEnabled {Proposer Acceptor Learner V : Type*}
    (s : SynodState Proposer Acceptor Learner V)
    (act : SynodAction Proposer Acceptor Learner V) : Prop :=
  match act with
  | .prepare p r =>
    (s.proposers p).crashed = false ∧
      match (s.proposers p).round with
      | none => True
      | some r₀ => r₀ < r
  | .recvPhase1a a b => (s.acceptors a).crashed = false ∧ Msg.phase1a b ∈ s.msgs
  | .recvPhase1b p a b mv => (s.proposers p).crashed = false ∧ Msg.phase1b a b mv ∈ s.msgs
  | .recvPhase2a a b v => (s.acceptors a).crashed = false ∧ Msg.phase2a b v ∈ s.msgs
  | .recvPhase2b l a b v => (s.learners l).crashed = false ∧ Msg.phase2b a b v ∈ s.msgs
  | .drop m => m ∈ s.msgs
  | .crashProposer _ => True
  | .crashAcceptor _ => True
  | .crashLearner _ => True
  | .stutter => True

instance instDecidableSynodEnabled {Proposer Acceptor Learner V : Type*}
    [DecidableEq Proposer] [DecidableEq Acceptor] [DecidableEq V]
    (s : SynodState Proposer Acceptor Learner V) :
    (act : SynodAction Proposer Acceptor Learner V) → Decidable (synodEnabled s act)
  | .prepare p r =>
    @instDecidableAnd _ _ inferInstance
      (match (s.proposers p).round with
        | none => inferInstanceAs (Decidable True)
        | some r₀ => inferInstanceAs (Decidable (r₀ < r)))
  | .recvPhase1a _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .recvPhase1b _ _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .recvPhase2a _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .recvPhase2b _ _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .drop _ => inferInstanceAs (Decidable (_ ∈ _))
  | .crashProposer _ | .crashAcceptor _ | .crashLearner _ | .stutter =>
    inferInstanceAs (Decidable True)

/-! ### Shared per-role local step helpers -/

/-- Reset per-round proposer fields to initiate Phase 1a at round `r`. -/
@[expose] def ProposerState.prepareStep {Proposer Acceptor V : Type*}
    (st : ProposerState Proposer Acceptor V) (r : ℕ) :
    ProposerState Proposer Acceptor V :=
  { st with round := some r, proposed := false, promised := ∅, maxVote := none }

/-- Process `Phase1a(b)` at acceptor `a`, returning the updated acceptor state and an optional
`Phase1b` promise packet. -/
@[expose] def AcceptorState.recvPhase1aStep {Proposer Acceptor V : Type*}
    [LinearOrder Proposer]
    (st : AcceptorState Proposer V) (a : Acceptor) (b : Ballot Proposer) :
    AcceptorState Proposer V × Option (Msg Proposer Acceptor V) :=
  if aboveMaxBal st.maxBal b then
    ({ st with maxBal := some b }, some (.phase1b a b st.maxVoted))
  else (st, none)

/-- Process `Phase1b(a, b, mv)` at proposer `p`, returning the updated proposer state and an
optional `Phase2a` proposal packet once a prepare quorum of promises is collected. -/
@[expose] def ProposerState.recvPhase1bStep {Proposer Acceptor V : Type*}
    [LinearOrder Proposer] [DecidableEq Acceptor]
    (qs : QuorumSystem Acceptor) (st : ProposerState Proposer Acceptor V)
    (p : Proposer) (a : Acceptor) (b : Ballot Proposer) (mv : Option (Vote Proposer V)) :
    ProposerState Proposer Acceptor V × Option (Msg Proposer Acceptor V) :=
  match st.round with
  | none => (st, none)
  | some r =>
    if b = ⟨r, p⟩ ∧ a ∉ st.promised then
      let promised' := insert a st.promised
      let maxVote' := mergeVote st.maxVote mv
      if !st.proposed && decide (∃ Q ∈ qs.prepareQuorums, Q ⊆ promised') then
        ({ st with proposed := true, promised := promised', maxVote := maxVote' },
          some (.phase2a ⟨r, p⟩ (maxVote'.elim st.input Vote.value)))
      else
        ({ st with promised := promised', maxVote := maxVote' }, none)
    else (st, none)

/-- Process `Phase2a(b, v)` at acceptor `a`, returning the updated acceptor state and an optional
`Phase2b` vote packet. -/
@[expose] def AcceptorState.recvPhase2aStep {Proposer Acceptor V : Type*}
    [LinearOrder Proposer]
    (st : AcceptorState Proposer V) (a : Acceptor) (b : Ballot Proposer) (v : V) :
    AcceptorState Proposer V × Option (Msg Proposer Acceptor V) :=
  if allowsVote st.maxBal b then
    ({ st with maxBal := some b, maxVoted := some ⟨b, v⟩ }, some (.phase2b a b v))
  else (st, none)

/-- Process `Phase2b(a, b, v)` at a learner, recording the vote and latching `learned` once an
accept quorum of matching votes has been received. -/
@[expose] def LearnerState.recvPhase2bStep {Proposer Acceptor V : Type*}
    [DecidableEq Proposer] [DecidableEq Acceptor] [DecidableEq V]
    (qs : QuorumSystem Acceptor) (st : LearnerState Proposer Acceptor V)
    (a : Acceptor) (b : Ballot Proposer) (v : V) :
    LearnerState Proposer Acceptor V :=
  let received' := insert ⟨a, b, v⟩ st.received
  let learned' :=
    if st.learned.isNone &&
        decide (∃ Q ∈ qs.acceptQuorums, ∀ a' ∈ Q, ⟨a', b, v⟩ ∈ received') then
      some v
    else st.learned
  { st with received := received', learned := learned' }

/-- Shared transition kernel parameterized by whether `.drop` erases from `msgs`. -/
@[expose] def synodStepCore {Proposer Acceptor Learner V : Type*}
    [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V]
    (dropErases : Bool) (qs : QuorumSystem Acceptor)
    (s : SynodState Proposer Acceptor Learner V)
    (act : SynodAction Proposer Acceptor Learner V) :
    SynodState Proposer Acceptor Learner V :=
  match act with
  | .prepare p r =>
    { s with
      msgs := insert (Msg.phase1a ⟨r, p⟩) s.msgs
      proposers := fun q => if q = p then (s.proposers p).prepareStep r else s.proposers q }
  | .recvPhase1a a b =>
    let res := (s.acceptors a).recvPhase1aStep a b
    { s with
      msgs := res.2.elim s.msgs fun m => insert m s.msgs
      acceptors := fun q => if q = a then res.1 else s.acceptors q }
  | .recvPhase1b p a b mv =>
    let res := (s.proposers p).recvPhase1bStep qs p a b mv
    { s with
      msgs := res.2.elim s.msgs fun m => insert m s.msgs
      proposers := fun q => if q = p then res.1 else s.proposers q }
  | .recvPhase2a a b v =>
    let res := (s.acceptors a).recvPhase2aStep a b v
    { s with
      msgs := res.2.elim s.msgs fun m => insert m s.msgs
      acceptors := fun q => if q = a then res.1 else s.acceptors q }
  | .recvPhase2b l a b v =>
    { s with
      learners := fun q =>
        if q = l then (s.learners l).recvPhase2bStep qs a b v else s.learners q }
  | .drop m =>
    if dropErases then { s with msgs := s.msgs.erase m } else s
  | .crashProposer p =>
    { s with proposers := fun q => if q = p then { s.proposers p with crashed := true }
        else s.proposers q }
  | .crashAcceptor a =>
    { s with acceptors := fun q => if q = a then { s.acceptors a with crashed := true }
        else s.acceptors q }
  | .crashLearner l =>
    { s with learners := fun q => if q = l then { s.learners l with crashed := true }
        else s.learners q }
  | .stutter => s

/-- State transition function of the asynchronous Single-Decree Synod protocol. -/
@[expose] def synodStep {Proposer Acceptor Learner V : Type*}
    [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V]
    (qs : QuorumSystem Acceptor) (s : SynodState Proposer Acceptor Learner V)
    (act : SynodAction Proposer Acceptor Learner V) :
    SynodState Proposer Acceptor Learner V :=
  synodStepCore true qs s act

/-- Asynchronous labelled transition system (`Cslib.LTS`) of Lamport's Single-Decree Synod
protocol. -/
@[expose] def synodLts {Proposer Acceptor Learner V : Type*}
    [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V]
    (qs : QuorumSystem Acceptor) :
    LTS (SynodState Proposer Acceptor Learner V) (SynodAction Proposer Acceptor Learner V) where
  Tr s act s' := synodEnabled s act ∧ s' = synodStep qs s act

instance instDeterministicSynodLts {Proposer Acceptor Learner V : Type*}
    [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V]
    (qs : QuorumSystem Acceptor) :
    (synodLts qs (Proposer := Proposer) (Learner := Learner) (V := V)).Deterministic where
  deterministic _ _ _ _ h₁ h₂ := h₁.2.trans h₂.2.symm

/-- `Reachable qs inputs s` holds when `s` is reachable from `initState inputs` in `synodLts qs`. -/
@[expose] def Reachable {Proposer Acceptor Learner V : Type*}
    [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V]
    (qs : QuorumSystem Acceptor) (inputs : Proposer → V)
    (s : SynodState Proposer Acceptor Learner V) : Prop :=
  (synodLts qs).CanReach (initState inputs) s

/-- Initial state `initState inputs` is reachable. -/
theorem reachable_initState {Proposer Acceptor Learner V : Type*}
    [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V]
    (qs : QuorumSystem Acceptor) (inputs : Proposer → V) :
    Reachable qs inputs (initState (Learner := Learner) inputs) :=
  LTS.CanReach.refl (synodLts qs) (initState inputs)

/-- Transitivity of Synod reachability along multi-step transitions. -/
theorem Reachable.trans {Proposer Acceptor Learner V : Type*}
    [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V]
    {qs : QuorumSystem Acceptor} {inputs : Proposer → V}
    {s s' : SynodState Proposer Acceptor Learner V}
    (hs : Reachable qs inputs s) (hreach : (synodLts qs).CanReach s s') :
    Reachable qs inputs s' :=
  hs.elim fun xl hxl => hreach.elim fun yl hyl => ⟨xl ++ yl, LTS.MTr.comp (synodLts qs) hxl hyl⟩

/-- The cumulative finite set of packets emitted along execution trace `xl` from `s₀` (ignoring
`.drop` erasures). -/
@[expose] def traceMsgs {Proposer Acceptor Learner V : Type*}
    [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V]
    (qs : QuorumSystem Acceptor) (s₀ : SynodState Proposer Acceptor Learner V)
    (xl : List (SynodAction Proposer Acceptor Learner V)) :
    Finset (Msg Proposer Acceptor V) :=
  (xl.foldl (synodStepCore false qs) s₀).msgs

/-- Value `v` is *chosen at ballot `b`* relative to packet set `msgs` when every acceptor in some
quorum `Q ∈ qs.acceptQuorums` has emitted `Phase2b(a, b, v)`. -/
@[expose] def ChosenAt {Proposer Acceptor V : Type*} [DecidableEq Acceptor]
    (qs : QuorumSystem Acceptor) (msgs : Finset (Msg Proposer Acceptor V))
    (b : Ballot Proposer) (v : V) : Prop :=
  ∃ Q ∈ qs.acceptQuorums, ∀ a ∈ Q, Msg.phase2b a b v ∈ msgs

/-- Learner `l` has learned value `v` at ballot `b` in state `s` when `l` has received
`Phase2b(a, b, v)` from every acceptor in some quorum `Q ∈ qs.acceptQuorums`. -/
@[expose] def SynodState.LearnedAt {Proposer Acceptor Learner V : Type*} [DecidableEq Acceptor]
    (qs : QuorumSystem Acceptor) (s : SynodState Proposer Acceptor Learner V)
    (l : Learner) (b : Ballot Proposer) (v : V) : Prop :=
  ∃ Q ∈ qs.acceptQuorums, ∀ a ∈ Q, ⟨a, b, v⟩ ∈ (s.learners l).received

end Cslib.Distributed.Paxos
