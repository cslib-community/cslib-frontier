/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Paxos.Defs
public import CslibFrontier.Computability.Distributed.Paxos.Liveness.AsyncQuorumProtocol

/-!
# Co-located crash-stop Synod instantiated as `AsyncQuorumProtocol`

Instantiates Single-Decree Synod with co-located proposer, acceptor, and learner state per node
as `synodQuorumProtocol`, reusing the per-role step helpers from `Paxos.Defs`.

## Main definitions

* `Cslib.Distributed.Paxos.SynodNodeState`, `Cslib.Distributed.Paxos.synodQuorumProtocol`:
  co-located crash-stop Single-Decree Synod instantiated as an `AsyncQuorumProtocol`.
-/

public section

namespace Cslib.Distributed.Paxos

/-! ### Co-located Synod instantiated as an `AsyncQuorumProtocol` -/

/-- Co-located Single-Decree Synod node state when each process `p : P` plays proposer, acceptor,
and learner simultaneously. -/
@[ext]
structure SynodNodeState (P V : Type*) where
  /-- Co-located proposer state. -/
  prop : ProposerState P P V
  /-- Co-located acceptor state. -/
  acc : AcceptorState P V
  /-- Co-located learner state. -/
  learn : LearnerState P P V
  deriving @[expose] DecidableEq

/-- Co-located Single-Decree Synod protocol instantiated as an `AsyncQuorumProtocol` over a finite,
linearly ordered process set `P` and quorum system `qs : QuorumSystem P`. -/
@[expose] def synodQuorumProtocol {P V : Type*} [Fintype P] [LinearOrder P] [DecidableEq V]
    (qs : QuorumSystem P) :
    AsyncQuorumProtocol P (SynodNodeState P V) ℕ (Msg P P V) V where
  init _ v :=
    { prop := { input := v, round := none, proposed := false, promised := ∅, maxVote := none,
                crashed := false }
      acc := { maxBal := none, maxVoted := none, crashed := false }
      learn := { received := ∅, learned := none, crashed := false } }
  localEnabled _ r st :=
    st.state.prop.crashed = false ∧
      match st.state.prop.round with
      | none => True
      | some r₀ => r₀ < r
  onLocal p r st :=
    { nextState := { st.state with prop := st.state.prop.prepareStep r }
      outgoing := Finset.univ.image fun q => (q, Msg.phase1a ⟨r, p⟩)
      decideVal := none }
  onRecv src dest body st :=
    match body with
    | .phase1a b =>
      if st.state.acc.crashed = false then
        let res := st.state.acc.recvPhase1aStep dest b
        { nextState := { st.state with acc := res.1 }
          outgoing := res.2.elim ∅ fun m => {(b.proposer, m)}
          decideVal := none }
      else StepResult.noop st.state
    | .phase1b a b mv =>
      if st.state.prop.crashed = false ∧ src = a then
        let res := st.state.prop.recvPhase1bStep qs dest a b mv
        { nextState := { st.state with prop := res.1 }
          outgoing := res.2.elim ∅ fun m => Finset.univ.image fun q => (q, m)
          decideVal := none }
      else StepResult.noop st.state
    | .phase2a b v =>
      if st.state.acc.crashed = false then
        let res := st.state.acc.recvPhase2aStep dest b v
        { nextState := { st.state with acc := res.1 }
          outgoing := res.2.elim ∅ fun m => Finset.univ.image fun q => (q, m)
          decideVal := none }
      else StepResult.noop st.state
    | .phase2b a b v =>
      if st.state.learn.crashed = false ∧ src = a then
        let learn' := st.state.learn.recvPhase2bStep qs a b v
        { nextState := { st.state with learn := learn' }
          outgoing := ∅
          decideVal := learn'.learned }
      else StepResult.noop st.state

end Cslib.Distributed.Paxos
