/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Paxos.Defs
public import CslibFrontier.Computability.Distributed.Paxos.Safety

/-!
# Crash-Stop Single-Decree Synod Protocol Step

This barrel module re-exports the operational model
(`CslibFrontier.Computability.Distributed.Paxos.Defs`) and crash-stop safety theorems
(`CslibFrontier.Computability.Distributed.Paxos.Safety`) for Lamport's Single-Decree Synod
consensus protocol (§2 of [Lamport1998]; §2 of [Lamport2001]), while keeping the non-dropping
shadow simulation and inductive invariant (`CoreInvariant`) internal.

This formalizes a **crash-stop intermediate step** towards [Lamport1998] and [Lamport2001], and
**not** the crash-recovery cited results of those papers. Over separate prepare and accept quorum
families (`QuorumSystem`) with cross-phase intersection, we model the four Synod phases
(`Phase1a`/`1b`/`2a`/`2b`) as a ghost-free asynchronous message-passing labelled transition system
(`Cslib.LTS`) allowing arbitrary message reordering, duplication, packet loss/omission, and
permanent **crash-stop** node failures (`crashed : Bool`).

**Step scope and model deviations:** In [Lamport1998] (§1.3, §2.3, Appendix A2 `Forget`) and
[Lamport2001] (§2.1, §2.5), nodes may fail by stopping and later restart using persistent stable
storage (`lastTried`, `maxBal`, `maxVoted`) while losing volatile per-round state; here crashes are
permanent (`crashed : Bool`), while `.prepare p r` resets per-round proposer fields (`proposed`,
`promised`, `maxVote`). Phase 2b uses [Lamport2001] §2.2's `mb ≤ b` voting guard (`allowsVote`,
updating `maxBal := some b`) rather than [Lamport1998] §2.3 step (4)'s `b = nextBal[q]`. Section 3
Multi-Paxos state-machine / ledger replication also remains open under issue #7207. The quorum
generalization implements the cross-phase condition of [HowardMalkhiSpiegelman2017], §5 Eq. (3),
in this crash-stop kernel: prepare quorums need not intersect each other, and accept quorums need
not intersect each other. Only an earlier accept quorum and a later prepare quorum are intersected
in the agreement proof. This does not add persistent-storage recovery or dynamic reconfiguration.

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
* `Cslib.Distributed.Paxos.initState`: initial global configuration for proposer input assignment
  `inputs`.
* `Cslib.Distributed.Paxos.SynodAction`, `Cslib.Distributed.Paxos.synodEnabled`,
  `Cslib.Distributed.Paxos.synodStep`, `Cslib.Distributed.Paxos.synodLts`: asynchronous crash-stop
  Synod transitions and `Cslib.LTS` semantics with reordering, duplication, `.drop`, `.crash*`, and
  `.stutter`.
* `Cslib.Distributed.Paxos.Reachable`, `Cslib.Distributed.Paxos.traceMsgs`: reachable states and
  packets emitted along an execution trace.
* `Cslib.Distributed.Paxos.ChosenAt`, `Cslib.Distributed.Paxos.SynodState.LearnedAt`: quorum
  acceptance in Phase 2b and quorum learning at a learner.

## Main results

* `Cslib.Distributed.Paxos.phase2a_unique_of_ballot_crashStop`: crash-stop step showing at most one
  value is ever proposed in `Phase2a` for any ballot `b`.
* `Cslib.Distributed.Paxos.chosenAt_implies_higher_phase2a_eq_crashStop`: crash-stop step for
  Lamport's inductive ballot-choice invariant—once a quorum has voted `(b, v)`, every
  `Phase2a(b', v')` emitted in the trace with `b ≤ b'` satisfies `v' = v`.
* `Cslib.Distributed.Paxos.paxos_agreement_crashStop`: crash-stop global learner agreement step
  across any two learners and any two ballots in any reachable state.
* `Cslib.Distributed.Paxos.paxos_validity_crashStop`: crash-stop nontriviality/validity step—any
  value learned by a learner in a reachable state equals some proposer's initial input.

## References

* [L. Lamport, *The Part-Time Parliament*][Lamport1998]
* [L. Lamport, *Paxos Made Simple*][Lamport2001]
* [H. Howard, D. Malkhi, and A. Spiegelman, *Flexible Paxos*][HowardMalkhiSpiegelman2017]
-/
