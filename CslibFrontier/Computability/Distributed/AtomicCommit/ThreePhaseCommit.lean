/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.AtomicCommit.TwoPhaseCommit
public import CslibFrontier.Computability.Distributed.AtomicCommit.ThreePhaseCommit.Defs
public import CslibFrontier.Computability.Distributed.AtomicCommit.ThreePhaseCommit.Safety
public import CslibFrontier.Computability.Distributed.AtomicCommit.ThreePhaseCommit.PartitionCut

/-!
# Global-Phase Three-Phase Commit and Partition-Cut Impossibility Steps

This module proves two intermediate steps toward non-blocking crash recovery and network-partition
impossibility (after [Skeen1981] and [SkeenStonebraker1983]), not the cited message-passing `3PC`
and crash-recovery endpoints (#7289):

1. **Global-phase FSA and survivor-polling Three-Phase Commit (`3PC`) step (after [Skeen1981],
   §§2–5, pp. 135–141):**
   Inserting the committable buffer state `.preCommitted` (`p_i`) between `.uncertain` (`w_i`) and
   `.committed` (`c_i`) ([Skeen1981], §4, Figure 6, p. 139; §5, Figure 7, p. 140) separates
   `.uncertain` operational sites from `.committed` sites. Unlike `TwoPCState` and `CommitProtocol`,
   `ThreePCState` and `threePCStep?` model centralized `3PC` at the global-phase FSA level via
   coordinator-directed phase-guarded single-site state updates (omitting in-flight message
   buffers), computes `backupPhase` by polling all operational survivors `alive` in one
   `electBackup` step (whereas [Skeen1981]'s Central Site Termination Protocol on p. 141 branches on
   the elected backup's own local state over messages), and is not yet instantiated as a
   `CommitProtocol` or extended with crash-recovery restarts or decentralized quorum `3PC` (#7289).
   Within this global-phase model we prove:
   * **Non-blocking state invariant step (`threePC_no_uncertain_and_committed_globalPhase`):** in
     every reachable configuration of `threePCLts`, if any operational site is `.init` or
     `.uncertain`, then no site (operational or crashed) has decided `.commit`.
   * **Safety and fault-free commit steps:** `threePC_decision_stable_globalPhase`,
     `threePC_agreement_globalPhase` (`AC1`), `threePC_abort_of_vote_no_globalPhase` (`AC2`), and
     `threePC_failureFree_commit_globalPhase` (`AC3`).
   * **Survivor termination steps (`threePCTerminate_mTr_globalPhase`,
     `threePC_nonblocking_termination_globalPhase`):** from every reachable configuration with
     `s.alive.Nonempty`, the operational survivors reach a unanimous decision via crash-free
     `threePCLts` steps without reviving any crashed site.

2. **Partition-cut impossibility step over `CommitProtocol` (after [SkeenStonebraker1983], §V-A,
   Theorem 4, p. 225, and Appendix Proof of Theorem 4, p. 227):**
   For asynchronous point-to-point message-passing protocols (`CommitProtocol` with `NormalStep`
   and group-informed `TimeoutStep`, without crash-recovery states, undeliverable-message
   notification, or a `3PC` instantiation; #7289) subject to cross-group message erasure `cutCfg`,
   no protocol satisfies `CommitProtocol.IsPartitionCutResilient G₁ G₂` for any nonempty disjoint
   groups `(G₁, G₂)` (`not_nonblocking_atomicCommit_of_partitionCut`). When `2 ≤ Fintype.card P`,
   such a simple bipartition (`G₁ ∪ G₂ = Finset.univ`) always exists
   (`not_exists_partitionCutResilient_atomicCommit`).

## Main definitions

* `Cslib.Distributed.AtomicCommit.ThreePCLocalState`: local states of `3PC` (`init`, `uncertain`,
  `preCommitted`, `committed`, `aborted`).
* `Cslib.Distributed.AtomicCommit.ThreePCLocalState.isCommittable`: committability predicate
  (`preCommitted` or `committed`).
* `Cslib.Distributed.AtomicCommit.ThreePCPhase`,
  `Cslib.Distributed.AtomicCommit.ThreePCState`,
  `Cslib.Distributed.AtomicCommit.ThreePCAction`: coordinator phases, global configurations, and
  transition labels of the global-phase `3PC` step.
* `Cslib.Distributed.AtomicCommit.backupPhase`,
  `Cslib.Distributed.AtomicCommit.threePCTerminate`: survivor-polling backup coordinator phase rule
  and termination map for the global-phase `3PC` step.
* `Cslib.Distributed.AtomicCommit.threePCStep?`,
  `Cslib.Distributed.AtomicCommit.threePCLts`,
  `Cslib.Distributed.AtomicCommit.ThreePCReachable`: operational `Cslib.LTS` semantics of the
  global-phase `3PC` step.
* `Cslib.Distributed.AtomicCommit.CommitEnvelope`,
  `Cslib.Distributed.AtomicCommit.CommitConfig`,
  `Cslib.Distributed.AtomicCommit.CommitProtocol`: asynchronous point-to-point commit protocol with
  group-informed partition-timeout steps.
* `Cslib.Distributed.AtomicCommit.PartitionState`,
  `Cslib.Distributed.AtomicCommit.PartitionAction`,
  `Cslib.Distributed.AtomicCommit.CommitProtocol.lts`,
  `Cslib.Distributed.AtomicCommit.CommitProtocol.IsPartitionCutResilient`: operational `cutCfg`
  partition `LTS` and partition-cut resilience predicate.

## Main results

* `Cslib.Distributed.AtomicCommit.threePC_decision_stable_globalPhase`: local decisions are
  irreversible in the global-phase `3PC` step.
* `Cslib.Distributed.AtomicCommit.threePC_no_uncertain_and_committed_globalPhase`: global-phase
  `3PC` step toward Skeen's non-blocking state invariant across normal and backup-recovery steps.
* `Cslib.Distributed.AtomicCommit.threePC_agreement_globalPhase`: global-phase `3PC` step toward
  `UniformAgreement` (`AC1`) across operational and crashed sites.
* `Cslib.Distributed.AtomicCommit.threePC_abort_of_vote_no_globalPhase`: global-phase `3PC` step
  toward `AbortValidity` (`AC2`).
* `Cslib.Distributed.AtomicCommit.threePC_failureFree_commit_globalPhase`: crash-free all-`yes`
  execution of the global-phase `3PC` model reaches `AllDecided _ .commit` (`AC3`).
* `Cslib.Distributed.AtomicCommit.threePCTerminate_mTr_globalPhase`: when `s.coord ∉ s.alive` and
  `b ∈ s.alive`, `threePCTerminate b s` is reached by a crash-free `threePCLts` execution and
  decides unanimously across `s.alive` in agreement with crashed sites.
* `Cslib.Distributed.AtomicCommit.threePC_nonblocking_termination_globalPhase`: every reachable
  `ThreePCState` with `s.alive.Nonempty` terminates among `s.alive` across recursive coordinator
  crashes in the global-phase `3PC` model.
* `Cslib.Distributed.AtomicCommit.cutCfg_comm`,
  `Cslib.Distributed.AtomicCommit.CommitProtocol.IsPartitionCutResilient.symm`: symmetry of
  `cutCfg` and `IsPartitionCutResilient` in `(G₁, G₂)`.
* `Cslib.Distributed.AtomicCommit.not_nonblocking_atomicCommit_of_partitionCut`: partition-cut
  impossibility step over `CommitProtocol` for any nonempty disjoint `(G₁, G₂)`.
* `Cslib.Distributed.AtomicCommit.not_exists_partitionCutResilient_atomicCommit`: for
  `2 ≤ Fintype.card P`, no `CommitProtocol` satisfies `IsPartitionCutResilient` across all simple
  two-way partitions.

## References

* [D. Skeen, *Nonblocking Commit Protocols*][Skeen1981]
* [D. Skeen, M. Stonebraker, *A Formal Model of Crash Recovery in a Distributed
  System*][SkeenStonebraker1983]
-/
