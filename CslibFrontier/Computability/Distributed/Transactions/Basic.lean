/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Transactions.History
public import CslibFrontier.Computability.Distributed.Transactions.AdyaDSG
public import CslibFrontier.Computability.Distributed.Transactions.Anomalies
public import CslibFrontier.Computability.Distributed.Transactions.Protocols

/-!
# Distributed Transactions, Adya Isolation Hierarchy, SSI, and 2PC + S2PL

This barrel module re-exports the transactional isolation and concurrency-control development under
`Cslib.Distributed.Transactions`:

* `Transactions.History`: multi-version transactional histories (`Version`, `TxnEvent`,
  `TxnHistory`), event predicates (`Committed`, `Aborted`, `WritesKey`, `ReadsVersion`,
  `FinalWriteVal`), real-time positions (`startPos`, `commitPos`, `RealTimeOrder`, `commitRank`),
  `TxnHistory.WellFormed`, and the decidable finite-trace checker `checkTraceWF`.
* `Transactions.AdyaDSG`: Adya's Direct Serialization Graph edges (`WWEdge`, `WREdge`, `RWEdge`,
  `WW_WREdge`, `DSGEdge`, `StrictDSGEdge`), generalized phenomena (`HasG0`, `HasG1a`, `HasG1b`,
  `HasG1c`, `HasGSingle`, `HasG2Item`), isolation levels (`IsReadUncommitted`, `IsReadCommitted`,
  `IsSnapshotIsolation`, `IsSerializable`, `IsStrictSerializable`), and hierarchy inclusions
  (`IsStrictSerializable.toSerializable`, `IsSerializable.toReadCommitted`,
  `IsSnapshotIsolation.toNoG1`, `IsSnapshotIsolation.toReadCommitted`,
  `IsSnapshotIsolation.toNoGSingle`, `IsReadCommitted.toReadUncommitted`).
* `Transactions.Anomalies`: finite well-formed separation counterexamples across the hierarchy —
  Lost Update (`exists_readCommitted_not_snapshotIsolation`), Write-Skew
  (`exists_snapshotIsolation_not_serializable_writeSkew`), Fekete's Read-Only Anomaly
  (`exists_snapshotIsolation_readOnlyAnomaly`), and non-strict serializability
  (`exists_serializable_not_strictSerializable`).
* `Transactions.Protocols`: Fekete / Cahill–Röhm–Fekete dangerous-structure theorem
  (`si_cycle_has_consecutive_rw`), Serializable Snapshot Isolation correctness
  (`ssi_implies_serializable`), Strict Two-Phase Locking (`IsS2PL`,
  `s2pl_implies_strictSerializable`), and the distributed `2PC` + per-shard `S2PL` composition
  (`LocalShardS2PL`, `DistributedTwoPCS2PL`, `distributed_2pc_s2pl_strictSerializable`) reusing
  `Cslib.Distributed.AtomicCommit.TwoPhaseCommit`.

## References

* [A. Adya, *Weak Consistency: A Generalized Theory and Optimistic Implementations for
  Distributed Transactions*][Adya1999]
* [A. Adya, B. Liskov, P. O'Neil, *Generalized Isolation Level
  Definitions*][AdyaLiskovONeil2000]
* [H. Berenson, P. Bernstein, J. Gray, J. Melton, E. O'Neil, P. O'Neil, *A Critique of ANSI SQL
  Isolation Levels*][BerensonEtAl1995]
* [M. J. Cahill, U. Röhm, A. D. Fekete, *Serializable Isolation for Snapshot
  Databases*][CahillRohmFekete2009]
* [A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil, D. Shasha, *Making Snapshot Isolation
  Serializable*][FeketeEtAl2005]
* [J. Gray, *Notes on Data Base Operating Systems*][Gray1978]
-/
