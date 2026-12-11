/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ChandyLamport.ConsistentCut
public import CslibFrontier.Computability.Distributed.ChandyLamport.Liveness

/-!
# Chandy–Lamport consistent-cut permutation, stable-property detection, and liveness

This module re-exports the correctness and liveness development of the Chandy–Lamport global
snapshot algorithm ([ChandyLamport1985], §3.3, §4 Theorem 1, and §5, pp. 70–75) across focused
topic modules:

* `ChandyLamport.ConsistentCut`: FIFO channel cut partition (`preInFlight`, `postInFlight`),
  `tracePreEvents`/`tracePostEvents`, explicit causal permutation (`chandyLamport_perm_mTr`),
  consistent-cut reachability (`chandyLamport_consistent_cut`), and stable-property detection
  (`stablePred_transfer`).
* `ChandyLamport.Liveness`: write-once stability (`snapState_stable_tr`, `chanRec_done_stable_tr`),
  weak FIFO channel fairness (`FairChannels`), strong connectivity (`StronglyConnected`),
  snapshot completion liveness (`snapshot_liveness`, `snapshot_liveness_complete`), and fair
  execution existence for input-enabled systems
  (`System.InputEnabled.exists_fair_snapOmegaExecution`).

## References

* [K. M. Chandy, L. Lamport, *Distributed Snapshots: Determining Global States of Distributed
  Systems*][ChandyLamport1985]
-/
