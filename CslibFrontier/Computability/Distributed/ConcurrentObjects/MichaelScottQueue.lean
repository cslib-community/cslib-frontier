/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.MichaelScottQueue.Basic
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.MichaelScottQueue.LockFree
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.MichaelScottQueue.Linearizability

/-!
# Michael–Scott Lock-Free Concurrent Queue

This module re-exports the Michael–Scott lock-free FIFO queue development ([MichaelScott1996],
§§2–3, Fig. 1, pp. 269–272, in the append-only fresh-node pool model) across three focused topic
modules:

* `MichaelScottQueue.Basic`: sequential FIFO queue specification (`QueueOp`, `QueueResp`,
  `queueStep`, `queueSeqSpec`), fine-grained operational machine (`QueueNode`, `MSPhase`,
  `MSQueueState`, `msQueueStep`, `msQueueSystem`), linked-list reachability (`MSQueueChain`), and
  the structural reachability & `≤ 1`-step tail-lag invariant
  (`msQueue_tail_reachable_and_lag_le_one`).
* `MichaelScottQueue.LockFree`: lock-freedom over finitely many processes (`msQueue_isLockFree`).
* `MichaelScottQueue.Linearizability`: forward-simulation proof of Herlihy–Wing linearizability
  for every reachable configuration (`msQueue_isLinearizable`).

## References

* [M. M. Michael, M. L. Scott, *Simple, Fast, and Practical Non-Blocking and Blocking Concurrent
  Queue Algorithms*][MichaelScott1996]
* [M. P. Herlihy, J. M. Wing, *Linearizability: A Correctness Condition for Concurrent
  Objects*][HerlihyWing1990]
* [M. Moir, N. Shavit, *Concurrent Data Structures*][MoirShavit2007]
-/
