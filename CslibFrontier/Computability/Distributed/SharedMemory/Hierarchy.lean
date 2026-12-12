/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SharedMemory.Hierarchy.Core
public import CslibFrontier.Computability.Distributed.SharedMemory.Hierarchy.TestAndSet

/-!
# Herlihy's wait-free shared-memory consensus hierarchy (`1 < 2 < ∞`)

This module re-exports the three fundamental levels `1 < 2 < ∞` of Herlihy's wait-free
shared-memory consensus hierarchy ([Herlihy1991], §3, pp. 130–135; see also [LouiAbuAmara1987]
cited in [Herlihy1991], §3.1, p. 132):

* `SharedMemory.Hierarchy.Core`: per-process rank wait-freedom (`Protocol.waitFree_of_procRank`),
  Level-1 atomic read/write registers (`registerObj`, `oneProcProtocol`,
  `not_waitFreeConsensus_registers`, `exists_register_consensus_iff`), Level-2
  commuting-or-overwriting primitives (`IsCommutingOrOverwriting`, `testAndSetObj`, `swapObj`,
  `fetchAndAddObj`), and Level-`∞` `CompareAndSwap` (`CASOp`, `casObj`,
  `not_isCommutingOrOverwriting_casObj`, `casConsensusProtocol`, `solvesWaitFreeConsensus_cas`).
* `SharedMemory.Hierarchy.TestAndSet`: `TASRegKind`, the explicit 3-step 2-process `TestAndSet`
  consensus protocol (`testAndSetProtocol`, `solvesWaitFreeConsensus_testAndSetProtocol`,
  `solvesWaitFreeConsensus_testAndSet_two`), the 3-process Level-2 impossibility
  `not_waitFreeConsensus_rmw_of_three_le`, and the sharp Level-2 characterization
  `exists_testAndSet_consensus_iff` (`Fintype.card P ≤ 2`).

## References

* [M. Herlihy, *Wait-Free Synchronization*][Herlihy1991]
* [M. C. Loui, H. H. Abu-Amara, *Memory Requirements for Agreement Among Unreliable Asynchronous
  Processes*][LouiAbuAmara1987]
-/
