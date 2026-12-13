/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.Basic
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.Hierarchy
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.CASCounter
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.RacingClaim

/-!
# The Non-Blocking Progress Hierarchy: Wait-Freedom, Lock-Freedom, and Obstruction-Freedom

This module re-exports the concurrent-object non-blocking progress hierarchy across focused topic
modules:

* `Progress.Basic`: transition labels (`StepLabel`), asynchronous concurrent-object transition
  systems (`ProgressSystem`, `lts`, `Reachable`, `InfiniteExec`, `soloIter`), and the three
  classical non-blocking progress properties (`IsWaitFree`, `IsLockFree`, `IsObstructionFree`;
  [Herlihy1991], §§2.2–2.3, pp. 128–129; [HerlihyLuchangcoMoir2003], §1, pp. 1–2;
  [MoirShavit2007], §1.1.3, pp. 1-5–1-6).
* `Progress.Hierarchy`: hierarchy implications (`IsWaitFree.isLockFree`,
  `IsLockFree.isObstructionFree`, `IsWaitFree.isObstructionFree`), the reusable
  bounded-shared-change lock-freedom criterion (`isLockFree_of_bounded_shared_changes`), and the
  wait-free single-step atomic increment witness (`atomicIncSystem`).
* `Progress.CASCounter`: two-step optimistic `CAS` fetch-and-increment counter (`casCounterSystem`)
  strictly separating lock-freedom from wait-freedom (`exists_lockFree_not_waitFree`).
* `Progress.RacingClaim`: shared-register claim-and-verify protocol (`racingClaimSystem`) strictly
  separating obstruction-freedom from lock-freedom (`exists_obstructionFree_not_lockFree`).

## References

* [M. Herlihy, *Wait-Free Synchronization*][Herlihy1991]
* [M. Herlihy, V. Luchangco, M. Moir, *Obstruction-Free Synchronization: Double-Ended Queues as an
  Example*][HerlihyLuchangcoMoir2003]
* [M. Moir, N. Shavit, *Concurrent Data Structures*][MoirShavit2007]
-/
