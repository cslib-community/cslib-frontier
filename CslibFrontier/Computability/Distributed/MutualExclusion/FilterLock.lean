/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.MutualExclusion.FilterLock.Defs
public import CslibFrontier.Computability.Distributed.MutualExclusion.FilterLock.Correctness
public import CslibFrontier.Computability.Distributed.MutualExclusion.SingleRegisterImpossibility

/-!
# Peterson's Bounded-State Filter Lock and Single-Register Impossibility

This module re-exports Peterson's bounded-state `n`-process filter lock and the single-register
covering-write impossibility development across focused topic modules:

* `FilterLock.Defs`: `FilterPhase`, `FilterState`, `FilterAction`, `filterStep?`,
  `filterStepTrace?`, `filterLock`, and `FilterState.Reachable` ([Peterson1981], Fig. 3, p. 116).
* `FilterLock.Correctness`: inductive level-capacity bounds (`atLevel_level_ge`,
  `card_at_level_le`), mutual exclusion (`filterLock_mutualExclusion`), single-step potential
  progress (`filterLock_step_progress`), and finite progress witness
  (`filterLock_exists_cs_execution`, #7296).
* `SingleRegisterImpossibility`: general deterministic asynchronous atomic read/write register
  protocols (`MutexProtocol`, `MutexConfig`, `MutexAction`) and the 1-register covering-write
  impossibility step (`not_deadlockFreeMutex_of_single_register`) toward [BurnsLynch1993],
  Theorem 5.1 (#7296).

## References

* [J. E. Burns, N. A. Lynch, *Bounds on Shared Memory for Mutual Exclusion*][BurnsLynch1993]
* [G. L. Peterson, *Myths About the Mutual Exclusion Problem*][Peterson1981]
-/
