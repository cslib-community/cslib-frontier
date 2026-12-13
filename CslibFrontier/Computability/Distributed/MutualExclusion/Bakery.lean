/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.MutualExclusion.Bakery.Defs
public import CslibFrontier.Computability.Distributed.MutualExclusion.Bakery.Safety
public import CslibFrontier.Computability.Distributed.MutualExclusion.Bakery.Liveness

/-!
# Lamport's Bakery Algorithm over Safe Overlapping Reads

This module re-exports Lamport's `P`-process Bakery mutual-exclusion algorithm over single-writer
safe registers ([Lamport1974], pp. 453–455) across focused topic modules:

* `Bakery.Defs`: `BakeryPhase`, `BakeryState`, `BakeryAction`, `bakeryStep?`, `bakeryStepTrace?`,
  `bakeryLTS`, `BakeryState.Reachable`, and `BakeryState.WeakFair`.
* `Bakery.Safety`: inductive safety invariants, critical-section ticket ordering (`bakery_cs_lt`),
  mutual exclusion (`bakery_mutualExclusion`), doorway ordering (`bakery_doorway_lt`), and
  First-Come-First-Served entry (`bakery_fcfs`).
* `Bakery.Liveness`: per-process starvation freedom (`bakery_starvationFree`) under weak step
  fairness and bounded failures.

## References

* [L. Lamport, *A New Solution of Dijkstra's Concurrent Programming Problem*][Lamport1974]
-/
