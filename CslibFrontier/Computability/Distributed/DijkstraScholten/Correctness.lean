/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.DijkstraScholten.Invariants
public import CslibFrontier.Computability.Distributed.DijkstraScholten.Safety
public import CslibFrontier.Computability.Distributed.DijkstraScholten.Liveness

/-!
# Invariants, soundness, and drain liveness of the Dijkstra–Scholten overlay

This module re-exports the correctness development for the asynchronous single-parent
Dijkstra–Scholten termination-detection overlay (`#7286`, after [DijkstraScholten1980], inspected
in `EWD687a - 2`–`5`, PDF pp. 5–8; see [Mattern1987] for non-diffusing context):

* `DijkstraScholten.Invariants`: ghost-free accounting measures (`State.inFlightBasicFrom`,
  `State.inFlightSignalTo`, `State.inFlightSignals`, `State.children`, `State.engagedNodes`,
  `State.engagedCount`, `State.drainMeasure`, `State.ancestor?`), root-parent invariance
  (`Reachable.root_parent_eq_none`), local neutrality (`Reachable.neutral_of_parent_none`,
  `Reachable.attach_iff`), and exact per-process deficit conservation
  (`Reachable.deficit_eq_inFlight_add_children`, `Reachable.parent_ne_of_deficit_eq_zero`).
* `DijkstraScholten.Safety`: engagement-tree reachability to `root` and acyclicity
  (`Reachable.engaged_reaches_root`, `Reachable.ancestor?_ne_self_of_pos`), termination soundness
  (`Reachable.terminated_implies_quiescent`, `Reachable.terminated_iff_globalQuiescence`), and the
  sequential-polling phantom-termination counterexample (`exists_phantom_termination_naive_poll`).
* `DijkstraScholten.Liveness`: unit-drop drain potential (`State.ComputationIdle.step_drainMeasure`,
  `State.ComputationIdle.mtr_drainMeasure`), deadlock-freedom during draining
  (`Reachable.isTerminal_iff_terminated_of_computationIdle`), and guaranteed bounded detection
  (`Reachable.quiescent_drains_to_terminated`).

## References

* [E. W. Dijkstra, C. S. Scholten,
  *Termination Detection for Diffusing Computations*][DijkstraScholten1980]
* [F. Mattern, *Algorithms for Distributed Termination Detection*][Mattern1987]
-/
