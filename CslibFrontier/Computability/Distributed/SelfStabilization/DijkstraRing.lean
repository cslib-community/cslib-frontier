/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SelfStabilization.DijkstraRing.Defs
public import CslibFrontier.Computability.Distributed.SelfStabilization.DijkstraRing.Convergence
public import CslibFrontier.Computability.Distributed.SelfStabilization.DijkstraRing.Counterexamples
public import CslibFrontier.Computability.Distributed.SelfStabilization.DijkstraRing.UniformRing

/-!
# Dijkstra's `K`-state self-stabilizing token ring and enabled-move composite-ring symmetry step

This module re-exports the Dijkstra token-ring development across focused topic modules and combines
the convergence bounds with the sharp periodic counterexamples into exact necessary-and-sufficient
characterizations:

* `DijkstraRing.Defs`: local privilege predicate, central-daemon (`dijkstraRing`) and simultaneous
  atomic-subset (`dijkstraDistRing`) transition systems, privileged sets, and canonical two-plateau
  configurations ([Dijkstra][Dijkstra1974], pp. 643–644).
* `DijkstraRing.Convergence`: deadlock-freedom, two-plateau characterization, closure under both
  daemons, exact `n`-step round-robin token circulation, discrepancy-potential worst-case
  convergence bounds (`dijkstraDistRing_mTr_legitimate_of_le`,
  `dijkstraDistRing_selfStabilizing_of_le`, `dijkstraRing_mTr_legitimate_of_le`), and Note 1
  central-daemon stabilization for `n - 1 ≤ K` (`dijkstraRing_selfStabilizing_of_pred_le`).
* `DijkstraRing.Counterexamples`: explicit periodic non-stabilizing executions showing sharpness of
  `n - 1 ≤ K` under the central daemon (`dijkstraRing_not_selfStabilizing_of_lt_pred`) and `n ≤ K`
  in the simultaneous atomic-subset model (`dijkstraDistRing_not_selfStabilizing_of_lt`).
* `DijkstraRing.UniformRing`: `UniformRingProtocol`, `IsRingPeriodic`, `b`-divisor privilege counts,
  and scheduler-scoped enabled-move composite-ring symmetry steps towards [Dijkstra][Dijkstra1973]
  (`EWD391`, #7291).

## Main results

* `Cslib.Distributed.SelfStabilization.dijkstraDistRing_selfStabilizing_iff`,
  `Cslib.Distributed.SelfStabilization.dijkstraRing_selfStabilizing_iff`: exact `n ≤ K` and
  `n - 1 ≤ K` characterizations for the simultaneous atomic-subset and central-daemon models
  (`2 ≤ n`, `2 ≤ K`).

## References

* [E. W. Dijkstra, *Self-stabilization in Spite of Distributed Control* (EWD391)][Dijkstra1973]
* [E. W. Dijkstra, *Self-stabilizing Systems in Spite of Distributed Control*][Dijkstra1974]
-/

public section

namespace Cslib.Distributed.SelfStabilization

/-- Original exact characterization in the simultaneous atomic-subset model (`2 ≤ n`, `2 ≤ K`):
`dijkstraDistRing n K` is self-stabilizing iff `n ≤ K`. -/
theorem dijkstraDistRing_selfStabilizing_iff {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hK : 2 ≤ K) :
    SelfStabilizing (dijkstraDistRing n K) (DijkstraLegitimate n K) ↔ n ≤ K :=
  ⟨fun hss => not_lt.mp fun hlt => dijkstraDistRing_not_selfStabilizing_of_lt hK hlt hss,
    dijkstraDistRing_selfStabilizing_of_le hn⟩

/-- Exact characterization under a central daemon (`2 ≤ n`, `2 ≤ K`), combining Note 1 of
[Dijkstra][Dijkstra1974] (p. 644, `K ≥ N`) with the original converse
`dijkstraRing_not_selfStabilizing_of_lt_pred`: Dijkstra's `K`-state token ring is self-stabilizing
iff `n - 1 ≤ K`. -/
theorem dijkstraRing_selfStabilizing_iff {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hK : 2 ≤ K) :
    SelfStabilizing (dijkstraRing n K) (DijkstraLegitimate n K) ↔ n - 1 ≤ K :=
  ⟨fun hss => not_lt.mp fun hlt =>
      dijkstraRing_not_selfStabilizing_of_lt_pred hK (by omega) hss,
    dijkstraRing_selfStabilizing_of_pred_le hn hK⟩

end Cslib.Distributed.SelfStabilization
