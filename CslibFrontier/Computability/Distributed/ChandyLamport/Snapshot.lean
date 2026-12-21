/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ChandyLamport.Snapshot.Defs
public import CslibFrontier.Computability.Distributed.ChandyLamport.Snapshot.Invariant

/-!
# Chandy–Lamport marker snapshot transformation and FIFO cut invariants

This module re-exports the Chandy–Lamport global-state recording transformation
([ChandyLamport1985], §3.2, p. 70) across focused topic modules:

* `Snapshot.Defs`: wire messages (`WireMsg`), marker-splitting projections (`unmarker`,
  `takeBeforeMarker`, `dropAfterMarker`), augmented states (`SnapProcState`, `SnapGlobalState`),
  `project`, `liftState`, `extractSnapshot`, `IsSnapshotComplete`, `SnapEvent`, `eraseTrace`,
  `SnapGlobalState.applyApp`, `System.snapLts`, and executable trace runners.
* `Snapshot.Invariant`: forgetful projection (`snapMTr_project`), non-blocking forward simulation
  (`snapTr_appInternal_of_tr`, `snapMTr_appRecv_of_tr`), `WellFormedSnapChan`, `IsPreSnapshot`,
  and the inductive single-marker FIFO cut invariant (`SnapInv`, `count_marker_le_one`,
  `isSnapshotComplete_no_markers`).

## References

* [K. M. Chandy, L. Lamport, *Distributed Snapshots: Determining Global States of Distributed
  Systems*][ChandyLamport1985]
-/
