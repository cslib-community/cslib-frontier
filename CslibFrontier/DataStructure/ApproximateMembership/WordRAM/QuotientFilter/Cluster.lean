/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.ApproximateMembership.WordRAM.QuotientFilter.Cluster.Basic
public import CslibFrontier.DataStructure.ApproximateMembership.WordRAM.QuotientFilter.Cluster.Scan
public import CslibFrontier.DataStructure.ApproximateMembership.WordRAM.QuotientFilter.Cluster.Op

/-!
# Memory-Program Realization of Quotient-Filter Cluster Operations

This umbrella module re-exports the deterministic cluster-level `Memory.Prog` operations
(`clusterOpProg`), parameter and scan records (`ClusterInput`, `ClusterSafe`, `ScanEnv`,
`ScanState`, `ScanStepCtx`, `SlotFrame`), and their realization, admissibility, cost, and
refinement theorems across focused submodules under `QuotientFilter/Cluster/`:

1. `Cluster.Basic`: `ClusterInput`, `mkClusterInput`, `ClusterSafe`, `ClusterMemSafe`,
   `SlotFrame`, `ClusterExtent`, and bit-packed slot accessors (`readBitProg`, `writeBitProg`,
   `readRemProg`, `writeRemProg`).
2. `Cluster.Find`: backward and forward cluster-extent discovery (`findClusterProg`), imported
   privately by `Cluster.Op`.
3. `Cluster.Scan`: prefix occupancy count and single-pass cluster scan (`ScanEnv`, `ScanState`,
   `ScanStepCtx`, `scanStepTargetProg`, `scanStepQueryProg`, `scanClusterProg`).
4. `Cluster.Mutate`: slot copying and right/left shift insert and delete mutations
   (`insertAfterScanProg`, `deleteAfterScanProg`), imported privately by `Cluster.Op`.
5. `Cluster.Op`: unified dispatcher `clusterOpProg`, `realizes_clusterOp`,
   `validHistory_clusterOp_mk`, `memoryCost_clusterOp_mk_le`, and the three refinement theorems
   `clusterOpProg_mk_insert`, `clusterOpProg_mk_delete`, and `clusterOpProg_mk_query`.

## Implementation notes

* `Cluster.Find`, `Cluster.Scan`, and `Cluster.Mutate` depend only on `Cluster.Basic`, forming a
  parallel diamond DAG assembled by `Cluster.Op`.
* Internal phase helpers (`Cluster.Find`, `Cluster.Mutate`) remain private to `Cluster.Op`; this
  umbrella publicly re-exports `Cluster.Basic`, `Cluster.Scan`, and `Cluster.Op` to preserve the
  downstream public surface consumed by `QuotientFilter.Code`, `QuotientFilter`, and regression
  tests.
-/
