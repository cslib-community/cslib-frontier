/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.PM1Pure
public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.RootedTree
public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.CartesianTree
public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.PM1MicroTable
public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.PM1Preproc
public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.PM1Query
public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.EulerTourCode
public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.LCAProgram
public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.RMQProgram

/-!
# Farach-Colton–Bender `⟨O(n), O(1)⟩` RMQ and LCA on the Word RAM

Re-export facade for the Bender and Farach-Colton (LATIN 2000) `⟨O(n), O(1)⟩` exact Range
Minimum Query (RMQ) and rooted-tree Lowest Common Ancestor (LCA) data structure and algorithms,
together with a deterministic, width-blind (`¬ReadsWidth`, `IsRandFree`) Word-RAM realization
over `Cslib.WordRAM.Basis.standard`.

## Architecture

1. **Pure-math core:**
   - `FarachColtonBender.PM1Pure`: exact RMQ specification (`IsRMQ`, `rmqArgmin`), linear
     block/table size bounds for `b = max 1 (⌊log₂ m / 2⌋)`, and the Four-Russians `±1` RMQ engine
     (`padDepth`, `relDepth`, `blockMask`, `microEntry`, `macroTable`, `pm1Query`,
     `isRMQ_pm1Query`).
   - `FarachColtonBender.RootedTree`: ordered rooted trees (`RootedTree`), ancestor and LCA
     specifications (`IsAncestor`, `IsLCA`, `lca`), Euler tour (`eulerTour`, `eulerDepth`,
     `firstOcc`) of exact length `2n - 1` with the `±1` adjacent-depth invariant (`eulerDepth_pm1`),
     exact reduction `eulerTour_eq_lca_of_isRMQ`, and CSR child-list layout (`childOffset`,
     `flatChildren`).
   - `FarachColtonBender.CartesianTree`: linear-time right-spine monotonic-stack Cartesian tree
     construction (`cartesianTree`) satisfying index-BST and min-heap invariants, reducing general
     array RMQ to LCA (`isRMQ_lca_cartesianTree`).

2. **Canonical Word-RAM realization (`Basis.standard`, `Fin 28`):**
   - `FarachColtonBender.PM1MicroTable`: register convention (`Reg`), `PM1RMQInput`, memory layout
     (`PM1IndexMem`), and the first four phases of `±1` RMQ preprocessing (`pm1MicroPreprocCode`,
     building block parameters, padded depth, binary `log₂` table, and micro-block lookup table).
   - `FarachColtonBender.PM1Preproc`: block-type bitmask extraction, macro sparse-table
     construction, and full linear-time `±1` RMQ preprocessing (`pm1PreprocCode`, `≤ 247m + 65`
     instructions, `≤ 10m + 1` workspace words).
   - `FarachColtonBender.PM1Query`: loop-free `O(1)` `±1` RMQ query routine (`pm1QueryCode`),
     batch program `pm1RmqProgram`, and `pm1RmqProgram_computesListInTime`.
   - `FarachColtonBender.EulerTourCode`: iterative stack-DFS Euler tour construction
     (`eulerTourCode`) on CSR rooted trees matching `eulerTour`, `eulerDepth`, and `firstOcc` in
     `O(n)` instructions.
   - `FarachColtonBender.LCAProgram`: rooted-tree LCA batch program (`lcaProgram`), shared
     `lcaIndexAndQueryCode` subroutine, and `lcaProgram_computesListInTime`.
   - `FarachColtonBender.RMQProgram`: linear-time Word-RAM monotonic-stack Cartesian tree builder
     (`cartesianBuildCode`), CSR converter (`cartesianToCSRCode`), general RMQ batch program
     (`rmqProgram`), and `rmqProgram_computesListInTime`.

## Main definitions

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.IsRMQ`: range minimum query witness.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.RootedTree`: ordered rooted tree on `Fin n`.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.RootedTree.eulerTour`, `eulerDepth`,
  `firstOcc`: Euler tour representation of a rooted tree.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.cartesianTree`: Cartesian tree of an array.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1Query`: Four-Russians `±1` RMQ function.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1RmqProgram`, `lcaProgram`, `rmqProgram`:
  canonical `Basis.standard` Word-RAM programs for `±1` RMQ, LCA, and general RMQ.

## Main results

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.isRMQ_pm1Query`: exact correctness of the
  block/sparse-table/Four-Russians `±1` RMQ algorithm.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.RootedTree.eulerTour_eq_lca_of_isRMQ`:
  exact LCA to `±1` RMQ reduction via the Euler tour.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.isRMQ_lca_cartesianTree`: exact general RMQ
  to Cartesian-tree LCA reduction.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1QueryCode_spec`: `O(1)` worst-case
  Word-RAM `±1` RMQ query execution.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1RmqProgram_computesListInTime`,
  `lcaProgram_computesListInTime`, `rmqProgram_computesListInTime`: end-to-end `O(n + q)`
  Word-RAM certificates from `State.init`.

## Implementation notes

The development is split into nine cohesive submodules separating the pure mathematical theory
(`PM1Pure`, `RootedTree`, `CartesianTree`) from the staged Word-RAM implementation
(`PM1MicroTable`, `PM1Preproc`, `PM1Query`, `EulerTourCode`, `LCAProgram`, `RMQProgram`), with
this file serving solely as a `public import` umbrella so downstream callers continue to import a
single module.
-/
