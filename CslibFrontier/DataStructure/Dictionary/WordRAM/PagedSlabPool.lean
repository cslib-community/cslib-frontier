/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.PagedSlabPool.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.PagedSlabPool.Ops
public import CslibFrontier.DataStructure.Dictionary.WordRAM.PagedSlabPool.Alloc
public import CslibFrontier.DataStructure.Dictionary.WordRAM.PagedSlabPool.SwapRemove

/-!
# Fixed-Page Bit-Packed Slab Pool on Word-RAM

This module implements a multi-class paged slab pool (`PagedSlabPool`) backed by bit-packed
Word-RAM arrays (`freeNext`, `clsCount`, `clsPage`, `owner`, `arena`) and a bump-plus-freelist
page allocator (`PoolInv`), supporting O(1) page-quota check, owner lookup, cell read/write,
slab allocation, and O(`sc`) swap-remove compaction with automatic empty tail-page reclamation.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabEntry`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.classPages`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.swapRemove`: pure slab entries,
  page-count arithmetic, and list swap-removal (`PagedSlabPool.Basic`).
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabPoolConfig`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabPoolEnv`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.GeomValid`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabSlotRep`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabPoolRep`: layout configuration,
  environment bounds, class geometry validity, and representation invariant
  (`PagedSlabPool.Basic`).
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.hasPageQuotaProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.readOwnerProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.readCellProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.writeCellProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.allocSlabProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.swapRemoveSlabProg`: `Memory.Prog`
  operations with defensive bounds guards (`PagedSlabPool.Ops`, `PagedSlabPool.Alloc`,
  `PagedSlabPool.SwapRemove`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_hasPageQuotaProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_readOwnerProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_readCellProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_writeCellProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_allocSlabProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_swapRemoveSlabProg`: framed
  correctness-and-cost specifications.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_hasPageQuotaProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_readOwnerProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_readCellProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_writeCellProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_allocSlabProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_swapRemoveSlabProg`: uniform
  parameter-free `Realizes .exact` certificates with zero local work.

## Implementation notes

This umbrella module re-exports four cohesive submodules (`Basic`, `Ops`, `Alloc`, `SwapRemove`),
while keeping the internal snapshot and packed-slot proof layer (`PagedSlabPool.View`) private to
the operation proofs via plain `import`.
-/
