/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Layout
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Pre
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Lookup
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Delete
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Update
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Insert

/-!
# Certified `Memory.Prog` Implementation of the SWAR Top-Down B+-Tree Query-Mapper

This module re-exports the layout-parameterized and static-`SuccinctWhp` SWAR B+-tree
preconditions and `Memory.Prog` subroutines across focused parallel submodules under
`SuccinctWhpBTreeProg`:

* `SuccinctWhpBTreeProg.Layout`: `BTreeSliceRef`, `BTreePoolBounds`, `Valid`, `MemRep`,
  `extractBTreeSlice`, 6 packed layout primitives, and static `WhpLargeEnv` bridge.
* `SuccinctWhpBTreeProg.Pre`: layout and static query/update/insert preconditions
  (`BTreeLayout{Query,Update,Insert}Pre`, `BTree{Query,Mod}GenPre`).
* `SuccinctWhpBTreeProg.Lookup`, `Delete`, `Update`: read-only lookup, lazy leaf deletion, and
  in-place value update (`btree{Lookup,Delete,Update}LayoutProg` and `btree*GenProg`).
* `SuccinctWhpBTreeProg.Insert`: top-down proactive-split insertion (`btreeInsertLayoutProg` and
  `btreeInsertGenProg`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BTreeSliceRef`, `BTreePoolBounds`:
  layout-parameterized slice descriptor and pool bounds for multi-track B+-trees.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeLookupLayoutProg`,
  `btreeDeleteLayoutProg`, `btreeUpdateLayoutProg`, `btreeInsertLayoutProg`:
  layout-parameterized `Memory.Prog` implementations of all four SWAR B+-tree operations.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeLookupGenProg`,
  `btreeDeleteGenProg`, `btreeUpdateGenProg`, `btreeInsertGenProg`:
  parameter-free static `SuccinctWhp` `Memory.Prog` wrappers.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_btreeLookupLayout`,
  `realizesBounded_btreeDeleteLayout`, `realizesBounded_btreeUpdateLayout`,
  `realizesBounded_btreeInsertLayout`: layout-parameterized `RealizesBounded .exact` certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeLookupGenProg_spec`,
  `btreeDeleteGenProg_spec`, `btreeUpdateGenProg_spec`, `btreeInsertGenProg_spec`:
  exact refinement, `O(1)` `memoryCost` bounds, `ValidProg`, and slice/segment frame laws.
-/
