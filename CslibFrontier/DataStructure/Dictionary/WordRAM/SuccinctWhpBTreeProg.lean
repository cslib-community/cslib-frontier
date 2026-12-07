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

This module re-exports the bounded-depth SWAR top-down split-only B+-tree preconditions and
parameter-free `Memory.Prog` subroutines across focused parallel submodules under
`SuccinctWhpBTreeProg`:

* `SuccinctWhpBTreeProg.Layout`: `BTreeSliceRef`, `BTreePoolBounds`, `Valid`, `MemRep`,
  `extractBTreeSlice`, 6 packed layout primitives, and static `WhpLargeEnv` bridge
  (`whpBTreeSlice_gen_setup`).
* `SuccinctWhpBTreeProg.Pre`: layout and static query/update/insert preconditions
  (`BTreeLayoutQueryPre`, `BTreeLayoutUpdatePre`, `BTreeLayoutInsertPre`, `BTreeQueryGenPre`,
  `BTreeModGenPre`).
* `SuccinctWhpBTreeProg.Lookup`: read-only lookup (`btreeLookupLayoutProg`, `btreeLookupGenProg`).
* `SuccinctWhpBTreeProg.Delete`, `Update`, `Insert`: lazy leaf deletion, in-place value update,
  and top-down proactive-split insertion (`btreeDeleteGenProg`, `btreeUpdateGenProg`,
  `btreeInsertGenProg`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BTreeLayoutQueryPre`,
  `BTreeLayoutUpdatePre`, `BTreeLayoutInsertPre`, `BTreeQueryGenPre`, `BTreeModGenPre`:
  layout and static preconditions for B+-tree operations.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeLookupLayoutProg`:
  layout-parameterized `Memory.Prog` implementation of `btreeLookup`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeLookupGenProg`,
  `btreeDeleteGenProg`, `btreeUpdateGenProg`, `btreeInsertGenProg`:
  parameter-free `Memory.Prog` implementations of all four SWAR B+-tree operations.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeLookupLayoutProg_spec`,
  `framedTriple_btreeLookupLayout`, `realizesBounded_btreeLookupLayout`: layout-level lookup
  specification, framed triple, and `RealizesBounded .exact` certificate.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_btreeLookupGen`,
  `realizes_btreeDeleteGen`, `realizes_btreeUpdateGen`, `realizes_btreeInsertGen`:
  parameter-free `Realizes .exact` certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeLookupGenProg_spec`,
  `btreeDeleteGenProg_spec`, `btreeUpdateGenProg_spec`, `btreeInsertGenProg_spec`:
  exact refinement, `O(1)` `memoryCost` bounds, `ValidProg`, and slice/segment frame laws.
-/
