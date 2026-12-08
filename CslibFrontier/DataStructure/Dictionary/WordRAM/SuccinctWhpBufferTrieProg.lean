/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Rt
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Frame
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.EverPresent
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Lookup
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Delete
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Insert
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.CheckSlot
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Clear

/-!
# Certified In-Place `Memory.Prog` Implementation of `BufTrie`

This module re-exports the flat in-place `BufRt` runtime descriptor, layout-validity predicate
`BufRt.Valid`, dirty-bucket tail and opposite-buffer frame laws (`BufRt.ItemsTailFrame`,
`BufRt.other_memRep`, `BufEpFrame`), and parameter-free `Memory.Prog` operations across parallel
submodules under `SuccinctWhpBufferTrieProg`:

* `SuccinctWhpBufferTrieProg.Rt`, `SuccinctWhpBufferTrieProg.Frame`: `BufRt`, `encBufRt`,
  `BufRt.Valid`, `BufRt.MemRep`, `BufRt.ItemsTailFrame`, `mkBufRt`, `BufEpFrame`,
  `BufReadGenPre`, and opposite-buffer preservation laws (reusing
  `Cslib.DataStructure.Memory.RWConfined` and `rwConfined_readOnly_validHistory` from
  `Realization.RWConfined`).
* `SuccinctWhpBufferTrieProg.EverPresent`, `Lookup`, `Delete`: in-place and static `Gen`
  read-only/delete operations (`bufEverPresentRtProg`, `bufLookupRtProg`, `bufDeleteRtProg`,
  `bufEverPresentGenProg`, `bufLookupGenProg`, `bufDeleteGenProg`).
* `SuccinctWhpBufferTrieProg.Insert`: path-allocating `bufInsertRtProg` and `bufInsertGenProg`.
* `SuccinctWhpBufferTrieProg.CheckSlot`, `Clear`: active log validation (`bufCheckSlotRtProg`,
  `bufCheckSlotGenProg`) and deamortized reset (`bufClearStepsRtProg`, `bufClearStepsGenProg`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufRt`, `encBufRt`, `mkBufRt`,
  `BufRt.Valid`, `BufRt.MemRep`, `BufRt.ItemsTailFrame`, `BufEpFrame`: in-place buffer descriptor,
  validity/representation invariants, and disjoint-segment frame invariant.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufLookupRtProg`,
  `bufEverPresentRtProg`, `bufDeleteRtProg`, `bufInsertRtProg`, `bufCheckSlotRtProg`,
  `bufClearStepsRtProg`: in-place `Memory.Prog` buffer-trie operations.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufLookupGenProg`,
  `bufEverPresentGenProg`, `bufDeleteGenProg`, `bufInsertGenProg`, `bufCheckSlotGenProg`,
  `bufClearStepsGenProg`: static `WhpCoreParams` wrappers.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufLookupRt`,
  `realizesBounded_bufEverPresentRt`, `realizesBounded_bufDeleteRt`,
  `realizesBounded_bufInsertRt`, `realizesBounded_bufCheckSlotRt`,
  `realizesBounded_bufClearStepsRt`: `RealizesBounded .exact` certificates over `BufRt`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufLookupRtProg_framedTriple`,
  `bufEverPresentRtProg_framedTriple`, `bufDeleteRtProg_framedTriple`,
  `bufInsertRtProg_framedTriple`, `bufCheckSlotRtProg_framedTriple`,
  `bufClearStepsRtProg_framedTriple`: `Memory.FramedTriple` specs over `BufRt`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufLookupGenProg_spec`,
  `bufEverPresentGenProg_spec`, `bufDeleteGenProg_spec`, `bufInsertGenProg_spec`,
  `bufCheckSlotGenProg_spec`, `bufClearStepsGenProg_spec`: static `WhpCoreParams` specs.
-/
