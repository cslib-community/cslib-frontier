/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.LocState
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.ScanBucket
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.PermEval
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.Permute
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.ToCsr

/-!
# Certified `Memory.Prog` Implementations of `locState`, `permuteByTarget`, and `fastToCsr`

This umbrella module re-exports the overflow-free 2-bit `locState` accessors, the `PermRt`
runtime bundle and bucket-interval scanner, the in-place cycle-following permutation
`permuteByTargetProg`, and the `fastToCsrGenProg` (`FastMemRep → CsrMemRep`) transition across
five focused submodules:

* `SuccinctWhpPermHealProg.LocState`: `readLocStateGenProg`, `writeLocStateGenProg`.
* `SuccinctWhpPermHealProg.ScanBucket`: `PermRt`, `mkPermRtGenProg`, `scanBucketLoopProg`.
* `SuccinctWhpPermHealProg.PermEval`: `permEvalActDestProg` and its exact mode-1 / non-mode-1 specs.
* `SuccinctWhpPermHealProg.Permute`: `permuteByTargetProg` and `permuteByTargetProg_spec`.
* `SuccinctWhpPermHealProg.ToCsr`: `fastToCsrGenProg` and `fastToCsrGenProg_spec`.
-/
