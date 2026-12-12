/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSeedCheckProg.InitFast
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSeedCheckProg.SeedCheck

/-!
# Certified `Memory.Prog` Subroutines for `emptyFastState` Initialization and `GoodSeedOnState`

This umbrella module re-exports the large-regime `emptyFastState` initializer and scratch-free
`GoodSeedOnState` checker across two focused public submodules (plus the internal `BucketLoop`
helper module):

* `SuccinctWhpSeedCheckProg.InitFast`: `initFastCostWhp`, `initFastGenProg`,
  `realizes_initFastGen`, and `initFastGenProg_spec`.
* `SuccinctWhpSeedCheckProg.SeedCheck`: `checkGoodSeedOnStateGenProg`,
  `realizes_checkGoodSeedOnStateGen`, and `checkGoodSeedOnStateGenProg_spec`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul,
  *Modern Hashing Made Simple*, Sections 3–5][BenderFarachColtonKuszmaulKuszmaul2024]
-/
