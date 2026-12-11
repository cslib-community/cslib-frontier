/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolSteps.ActStep
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolSteps.Frame
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolSteps.MaybeStart
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolSteps.TopSwap

/-!
# Single-Tick `CoreValid` Preservation for `BlockPoolState`

Umbrella module re-exporting the single-tick rebalancing specifications and proofs of
`BlockPoolState` as an intermediate step toward `#3167` and `#5356` (motivated by
[BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6):

* `Frame`: shared transition specification structures (`PureStepPreserves`, `StepPreserves`) and
  single-block retagging preservation lemmas.
* `ActStep`: active promotion/demotion stepping (`CoreValid.actStepOne_spec`).
* `MaybeStart`: idle-bucket job startup (`MaybeStartPromoteFrame`,
  `CoreValid.maybeStartPromote_frame`, `CoreValid.maybeStartBktJob_spec`).
* `TopSwap`: top-boundary swap and cleaning (`CommitTopSwapFrame`, `TopCleanStartSwapSpec`,
  `CoreValid.commitTopSwap_fields_and_unres`, `CoreValid.topSwapStepOne_spec`,
  `CoreValid.topClean_startSwap_spec`, `CoreValid.topCleanOne_spec`).

## Implementation notes

Each single-tick primitive lives in its own submodule with its single-use proof helpers kept
`private`, while shared specification frames (`PureStepPreserves`, `StepPreserves`) and reused
block-retagging lemmas are factored into `LargeBlockPoolSteps.Frame`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/
