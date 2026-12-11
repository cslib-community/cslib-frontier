/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModel.State
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModel.Valid
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModel.SelfHeal

/-!
# Pure Deamortized WHP Succinct Dynamic Dictionary Model

This umbrella module re-exports the pure state-transition model of the with-high-probability
fixed-capacity succinct dynamic dictionary
([Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul, SOSA 2024,
Sections 3–5][BenderFarachColtonKuszmaulKuszmaul2024]), organized across three focused submodules:

* `SuccinctWhpModel.State`: `FastState`, `WhpDictState`, `emptyFastState`, `whpInitPure`, and
  pure fast-mode operations (`fastQuery`, `fastDelete`, `fastInsert`, `overmarsStep`, `epochTick`,
  `fastStepPure`).
* `SuccinctWhpModel.Valid`: `OvermarsBucketInv`, `ValidFastState`, `ValidWhpState`,
  `whpInitPure_spec`, and exact lookup specs (`fastFindLoc_spec`, `fastQuery_spec`).
* `SuccinctWhpModel.SelfHeal`: `fastToCsr`, `csrToFast`, `trySelfHeal`, `whpStepPure`,
  `whpRunPure`, and their mode-transition correctness theorems.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul,
  *Modern Hashing Made Simple*, Sections 3–5][BenderFarachColtonKuszmaulKuszmaul2024]
-/
