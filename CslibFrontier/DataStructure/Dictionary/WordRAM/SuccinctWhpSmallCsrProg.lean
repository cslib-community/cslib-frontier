/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpHashProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg.Common
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg.Small
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg.CsrStep

/-!
# Certified `Memory.Prog` Subroutines for the Small Regime and CSR Fallback Operations

This umbrella module re-exports the parameter-free `Memory.Prog` subroutines certified over
`Basis.exact` for the small regime and CSR fallback path of `SuccinctWhp`, split along
mathematical seams under `SuccinctWhpSmallCsrProg/`:

1. `SuccinctWhpSmallCsrProg.Common`: canonical word encodings (`encodeOpWhp`, `encodeOptRes`),
   pure small-regime transition (`smallStepPure`), and `c`-only cost bound (`smallOpCostWhp`).
2. `SuccinctWhpSmallCsrProg.Small`: small-regime (`n_max < whpThreshold c`) linear-scan
   dispatcher `smallStepOpGenProg`, `realizes_smallStepOpGen`, and `smallStepOpGenProg_spec`.
3. `SuccinctWhpSmallCsrProg.CsrStep` (backed internally by `SuccinctWhpSmallCsrProg.CsrLoops`):
   CSR fallback (`whpThreshold c ≤ n_max`) dispatcher `csrStepOpGenProg`, `realizes_csrStepOpGen`,
   and `csrStepOpGenProg_spec`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.encodeOpWhp`, `encodeOptRes`,
  `smallStepPure`, `smallOpCostWhp`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.smallStepOpGenProg`, `SmallStepOpSpec`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.CsrPrefixPre`, `CsrStepOpPre`,
  `csrStepOpGenProg`, `CsrStepOpSpec`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_smallStepOpGen`,
  `smallStepOpGenProg_spec`: `Realizes .exact` certificate and exact `SmallMemRep` specification.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_csrStepOpGen`,
  `csrStepOpGenProg_spec`: `Realizes .exact` certificate and exact `CsrMemRep` specification.

## Implementation notes

Internal CSR loop machinery (`CsrLoops`) is imported privately by `CsrStep` rather than
re-exported here, so downstream dispatchers (`SuccinctWhpEpochTickProg`,
`SuccinctWhpPermHealProg`, and `SuccinctWhpTickHealProg.StepDispatch`) see only the top-level
encodings, dispatchers, and structured postconditions.
-/
