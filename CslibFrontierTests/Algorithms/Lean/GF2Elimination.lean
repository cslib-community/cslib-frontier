/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Algorithms.Lean.GF2Elimination.Spec

/-!
# Regression tests for `GF2Elimination`

Exercises `gf2Solve`, `gf2KernelBasis`, `gf2PivotCols`, and the `XORSAT.Dense.decide` bridge on a
rank-deficient rectangular `3 × 3` binary system (`row 2 = row 0 XOR row 1`), including zero-filled
short RHS inputs.
-/

-- This regression module intentionally exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Lean.GF2Elimination

open Cslib.Algorithms.Lean.GF2Elimination

/-- A rank-deficient `3 × 3` matrix over `𝔽₂` whose third row is the XOR of the first two. -/
private def rankDefRows : List (List Bool) :=
  [[true, false, true],
   [false, true, true],
   [true, true, false]]

private example : gf2PivotCols 3 rankDefRows = [0, 1] := by
  decide

private example : gf2KernelBasis 3 rankDefRows = [[true, true, true]] := by
  decide

/-- Short RHS `[true]` is zero-filled to `[true, false, false]`, which is inconsistent with
`row 2 = row 0 XOR row 1` (requiring `rhs[2] = true`). -/
private example : gf2Solve 3 rankDefRows [true] = none := by
  decide

/-- Consistent RHS `[true, false, true]` yields a valid solution agreed on by `XORSAT.Dense`. -/
private example :
    (gf2Solve 3 rankDefRows [true, false, true]).isSome = true ∧
    Cslib.Complexity.XORSAT.Dense.decide
      (toXORSATDenseInput 3 rankDefRows [true, false, true]) = true := by
  decide

end CslibFrontierTests.Algorithms.Lean.GF2Elimination
