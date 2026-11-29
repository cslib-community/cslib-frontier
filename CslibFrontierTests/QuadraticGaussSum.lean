/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/
import CslibFrontier.Computability.Complexity.Problems.QuadraticGaussSum.Algorithm

open Cslib.Complexity.QuadraticGaussSum

/-! Ordinary-import regression for cancellation over a nonempty affine space. -/

/-- One unconstrained variable with linear coefficient `2` and zero cross-term and phase:
the affine space is nonempty (two assignments contributing `1` and `-1`), and
`solveQuadGauss` reports `isZero = true` via the unpivoted even-coefficient cancellation
branch. -/
example :
    let q : QuadGaussInput :=
      { width := 1
        rows := []
        qmat := [[false]]
        lin := [(false, true)]
        phase := (false, false) }
    (solveQuadGauss q).isZero = true := by
  decide
