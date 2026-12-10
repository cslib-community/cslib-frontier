/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein

/-!
# Tests for `TrinomialWord` and `TrinomialRothRuckenstein`

Concrete `GF(4)` (`r_tr = 3 ^ 0 = 1`) word-level trinomial arithmetic, `kernelVecWord`, and
Sudan / Roth–Ruckenstein evaluations.
-/

public section

namespace CslibFrontierTests.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein

open Cslib Cslib.Kolmogorov.KtNonBlackBox

/-- Concrete `GF(4)` (`r_tr = 1`, `X^2 + X + 1`) arithmetic, inversion (including `r_tr = 0` and
`a = 0`), dot product, Horner evaluation, and `kernelVecWord` on rank-1 and full-rank systems. -/
example :
    gfAddWord 2 3 = 1 ∧
      gfPowWord 1 2 2 = 3 ∧ gfPowWord 1 2 3 = 1 ∧
      gfInvWord 0 3 = 0 ∧ gfInvWord 1 0 = 0 ∧ gfInvWord 1 2 = 3 ∧ gfInvWord 1 3 = 2 ∧
      dotGFWord 1 [2, 3] [3, 2] = 0 ∧
      evalPolyGFWord 1 [1, 1, 1] 2 = 0 ∧
      kernelVecWord 1 2 [[1, 2]] = [2, 1] ∧
      dotGFWord 1 [1, 2] (kernelVecWord 1 2 [[1, 2]]) = 0 ∧
      kernelVecWord 1 2 [[1, 0], [0, 1]] = [0, 0] := by
  decide

/-- Concrete `GF(4)` (`r_tr = 1`, `Qsize = 4`) Hadamard inner product, bivariate word utilities,
`stripXWord`, `rrRootsWord`, `rsHadamardEncodeWord`, and Sudan-box edge cases. -/
example :
    hadamardDotWord 3 3 = false ∧ hadamardDotWord 3 2 = true ∧
      maxRowLen [[1], [1, 2, 3], []] = 3 ∧
      rowIsZeroWord 1 [0, 4] = true ∧ bivIsZeroWord 1 [[0], [4, 0]] = true ∧
      evalZeroPolyWord [[1, 2], [3]] = [1, 3] ∧
      xValWord 1 [[0, 1, 2], [0, 1]] = 1 ∧
      stripXWord 1 [[0, 1, 2], [0, 1]] = [[1, 2], [1]] ∧
      rrRootsWord 1 4 2 [[0, 1, 2], [0, 1]] = [[1, 2]] ∧
      wordToLowBits 2 2 = [false, true] ∧
      wordsToBits 2 2 [1, 2] = [true, false, false, true] ∧
      rsHadamardEncodeWord 1 2 [true, false, false, true] [false, true, true, false] = false ∧
      rsHadamardEncodeWord 1 2 [true, false, false, true] [false, true, false, true] = true ∧
      bivOfBoxVecWord 2 3 [1, 2, 3, 4, 5, 6] = [[1, 2], [3, 4], [5, 6]] ∧
      (rsHadamardDecodeWord 1 4 2 2 [] 0).length = 4 := by
  decide

end CslibFrontierTests.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein
