/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Preliminaries
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.ZeroTriangle
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Conv3Sum

/-!
# Deterministic Subquadratic Unrestricted-Universe Zero-Weight Triangle and Convolution-3SUM

Umbrella module re-exporting the deterministic (`IsRandFree`, `¬ReadsWidth`), standard-basis
(`Cslib.WordRAM.Basis.standard`) Word-RAM solvers for **unrestricted `W`-bit signed integer**
Zero-Weight Triangle and Convolution-3SUM.

Unlike word-packing / tabulation algorithms that restrict integer inputs to a bounded universe,
every weight comparison is performed via full-width signed arithmetic (`shiftSigned M z = z + M`)
after scanning the instance's actual maximum magnitude `M`, while `[Chan2008]` geometric dominance
divide-and-conquer operates on middle-vertex slabs of width
`d = chanSlabSize t = max 1 (⌊log₂(t + 2) / (3 log₂(log₂(t + 2) + 2))⌋)`.

## Sub-module architecture

* `Preliminaries`: problem instances (`ZeroTriangleInstance`), flat `Signed.encode` encodings,
  unrestricted admissibility (`ZeroTriangleInstance.Admissible`, `conv3SumAdmissible`), slab width
  `chanSlabSize`, shifted signed arithmetic, and pure Fisher–Yates permutation decoding.
* `Primitives`: reusable Word-RAM building blocks (`decodeShiftCode`, `scanMaxMagCode`),
  the 44-register bank `ChanDomReg`, `computeChanSlabSizeCode`, `fillRangeLoop`, and `fyDecodeCode`.
* `BaseCaseBSearch`: matrix memory invariant (`MatrixMem`, `MatrixBasesBefore`) and `O(log ds)`
  monotone shifted-sum binary search (`baseCaseBSearchCode`).
* `CoordSort`: scratch-memory layout offsets (`chanKeyBase`..`chanStackBase`), unsigned
  dominance coordinate key `domCoordKey`, and `MergeSort`-backed coordinate sorting
  (`buildCoordKeysAndSortCode`).
* `DomDfsCode`, `DomDfsInvariant`, `DomDfsStep`: dominance recursion potential `domPot`,
  explicit-stack DFS instructions, ghost-stack invariants and midpoint-split algebra, and full
  potential-amortized DFS loop verification.
* `SlabLoop`: naive `O(t^2)` slab-1 fallback, `ds!`-permutation loop, unique-permutation
  partition bound, and per-slab `O(t^2 log d)` verification (`exec_chanDomSlabStep`).
* `ZeroTriangle`: real-analytic logarithmic bounds, reusable 44-register Zero-Weight Triangle
  subroutine (`chanDomZeroTriangleSub`), and headline `O(t^3 (log log t)^2 / log t)` / `o(t^3)`
  theorems (`chanDomZeroTriangleProgram_decidesInTime`, `chanDomZeroTriangleSteps_le_div_log`,
  `tendsto_chanDomZeroTriangleSteps_div_cube_zero`, `uniformDecidableInO_chanDomZeroTriangle`).
* `Conv3Sum`: 52-register reduction from one-array Convolution-3SUM to `2 * (⌊√N⌋ + 1)`
  Zero-Weight Triangle calls and headline `O(n^2 (log log n)^2 / log n)` / `o(n^2)` theorems
  (`unrestrictedConv3SumProgram_decidesInTime`, `unrestrictedConv3SumSteps_le_div_log`,
  `tendsto_unrestrictedConv3SumSteps_div_sq_zero`, `uniformDecidableInO_unrestrictedConv3Sum`).

## Implementation notes

This umbrella exposes the full public API of `Preliminaries`, `ZeroTriangle`, and `Conv3Sum`
under the original `Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad` namespace so existing
entry points and tests require no import changes, while internal Word-RAM building blocks remain
organized in focused sub-modules.

## References

* [T. M. Chan, *All-Pairs Shortest Paths with Real Weights in O(n³ / log n) Time*][Chan2008]
* [V. Vassilevska Williams and R. Williams, *Finding, Minimizing, and Counting Weighted
  Subgraphs*][VassilevskaWilliamsWilliams2013]
-/
