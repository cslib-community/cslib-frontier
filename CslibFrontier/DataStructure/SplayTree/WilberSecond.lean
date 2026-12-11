/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.WilberSecond.ArboralSatisfaction
public import CslibFrontier.DataStructure.SplayTree.WilberSecond.IndependentRectangles
public import CslibFrontier.DataStructure.SplayTree.WilberSecond.FunnelBound

/-!
# Arboral Satisfaction, Independent Rectangles, and Wilber's Second Lower Bound

Umbrella module re-exporting the geometric arboral-satisfaction, independent-rectangles, and
Wilber's second lower bound (the **Funnel Bound**, [Wilber1989]) development after
[DemaineHarmonIaconoKanePatrascu2009]:

* `CslibFrontier.DataStructure.SplayTree.WilberSecond.ArboralSatisfaction`: 2D execution point sets
  (`InBox`, `ArborallySatisfied`, `accessPoints`, `executionPoints`) and the proof that every
  `TouchedExecution` produces an arborally satisfied point set
  (`arborallySatisfied_executionPoints`).
* `CslibFrontier.DataStructure.SplayTree.WilberSecond.IndependentRectangles`: axis-aligned
  rectangles (`Rect`, `Rect.Valid`, `Rect.Contains`, `Rect.InInterior`, `Rect.UnsatisfiedIn`),
  independent rectangle collections (`IndependentRects`), and the charging lower bound
  `I.card ≤ 12 * (E \ X).card` (`card_independentRects_le`).
* `CslibFrontier.DataStructure.SplayTree.WilberSecond.FunnelBound`: backward funnel scan
  (`FunnelEntry`, `funnelScan`, `funnelOf`, `funnelAlter`, `wilberSecond`) and **Wilber's Second
  Lower Bound** (`wilberSecond_le_twelve_mul_cost_sub`, `wilberSecond_le_twelve_mul_cost`,
  `wilberSecond_le_twelve_mul_touchedCost`, `wilberSecond_le_twelve_mul_stepCost`).

## Implementation notes

The proof is split into three layered submodules matching the mathematical architecture of
[DemaineHarmonIaconoKanePatrascu2009], with this umbrella file publicly re-exporting all three so
downstream callers importing `CslibFrontier.DataStructure.SplayTree.WilberSecond` retain the full
API unchanged.

## References

* [Wilber1989] Robert Wilber, *Lower Bounds for Accessing Binary Search Trees with Rotations*,
  SIAM Journal on Computing 18(1), 56–67, 1989 (cited at topic level; journal full text not
  inspected).
* [DemaineHarmonIaconoKanePatrascu2009] Erik D. Demaine, Dion Harmon, John Iacono, Daniel M.
  Kane, and Mihai Pătraşcu, *The Geometry of Binary Search Trees*, SODA 2009, pp. 496–505 (cited
  at topic level; proceedings full text not inspected).
-/
