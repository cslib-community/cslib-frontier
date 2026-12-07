/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid
public import CslibFrontier.Foundations.Data.Finset.Rank

/-!
# Uniform space-time bands and empty-gap indices

This module defines uniform key and time bands of width `D` over `initialGrid X`, together with
occupied column projections, `gapIndex`, and the `SameEmptyGap` relation on unoccupied bands.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.occupiedColumns`: occupied first coordinates in
  row/time band `D`.
* `Cslib.DataStructure.SplayTree.Geometry.gapIndex`: number of occupied columns strictly before
  `x` in band `D`.
* `Cslib.DataStructure.SplayTree.Geometry.SameEmptyGap`: predicate asserting two columns `x` and `y`
  are unoccupied in band `D` and share the same `gapIndex`.
* `Cslib.DataStructure.SplayTree.Geometry.uniformKeyBand`: coarse key-band coordinate `x.val / D`.
* `Cslib.DataStructure.SplayTree.Geometry.uniformTimeBand`: coarse time-band coordinate
  `(t - 1).toNat / D` (returning `0` on rows `t ≤ 1`).
* `Cslib.DataStructure.SplayTree.Geometry.uniformOccupied`: occupied `(keyBand, timeBand)` cells
  of `initialGrid X`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

/-- Occupied columns in row/time band `D` of `occupied`. -/
@[expose] def occupiedColumns {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (D : β) : Finset α :=
  (occupied.filter fun p => p.2 = D).image Prod.fst

/-- Number of occupied key bands strictly before the target band `x` in band `D`. -/
@[expose] def gapIndex {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (D : β) (x : α) : ℕ :=
  Finset.orderedRank (occupiedColumns occupied D) x

/-- Two empty bands `x` and `y` in row/time band `D` belong to the same maximal empty run. -/
@[expose] def SameEmptyGap {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (D : β) (x y : α) : Prop :=
  (x, D) ∉ occupied ∧ (y, D) ∉ occupied ∧ gapIndex occupied D x = gapIndex occupied D y

/-- Coarse uniform key-band index `x.val / D`. -/
@[expose] def uniformKeyBand {n : ℕ} (D : ℕ) (x : Fin n) : ℕ := x.val / D

/-- Coarse uniform time-band index `(t - 1).toNat / D` (returning `0` on rows `t ≤ 1`). -/
@[expose] def uniformTimeBand (D : ℕ) (t : ℤ) : ℕ := (t - 1).toNat / D

/-- Coarse `(keyBand, timeBand)` cells occupied by the initial access grid `initialGrid X`. -/
@[expose] def uniformOccupied {n : ℕ} (X : List (Fin n)) (D : ℕ) : Finset (ℕ × ℕ) :=
  (initialGrid X).image fun p => (uniformKeyBand D p.1, uniformTimeBand D p.2)

end Cslib.DataStructure.SplayTree.Geometry
