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
occupied column projections and `gapIndex`.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.occupiedColumns`: occupied first coordinates in
  row/time band `r`.
* `Cslib.DataStructure.SplayTree.Geometry.gapIndex`: number of occupied columns strictly before
  `x` in band `r`.
* `Cslib.DataStructure.SplayTree.Geometry.uniformKeyBand`: coarse key-band coordinate `x.val / D`.
* `Cslib.DataStructure.SplayTree.Geometry.uniformTimeBand`: coarse time-band coordinate
  `(t - 1).toNat / D` (returning `0` on rows `t ≤ 1`).
* `Cslib.DataStructure.SplayTree.Geometry.uniformOccupied`: occupied `(keyBand, timeBand)` cells
  of `initialGrid X`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

/-- Occupied columns in row/time band `r` of `occupied`. -/
@[expose] def occupiedColumns {α β : Type*} [DecidableEq α] [DecidableEq β]
    (occupied : Finset (α × β)) (r : β) : Finset α :=
  (occupied.filter fun p => p.2 = r).image Prod.fst

/-- Number of occupied key bands strictly before the target band `x` in band `r`. -/
@[expose] def gapIndex {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (r : β) (x : α) : ℕ :=
  Finset.orderedRank (occupiedColumns occupied r) x

/-- Coarse uniform key-band index `x.val / D`. -/
@[expose] def uniformKeyBand {n : ℕ} (D : ℕ) (x : Fin n) : ℕ := x.val / D

/-- Coarse uniform time-band index `(t - 1).toNat / D` (returning `0` on rows `t ≤ 1`). -/
@[expose] def uniformTimeBand (D : ℕ) (t : ℤ) : ℕ := (t - 1).toNat / D

/-- Coarse `(keyBand, timeBand)` cells occupied by the initial access grid `initialGrid X`. -/
@[expose] def uniformOccupied {n : ℕ} (X : List (Fin n)) (D : ℕ) : Finset (ℕ × ℕ) :=
  (initialGrid X).image fun p => (uniformKeyBand D p.1, uniformTimeBand D p.2)

end Cslib.DataStructure.SplayTree.Geometry
