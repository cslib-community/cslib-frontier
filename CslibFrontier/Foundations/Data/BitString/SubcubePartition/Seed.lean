/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Small nonsingular subcube partitions

The four points in dimension two, a partition into three edges and two points in dimension
three, and a seven-cell partition in dimension four serve as base cases for constructions.

## Main definitions

* `seedTwo` consists of all four points.
* `seedThree` has three edges and two antipodal points.
* `seedFour` is a seven-cell seed for even dimensions.
-/

public section

namespace Cslib.BitString.SubcubePartition

/-- The four points of a square. -/
@[expose] def seedTwo : Finset (PartialAssignment (Fin 2)) :=
  {![some false, some false], ![some false, some true],
    ![some true, some false], ![some true, some true]}

/-- Three edges, one in each direction, and two antipodal points. -/
@[expose] def seedThree : Finset (PartialAssignment (Fin 3)) :=
  {![some false, some false, some false], ![some true, some true, some true],
    ![none, some false, some true], ![some true, none, some false],
    ![some false, some true, none]}

/-- A seven-cell partition of the four-dimensional cube. -/
@[expose] def seedFour : Finset (PartialAssignment (Fin 4)) :=
  {![some false, some true, none, none], ![some false, some false, some false, none],
    ![some true, some false, some false, some false], ![some true, none, some false, some true],
    ![some true, some true, none, some false], ![none, some false, some true, none],
    ![some true, some true, some true, some true]}

/-- The square partition has four cells. -/
@[simp] theorem card_seedTwo : seedTwo.card = 4 := by decide

/-- The three-dimensional partition has five cells. -/
@[simp] theorem card_seedThree : seedThree.card = 5 := by decide

/-- The four-dimensional partition has seven cells. -/
@[simp] theorem card_seedFour : seedFour.card = 7 := by decide

/-- Every word belongs to exactly one square cell. -/
theorem isPartition_seedTwo : IsPartition seedTwo := by
  rw [isPartition_iff_card_filter]
  decide

/-- Every word belongs to exactly one of the three edges or two points. -/
theorem isPartition_seedThree : IsPartition seedThree := by
  rw [isPartition_iff_card_filter]
  decide

/-- Every word belongs to exactly one of the seven cells. -/
theorem isPartition_seedFour : IsPartition seedFour := by
  rw [isPartition_iff_card_filter]
  decide

/-- Both signs of either coordinate occur twice. -/
theorem nonsingular_seedTwo : Nonsingular seedTwo := by
  unfold Nonsingular
  decide

/-- Both signs of each coordinate occur twice. -/
theorem nonsingular_seedThree : Nonsingular seedThree := by
  unfold Nonsingular
  decide

/-- Both signs of each coordinate occur at least twice. -/
theorem nonsingular_seedFour : Nonsingular seedFour := by
  unfold Nonsingular
  decide

end Cslib.BitString.SubcubePartition
