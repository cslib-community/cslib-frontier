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
-/

public section

namespace Cslib.BitString.SubcubePartition

private theorem isPartition_of_count {ι : Type*} [Fintype ι] {P : Finset (PartialAssignment ι)}
    (h : ∀ x : ι → Bool, (P.filter fun ρ => ρ.Agrees x).card = 1) : IsPartition P := by
  simpa only [IsPartition, Finset.card_eq_one_iff_existsUnique, Finset.mem_filter] using h

/-- The four points of a square. -/
def seedTwo : Finset (PartialAssignment (Fin 2)) :=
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
  apply isPartition_of_count
  decide

/-- Every word belongs to exactly one of the three edges or two points. -/
theorem isPartition_seedThree : IsPartition seedThree := by
  apply isPartition_of_count
  decide

/-- Every word belongs to exactly one of the seven cells. -/
theorem isPartition_seedFour : IsPartition seedFour := by
  apply isPartition_of_count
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
