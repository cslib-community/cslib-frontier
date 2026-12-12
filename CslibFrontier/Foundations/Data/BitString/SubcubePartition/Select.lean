/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic

/-!
# Selecting between subcube partitions

The fresh coordinate `none` chooses one of two families on disjoint coordinates. The
chosen family leaves all the coordinates of the other family free.

## Main definitions

* `select` chooses between two families on disjoint variables using a new bit.

## Main results

* `Cslib.BitString.SubcubePartition.IsPartition.select` constructs a partition.
* `Cslib.BitString.SubcubePartition.nonsingular_select_iff` preserves nonsingularity when
  there are at least two cells in each family.
* `Cslib.BitString.SubcubePartition.support_card_le_of_mem_select` bounds the number of
  fixed coordinates.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset

variable {ι κ : Type*} {P : Finset (PartialAssignment ι)} {Q : Finset (PartialAssignment κ)}

private def leftCell : PartialAssignment ι ↪ PartialAssignment (Option (ι ⊕ κ)) :=
  ⟨fun ρ i => Option.elim i (some false) (Sum.elim ρ fun _ => none),
    fun _ _ h => funext fun i => congrFun h (some (.inl i))⟩

private def rightCell : PartialAssignment κ ↪ PartialAssignment (Option (ι ⊕ κ)) :=
  ⟨fun ρ i => Option.elim i (some true) (Sum.elim (fun _ => none) ρ),
    fun _ _ h => funext fun i => congrFun h (some (.inr i))⟩

private theorem leftCell_apply (ρ : PartialAssignment ι) :
    leftCell (κ := κ) ρ = fun i => i.elim (some false) (Sum.elim ρ fun _ => none) := rfl

private theorem rightCell_apply (ρ : PartialAssignment κ) :
    rightCell (ι := ι) ρ = fun i => i.elim (some true) (Sum.elim (fun _ => none) ρ) := rfl

/-- A false selector chooses the left family and a true selector chooses the right. -/
def select (P : Finset (PartialAssignment ι)) (Q : Finset (PartialAssignment κ)) :
    Finset (PartialAssignment (Option (ι ⊕ κ))) :=
  (P.map leftCell).disjUnion (Q.map rightCell) (by
    rw [disjoint_left]
    intro ρ hl hr
    obtain ⟨σ, _, rfl⟩ := mem_map.mp hl
    obtain ⟨τ, _, h⟩ := mem_map.mp hr
    have : some true = some false := congrFun h none
    contradiction)

/-- Membership specifies how the selected side is embedded in the larger cube. -/
theorem mem_select {ρ : PartialAssignment (Option (ι ⊕ κ))} :
    ρ ∈ select P Q ↔
      (∃ σ ∈ P, (fun i => Option.elim i (some false) (Sum.elim σ fun _ => none)) = ρ) ∨
      (∃ σ ∈ Q, (fun i => Option.elim i (some true) (Sum.elim (fun _ => none) σ)) = ρ) := by
  simp [select, mem_map, leftCell_apply, rightCell_apply]

/-- The selected family has one cell per cell of the two input families. -/
@[simp] theorem card_select (P : Finset (PartialAssignment ι))
    (Q : Finset (PartialAssignment κ)) : (select P Q).card = P.card + Q.card := by
  simp [select]

private theorem unique_select_iff (x : Option (ι ⊕ κ) → Bool) :
    (∃! ρ, ρ ∈ select P Q ∧ ρ.Agrees x) ↔
      if x none then ∃! σ, σ ∈ Q ∧ σ.Agrees (fun i => x (some (.inr i)))
      else ∃! ρ, ρ ∈ P ∧ ρ.Agrees (fun i => x (some (.inl i))) := by
  classical
  have left (ρ : PartialAssignment ι) :
      (leftCell ρ).Agrees x ↔ x none = false ∧ ρ.Agrees (fun i => x (some (.inl i))) := by
    simp [leftCell_apply, PartialAssignment.Agrees,
      Option.forall, Sum.forall]
  have right (ρ : PartialAssignment κ) :
      (rightCell ρ).Agrees x ↔ x none = true ∧ ρ.Agrees (fun i => x (some (.inr i))) := by
    simp [rightCell_apply, PartialAssignment.Agrees,
      Option.forall, Sum.forall]
  have count : (∃! ρ, ρ ∈ select P Q ∧ ρ.Agrees x) ↔
      ((select P Q).filter fun ρ => ρ.Agrees x).card = 1 := by
    simp only [card_eq_one_iff_existsUnique, mem_filter]
  rw [count]
  simp only [select, filter_disjUnion, card_disjUnion, filter_map, card_map, Function.comp_def]
  cases h : x none <;> simp [left, right, h, card_eq_one_iff_existsUnique]

/-- Every input meets exactly the cell from the side chosen by its selector. -/
theorem IsPartition.select (hP : IsPartition P) (hQ : IsPartition Q) :
    IsPartition (select P Q) := by
  intro x
  rw [unique_select_iff]
  split
  · exact hQ _
  · exact hP _

/-- Each side can be recovered by fixing the selector. -/
theorem isPartition_select_iff :
    IsPartition (select P Q) ↔ IsPartition P ∧ IsPartition Q := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hp, hq⟩ => hp.select hq⟩
  · intro x
    let y : Option (ι ⊕ κ) → Bool := fun i => i.elim false (Sum.elim x fun _ => false)
    exact (unique_select_iff y).mp (h y)
  · intro x
    let y : Option (ι ⊕ κ) → Bool := fun i => i.elim true (Sum.elim (fun _ => false) x)
    exact (unique_select_iff y).mp (h y)

/-- Each old coordinate is used on its own side. A cell from either side uses the selector. -/
theorem Tight.select (hP : Tight P) (hQ : Tight Q) (hne : P.Nonempty ∨ Q.Nonempty) :
    Tight (select P Q) := by
  rintro (_ | (i | j))
  · rcases hne with ⟨ρ, hρ⟩ | ⟨ρ, hρ⟩
    · exact ⟨leftCell ρ, mem_disjUnion.mpr (.inl (mem_map_of_mem _ hρ)), Option.some_ne_none _⟩
    · exact ⟨rightCell ρ, mem_disjUnion.mpr (.inr (mem_map_of_mem _ hρ)), Option.some_ne_none _⟩
  · obtain ⟨ρ, hρ, hi⟩ := hP i
    exact ⟨leftCell ρ, mem_disjUnion.mpr (.inl (mem_map_of_mem _ hρ)), hi⟩
  · obtain ⟨ρ, hρ, hj⟩ := hQ j
    exact ⟨rightCell ρ, mem_disjUnion.mpr (.inr (mem_map_of_mem _ hρ)), hj⟩

/-- Each old polarity count is unchanged. The selector counts the cells of each side. -/
theorem nonsingular_select_iff :
    Nonsingular (select P Q) ↔ Nonsingular P ∧ Nonsingular Q ∧ 2 ≤ P.card ∧ 2 ≤ Q.card := by
  simp only [Nonsingular, select, filter_disjUnion, card_disjUnion, filter_map, card_map,
    Function.comp_def]
  have h : ((2 ≤ P.card ∧ 2 ≤ Q.card) ∧ Nonsingular P ∧ Nonsingular Q) ↔
      Nonsingular P ∧ Nonsingular Q ∧ 2 ≤ P.card ∧ 2 ≤ Q.card :=
    ⟨fun ⟨s, p, q⟩ => ⟨p, q, s⟩, fun ⟨p, q, s⟩ => ⟨s, p, q⟩⟩
  simpa [Nonsingular, Option.forall, Sum.forall, leftCell_apply, rightCell_apply] using! h

/-- A cell fixes the selector in addition to the coordinates fixed on its own side. -/
theorem support_card_le_of_mem_select [Fintype ι] [Fintype κ] {d : ℕ}
    {ρ : PartialAssignment (Option (ι ⊕ κ))} (hρ : ρ ∈ select P Q)
    (hP : ∀ σ ∈ P, σ.support.card ≤ d) (hQ : ∀ σ ∈ Q, σ.support.card ≤ d) :
    ρ.support.card ≤ d + 1 := by
  rcases mem_disjUnion.mp hρ with hl | hr
  · obtain ⟨σ, hσ, rfl⟩ := mem_map.mp hl
    have : (leftCell (κ := κ) σ).support = (σ.support.map .inl).insertNone := by
      ext (_ | (i | j)) <;> simp [leftCell_apply, mem_map]
    simpa [this] using hP σ hσ
  · obtain ⟨σ, hσ, rfl⟩ := mem_map.mp hr
    have : (rightCell (ι := ι) σ).support = (σ.support.map .inr).insertNone := by
      ext (_ | (i | j)) <;> simp [rightCell_apply, mem_map]
    simpa [this] using hQ σ hσ

end Cslib.BitString.SubcubePartition
