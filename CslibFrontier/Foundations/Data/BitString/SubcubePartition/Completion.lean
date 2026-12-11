/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Cover

/-!
# Completing disjoint Boolean subcubes by points

## Main definitions

* `singletonCell` embeds total assignments as cells of dimension zero.

## Main results

* `exists_of_disjoint` fills the uncovered part by singletons and counts cells, points
  and variable degrees in the resulting partition.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset PartialAssignment

variable {ι I : Type*}

/-- The partial assignment fixing every bit to the corresponding bit of its input. -/
@[expose] def singletonCell : (ι → Bool) ↪ PartialAssignment ι :=
  Function.Embedding.arrowCongrRight .some

/-- A singleton cell fixes each bit to its input value. -/
@[simp] theorem singletonCell_apply (x : ι → Bool) (j : ι) :
    singletonCell x j = some (x j) := rfl

/-- A singleton cell contains exactly its defining input. -/
@[simp] theorem agrees_singletonCell {x y : ι → Bool} :
    (singletonCell x).Agrees y ↔ y = x :=
  ⟨fun h => funext fun i => h i (x i) rfl, by rintro rfl i b h; exact Option.some.inj h⟩

/-- A singleton cell has no free coordinates. -/
@[simp] theorem free_singletonCell [Fintype ι] (x : ι → Bool) :
    (singletonCell x).free = ∅ := by
  ext
  simp

/-- Pairwise disjoint subcubes extend to a partition by adding one cell per uncovered point.
Every added cell mentions every coordinate. If the initial cells all have positive
dimension, precisely the added cells are points. -/
theorem exists_of_disjoint [Fintype ι] [DecidableEq ι] [Fintype I] (f : I → PartialAssignment ι)
    (h : ∀ i k x, (f i).Agrees x → (f k).Agrees x → i = k) :
    ∃ P : Finset (PartialAssignment ι), IsPartition P ∧
      P.card + (∑ i, 2 ^ (f i).free.card) = 2 ^ Fintype.card ι + Fintype.card I ∧
      ((∀ i, (f i).free.Nonempty) → P.card = pointCount P + Fintype.card I) ∧
      ∀ j, P.card = degree P j + (univ.filter fun i => f i j = none).card := by
  classical
  have hf : Function.Injective f := by
    intro i k he
    have hx := (f i).agrees_fill (fun _ => false)
    exact h i k _ hx (by rw [← he]; exact hx)
  let g : I ↪ PartialAssignment ι := ⟨f, hf⟩
  let R := univ.filter fun x => ¬∃ i, (f i).Agrees x
  have hr (x) : x ∈ R ↔ ¬∃ i, (f i).Agrees x := mem_filter.trans (and_iff_right (mem_univ _))
  have hd : Disjoint (univ.map g) (R.map singletonCell) := by
    rw [disjoint_left]
    intro ρ hi hp
    obtain ⟨i, _, rfl⟩ := mem_map.mp hi
    obtain ⟨x, hx, he⟩ := mem_map.mp hp
    exact (hr _).mp hx ⟨i, show (g i).Agrees x by rw [← he]; exact agrees_singletonCell.mpr rfl⟩
  let P := (univ.map g).disjUnion (R.map singletonCell) hd
  have hp : IsPartition P := by
    intro x
    have classify (ρ) (hρ : ρ ∈ P) (ha : ρ.Agrees x) :
        (∃ i, (f i).Agrees x ∧ g i = ρ) ∨ (x ∈ R ∧ singletonCell x = ρ) := by
      rcases mem_disjUnion.mp hρ with hl | hr
      · obtain ⟨i, _, rfl⟩ := mem_map.mp hl
        exact .inl ⟨i, ha, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := mem_map.mp hr
        rw [agrees_singletonCell.mp ha]
        exact .inr ⟨hy, rfl⟩
    by_cases hx : ∃ i, (f i).Agrees x
    · obtain ⟨i, hi⟩ := hx
      refine ⟨g i, ⟨mem_disjUnion.mpr (.inl (mem_map_of_mem _ (mem_univ i))), hi⟩, ?_⟩
      rintro ρ ⟨hρ, ha⟩
      rcases classify ρ hρ ha with ⟨k, hk, rfl⟩ | ⟨hy, _⟩
      · exact congrArg g (h k i x hk hi)
      · exact ((hr _).mp hy ⟨i, hi⟩).elim
    · refine ⟨singletonCell x, ⟨mem_disjUnion.mpr (.inr (mem_map_of_mem _ ((hr x).mpr hx))),
        agrees_singletonCell.mpr rfl⟩, ?_⟩
      rintro ρ ⟨hρ, ha⟩
      rcases classify ρ hρ ha with ⟨i, hi, _⟩ | ⟨_, he⟩
      · exact (hx ⟨i, hi⟩).elim
      · exact he.symm
  refine ⟨P, hp, ?_, ?_, ?_⟩
  · have hv := hp.volume
    have hc : P.card = Fintype.card I + R.card := by
      simp only [P, card_disjUnion, card_map, card_univ]
    simp only [P, sum_disjUnion, sum_map, free_singletonCell, card_empty, pow_zero, sum_const,
      Nat.nsmul_eq_mul, mul_one] at hv
    change (∑ i, 2 ^ (f i).free.card) + R.card = _ at hv
    omega
  · intro hn
    have hn' (i) := (hn i).ne_empty
    simp only [P, pointCount, filter_disjUnion, card_disjUnion, filter_map, card_map]
    simp [g, hn', add_comm]
  · intro j
    rw [degree, add_comm, ← card_filter_add_card_filter_not (s := P) (fun ρ => ρ j = none)]
    simp only [P, filter_disjUnion, card_disjUnion, filter_map, card_map]
    simp [g]

end Cslib.BitString.SubcubePartition
