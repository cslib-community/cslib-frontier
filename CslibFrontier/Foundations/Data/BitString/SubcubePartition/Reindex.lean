/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic

/-!
# Reindexing subcube partitions

The coordinates of a subcube partition can be renamed along an equivalence without
changing the cell count, tightness or nonsingularity.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset

variable {ι κ : Type*} {P : Finset (PartialAssignment ι)}

/-- Rename all the coordinates of a subcube family along an equivalence. -/
def reindex (e : ι ≃ κ) (P : Finset (PartialAssignment ι)) :
    Finset (PartialAssignment κ) :=
  P.map (e.arrowCongr (Equiv.refl (Option Bool))).toEmbedding

/-- Pulling a cell back along the renaming tests membership in the original family. -/
@[simp] theorem mem_reindex {e : ι ≃ κ} {ρ : PartialAssignment κ} :
    ρ ∈ reindex e P ↔ ρ ∘ e ∈ P :=
  mem_map_equiv (f := e.arrowCongr (Equiv.refl (Option Bool)))

/-- Renaming coordinates preserves the number of cells. -/
@[simp] theorem card_reindex (e : ι ≃ κ) (P : Finset (PartialAssignment ι)) :
    (reindex e P).card = P.card :=
  card_map _

/-- Filtering after a renaming can be performed on the original cells. -/
theorem filter_reindex (e : ι ≃ κ) (P : Finset (PartialAssignment ι))
    (p : PartialAssignment κ → Prop) [DecidablePred p] :
    (reindex e P).filter p = reindex e (P.filter fun ρ => p (ρ ∘ e.symm)) :=
  filter_map

/-- Renaming coordinates preserves the partition property. -/
theorem IsPartition.reindex (h : IsPartition P) (e : ι ≃ κ) : IsPartition (reindex e P) := by
  intro x
  refine ((e.arrowCongr (Equiv.refl (Option Bool))).existsUnique_congr' ?_).mp (h (x ∘ e))
  intro ρ
  rw [mem_reindex]
  exact and_congr Iff.rfl (e.forall_congr fun _ => Iff.rfl)

/-- Renaming coordinates preserves tightness. -/
theorem Tight.reindex (h : Tight P) (e : ι ≃ κ) : Tight (reindex e P) := by
  intro i
  obtain ⟨ρ, hρ, hi⟩ := h (e.symm i)
  exact ⟨ρ ∘ e.symm, mem_map_of_mem (e.arrowCongr (Equiv.refl _)).toEmbedding hρ, hi⟩

/-- Renaming coordinates preserves nonsingularity. -/
theorem Nonsingular.reindex (h : Nonsingular P) (e : ι ≃ κ) :
    Nonsingular (reindex e P) := by
  intro i b
  rw [filter_reindex, card_reindex]
  exact h (e.symm i) b

/-- Renaming coordinates leaves the number of singleton cells unchanged. -/
@[simp] theorem pointCount_reindex [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (P : Finset (PartialAssignment ι)) :
    pointCount (reindex e P) = pointCount P := by
  rw [pointCount, filter_reindex, card_reindex, pointCount]
  refine congrArg card (filter_congr fun ρ _ => ?_)
  simp only [eq_empty_iff_forall_notMem, PartialAssignment.mem_free, Function.comp_apply]
  exact e.symm.forall_congr fun _ => Iff.rfl

end Cslib.BitString.SubcubePartition
