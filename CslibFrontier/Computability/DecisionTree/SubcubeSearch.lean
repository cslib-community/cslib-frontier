/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.SearchBlocks

/-!
# Identifying cells with decision trees

A tree identifies a partition if its output on each input is the unique cell containing
that input. Several leaves may carry the same label. For a hitting unsatisfiable CNF,
the cell specifies the clause falsified by the input.

## Main definitions

* `Identifies` specifies which cell an input must reach.
* `queryBranch` retains all cells compatible with the answer to one query.

## Main results

* `card_queryBranch_add_card_queryBranch` counts cells duplicated by the query.
* `SeparatesOn.queryBranch` shows that separation persists on both branches.
-/

public section

namespace Cslib

/-- Relabelling outputs preserves the number of structural leaves. -/
@[simp] theorem DecisionTree.leafCount_map {ι β γ : Type*} (f : β → γ) (t : DecisionTree ι β) :
    (t.map f).leafCount = t.leafCount := by
  induction t <;> simp_all [DecisionTree.map, DecisionTree.leafCount]

namespace BitString.SubcubePartition

open Finset

/-- On every input the tree outputs a member of the family containing the input. -/
@[expose] def Identifies {ι : Type*} (P : Finset (PartialAssignment ι))
    (T : DecisionTree ι (PartialAssignment ι)) : Prop :=
  ∀ x, T.eval x ∈ P ∧ (T.eval x).Agrees x

variable {ι : Type*} {P : Finset (PartialAssignment ι)} {S : Finset ι}

/-- Cells that can still occur when the answer to the query at `i` is `b`. -/
@[expose] def queryBranch (P : Finset (PartialAssignment ι)) (i : ι) (b : Bool) :
    Finset (PartialAssignment ι) :=
  P.filter fun ρ => ρ i ≠ some (!b)

/-- Exactly the cells leaving the queried coordinate free occur on both branches. -/
theorem card_queryBranch_add_card_queryBranch (P : Finset (PartialAssignment ι)) (i : ι) :
    (queryBranch P i false).card + (queryBranch P i true).card =
      P.card + (P.filter fun ρ => ρ i = none).card := by
  have one : P.card = ∑ _ρ ∈ P, 1 := by simp
  rw [queryBranch, queryBranch, card_filter, card_filter, card_filter, one, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun ρ _ => ?_
  rcases ρ i with _ | (_ | _) <;> simp

/-- Surviving rows remain separated on the yet unqueried coordinates. -/
theorem SeparatesOn.queryBranch [DecidableEq ι] (h : SeparatesOn P S) (i : ι) (b : Bool) :
    SeparatesOn (queryBranch P i b) (S.erase i) := by
  intro ρ hρ σ hσ hne
  obtain ⟨hr, hr'⟩ := mem_filter.mp hρ
  obtain ⟨hs, hs'⟩ := mem_filter.mp hσ
  obtain ⟨j, hj, h₁, h₂, hd⟩ := h ρ hr σ hs hne
  refine ⟨j, mem_erase.mpr ⟨?_, hj⟩, h₁, h₂, hd⟩
  rintro rfl
  have eq : ∀ (o : Option Bool) (b : Bool), o ≠ none → o ≠ some (!b) → o = some b := by decide
  exact hd ((eq _ _ h₁ hr').trans (eq _ _ h₂ hs').symm)

end BitString.SubcubePartition

end Cslib
