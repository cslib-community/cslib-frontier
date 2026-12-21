/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Reindex

/-!
# Minimal covers by Boolean subcubes

A family of falsifying patterns is minimally unsatisfiable precisely when it covers
the cube and each pattern has a private point. We use the same predicate relative to
a subcube, so a restriction keeps the original rows as distinct indices.

## Main definitions

* `IsMinimalOn` expresses irredundancy and coverage relative to a cell.
* `IsMinimalCover` specializes to the full cube.
* `degree` counts the occurrences of a variable with either sign.
* `pointCounts` and `minimumDegrees` collect attainable values at fixed deficiency.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset PartialAssignment

variable {ι : Type*} {P : Finset (PartialAssignment ι)} {D : PartialAssignment ι}

/-- A cover of a cell in which each member has a private point inside that cell. -/
structure IsMinimalOn (P : Finset (PartialAssignment ι)) (D : PartialAssignment ι) : Prop where
  /-- Every point in the cell is covered. -/
  covers : ∀ x, D.Agrees x → ∃ ρ ∈ P, ρ.Agrees x
  /-- Each member is necessary. -/
  witness : ∀ ρ ∈ P, ∃ x, D.Agrees x ∧ ρ.Agrees x ∧ ∀ σ ∈ P, σ.Agrees x → σ = ρ

/-- A minimally unsatisfiable family in the falsifying-pattern representation. -/
abbrev IsMinimalCover (P : Finset (PartialAssignment ι)) : Prop :=
  IsMinimalOn P PartialAssignment.empty

/-- The number of rows fixing a given bit, in either direction. -/
@[expose] def degree (P : Finset (PartialAssignment ι)) (i : ι) : ℕ :=
  (P.filter fun ρ => ρ i ≠ none).card

/-- The attainable numbers of singleton cells in tight families of a given
deficiency and class. -/
@[expose] def pointCounts (C : ∀ n : ℕ, Finset (PartialAssignment (Fin n)) → Prop)
    (k : ℕ) : Set ℕ :=
  {f | ∃ (n : ℕ) (P : Finset (PartialAssignment (Fin n))), C n P ∧ Tight P ∧
    P.card = n + k ∧ pointCount P = f}

/-- The attainable minimum degrees. `IsLeast` requires the minimum to be attained,
so a family with no coordinates contributes no value. -/
@[expose] def minimumDegrees (C : ∀ n : ℕ, Finset (PartialAssignment (Fin n)) → Prop)
    (k : ℕ) : Set ℕ :=
  {d | ∃ (n : ℕ) (P : Finset (PartialAssignment (Fin n))), C n P ∧ Tight P ∧
    P.card = n + k ∧ IsLeast (Set.range (degree P)) d}

/-- Coverage gives at least one row, even in dimension zero. -/
theorem IsMinimalOn.nonempty (h : IsMinimalOn P D) : P.Nonempty := by
  obtain ⟨ρ, hr, -⟩ := h.covers _ (D.agrees_fill fun _ => false)
  exact ⟨ρ, hr⟩

/-- The cells of a partition all have private points. -/
theorem IsPartition.isMinimalCover (h : IsPartition P) : IsMinimalCover P where
  covers x _ := (h x).exists.imp fun _ hx => hx
  witness ρ hr := by
    let x := ρ.fill fun _ => false
    have hx : ρ.Agrees x := ρ.agrees_fill _
    exact ⟨x, agrees_empty x, hx, fun σ hs hy => (h x).unique ⟨hs, hy⟩ ⟨hr, hx⟩⟩

/-- Tightness is equivalent to positivity of all variable degrees. -/
theorem tight_iff_degree_pos : Tight P ↔ ∀ i, 0 < degree P i := by
  simp [Tight, degree, Finset.card_pos, Finset.Nonempty]

/-- Each variable is counted at most once per row. -/
theorem degree_le_card (P : Finset (PartialAssignment ι)) (i : ι) : degree P i ≤ P.card :=
  card_filter_le _ _

/-- A point cell contributes to every variable's degree. -/
theorem pointCount_le_degree [Fintype ι] [DecidableEq ι]
    (P : Finset (PartialAssignment ι)) (i : ι) : pointCount P ≤ degree P i := by
  apply card_le_card
  intro ρ hr
  obtain ⟨hρ, he⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨hρ, fun hi => by
    have := PartialAssignment.mem_free.mpr hi
    simp [he] at this⟩

/-- Renaming coordinates preserves minimality of a cover of the entire cube. -/
theorem IsMinimalCover.reindex {κ : Type*} (h : IsMinimalCover P) (e : ι ≃ κ) :
    IsMinimalCover (reindex e P) := by
  have agrees (ρ : PartialAssignment κ) (x : κ → Bool) :
      Agrees (ρ ∘ e) (x ∘ e) ↔ ρ.Agrees x := e.forall_congr fun _ => Iff.rfl
  constructor
  · intro x _
    obtain ⟨ρ, hρ, ha⟩ := h.covers (x ∘ e) (agrees_empty _)
    refine ⟨ρ ∘ e.symm, mem_reindex.mpr ?_, (agrees _ _).mp ?_⟩
    · simpa [Function.comp_def] using hρ
    · simpa [Function.comp_def] using ha
  · intro ρ hρ
    obtain ⟨x, _, ha, hu⟩ := h.witness _ (mem_reindex.mp hρ)
    refine ⟨x ∘ e.symm, agrees_empty _, (agrees _ _).mp ?_, fun σ hσ hb => ?_⟩
    · simpa [Function.comp_def] using ha
    · have hs := (agrees _ _).mpr hb
      simp only [Function.comp_def, e.symm_apply_apply] at hs
      have he := hu _ (mem_reindex.mp hσ) hs
      ext1 i
      obtain ⟨j, rfl⟩ := e.surjective i
      exact congrFun he j

end Cslib.BitString.SubcubePartition
