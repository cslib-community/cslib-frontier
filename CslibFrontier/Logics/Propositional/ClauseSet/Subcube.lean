/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Cover
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Models
public import CslibFrontier.Logics.Propositional.ClauseSet.Satisfiable

/-!
# Forbidden subcubes and clause sets

A pattern fixing a bit to `b` gives a literal of polarity `!b`. Thus the words
agreeing with a pattern are precisely those falsifying its clause. The translation
works for arbitrary families, including overlapping cells and the empty pattern.

## Main results

* `exists_toClauseSet_iff` characterizes the image as the clause sets without
  tautologies. Distinct patterns yield distinct clauses.
* `solutions_toClauseSet`, `occurrences_toClauseSet` and `full_count_toClauseSet`
  identify solutions, degrees and full clauses.
* `isPartition_iff_unsat_hitting` and `isMinimalCover_iff_toClauseSet` identify
  unsatisfiable hitting clause sets and minimally unsatisfiable clause sets.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset Cslib.Logic.PL PartialAssignment

variable {ι : Type*} [Fintype ι] {P : Finset (PartialAssignment ι)} {ρ : PartialAssignment ι}

/-- The clause falsified exactly by the words agreeing with the pattern. -/
def forbiddenClause (ρ : PartialAssignment ι) : Finset (Literal ι) :=
  univ.filter fun l => ρ l.1 = some (!l.2)

/-- The polarity of a literal is opposite to the fixed value of its bit. -/
@[simp] theorem mem_forbiddenClause {l : Literal ι} :
    l ∈ forbiddenClause ρ ↔ ρ l.1 = some (!l.2) := by
  simp [forbiddenClause]

/-- The literals recover every fixed value, hence also the free coordinates. -/
theorem forbiddenClause_injective : Function.Injective (forbiddenClause (ι := ι)) := by
  intro ρ σ h
  funext i
  apply Option.ext
  intro b
  simpa using (show (i, !b) ∈ forbiddenClause ρ ↔ (i, !b) ∈ forbiddenClause σ by rw [h])

private theorem clause_true_iff {x : ι → Bool} :
    (∃ l ∈ forbiddenClause ρ, x l.1 = l.2) ↔ ¬ρ.Agrees x := by
  constructor
  · rintro ⟨l, hl, hx⟩ h
    exact (Bool.not_eq_self _).mp ((h _ _ (mem_forbiddenClause.mp hl)).symm.trans hx)
  · intro h
    unfold Agrees at h
    push Not at h
    obtain ⟨i, b, hb, hx⟩ := h
    exact ⟨(i, !b), by simp [hb], Bool.eq_not_of_ne hx⟩

private theorem mentions_iff (i : ι) :
    (∃ l ∈ forbiddenClause ρ, l.1 = i) ↔ ρ i ≠ none := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    simp [mem_forbiddenClause.mp hl]
  · intro h
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h
    exact ⟨(i, !b), by simp [hb], rfl⟩

variable [DecidableEq ι]

/-- Interpret each cell as a forbidden subcube, taking one clause per cell. -/
@[expose] def toClauseSet (P : Finset (PartialAssignment ι)) : ClauseSet ι :=
  P.image forbiddenClause

/-- A clause set has a forbidden-pattern representation precisely when no clause
contains both polarities of a variable. -/
theorem exists_toClauseSet_iff (ψ : ClauseSet ι) :
    (∃ P, toClauseSet P = ψ) ↔ ∀ C ∈ ψ, ∀ i, (i, true) ∈ C → (i, false) ∉ C := by
  constructor
  · rintro ⟨P, rfl⟩ C hC i ht hf
    obtain ⟨ρ, -, rfl⟩ := mem_image.mp hC
    simp only [mem_forbiddenClause] at ht hf
    rw [ht] at hf
    cases hf
  · intro h
    let g (C : Finset (Literal ι)) (i : ι) : Option Bool :=
      if (i, true) ∈ C then some false else if (i, false) ∈ C then some true else none
    refine ⟨ψ.image g, ?_⟩
    rw [toClauseSet, image_image]
    refine (image_congr (g := id) ?_).trans image_id
    intro C hC
    ext ⟨i, b⟩
    by_cases ht : (i, true) ∈ C
    · cases b <;> simp [g, ht, h C hC i ht]
    · cases b <;> simp [g, ht]

/-- Translating a family preserves the number of clauses. -/
@[simp] theorem card_toClauseSet (P : Finset (PartialAssignment ι)) :
    (toClauseSet P).card = P.card :=
  card_image_of_injective _ forbiddenClause_injective

/-- An assignment satisfies the clause set exactly when it avoids every pattern. -/
@[simp] theorem sat_toClauseSet_iff {x : ι → Bool} :
    (toClauseSet P).Sat x ↔ x ∈ models P := by
  simp only [toClauseSet, ClauseSet.sat_image_iff, clause_true_iff, mem_models]

/-- Solutions of the clause set are the uncovered points. -/
@[simp] theorem solutions_toClauseSet (P : Finset (PartialAssignment ι)) :
    (toClauseSet P).solutions = models P := by
  ext
  rw [ClauseSet.mem_solutions, sat_toClauseSet_iff]

/-- Literal occurrences counted once per clause are the coordinate degree. -/
@[simp] theorem occurrences_toClauseSet (P : Finset (PartialAssignment ι)) (i : ι) :
    (toClauseSet P).occurrences i = degree P i := by
  rw [ClauseSet.occurrences, toClauseSet, filter_image,
    card_image_of_injective _ forbiddenClause_injective, degree]
  exact congrArg card (filter_congr fun _ _ => mentions_iff i)

/-- The clauses mentioning every variable correspond to singleton cells. -/
theorem full_count_toClauseSet (P : Finset (PartialAssignment ι)) :
    ((toClauseSet P).filter fun C => ∀ i, ∃ l ∈ C, l.1 = i).card = pointCount P := by
  rw [toClauseSet, filter_image, card_image_of_injective _ forbiddenClause_injective, pointCount]
  refine congrArg card (filter_congr fun ρ _ => ?_)
  simp only [mentions_iff, eq_empty_iff_forall_notMem, mem_free]

private theorem unsat_iff :
    ¬(toClauseSet P).Satisfiable ↔ ∀ x : ι → Bool, ∃ ρ ∈ P, ρ.Agrees x := by
  simp [ClauseSet.Satisfiable, not_forall]

/-- A family is an exact partition precisely when its clause set is unsatisfiable
and each pair of distinct clauses contains opposite literals. -/
theorem isPartition_iff_unsat_hitting :
    IsPartition P ↔ ¬(toClauseSet P).Satisfiable ∧
      ∀ C ∈ toClauseSet P, ∀ D ∈ toClauseSet P, C ≠ D →
        ∃ i b, (i, b) ∈ C ∧ (i, !b) ∈ D := by
  rw [unsat_iff]
  constructor
  · intro h
    refine ⟨fun x => (h x).exists, ?_⟩
    intro C hC D hD hne
    obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp hC
    obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hD
    obtain ⟨i, hr, hs, hn⟩ := h.conflict hρ hσ (mt (congrArg forbiddenClause) hne)
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hr
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hs
    have hab : a ≠ b := by simpa [ha, hb] using hn
    exact ⟨i, b, mem_forbiddenClause.mpr (ha.trans (congrArg some (Bool.eq_not_of_ne hab))),
      by simp [hb]⟩
  · rintro ⟨covers, hh⟩ x
    obtain ⟨ρ, hρ, hρx⟩ := covers x
    refine ⟨ρ, ⟨hρ, hρx⟩, ?_⟩
    rintro σ ⟨hσ, hσx⟩
    by_contra hne
    obtain ⟨i, b, h₁, h₂⟩ := hh _ (mem_image_of_mem forbiddenClause hσ)
      _ (mem_image_of_mem forbiddenClause hρ) (fun he => hne (forbiddenClause_injective he))
    have hi : x i = !b := hσx i _ (mem_forbiddenClause.mp h₁)
    have hj : x i = b := hρx i b (by simpa using h₂)
    exact (Bool.not_eq_self _).mp (hi.symm.trans hj)

/-- Irredundant coverage is unsatisfiability with satisfiability restored by
deleting any one clause. -/
theorem isMinimalCover_iff_toClauseSet :
    IsMinimalCover P ↔ ¬(toClauseSet P).Satisfiable ∧
      ∀ C ∈ toClauseSet P, ClauseSet.Satisfiable ((toClauseSet P).erase C) := by
  have erase (ρ : PartialAssignment ι) :
      (toClauseSet P).erase (forbiddenClause ρ) = toClauseSet (P.erase ρ) :=
    (image_erase forbiddenClause_injective P ρ).symm
  rw [unsat_iff]
  constructor
  · intro h
    refine ⟨fun x => h.covers x (agrees_empty _), ?_⟩
    intro C hC
    obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp hC
    obtain ⟨x, -, -, hu⟩ := h.witness ρ hρ
    rw [erase]
    refine ⟨x, sat_toClauseSet_iff.mpr (mem_models.mpr ?_)⟩
    intro σ hσ ha
    obtain ⟨hne, hσ⟩ := mem_erase.mp hσ
    exact hne (hu σ hσ ha)
  · rintro ⟨covers, hd⟩
    refine ⟨fun x _ => covers x, ?_⟩
    intro ρ hρ
    have hs := hd _ (mem_image_of_mem forbiddenClause hρ)
    rw [erase] at hs
    obtain ⟨x, hx⟩ := hs
    have uniq (σ) (hσ : σ ∈ P) (ha : σ.Agrees x) : σ = ρ := by
      by_contra hn
      exact mem_models.mp (sat_toClauseSet_iff.mp hx) σ (mem_erase.mpr ⟨hn, hσ⟩) ha
    obtain ⟨σ, hσ, ha⟩ := covers x
    exact ⟨x, agrees_empty x, uniq σ hσ ha ▸ ha, uniq⟩

end Cslib.BitString.SubcubePartition
