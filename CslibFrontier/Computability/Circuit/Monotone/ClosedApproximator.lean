/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Foundations.Combinatorics.Sunflower.Closure

/-!
# Closed monotone approximators

Given an ambient finite family `P` of finite sets and a parameter `r`, the `r`-closed subfamilies
of `P` (`Cslib.ImplicationClosure.IsClosed`) form the approximate domain for the
Razborov–Alon–Boppana method of approximations [AlonBoppana1987],
[Jukna, Section 9.10][Jukna2012]. Constants are interpreted as `P` (`top`) and `∅` (`bot`),
conjunction as intersection (`inf`), disjunction as the `r`-closure of the union (`sup`), and
input variables as principal upsets `{W ∈ P | E ⊆ W}` (`principal`).

An approximator `A` is decoded against any decidable predicate `p : Finset α → Prop` on sets by
asking whether some member of `A.terms` satisfies `p` (`ClosedApproximator.decode`). Under this
interpretation, constants are exact whenever `∅ ∈ P` and `p ∅`, disjunctions make no positive
errors (`le_decode_interpretation_or`), and conjunctions make no negative errors
(`decode_interpretation_and_le`). Positive errors at a conjunction arise only when two minimal
witnesses have a union outside `P` (`le_decode_interpretation_and`), and negative errors at a
disjunction arise only when closing the union introduces a newly accepted set
(`decode_interpretation_or_le`). Bounds on minimal members are given directly by
`Cslib.ImplicationClosure.card_filter_minimals_le` and `Cslib.ImplicationClosure.card_minimals_le`.

## Main definitions

* `Cslib.Circuits.Monotone.ClosedApproximator`: an `r`-closed subfamily of `P`.
* `Cslib.Circuits.Monotone.ClosedApproximator.decode`: existential decoding against a set predicate.
* `Cslib.Circuits.Monotone.ClosedApproximator.top`,
  `Cslib.Circuits.Monotone.ClosedApproximator.bot`,
  `Cslib.Circuits.Monotone.ClosedApproximator.inf`,
  `Cslib.Circuits.Monotone.ClosedApproximator.sup`: the lattice operations on closed subfamilies.
* `Cslib.Circuits.Monotone.ClosedApproximator.principal`: the principal upset of a set `E` in `P`.
* `Cslib.Circuits.Monotone.ClosedApproximator.interpretation`: the approximate interpretation of
  the monotone basis.

## Main results

* `Cslib.Circuits.Monotone.ClosedApproximator.decode_principal_eq_true`: for an antitone predicate
  and `E ∈ P`, the principal approximator of `E` decodes to `true` iff `p E`.
* `Cslib.Circuits.Monotone.ClosedApproximator.le_decode_interpretation_and`: positive soundness of
  conjunction when unions of minimal witnesses stay in `P`.
* `Cslib.Circuits.Monotone.ClosedApproximator.decode_interpretation_or_le`: negative soundness of
  disjunction when closing the union creates no new witness.

## References

* [N. Alon, R. B. Boppana, *The monotone circuit complexity of Boolean functions*][AlonBoppana1987]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Section 9.10][Jukna2012]
-/

public section

namespace Cslib.Circuits.Monotone

open Finset Cslib.ImplicationClosure

/-- A closed monotone approximator: an `r`-closed subfamily of an ambient family `P`. -/
structure ClosedApproximator {α : Type*} [DecidableEq α] (r : ℕ) (P : Finset (Finset α)) where
  /-- The sets in the approximator. -/
  terms : Finset (Finset α)
  subset_ambient : terms ⊆ P
  isClosed : IsClosed r P terms

namespace ClosedApproximator

variable {α : Type*} [DecidableEq α] {r : ℕ} {P : Finset (Finset α)}

/-- Decode an approximator against a predicate `p` on sets: `true` iff some member satisfies `p`. -/
def decode (A : ClosedApproximator r P) (p : Finset α → Prop) [DecidablePred p] : Bool :=
  decide (∃ W ∈ A.terms, p W)

/-- `A.decode p` is `true` if and only if some member of `A.terms` satisfies `p`. -/
@[simp] theorem decode_eq_true {A : ClosedApproximator r P} {p : Finset α → Prop}
    [DecidablePred p] : A.decode p = true ↔ ∃ W ∈ A.terms, p W :=
  decide_eq_true_iff

/-- The top approximator (`true`): the entire ambient family `P`. -/
def top : ClosedApproximator r P where
  terms := P
  subset_ambient := subset_rfl
  isClosed := isClosed_self

/-- The bottom approximator (`false`): the empty family. -/
def bot : ClosedApproximator r P where
  terms := ∅
  subset_ambient := empty_subset _
  isClosed := isClosed_empty

/-- The meet of two approximators (conjunction): the intersection of their families. -/
def inf (A B : ClosedApproximator r P) : ClosedApproximator r P where
  terms := A.terms ∩ B.terms
  subset_ambient := inter_subset_left.trans A.subset_ambient
  isClosed := A.isClosed.inter B.isClosed

/-- The join of two approximators (disjunction): the `r`-closure of the union of their families. -/
noncomputable def sup (A B : ClosedApproximator r P) : ClosedApproximator r P where
  terms := closure r P (A.terms ∪ B.terms)
  subset_ambient := closure_subset (union_subset A.subset_ambient B.subset_ambient)
  isClosed := isClosed_closure _

/-- The principal approximator of `E`: all members of `P` containing `E`. -/
def principal (r : ℕ) (P : Finset (Finset α)) (E : Finset α) : ClosedApproximator r P where
  terms := P.filter (E ⊆ ·)
  subset_ambient := filter_subset _ _
  isClosed := isClosed_filter_subset E

/-- The terms of `top` are the ambient family `P`. -/
@[simp] theorem terms_top : (top : ClosedApproximator r P).terms = P := by
  simp [top]

/-- The terms of `bot` are empty. -/
@[simp] theorem terms_bot : (bot : ClosedApproximator r P).terms = ∅ := by
  simp [bot]

/-- The terms of `inf A B` are `A.terms ∩ B.terms`. -/
@[simp] theorem terms_inf (A B : ClosedApproximator r P) :
    (inf A B).terms = A.terms ∩ B.terms := by
  simp [inf]

/-- The terms of `sup A B` are the `r`-closure of `A.terms ∪ B.terms`. -/
@[simp] theorem terms_sup (A B : ClosedApproximator r P) :
    (sup A B).terms = closure r P (A.terms ∪ B.terms) := by
  simp [sup]

/-- The terms of `principal r P E` are the members of `P` containing `E`. -/
@[simp] theorem terms_principal (E : Finset α) :
    (principal r P E).terms = P.filter (E ⊆ ·) := by
  simp [principal]

/-- `top` decodes to `true` whenever `∅ ∈ P` and `p ∅`. -/
theorem decode_top {p : Finset α → Prop} [DecidablePred p] (hP : ∅ ∈ P) (hp : p ∅) :
    (top : ClosedApproximator r P).decode p = true :=
  decode_eq_true.2 ⟨∅, hP, hp⟩

/-- `bot` always decodes to `false`. -/
@[simp] theorem decode_bot (p : Finset α → Prop) [DecidablePred p] :
    (bot : ClosedApproximator r P).decode p = false := by
  rw [Bool.eq_false_iff, Ne, decode_eq_true]
  exact fun ⟨_, h, _⟩ => notMem_empty _ h

/-- For a downward-closed predicate `p` and `E ∈ P`, `principal r P E` decodes to `true` iff
`p E`. -/
theorem decode_principal_eq_true {E : Finset α} (hE : E ∈ P) {p : Finset α → Prop}
    [DecidablePred p] (hmono : ∀ {U V}, U ⊆ V → p V → p U) :
    (principal r P E).decode p = true ↔ p E := by
  rw [decode_eq_true]
  exact ⟨fun ⟨_, hW, hpW⟩ => hmono (mem_filter.1 hW).2 hpW,
    fun hpE => ⟨E, mem_filter.2 ⟨hE, subset_rfl⟩, hpE⟩⟩

/-- The approximate interpretation of the monotone basis on `r`-closed subfamilies of `P`:
`top` and `bot` for constants, intersection for conjunction, and closure of the union for
disjunction. -/
noncomputable def interpretation : Interpretation signature (ClosedApproximator r P)
  | .const b, _ => if b then top else bot
  | .and, A => inf (A 0) (A 1)
  | .or, A => sup (A 0) (A 1)

/-- Constant gates decode to themselves whenever `∅ ∈ P` and `p ∅`. -/
theorem decode_interpretation_const {p : Finset α → Prop} [DecidablePred p] (hP : ∅ ∈ P)
    (hp : p ∅) (b : Bool) (A : Fin 0 → ClosedApproximator r P) :
    (interpretation (.const b) A).decode p = b := by
  cases b with
  | false => exact decode_bot p
  | true => exact decode_top hP hp

/-- Disjunction makes no positive errors: closing the union only adds sets. -/
theorem le_decode_interpretation_or (A : Fin 2 → ClosedApproximator r P)
    (p : Finset α → Prop) [DecidablePred p] :
    Monotone.interpretation .or (fun i => (A i).decode p) ≤ (interpretation .or A).decode p := by
  rw [Bool.le_iff_imp, interpretation_or, Bool.or_eq_true, decode_eq_true, decode_eq_true,
    decode_eq_true]
  rintro (⟨W, hW, hpW⟩ | ⟨W, hW, hpW⟩)
  · exact ⟨W, subset_closure _ (mem_union_left _ hW), hpW⟩
  · exact ⟨W, subset_closure _ (mem_union_right _ hW), hpW⟩

/-- Conjunction is positively sound for a downward-closed, union-closed predicate whenever every
pair of minimal witnesses from the two arguments has union inside `P`. -/
theorem le_decode_interpretation_and {p : Finset α → Prop} [DecidablePred p]
    (hmono : ∀ {U V}, U ⊆ V → p V → p U) (hunion : ∀ {U V}, p U → p V → p (U ∪ V))
    (A : Fin 2 → ClosedApproximator r P)
    (h : ∀ X ∈ minimals (A 0).terms, ∀ Y ∈ minimals (A 1).terms, p X → p Y → X ∪ Y ∈ P) :
    Monotone.interpretation .and (fun i => (A i).decode p) ≤
      (interpretation .and A).decode p := by
  rw [Bool.le_iff_imp, interpretation_and, Bool.and_eq_true, decode_eq_true, decode_eq_true,
    decode_eq_true]
  rintro ⟨⟨X₀, hX₀, hpX₀⟩, ⟨Y₀, hY₀, hpY₀⟩⟩
  obtain ⟨X, hX, hXX₀⟩ := exists_mem_minimals_subset hX₀
  obtain ⟨Y, hY, hYY₀⟩ := exists_mem_minimals_subset hY₀
  have hpX : p X := hmono hXX₀ hpX₀
  have hpY : p Y := hmono hYY₀ hpY₀
  have hXY : X ∪ Y ∈ P := h X hX Y hY hpX hpY
  exact ⟨X ∪ Y, mem_inter.2
    ⟨(A 0).isClosed.mem_of_subset (minimals_subset _ hX) subset_union_left hXY,
      (A 1).isClosed.mem_of_subset (minimals_subset _ hY) subset_union_right hXY⟩,
    hunion hpX hpY⟩

/-- Conjunction makes no negative errors: every member of the intersection lies in both
arguments. -/
theorem decode_interpretation_and_le (A : Fin 2 → ClosedApproximator r P)
    (p : Finset α → Prop) [DecidablePred p] :
    (interpretation .and A).decode p ≤
      Monotone.interpretation .and (fun i => (A i).decode p) := by
  rw [Bool.le_iff_imp, interpretation_and, Bool.and_eq_true, decode_eq_true, decode_eq_true,
    decode_eq_true]
  rintro ⟨W, hW, hpW⟩
  exact ⟨⟨W, (mem_inter.1 hW).1, hpW⟩, ⟨W, (mem_inter.1 hW).2, hpW⟩⟩

/-- Disjunction is negatively sound whenever closing the union introduces no new witness for `p`. -/
theorem decode_interpretation_or_le {p : Finset α → Prop} [DecidablePred p]
    (A : Fin 2 → ClosedApproximator r P)
    (h : (∃ W ∈ closure r P ((A 0).terms ∪ (A 1).terms), p W) →
      ∃ W ∈ (A 0).terms ∪ (A 1).terms, p W) :
    (interpretation .or A).decode p ≤ Monotone.interpretation .or (fun i => (A i).decode p) := by
  rw [Bool.le_iff_imp, interpretation_or, Bool.or_eq_true, decode_eq_true, decode_eq_true,
    decode_eq_true]
  intro hcl
  obtain ⟨W, hW, hpW⟩ := h hcl
  exact (mem_union.1 hW).imp (⟨W, ·, hpW⟩) (⟨W, ·, hpW⟩)

end ClosedApproximator

end Cslib.Circuits.Monotone
