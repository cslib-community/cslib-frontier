/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.Completeness

/-!
# Right-associated list conjunction and disjunction for Frege formulas

Provides shared right-associated `andList` (`[] ↦ ⊤`) and `orList` (`[] ↦ ⊥`) connectives on
`Cslib.Logic.PL.Frege.Formula V`, together with their Boolean evaluation, atom occurrence,
substitution, and formula-size lemmas.

## Main definitions

* `Cslib.Logic.PL.Frege.andList`: right-associated conjunction of a list of formulas (`[] ↦ ⊤`).
* `Cslib.Logic.PL.Frege.orList`: right-associated disjunction of a list of formulas (`[] ↦ ⊥`).

## Main results

* `Cslib.Logic.PL.Frege.eval_andList`, `Cslib.Logic.PL.Frege.eval_orList`: Boolean evaluation as
  `List.all` / `List.any`.
* `Cslib.Logic.PL.Frege.mem_atoms_andList_iff`, `Cslib.Logic.PL.Frege.mem_atoms_orList_iff`:
  atom membership characterizations.
* `Cslib.Logic.PL.Frege.subst_andList`, `Cslib.Logic.PL.Frege.subst_orList`: substitution
  distributes over `andList` and `orList`.
* `Cslib.Logic.PL.Frege.size_andList`, `Cslib.Logic.PL.Frege.size_orList`,
  `Cslib.Logic.PL.Frege.size_le_andList`, `Cslib.Logic.PL.Frege.size_le_orList`,
  `Cslib.Logic.PL.Frege.size_andList_le`, `Cslib.Logic.PL.Frege.size_orList_le`: exact formula
  sizes and lower/upper bounds.
-/

public section

namespace Cslib.Logic.PL.Frege

/-- Right-associated conjunction of a list of formulas (`[] ↦ ⊤`). -/
@[expose] def andList {V : Type*} : List (Formula V) → Formula V
  | [] => ⊤
  | φ :: fs => .and φ (andList fs)

/-- Right-associated disjunction of a list of formulas (`[] ↦ ⊥`). -/
@[expose] def orList {V : Type*} : List (Formula V) → Formula V
  | [] => ⊥
  | φ :: fs => .or φ (orList fs)

/-- Boolean evaluation of `andList fs` equals `fs.all` of each formula's evaluation. -/
@[simp] theorem eval_andList {V : Type*} (σ : V → Bool) (fs : List (Formula V)) :
    (andList fs).eval σ = fs.all (fun φ => φ.eval σ) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih => simp only [andList, Proposition.eval_and_bool, List.all_cons, ih]

/-- Boolean evaluation of `orList fs` equals `fs.any` of each formula's evaluation. -/
@[simp] theorem eval_orList {V : Type*} (σ : V → Bool) (fs : List (Formula V)) :
    (orList fs).eval σ = fs.any (fun φ => φ.eval σ) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih => simp only [orList, Proposition.eval_or_bool, List.any_cons, ih]

/-- An atom occurs in `andList fs` iff it occurs in some member formula `φ ∈ fs`. -/
theorem mem_atoms_andList_iff {V : Type*} {fs : List (Formula V)} {v : V} :
    v ∈ (andList fs).atoms ↔ ∃ φ ∈ fs, v ∈ φ.atoms := by
  induction fs with
  | nil => simp [andList, Top.top, Proposition.verum, Proposition.atoms]
  | cons φ fs ih =>
    simp only [andList, Proposition.atoms, List.mem_append, List.mem_cons, exists_eq_or_imp, ih]

/-- An atom occurs in `orList fs` iff it occurs in some member formula `φ ∈ fs`. -/
theorem mem_atoms_orList_iff {V : Type*} {fs : List (Formula V)} {v : V} :
    v ∈ (orList fs).atoms ↔ ∃ φ ∈ fs, v ∈ φ.atoms := by
  induction fs with
  | nil => simp [orList, Bot.bot, Proposition.atoms]
  | cons φ fs ih =>
    simp only [orList, Proposition.atoms, List.mem_append, List.mem_cons, exists_eq_or_imp, ih]

/-- Substitution distributes over `andList`. -/
theorem subst_andList {α β : Type*} (f : α → Formula β) (fs : List (Formula α)) :
    (andList fs).subst f = andList (fs.map (Proposition.subst f)) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih => change Proposition.and _ _ = _; rw [ih]; rfl

/-- Substitution distributes over `orList`. -/
theorem subst_orList {α β : Type*} (f : α → Formula β) (fs : List (Formula α)) :
    (orList fs).subst f = orList (fs.map (Proposition.subst f)) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih => change Proposition.or _ _ = _; rw [ih]; rfl

/-- Exact formula size of `andList fs`: `proofSize fs + fs.length + 3`. -/
theorem size_andList {V : Type*} (fs : List (Formula V)) :
    (andList fs).size = proofSize fs + fs.length + 3 := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    simp only [andList, Proposition.size, proofSize_cons, List.length_cons, ih]
    omega

/-- Exact formula size of `orList fs`: `proofSize fs + fs.length + 1`. -/
theorem size_orList {V : Type*} (fs : List (Formula V)) :
    (orList fs).size = proofSize fs + fs.length + 1 := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    simp only [orList, Proposition.size, proofSize_cons, List.length_cons, ih]
    omega

/-- Every member of `fs` has formula size at most `(andList fs).size`. -/
theorem size_le_andList {V : Type*} {fs : List (Formula V)} {a : Formula V} (ha : a ∈ fs) :
    a.size ≤ (andList fs).size := by
  induction fs with
  | nil => cases ha
  | cons φ fs ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · simp only [andList, Proposition.size]; omega
    · have := ih ha'; simp only [andList, Proposition.size]; omega

/-- Every member of `fs` has formula size at most `(orList fs).size`. -/
theorem size_le_orList {V : Type*} {fs : List (Formula V)} {a : Formula V} (ha : a ∈ fs) :
    a.size ≤ (orList fs).size := by
  induction fs with
  | nil => cases ha
  | cons φ fs ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · simp only [orList, Proposition.size]; omega
    · have := ih ha'; simp only [orList, Proposition.size]; omega

/-- Sharp linear formula-size upper bound for `orList xs` given a uniform per-element bound `M`. -/
theorem size_orList_le {V : Type*} {M : ℕ} {xs : List (Formula V)}
    (hxs : ∀ a ∈ xs, a.size ≤ M) :
    (orList xs).size ≤ xs.length * (M + 1) + 1 := by
  have h1 := size_orList xs
  have h2 := proofSize_le_mul hxs
  rw [Nat.mul_add, mul_one]
  omega

/-- Sharp linear formula-size upper bound for `andList xs` given a uniform per-element bound `M`. -/
theorem size_andList_le {V : Type*} {M : ℕ} {xs : List (Formula V)}
    (hxs : ∀ a ∈ xs, a.size ≤ M) :
    (andList xs).size ≤ xs.length * (M + 1) + 3 := by
  have h1 := size_andList xs
  have h2 := proofSize_le_mul hxs
  rw [Nat.mul_add, mul_one]
  omega

end Cslib.Logic.PL.Frege
