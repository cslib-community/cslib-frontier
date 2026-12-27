/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.DNF
import Mathlib.Data.Fintype.Pi

/-!
# Monotone formulas in disjunctive normal form

Each satisfying assignment of a monotone function gives a term consisting of
its true variables. A formula with a negated literal can also be monotone as
a function, even when all its terms are consistent.

## Main results

* `monotone_iff_exists_positive` characterizes functions with a positive DNF.
* `exists_not_positive_of_nonempty` separates syntax from semantic monotonicity.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 4.3, p. 107.
-/

public section

namespace Cslib.Logic.PL.DNF

variable {V : Type*}

/-- A monotone DNF in the syntactic sense has only unnegated variables. -/
@[expose] def Positive (φ : DNF V) : Prop :=
  ∀ t ∈ φ, ∀ l ∈ t, l.2 = true

/-- Each true term remains true upon increasing any coordinates. -/
theorem Positive.monotone {φ : DNF V} (h : Positive φ) :
    Monotone fun x => φ.eval x := by
  intro x y hxy
  apply Bool.le_iff_imp.mpr
  intro hx
  obtain ⟨t, ht, he⟩ := (eval_eq_true_iff x φ).mp hx
  refine (eval_eq_true_iff y φ).mpr ⟨t, ht, (Term.eval_eq_true_iff y t).mpr ?_⟩
  intro l hl
  rw [h t ht l hl]
  exact Bool.le_iff_imp.mp (hxy l.1) (((Term.eval_eq_true_iff x t).mp he l hl).trans (h t ht l hl))

/-- **Exercise 4.3** [O'Donnell][ODonnell2014]. Over finitely many variables,
the functions admitting positive DNFs are exactly the monotone functions. -/
theorem monotone_iff_exists_positive [Finite V] (f : (V → Bool) → Bool) :
    Monotone f ↔ ∃ φ : DNF V, Positive φ ∧ ∀ x, φ.eval x = f x := by
  classical
  constructor
  · intro hf
    let := Fintype.ofFinite V
    let term := fun x : V → Bool =>
      (Finset.univ.filter fun i => x i).toList.map fun i => (i, true)
    let φ := (Finset.univ.filter fun x => f x).toList.map term
    refine ⟨φ, ?_, fun y => ?_⟩
    · intro t ht l hl
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ht
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
      rfl
    · rw [Bool.eq_iff_iff, eval_eq_true_iff]
      constructor
      · rintro ⟨t, ht, he⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
        have hxy : x ≤ y := by
          intro i
          refine Bool.le_iff_imp.mpr fun hi => ?_
          exact (Term.eval_eq_true_iff y _).mp he (i, true)
            (List.mem_map.mpr ⟨i, by simp [hi], rfl⟩)
        exact Bool.le_iff_imp.mp (hf hxy) (by simpa using hx)
      · intro hy
        refine ⟨term y, List.mem_map.mpr ⟨y, by simp [hy], rfl⟩, ?_⟩
        simp [Term.eval_eq_true_iff, term]
  · rintro ⟨φ, hp, he⟩
    rw [← funext he]
    exact hp.monotone

/-- With at least one variable, a disjunction of complementary singletons
computes a monotone function despite containing a negated literal. -/
theorem exists_not_positive_of_nonempty [Nonempty V] :
    ∃ φ : DNF V, ¬ Positive φ ∧ Monotone (fun x => φ.eval x) ∧
      ∀ t ∈ φ, (t.map Prod.fst).Nodup := by
  obtain ⟨i⟩ := ‹Nonempty V›
  refine ⟨[[(i, false)], [(i, true)]], ?_, ?_, ?_⟩
  · simp [Positive]
  · intro x y _
    simp [Literal.eval]
  · simp

end Cslib.Logic.PL.DNF
