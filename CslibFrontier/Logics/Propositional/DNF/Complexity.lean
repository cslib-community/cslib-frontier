/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Order.Lattice.Nat
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Logics.Propositional.CNF.TruthTable
import CslibFrontier.Logics.Propositional.DNF.ModelCount

/-!
# Size and width of a DNF representation

Reinterpreting a list of clauses as a list of terms computes the dual function.
Applied to a truth table, this gives simultaneous size and width bounds.
Removing contradictory terms and repeated literals never increases either cost,
so the minimum of each is attained with distinct variables within every term.

## Main results

* `CNF.eval_as_dnf` gives Boolean duality without changing the literals.
* `DNF.exists_bounded` gives a DNF with at most one term per input.
* `DNF.minSize_le_iff` and `DNF.minWidth_le_iff` characterize the two minima.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Definition 4.3,
  p. 94, and Exercises 4.1–4.2, p. 107.
-/

public section

namespace Cslib.Logic.PL

variable {V : Type*} {n : ℕ}

/-- **Exercise 4.2** [O'Donnell][ODonnell2014]. Reading a CNF as a DNF
interchanges AND and OR, preserving the literal signs. -/
theorem CNF.eval_as_dnf (φ : CNF V) (x : V → Bool) :
    DNF.eval x φ = !CNF.eval (fun i => !x i) φ := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, Bool.not_eq_true', ← Bool.not_eq_true,
    CNF.eval_eq_true_iff]
  simp only [Clause.eval_eq_true_iff, Term.eval_eq_true_iff, not_forall, not_exists,
    not_and, exists_prop]
  exact exists_congr fun t => and_congr_right fun _ =>
    forall₂_congr fun l _ => by cases x l.1 <;> cases l.2 <;> decide

namespace DNF

/-- Maximum number of literals in a term, with width zero for the empty DNF. -/
@[expose] def width (φ : DNF V) : ℕ :=
  φ.foldr (fun t w => max t.length w) 0

/-- Width bounds can be checked one term at a time. -/
theorem width_le_iff {φ : DNF V} {w : ℕ} :
    width φ ≤ w ↔ ∀ t ∈ φ, t.length ≤ w := by
  induction φ with
  | nil => simp [width]
  | cons t φ ih =>
    change max t.length (width φ) ≤ w ↔ _
    simp [max_le_iff, ih]

private theorem width_clean_le [DecidableEq V] (φ : DNF V) : width φ.clean ≤ width φ := by
  refine width_le_iff.mpr fun t ht => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact (List.dedup_sublist s).length_le.trans
    (width_le_iff.mp le_rfl s (List.mem_filter.mp hs).1)

/-- **Exercise 4.1** [O'Donnell][ODonnell2014]. A single DNF meets both bounds,
with no repeated variable or conflicting signs in any term. -/
theorem exists_bounded (f : (Fin n → Bool) → Bool) :
    ∃ φ : DNF (Fin n), (∀ x, φ.eval x = f x) ∧ φ.length ≤ 2 ^ n ∧ width φ ≤ n ∧
      ∀ t ∈ φ, (t.map Prod.fst).Nodup := by
  let g := fun x : Fin n → Bool => !f (fun i => !x i)
  let φ : DNF (Fin n) := CNF.ofTruthTable g
  refine ⟨φ.clean, ?_, (length_clean_le φ).trans (CNF.length_ofTruthTable_le g),
    (width_clean_le φ).trans ?_, fun _ h => nodup_map_fst_of_mem_clean h⟩
  · intro x
    rw [eval_clean, CNF.eval_as_dnf, CNF.eval_ofTruthTable]
    simp [g]
  · exact width_le_iff.mpr fun _ h => (CNF.length_of_mem_ofTruthTable h).le

/-- **DNFsize**, the least number of terms computing a function
[O'Donnell, Definition 4.3][ODonnell2014]. -/
@[expose] noncomputable def minSize (f : (Fin n → Bool) → Bool) : ℕ :=
  sInf {s | ∃ φ : DNF (Fin n), (∀ x, φ.eval x = f x) ∧ φ.length ≤ s}

/-- **DNFwidth**, the least possible maximum term length
[O'Donnell, Definition 4.3][ODonnell2014]. -/
@[expose] noncomputable def minWidth (f : (Fin n → Bool) → Bool) : ℕ :=
  sInf {w | ∃ φ : DNF (Fin n), (∀ x, φ.eval x = f x) ∧ width φ ≤ w}

private theorem cost_le_iff (cost : DNF (Fin n) → ℕ) (hc : ∀ φ, cost φ.clean ≤ cost φ)
    (f : (Fin n → Bool) → Bool) (k : ℕ) :
    sInf {d | ∃ φ : DNF (Fin n), (∀ x, φ.eval x = f x) ∧ cost φ ≤ d} ≤ k ↔
    ∃ φ : DNF (Fin n), (∀ x, φ.eval x = f x) ∧ cost φ ≤ k ∧
      ∀ t ∈ φ, (t.map Prod.fst).Nodup := by
  obtain ⟨φ, hφ, -⟩ := exists_bounded f
  rw [Nat.sInf_le_iff_of_exists (Nat.exists_eq_sInf_of_exists cost
    (P := fun ψ => ∀ x, DNF.eval x ψ = f x) ⟨φ, hφ⟩)]
  constructor
  · rintro ⟨ψ, h, hk⟩
    exact ⟨ψ.clean, fun x => (eval_clean x ψ).trans (h x), (hc ψ).trans hk,
      fun _ ht => nodup_map_fst_of_mem_clean ht⟩
  · rintro ⟨ψ, h, hk, -⟩
    exact ⟨ψ, h, hk⟩

/-- A size bound holds exactly when a DNF meeting it uses distinct variables per term. -/
theorem minSize_le_iff {f : (Fin n → Bool) → Bool} {s : ℕ} :
    minSize f ≤ s ↔ ∃ φ : DNF (Fin n), (∀ x, φ.eval x = f x) ∧ φ.length ≤ s ∧
      ∀ t ∈ φ, (t.map Prod.fst).Nodup :=
  cost_le_iff List.length length_clean_le f s

/-- A width bound holds exactly when a DNF meeting it uses distinct variables per term. -/
theorem minWidth_le_iff {f : (Fin n → Bool) → Bool} {w : ℕ} :
    minWidth f ≤ w ↔ ∃ φ : DNF (Fin n), (∀ x, φ.eval x = f x) ∧ width φ ≤ w ∧
      ∀ t ∈ φ, (t.map Prod.fst).Nodup :=
  cost_le_iff width width_clean_le f w

end DNF

end Cslib.Logic.PL
