/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import CslibFrontier.Foundations.GroupTheory.Perm.CycleSurgery

/-!
# Bounded walks and orbits of permutation tables

A successor table is a list of natural-number indices. A walk iterates table lookup, with zero
as the successor of an out-of-range index. An orbit scan checks the requested number of steps,
including step zero. If the table encodes a finite permutation, scanning as many steps as there
are elements detects membership in the same cycle.

## Main results

* `Cslib.PermutationTable.orbitBool_eq_true_iff`: a bounded scan detects the cycle relation
  of an injectively indexed finite permutation.
-/

public section

namespace Cslib.PermutationTable

/-- Iterate successor-table lookup for the requested steps. Missing entries return zero. -/
@[expose] def walk (table : List ℕ) (steps start : ℕ) : ℕ :=
  (fun i => table.getD i 0)^[steps] start

/-- Check whether the first `n` iterates, starting with `i` itself, include `j`. -/
@[expose] def orbitBool (n : ℕ) (table : List ℕ) (i j : ℕ) : Bool :=
  (List.range n).any fun k => decide (walk table k i = j)

/-- If lookup agrees with an indexed map, the whole walk agrees with iterating that map. -/
theorem walk_eq_iterate {α : Type*} (f : α → α) {index : α → ℕ} (table : List ℕ)
    (ht : ∀ a, table.getD (index a) 0 = index (f a)) (steps : ℕ) (a : α) :
    walk table steps (index a) = index (f^[steps] a) := by
  have h : Function.Semiconj index f (fun i => table.getD i 0) := fun a => (ht a).symm
  exact (h.iterate_right steps a).symm

/-- An injectively indexed finite permutation has the same orbits as its table. The clock is
the cardinality of the permuted type. -/
theorem orbitBool_eq_true_iff {α : Type*} [Fintype α] (f : Equiv.Perm α)
    {index : α → ℕ} (hi : Function.Injective index) (table : List ℕ)
    (ht : ∀ a, table.getD (index a) 0 = index (f a)) (a b : α) :
    orbitBool (Fintype.card α) table (index a) (index b) = true ↔ f.SameCycle a b := by
  simp only [orbitBool, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    walk_eq_iterate f table ht, Equiv.Perm.sameCycle_iff_bounded, hi.eq_iff]

end Cslib.PermutationTable
