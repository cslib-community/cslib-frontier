/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Finset.Prod

import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Card

/-!
# Difference-representation multiplicity in additive abelian groups

Shared definition `Cslib.diffRep` counting ordered pairs `(x, y) ∈ D × D` with `x - y = d`,
together with its basic symmetry (`diffRep_neg`), diagonal (`diffRep_zero`), and cardinality
(`diffRep_le_card`) laws. Used by both additive combinatorics (`BalogSzemerediGowers`) and
abelian difference sets (`SingerDifferenceSetsMultiplierAndBollobasSubspace`).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib

open Finset

/-- Number of ordered pairs `(x, y) ∈ D × D` with difference `x - y = d`. -/
@[expose] def diffRep {G : Type*} [AddCommGroup G] [DecidableEq G]
    (D : Finset G) (d : G) : ℕ :=
  ((D ×ˢ D).filter fun p => p.1 - p.2 = d).card

/-- Every difference `d` has at most `#D` representations as `x - y` with `x, y ∈ D`. -/
theorem diffRep_le_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    (D : Finset G) (d : G) : diffRep D d ≤ D.card := by
  unfold diffRep
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    exact (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).1
  · intro p₁ hp₁ p₂ hp₂ hfst
    have h₁ : p₁.1 - p₁.2 = d := (mem_filter.mp (mem_coe.mp hp₁)).2
    have h₂ : p₂.1 - p₂.2 = d := (mem_filter.mp (mem_coe.mp hp₂)).2
    have heq : p₁.1 - p₁.2 = p₁.1 - p₂.2 := by rw [h₁, ← h₂, hfst]
    exact Prod.ext hfst (sub_right_inj.mp heq)

/-- The zero difference `0 = x - x` has exactly `#D` representations in `D × D`. -/
theorem diffRep_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (D : Finset G) :
    diffRep D 0 = D.card := by
  unfold diffRep
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · intro p₁ hp₁ p₂ hp₂ h
    have h₁ : p₁.1 = p₁.2 := sub_eq_zero.mp (mem_filter.mp hp₁).2
    have h₂ : p₂.1 = p₂.2 := sub_eq_zero.mp (mem_filter.mp hp₂).2
    exact Prod.ext h (h₁.symm.trans (h.trans h₂))
  · intro x hx
    exact ⟨(x, x), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, sub_self x⟩, rfl⟩

/-- Negating the difference preserves representation multiplicity. -/
theorem diffRep_neg {G : Type*} [AddCommGroup G] [DecidableEq G] (D : Finset G) (d : G) :
    diffRep D (-d) = diffRep D d :=
  card_equiv (.prodComm _ _) fun ⟨x, y⟩ => by
    simp only [mem_filter, mem_product, Equiv.prodComm_apply, Prod.swap_prod_mk,
      and_comm, ← neg_sub x y, neg_eq_iff_eq_neg]

end Cslib
