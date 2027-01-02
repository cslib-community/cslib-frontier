/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, parity of finite sets with an involution)

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Parity of a finite set with an involution

## Main results

* `Finset.even_card_of_involution`: a finite set preserved by a fixed-point-free involution
  has even cardinality.
* `Cslib.ForMathlib.Finset.sum_sum_eq_zero_of_symm`: in characteristic two, the entries of a
  symmetric square array with zero diagonal sum to zero.
-/

public section

namespace Finset

/-- A finite set with a fixed-point-free involution has even cardinality. -/
theorem even_card_of_involution {α : Type*} {T : Finset α} (g : α → α)
    (hmem : ∀ x ∈ T, g x ∈ T) (hinv : ∀ x ∈ T, g (g x) = x) (hne : ∀ x ∈ T, g x ≠ x) :
    Even #T := by
  rw [← ZMod.natCast_eq_zero_iff_even, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact sum_involution (fun x _ => g x) (fun _ _ => by decide) (fun x hx _ => hne x hx)
    (fun x hx => hmem x hx) (fun x hx => hinv x hx)

end Finset

/-- In characteristic two, the entries of a symmetric square array with zero diagonal sum to
zero: the entries at `(i, j)` and `(j, i)` cancel. -/
theorem Cslib.ForMathlib.Finset.sum_sum_eq_zero_of_symm {ι R : Type*} [NonAssocSemiring R]
    [CharP R 2] {s : Finset ι} {F : ι → ι → R} (hsymm : ∀ i ∈ s, ∀ j ∈ s, F i j = F j i)
    (hdiag : ∀ i ∈ s, F i i = 0) : ∑ i ∈ s, ∑ j ∈ s, F i j = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => p.swap) (fun p hp => ?_) (fun p hp hne h => hne ?_)
    (fun p hp => ?_) fun p _ => p.swap_swap
  · rw [Finset.mem_product] at hp
    exact hsymm _ hp.1 _ hp.2 ▸ CharTwo.add_self_eq_zero (F p.2 p.1)
  · rw [Finset.mem_product] at hp
    exact (congrArg (F p.1) (congrArg Prod.fst h)).trans (hdiag _ hp.1)
  · rw [Finset.mem_product] at hp ⊢
    exact hp.symm
