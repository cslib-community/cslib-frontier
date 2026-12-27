/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.GroupTheory.Perm.SameCycle
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Bounds.Basic

/-!
# Circular lists from classes of a linear order

To turn the finite classes of an equivalence relation on a linear order into circular
lists, send every element to the next larger element of its class and the largest
element of a class to the least. `IsCyclicSucc S nxt` states the two cases, and the
cycles of such a successor are the classes of `S`.

## Main definitions

* `Cslib.ForMathlib.Equiv.Perm.CycleOrder.IsCyclicSucc`:
  `nxt` is the cyclic successor within the classes of `S`.

## Main results

* `Cslib.ForMathlib.Equiv.Perm.CycleOrder.IsCyclicSucc.exists_perm`: such a successor is
  a permutation, and its cycles are the classes.
-/

public section

namespace Cslib.ForMathlib.Equiv.Perm.CycleOrder

open _root_.Equiv _root_.Equiv.Perm

variable {α : Type*} [LinearOrder α]

/-- `nxt x` is the least element of the class of `x` above `x`, or the least element of
the class when `x` is its largest element. -/
structure IsCyclicSucc (S : α → α → Prop) (nxt : α → α) : Prop where
  /-- The next larger element of the class. -/
  up (x : α) : (∃ y, S x y ∧ x < y) → IsLeast {y | S x y ∧ x < y} (nxt x)
  /-- From the largest element back to the least. -/
  wrap (x : α) : (¬∃ y, S x y ∧ x < y) → IsLeast {y | S x y} (nxt x)

namespace IsCyclicSucc

variable {S : α → α → Prop} {nxt : α → α}

-- The successor of an element is in its class.
private theorem rel (h : IsCyclicSucc S nxt) (x : α) : S x (nxt x) := by
  by_cases hx : ∃ y, S x y ∧ x < y
  exacts [(h.up x hx).1.1, (h.wrap x hx).1]

-- Above the successor there are fewer elements of the class than above the element.
private theorem ncard_above_lt (hS : Equivalence S) (hfin : ∀ x, {y | S x y}.Finite)
    (h : IsCyclicSucc S nxt) {x : α} (hx : ∃ y, S x y ∧ x < y) :
    {z | S (nxt x) z ∧ nxt x < z}.ncard < {z | S x z ∧ x < z}.ncard :=
  have hup := h.up x hx
  Set.ncard_lt_ncard
    ⟨fun _ hz => ⟨hS.trans hup.1.1 hz.1, hup.1.2.trans hz.2⟩, fun hsub => (hsub hup.1).2.false⟩
    ((hfin x).subset fun _ hz => hz.1)

-- Climbing reaches every larger element of the class.
private theorem reach_of_le (hS : Equivalence S) (hfin : ∀ x, {y | S x y}.Finite)
    (h : IsCyclicSucc S nxt) {x y : α} (hxy : S x y) (hle : x ≤ y) : ∃ k, nxt^[k] x = y := by
  induction hn : {z | S x z ∧ x < z}.ncard using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases hle.eq_or_lt with rfl | hlt
    · exact ⟨0, rfl⟩
    have hup := h.up x ⟨y, hxy, hlt⟩
    obtain ⟨k, hk⟩ := ih _ (hn ▸ ncard_above_lt hS hfin h ⟨y, hxy, hlt⟩)
      (hS.trans (hS.symm hup.1.1) hxy) (hup.2 ⟨hxy, hlt⟩) rfl
    exact ⟨k + 1, (Function.iterate_succ_apply nxt k x).trans hk⟩

-- Climbing reaches the largest element of the class.
private theorem reach_top (hS : Equivalence S) (hfin : ∀ x, {y | S x y}.Finite)
    (h : IsCyclicSucc S nxt) (x : α) :
    ∃ t k, nxt^[k] x = t ∧ S x t ∧ ¬∃ y, S t y ∧ t < y := by
  induction hn : {z | S x z ∧ x < z}.ncard using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : ∃ y, S x y ∧ x < y
    · obtain ⟨t, k, hk, hxt, ht⟩ := ih _ (hn ▸ ncard_above_lt hS hfin h hx) (nxt x) rfl
      exact ⟨t, k + 1, (Function.iterate_succ_apply nxt k x).trans hk,
        hS.trans (h.up x hx).1.1 hxt, ht⟩
    · exact ⟨x, 0, rfl, hS.refl x, hx⟩

-- Iterating the successor from an element reaches every element of its class.
private theorem reach (hS : Equivalence S) (hfin : ∀ x, {y | S x y}.Finite)
    (h : IsCyclicSucc S nxt) {x y : α} (hxy : S x y) : ∃ k, nxt^[k] x = y := by
  rcases le_or_gt x y with hle | hlt
  · exact reach_of_le hS hfin h hxy hle
  obtain ⟨t, k, hk, hxt, ht⟩ := reach_top hS hfin h x
  have hw := h.wrap t ht
  have hty : S t y := hS.trans (hS.symm hxt) hxy
  obtain ⟨k', hk'⟩ := reach_of_le hS hfin h (hS.trans (hS.symm hw.1) hty) (hw.2 hty)
  exact ⟨k' + (k + 1), by rw [Function.iterate_add_apply, Function.iterate_succ_apply', hk, hk']⟩

/-- The cyclic successor within finite classes is a permutation, and its cycles are the
classes. In one infinite class ordered like `ℕ` the successor is not onto. -/
theorem exists_perm (hS : Equivalence S) (hfin : ∀ x, {y | S x y}.Finite)
    (h : IsCyclicSucc S nxt) : ∃ σ : Perm α, ⇑σ = nxt ∧ ∀ x y, σ.SameCycle x y ↔ S x y :=
  exists_sameCycle_iff_of_iterate hS h.rel fun _ _ => reach hS hfin h

end IsCyclicSucc

end Cslib.ForMathlib.Equiv.Perm.CycleOrder
