/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, parity of finite sets with an involution)

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

/-!
# Parity of a finite set with an involution

## Main results

* `Finset.even_card_of_involution`: a finite set preserved by a fixed-point-free involution
  has even cardinality.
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
