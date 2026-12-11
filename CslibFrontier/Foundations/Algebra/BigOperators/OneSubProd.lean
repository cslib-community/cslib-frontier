/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# One minus a product of numbers in `[0, 1]`

`Finset.one_sub_prod_le_sum_one_sub`: if every `b i` lies in `[0, 1]`, then
`1 - ∏ b i ≤ ∑ (1 - b i)` (a union bound: the event that some independent trial fails has
probability at most the sum of the failure probabilities).
-/

public section

namespace Finset

/-- `1 - ∏ i ∈ s, b i ≤ ∑ i ∈ s, (1 - b i)` when every `b i` lies in `[0, 1]`. -/
theorem one_sub_prod_le_sum_one_sub {ι R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] (s : Finset ι) {b : ι → R} (h0 : ∀ i ∈ s, 0 ≤ b i)
    (h1 : ∀ i ∈ s, b i ≤ 1) : 1 - ∏ i ∈ s, b i ≤ ∑ i ∈ s, (1 - b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h0' : ∀ i ∈ s, 0 ≤ b i := fun i hi => h0 i (mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, b i ≤ 1 := fun i hi => h1 i (mem_insert_of_mem hi)
    have hP : 0 ≤ 1 - ∏ i ∈ s, b i := sub_nonneg.2 (prod_le_one₀ h0' h1')
    have hb : b a * (1 - ∏ i ∈ s, b i) ≤ 1 - ∏ i ∈ s, b i :=
      mul_le_of_le_one_left hP (h1 a (mem_insert_self a s))
    rw [prod_insert ha, sum_insert ha]
    calc 1 - b a * ∏ i ∈ s, b i = (1 - b a) + b a * (1 - ∏ i ∈ s, b i) := by ring
      _ ≤ (1 - b a) + ∑ i ∈ s, (1 - b i) := add_le_add le_rfl (hb.trans (ih h0' h1'))

end Finset
