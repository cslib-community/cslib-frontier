/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Order.Preorder.Finite

/-!
# Rigidity of a vector sum and Gram matrix across cuts

Start with a tuple of vectors `u`. For each observer `i`, replace the entry `u j` by `v j`
precisely when `i ∈ S j`. The sets of observers seeing the replacements may be nested or
overlap. They just have to be nonempty and pairwise distinct.

## Main results

* `Cslib.eq_of_sum_and_gram_eq_on_cuts` proves that if every observer sees the original
  sum and Gram matrix, then every replacement is trivial.

This is an original combinatorial result. For example, the entries can be vectors of integer
digits encoding labels on the two sides of each cut. With one observer seeing all original
labels, agreement of the sums and Gram matrices then checks every label equality at once.
-/

namespace Cslib

open Finset

/-- A family of distinct nonempty replacement sets cannot conceal a change of vectors
from both the sum and the Gram matrix. The set of observers may be infinite. -/
public theorem eq_of_sum_and_gram_eq_on_cuts {ι κ D R : Type*} [Fintype κ] [Fintype D]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (S : κ → Set ι) [∀ j, DecidablePred (· ∈ S j)]
    (hne : ∀ j, (S j).Nonempty) (hinj : Function.Injective S) (u v : κ → D → R)
    (hsum : ∀ i, (∑ j, if i ∈ S j then v j else u j) = ∑ j, u j)
    (hgram : ∀ i j k, (if i ∈ S j then v j else u j) ⬝ᵥ (if i ∈ S k then v k else u k) =
      u j ⬝ᵥ u k) :
    v = u := by
  classical
  by_contra h
  -- Choose a changed entry with inclusion-minimal replacement set.
  obtain ⟨j, hj, hmin⟩ := Set.Finite.exists_minimalFor S {t | v t ≠ u t}
    (Set.toFinite _) (Function.ne_iff.mp h)
  obtain ⟨i, hi⟩ := hne j
  have hdiag : v j ⬝ᵥ v j = u j ⬝ᵥ u j := by simpa [hi] using hgram i j j
  have hcross : u j ⬝ᵥ (v j - u j) = 0 := by
    have ht := congrArg (dotProduct (u j)) (sub_eq_zero.mpr (hsum i))
    rw [← sum_sub_distrib, dotProduct_sum, dotProduct_zero] at ht
    rw [Fintype.sum_eq_single j] at ht
    · simpa [hi] using ht
    intro k hkj
    by_cases hk : v k = u k
    · simp [hk]
    -- Another changed entry is replaced by some observer who leaves j alone.
    have hs : ¬ S k ⊆ S j := fun hsub =>
      hkj (hinj (Set.Subset.antisymm hsub (hmin hk hsub)))
    obtain ⟨l, hl, hlj⟩ := Set.not_subset.mp hs
    have he : u j ⬝ᵥ v k = u j ⬝ᵥ u k := by simpa [hl, hlj] using hgram l j k
    split <;> simp [dotProduct_sub, he]
  rw [dotProduct_sub, sub_eq_zero] at hcross
  apply hj
  rw [← sub_eq_zero, ← dotProduct_self_eq_zero, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, dotProduct_comm (v j) (u j), hdiag, hcross]
  simp

end Cslib
