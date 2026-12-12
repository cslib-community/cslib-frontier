/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Sharpness
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A finite search bound at fixed deficiency

In dimension `n`, a family of `n + k` cells can be listed as a ternary matrix with
`n + k` rows and `n` columns. The dimension bound controls both matrix sizes.

## Main results

* `Cslib.BitString.SubcubePartition.encard_nonsingular_le` bounds the number of
  nonsingular partitions of deficiency `k`, with coordinates named by `Fin n`.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset

/-- Only finitely many nonsingular partitions have deficiency `k` when their coordinates
are named consecutively. Different orderings of the cells give the same partition. -/
theorem encard_nonsingular_le (k : ℕ) :
    {p : Σ n : ℕ, Finset (PartialAssignment (Fin n)) |
      IsPartition p.2 ∧ Nonsingular p.2 ∧ p.2.card = p.1 + k}.encard ≤
        ↑((4 * k + 1) * 3 ^ (4 * k * (5 * k)) : ℕ) := by
  classical
  let families (n : ℕ) : Finset (Σ d : ℕ, Finset (PartialAssignment (Fin d))) :=
    ((univ : Finset (PartialAssignment (Fin n))).powersetCard (n + k)).image (Sigma.mk n)
  let dims := range (4 * k + 1)
  refine (Set.encard_le_encard (t := ↑(dims.biUnion families)) ?_).trans ?_
  · rintro ⟨n, P⟩ ⟨hP, hs, hc⟩
    have hn := (exists_nonsingular_iff (n := n) (k := k)).mp ⟨P, hP, hs, hc⟩
    refine mem_biUnion.mpr ⟨n, mem_range.mpr (by omega), ?_⟩
    exact mem_image.mpr ⟨P, mem_powersetCard.mpr ⟨subset_univ _, hc⟩, rfl⟩
  · rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    have hm : dims.card = 4 * k + 1 := card_range _
    rw [← hm]
    refine card_biUnion_le_card_mul _ _ _ fun n hn => ?_
    have hn' : n < 4 * k + 1 := mem_range.mp hn
    unfold families
    refine card_image_le.trans ?_
    simp only [card_powersetCard, card_univ, PartialAssignment, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
    refine (Nat.choose_le_pow _ _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) (by omega))

end Cslib.BitString.SubcubePartition
