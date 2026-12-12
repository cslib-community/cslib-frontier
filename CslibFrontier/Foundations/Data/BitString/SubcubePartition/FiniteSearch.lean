/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Sharpness
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A finite search bound at fixed deficiency

In dimension `n`, a family of `n + k` cells can be listed as a ternary matrix with
`n + k` rows and `n` columns. The dimension bound controls both matrix sizes.

## Main results

* `Cslib.BitString.SubcubePartition.card_degreeCandidates_le` bounds the whole search
  space, including the families that fail the partition or nonsingularity checks.
* `Cslib.BitString.SubcubePartition.encard_nonsingular_le` bounds the number of
  nonsingular partitions of deficiency `k`, with coordinates named by `Fin n`.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset

/-- All families of deficiency `k` up to the nonsingular dimension bound. -/
@[expose] def degreeCandidates (k : ℕ) : Finset (Σ n : ℕ, Finset (PartialAssignment (Fin n))) :=
  (range (4 * k - 5 + 1)).sigma fun n =>
    (univ : Finset (PartialAssignment (Fin n))).powersetCard (n + k)

/-- The enumeration fixes the size of a family from its dimension. -/
theorem mem_degreeCandidates {k n : ℕ} {P : Finset (PartialAssignment (Fin n))} :
    ⟨n, P⟩ ∈ degreeCandidates k ↔ n ≤ 4 * k - 5 ∧ P.card = n + k := by
  simp [degreeCandidates]

/-- Every nonsingular partition is among the candidates at its deficiency. -/
theorem Nonsingular.mem_degreeCandidates {k n : ℕ} {P : Finset (PartialAssignment (Fin n))}
    (hs : Nonsingular P) (h : IsPartition P) (hc : P.card = n + k) :
    ⟨n, P⟩ ∈ degreeCandidates k := by
  have hn := exists_nonsingular_iff.mp ⟨P, h, hs, hc⟩
  exact SubcubePartition.mem_degreeCandidates.mpr ⟨by omega, hc⟩

/-- An upper bound on the number of candidate families before testing any predicates. -/
theorem card_degreeCandidates_le (k : ℕ) :
    (degreeCandidates k).card ≤ (4 * k - 5 + 1) * 3 ^ (4 * k * (5 * k)) := by
  rw [degreeCandidates, card_sigma]
  refine (sum_le_sum (g := fun _ => 3 ^ (4 * k * (5 * k))) ?_).trans_eq ?_
  · intro n hn
    have hn' := mem_range.mp hn
    simp only [card_powersetCard, card_univ, PartialAssignment, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
    refine (Nat.choose_le_pow _ _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) (by omega))
  · simp

/-- Only finitely many nonsingular partitions have deficiency `k` when their coordinates
are named consecutively. Different orderings of the cells give the same partition. -/
theorem encard_nonsingular_le (k : ℕ) :
    {p : Σ n : ℕ, Finset (PartialAssignment (Fin n)) |
      IsPartition p.2 ∧ Nonsingular p.2 ∧ p.2.card = p.1 + k}.encard ≤
        ↑((4 * k - 5 + 1) * 3 ^ (4 * k * (5 * k)) : ℕ) := by
  refine (Set.encard_le_encard (t := ↑(degreeCandidates k)) ?_).trans ?_
  · rintro ⟨n, P⟩ ⟨hP, hs, hc⟩
    exact hs.mem_degreeCandidates hP hc
  · rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact card_degreeCandidates_le k

end Cslib.BitString.SubcubePartition
