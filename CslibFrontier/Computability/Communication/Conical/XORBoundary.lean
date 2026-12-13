/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Boundaries of XOR constraints

The boundary of a set of constraints records the variables that survive when the
equations are added modulo two. Double counting incidences converts expansion of
the union of the scopes into a lower bound on the size of the boundary.

## Main results

* `boundary_symmDiff` shows that the boundary respects symmetric differences.
* `parityOn_boundary` evaluates the sum of a set of XOR constraints.
* `lt_five_mul_card_boundary` bounds the boundary of an expanding set of triples.
-/

public section

open Finset
open scoped symmDiff

namespace Cslib.Communication.Conical

variable {N M : ℕ} (T : Fin M → Finset (Fin N)) (S U : Finset (Fin M))

/-- Variables occurring an odd number of times among the constraints in `S`. -/
def boundary (T : Fin M → Finset (Fin N)) (S : Finset (Fin M)) : Finset (Fin N) :=
  univ.filter fun v => parityOn S fun i => decide (v ∈ T i)

@[simp] theorem boundary_empty : boundary T ∅ = ∅ := by
  simp [boundary]

@[simp] theorem boundary_singleton (i : Fin M) : boundary T {i} = T i := by
  ext v
  simp [boundary]

theorem boundary_symmDiff : boundary T (S ∆ U) = boundary T S ∆ boundary T U := by
  ext v
  simp only [boundary, mem_filter, mem_univ, true_and, parityOn_symmDiff, mem_symmDiff]
  cases parityOn S (fun i => decide (v ∈ T i)) <;>
    cases parityOn U (fun i => decide (v ∈ T i)) <;> decide

/-- The parity of the boundary is the parity of all the selected equations. -/
theorem parityOn_boundary (x : Fin N → Bool) :
    parityOn (boundary T S) x = parityOn S (fun i => parityOn (T i) x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hinsert : insert i S = {i} ∆ S := by
      rw [symmDiff_eq_union (disjoint_singleton_left.mpr hi), singleton_union]
    rw [parityOn_insert hi, hinsert, boundary_symmDiff, boundary_singleton, parityOn_symmDiff, ih]

theorem mem_boundary (v : Fin N) :
    v ∈ boundary T S ↔ (S.filter fun i => v ∈ T i).card % 2 = 1 := by
  simp [boundary, parityOn]

/-- Every covered variable contributes at least two incidences, counting one extra
incidence for variables on the boundary. -/
theorem two_mul_card_biUnion_le :
    2 * (S.biUnion T).card ≤ (∑ i ∈ S, (T i).card) + (boundary T S).card := by
  have h (v : Fin N) :
      2 * (if v ∈ S.biUnion T then 1 else 0) ≤
        (S.filter fun i => v ∈ T i).card + (if v ∈ boundary T S then 1 else 0) := by
    by_cases hv : v ∈ S.biUnion T
    · obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
      have hpos : 0 < (S.filter fun i => v ∈ T i).card :=
        card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hvi⟩⟩
      simp only [ite_eq_left hv, mem_boundary]
      split <;> omega
    · simp [hv]
  have htot : (∑ v, (S.filter fun i => v ∈ T i).card) = ∑ i ∈ S, (T i).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter, filter_mem_eq_inter, univ_inter]
  have hsum := sum_le_sum (s := univ) fun v _ => h v
  simpa only [← mul_sum, sum_add_distrib, htot, ← card_filter, filter_mem_eq_inter,
    univ_inter] using hsum

/-- An expanding collection of triples has boundary larger than a fifth of its size. -/
theorem lt_five_mul_card_boundary (hT : ∀ i, (T i).card = 3)
    (h : 8 * S.card / 5 < (S.biUnion T).card) :
    S.card < 5 * (boundary T S).card := by
  have hinc := two_mul_card_biUnion_le T S
  simp only [hT, sum_const, nsmul_eq_mul, Nat.cast_id] at hinc
  omega

end Cslib.Communication.Conical
