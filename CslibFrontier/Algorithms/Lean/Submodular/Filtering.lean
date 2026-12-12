/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Submodular.Greedy
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.NumberTheory.PrimeCollision
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Tauto

/-!
# Greedy selection of one-sided tests without replacement

A test accepts every genuine solution. A false one passes at most `b` tests in the pool.
Minimizing the **total** survivor count needs no prior count of genuine solutions. After
`k` distinct tests any surviving false solution can pass at most `b - k` more. This gives
a falling-factorial bound even when different false solutions pass different tests.

The motivating application is counting zeros of an integer score via small primes. The
same selected primes work for every restriction of the input set because the final
conclusion is pointwise. These are original finite bounds on survivors, independent of
how the counts used in selection are evaluated.

## Main definitions

* `Cslib.Algorithms.Lean.Submodular.survivors` filters by a set of tests.

## Main results

* `card_sdiff_survivors_greedy_mul_descFactorial_le` bounds the false survivors.
* `greedy_prime_tests_iff_zero` separates all zeros by boundedly many prime tests.
-/

public section

namespace Cslib.Algorithms.Lean.Submodular

open Finset

variable {X ι : Type*} [DecidableEq ι]

/-- Inputs in `U` passing all tests in `S`, with `A x` the tests passed by `x`. -/
@[expose] def survivors (U : Finset X) (A : X → Finset ι) (S : Finset ι) : Finset X :=
  U.filter fun x => S ⊆ A x

private theorem step_bound [DecidableEq X] (U G : Finset X) (A : X → Finset ι)
    (Q S T : Finset ι) (b : ℕ) (hG : G ⊆ survivors U A Q)
    (hb : ∀ x ∈ U \ G, #(Q ∩ A x) ≤ b) (hS : S ⊆ Q) (hT : T ⊆ Q)
    (hmin : ∀ i ∈ Q \ S, #(survivors U A T) ≤ #(survivors U A (insert i S))) :
    (#Q - #S) * #(survivors U A T \ G) ≤ #(survivors U A S \ G) * (b - #S) := by
  have hgood (J : Finset ι) (hJ : J ⊆ Q) : G ⊆ survivors U A J := by
    intro x hx
    obtain ⟨hu, hq⟩ := mem_filter.mp (hG hx)
    exact mem_filter.mpr ⟨hu, hJ.trans hq⟩
  rw [← card_sdiff_of_subset hS]
  refine card_mul_le_card_mul (fun i x => i ∈ A x) ?_ ?_
  · intro i hi
    have heq : (survivors U A S \ G).bipartiteAbove (fun j x => j ∈ A x) i =
        survivors U A (insert i S) \ G := by
      ext x
      simp only [mem_bipartiteAbove, mem_sdiff, survivors, mem_filter, insert_subset_iff]
      tauto
    rw [heq, card_sdiff_of_subset (hgood T hT),
      card_sdiff_of_subset (hgood _ (insert_subset (mem_sdiff.mp hi).1 hS))]
    exact Nat.sub_le_sub_right (hmin i hi) _
  · intro x hx
    obtain ⟨hx, hg⟩ := mem_sdiff.mp hx
    obtain ⟨hu, ha⟩ := mem_filter.mp hx
    have heq : (Q \ S).bipartiteBelow (fun i y => i ∈ A y) x = (Q ∩ A x) \ S := by
      ext i
      simp only [mem_bipartiteBelow, mem_sdiff, mem_inter]
      tauto
    rw [heq, card_sdiff_of_subset (subset_inter hS ha)]
    exact Nat.sub_le_sub_right (hb x (mem_sdiff.mpr ⟨hu, hg⟩)) _

/-- With at most `b` passing tests per false solution, minimizing total survivors by
the ordinary greedy scan on the dual order leaves at most the without-replacement fraction
`(b)ₖ / (|Q|)ₖ` of the original false solutions when `k ≤ |Q|`. -/
theorem card_sdiff_survivors_greedy_mul_descFactorial_le [DecidableEq X]
    (U G : Finset X) (A : X → Finset ι) (xs : List ι) (b k : ℕ)
    (hG : G ⊆ survivors U A xs.toFinset)
    (hb : ∀ x ∈ U \ G, #(xs.toFinset ∩ A x) ≤ b) :
    #(survivors U A (submodularGreedy (fun S => OrderDual.toDual #(survivors U A S)) xs k) \ G) *
      xs.toFinset.card.descFactorial k ≤ #(U \ G) * b.descFactorial k := by
  let f := fun S => OrderDual.toDual #(survivors U A S)
  induction k with
  | zero => simp [survivors]
  | succ k ih =>
    by_cases hk : xs.toFinset.card ≤ k
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_le hk), mul_zero]
      exact Nat.zero_le _
    let S := submodularGreedy f xs k
    let T := submodularGreedy f xs (k + 1)
    have hstep := step_bound U G A xs.toFinset S T b hG hb
      (submodularGreedy_subset_toFinset f xs k)
      (submodularGreedy_subset_toFinset f xs (k + 1)) (by
        intro i hi
        obtain ⟨hmem, hnew⟩ := mem_sdiff.mp hi
        change f (insert i S) ≤ f (submodularGreedy f xs (k + 1))
        rw [submodularGreedy_succ]
        exact submodularGreedyStep_max f _ S (by simpa using List.mem_toFinset.mp hmem) hnew)
    have hcard : #S = k := (card_submodularGreedy_eq_min f xs k).trans
      (min_eq_left (le_of_not_ge hk))
    rw [hcard] at hstep
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, ← mul_assoc, mul_comm _ (_ - _)]
    refine (Nat.mul_le_mul_right _ hstep).trans ?_
    rw [mul_right_comm, ← mul_assoc, mul_right_comm #(U \ G)]
    exact Nat.mul_le_mul_right _ ih

/-- One greedy prime list distinguishes **all** zeros at once. The selection criterion
uses divisibility counts only. The strict inequality includes the cost of every input
in `U` so the zero count need not be known, even for setting the budget `k`. -/
theorem greedy_prime_tests_iff_zero (U : Finset X) (P : X → ℤ) (ps : List ℕ) (b k : ℕ)
    (hp : ∀ p ∈ ps.toFinset, Nat.Prime p)
    (hB : ∀ x ∈ U, Nat.log 2 (P x).natAbs ≤ b)
    (hsize : U.card * b.descFactorial k < ps.toFinset.card.descFactorial k) :
    let pass := fun x => ps.toFinset.filter fun (p : ℕ) => (p : ℤ) ∣ P x
    let J := submodularGreedy (fun S => OrderDual.toDual #(survivors U pass S)) ps k
    ∀ x ∈ U, (∀ p ∈ J, (p : ℤ) ∣ P x) ↔ P x = 0 := by
  classical
  intro pass J
  let G := U.filter fun x => P x = 0
  have hG : G ⊆ survivors U pass ps.toFinset := by
    intro x hx
    obtain ⟨hu, he⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hu, fun p hp' => mem_filter.mpr ⟨hp', ?_⟩⟩
    rw [he]
    exact dvd_zero _
  have hb : ∀ x ∈ U \ G, #(ps.toFinset ∩ pass x) ≤ b := by
    intro x hx
    obtain ⟨hu, hg⟩ := mem_sdiff.mp hx
    have hn : P x ≠ 0 := fun e => hg (mem_filter.mpr ⟨hu, e⟩)
    exact (card_le_card inter_subset_right).trans
      ((Nat.card_filter_prime_dvd_le_log hp hn).trans (hB x hu))
  have h := card_sdiff_survivors_greedy_mul_descFactorial_le U G pass ps b k hG hb
  intro x hu
  refine ⟨fun hd => ?_, fun he p _ => ?_⟩
  · by_contra he
    have hx : x ∈ survivors U pass J \ G := by
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu, fun p hmem => ?_⟩,
        fun hg => he (mem_filter.mp hg).2⟩
      exact mem_filter.mpr ⟨submodularGreedy_subset_toFinset _ ps k hmem, hd p hmem⟩
    apply not_le_of_gt hsize
    exact (Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨x, hx⟩)).trans
      (h.trans (Nat.mul_le_mul_right _ (card_le_card sdiff_subset)))
  · rw [he]
    exact dvd_zero _

end Cslib.Algorithms.Lean.Submodular
