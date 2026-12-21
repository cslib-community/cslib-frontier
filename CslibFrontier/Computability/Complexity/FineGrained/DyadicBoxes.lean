/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.DyadicCover
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Counting weighted records in orthogonal range queries

A block of assignments carries several ordered labels. Once the other blocks have been
fixed, a conjunction of comparisons asks for the labels in a box. Records with equal
labels can have different roles in the remaining comparisons, so each record keeps its
own weight.

## Main definitions

* `Cslib.Complexity.ancestorBoxes`: all coordinatewise dyadic ancestor boxes containing a point up
  to scale `w i` in each coordinate.
* `Cslib.Complexity.queryBoxes`: Cartesian product of canonical 1D dyadic covers for a closed box.

## Main results

* `Cslib.Complexity.dyadic_bucket_bounds`: finite storage, discarded-bucket direct-work, and exact
  weighted-sum decomposition. Index a record by its dyadic ancestors up to scale `w i` in each
  coordinate and retain only buckets of size greater than `t`. The same index gives exact weighted
  sums for every box with coordinate lengths less than `2 ^ (w i + 1)`, independent of the ambient
  label universe.

In `d` dimensions with a common scale `w`, at most `n * (w + 1)^d` record occurrences
are stored. At most `t * (2 * (w + 1))^d` occurrences per query require direct inspection
outside the retained buckets. The retained buckets can overlap, but the canonical boxes
used by any one query partition its answers.
-/

public section

namespace Cslib.Complexity

open Finset Cslib.DyadicCover

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

/-- All boxes containing a point up to the given coordinate scales. -/
@[expose] def ancestorBoxes (w x : ι → ℕ) : Finset (ι → DyadicBlock) :=
  Fintype.piFinset fun i => (range (w i + 1)).image fun j => ⟨j, x i / 2 ^ j⟩

/-- Products of canonical aligned intervals for a closed box. -/
@[expose] def queryBoxes (lo hi : ι → ℕ) : Finset (ι → DyadicBlock) :=
  Fintype.piFinset fun i => dyadicCover (lo i) (hi i)

private theorem card_queryBoxes_inter_ancestorBoxes (w lo hi x : ι → ℕ)
    (hw : ∀ i, Nat.log 2 (hi i - lo i + 1) ≤ w i) :
    #(queryBoxes lo hi ∩ ancestorBoxes w x) =
      if ∀ i, lo i ≤ x i ∧ x i ≤ hi i then 1 else 0 := by
  have hin (b : ι → DyadicBlock) (hb : b ∈ queryBoxes lo hi) :
      b ∈ ancestorBoxes w x ↔ ∀ i, InBlock (x i) (b i) := by
    rw [ancestorBoxes, Fintype.mem_piFinset]
    refine forall_congr' fun i => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, _, he⟩ := mem_image.mp h
      rw [← he]
      rfl
    · have hp := pow_le_of_mem_dyadicCover (Fintype.mem_piFinset.mp hb i)
      exact mem_image.mpr ⟨(b i).step, mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_log_of_pow_le (by decide) hp).trans (hw i))), DyadicBlock.ext rfl h⟩
  split
  next h =>
    have hit (i) := (dyadicCover_partition _ _ _).mp (h i)
    choose b hb hp using fun i => (hit i).exists
    have hq : b ∈ queryBoxes lo hi := Fintype.mem_piFinset.mpr hb
    refine card_eq_one_iff_existsUnique.mpr ⟨b, mem_inter.mpr ⟨hq, (hin b hq).mpr hp⟩, ?_⟩
    intro a ha
    obtain ⟨ha, hx⟩ := mem_inter.mp ha
    exact funext fun i => (hit i).unique
      ⟨Fintype.mem_piFinset.mp ha i, (hin a ha).mp hx i⟩ ⟨hb i, hp i⟩
  next h =>
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun b hb => ?_)
    obtain ⟨hq, hx⟩ := mem_inter.mp hb
    exact h fun i =>
      mem_Icc_of_mem_dyadicCover (Fintype.mem_piFinset.mp hq i) ((hin b hq).mp hx i)

/-- Index the records before choosing the box or the weights. The first two inequalities
control the number and total size of the retained buckets. Each query has bounded direct
work in the discarded buckets. Its weighted count is exactly the sum of that contribution
and the retained bucket totals. -/
theorem dyadic_bucket_bounds (U : Finset X) (p : X → ι → ℕ) (w : ι → ℕ) (t : ℕ) :
    let bucket := fun b : ι → DyadicBlock => U.filter fun x => b ∈ ancestorBoxes w (p x)
    let H := (U.biUnion fun x => ancestorBoxes w (p x)).filter fun b => t < #(bucket b)
    #H * (t + 1) ≤ ∑ b ∈ H, #(bucket b) ∧
      (∑ b ∈ H, #(bucket b)) ≤ #U * ∏ i, (w i + 1) ∧
      ∀ lo hi : ι → ℕ, (∀ i, Nat.log 2 (hi i - lo i + 1) ≤ w i) →
        (∑ b ∈ queryBoxes lo hi \ H, #(bucket b)) ≤ (∏ i, 2 * (w i + 1)) * t ∧
        ∀ {R : Type*} [AddCommMonoid R] (f : X → R),
          (∑ x ∈ U with ∀ i, lo i ≤ p x i ∧ p x i ≤ hi i, f x) =
            (∑ b ∈ queryBoxes lo hi \ H, ∑ x ∈ bucket b, f x) +
              ∑ b ∈ queryBoxes lo hi ∩ H, ∑ x ∈ bucket b, f x := by
  intro bucket H
  refine ⟨?_, ?_, fun lo hi hl => ?_⟩
  · rw [← Nat.nsmul_eq_mul]
    exact card_nsmul_le_sum H (fun b => #(bucket b)) (t + 1) fun b hb => (mem_filter.mp hb).2
  · let r := fun (b : ι → DyadicBlock) x => b ∈ ancestorBoxes w (p x)
    change (∑ b ∈ H, #(U.bipartiteAbove r b)) ≤ _
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, ← Nat.nsmul_eq_mul]
    refine sum_le_card_nsmul U _ _ fun x _ => ?_
    refine (card_le_card (show H.bipartiteBelow r x ⊆ ancestorBoxes w (p x) from
      fun _ hb => ((mem_bipartiteBelow r).mp hb).2)).trans ?_
    rw [ancestorBoxes, Fintype.card_piFinset]
    exact prod_le_prod fun _ _ => card_image_le.trans_eq (card_range _)
  constructor
  · have hcard : #(queryBoxes lo hi) ≤ ∏ i, 2 * (w i + 1) := by
      rw [queryBoxes, Fintype.card_piFinset]
      exact prod_le_prod fun i _ => (card_dyadicCover_le_log _ _).trans
        (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (hl i) 1))
    refine le_trans ?_ (Nat.mul_le_mul_right t
      ((card_le_card (sdiff_subset (t := H))).trans hcard))
    rw [← Nat.nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun b hb => le_of_not_gt fun h => ?_
    obtain ⟨x, hx⟩ := card_pos.mp ((Nat.zero_le t).trans_lt h)
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩, h⟩)
  · intro R _ f
    rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
    simp only [bucket, sum_filter]
    rw [sum_comm (s := queryBoxes lo hi)]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter, sum_const, filter_mem_eq_inter,
      card_queryBoxes_inter_ancestorBoxes _ _ _ _ hl]
    split <;> simp only [one_nsmul, zero_nsmul]

end Cslib.Complexity
