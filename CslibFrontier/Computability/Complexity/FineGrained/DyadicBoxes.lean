/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.ObliviousRoutingPSI.Router
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Large buckets for orthogonal range queries

A block of assignments carries several ordered labels. Once the other blocks have been
fixed, a conjunction of comparisons asks for the labels in a box. Assignments with equal
labels can have different roles in later comparisons, so all counts are on assignments.

The canonical dyadic boxes of **one** query partition its answers. Boxes used by different
queries may overlap. Charge their total storage to the ancestor boxes of each point.
Discarding small buckets then gives two bounds simultaneously, without constructing a
separate partition for each query.

## Main results

* `Cslib.Complexity.card_queryBoxes_inter_ancestorBoxes` gives disjointness using the existing
  one-dimensional prefix router in each coordinate.
* `Cslib.Complexity.dyadic_bucket_bounds` gives an original finite tradeoff. For `n` input
  records with `d` labels of `w` bits, the retained buckets of size greater than `t` have
  total size at most `n * (w + 1)^d`. At most `t * (2 * (w + 1))^d` answers to any one
  query are outside those buckets.
-/

public section

namespace Cslib.Complexity

open Finset Cslib.Crypto.Protocols.ObliviousRoutingPSI

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- All dyadic ancestor boxes of a point, one choice of scale per coordinate. -/
@[expose] def ancestorBoxes (x : ι → Fin (2 ^ w)) : Finset (ι → DyadicBlock) :=
  Fintype.piFinset fun i => (prefixRouter w).probeSet (x i)

/-- The canonical decomposition of a box query, clipped to the label universe. -/
@[expose] def queryBoxes (w : ℕ) (q : ι → NatInterval) : Finset (ι → DyadicBlock) :=
  Fintype.piFinset fun i => (prefixRouter w).cover (q i)

/-- Count shared witnesses, including the zero count outside the box. -/
theorem card_queryBoxes_inter_ancestorBoxes (x : ι → Fin (2 ^ w)) (q : ι → NatInterval) :
    #(queryBoxes w q ∩ ancestorBoxes x) =
      if ∀ i, (q i).lo ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ (q i).hi then 1 else 0 := by
  have hle : #(queryBoxes w q ∩ ancestorBoxes x) ≤ 1 := by
    rw [queryBoxes, ancestorBoxes, ← Fintype.piFinset_inter, Fintype.card_piFinset]
    refine (prod_le_pow_card _ _ 1 fun i _ =>
      (prefixRouter w).card_inter_le_one (x i) (q i)).trans_eq (one_pow _)
  have hpos : 0 < #(queryBoxes w q ∩ ancestorBoxes x) ↔
      ∀ i, (q i).lo ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ (q i).hi := by
    rw [card_pos]
    constructor
    · rintro ⟨b, hb⟩ i
      obtain ⟨hq, hp⟩ := mem_inter.mp hb
      exact prefixRouter_near_iff.mp ⟨b i, Fintype.mem_piFinset.mp hq i,
        Fintype.mem_piFinset.mp hp i⟩
    · intro hx
      choose b hb hp using fun i => show ∃ a ∈ (prefixRouter w).cover (q i),
        a ∈ (prefixRouter w).probeSet (x i) from prefixRouter_near_iff.mpr (hx i)
      exact ⟨b, mem_inter.mpr ⟨Fintype.mem_piFinset.mpr hb, Fintype.mem_piFinset.mpr hp⟩⟩
  split
  next h => exact le_antisymm hle (hpos.mpr h)
  next h => exact Nat.eq_zero_of_not_pos (mt hpos.mp h)

private theorem card_queryBoxes_le (w : ℕ) (q : ι → NatInterval) :
    #(queryBoxes w q) ≤ (2 * (w + 1)) ^ Fintype.card ι := by
  rw [queryBoxes, Fintype.card_piFinset, ← card_univ]
  refine prod_le_pow_card _ _ _ fun i _ => ?_
  change #(dyadicCover (q i).lo (min (q i).hi (2 ^ w - 1))) ≤ _
  refine (card_dyadicCover_le_log _ _).trans ?_
  have hp : 0 < 2 ^ w := Nat.two_pow_pos _
  have hlen : min (q i).hi (2 ^ w - 1) - (q i).lo + 1 ≤ 2 ^ w := by omega
  have h := Nat.log_mono_right (b := 2) hlen
  rw [Nat.log_pow (by decide)] at h
  omega

/-- Retain all nonempty dyadic buckets larger than `t`. The first two bounds control
their number and total size. The last bounds the number of exceptional records per
query. By `card_queryBoxes_inter_ancestorBoxes` each returned record is counted just once,
even though it may occur in many buckets across queries. -/
theorem dyadic_bucket_bounds [DecidableEq X] (U : Finset X) (p : X → ι → Fin (2 ^ w)) (t : ℕ) :
    let bucket := fun b => U.filter fun x => b ∈ ancestorBoxes (p x)
    let H := (U.biUnion fun x => ancestorBoxes (p x)).filter fun b => t < #(bucket b)
    #H * (t + 1) ≤ ∑ b ∈ H, #(bucket b) ∧
      (∑ b ∈ H, #(bucket b)) ≤ #U * (w + 1) ^ Fintype.card ι ∧
      ∀ q : ι → NatInterval,
        #((queryBoxes w q \ H).biUnion bucket) ≤ (2 * (w + 1)) ^ Fintype.card ι * t := by
  intro bucket H
  refine ⟨card_nsmul_le_sum _ _ _ fun b hb => (mem_filter.mp hb).2, ?_, fun q => ?_⟩
  · let r := fun b x => b ∈ ancestorBoxes (p x)
    change (∑ b ∈ H, #(U.bipartiteAbove r b)) ≤ _
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    refine sum_le_card_nsmul _ _ _ fun x _ => ?_
    refine (card_le_card (show H.bipartiteBelow r x ⊆ ancestorBoxes (p x) from
      fun _ hb => (mem_bipartiteBelow.mp hb).2)).trans ?_
    rw [ancestorBoxes, Fintype.card_piFinset, ← card_univ]
    refine prod_le_pow_card _ _ _ fun i _ => ?_
    rw [ObliviousRouter.probeSet]
    exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  · refine (card_biUnion_le_card_mul _ _ t ?_).trans (Nat.mul_le_mul_right _
      ((card_le_card sdiff_subset).trans (card_queryBoxes_le w q)))
    intro b hb
    by_contra! h
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le t) h)
    obtain ⟨hu, ha⟩ := mem_filter.mp hx
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hu, ha⟩, h⟩)

end Cslib.Complexity
