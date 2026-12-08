/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Streaming.MisraGries
public import Mathlib.Algebra.Free
import Mathlib.Algebra.Order.Group.Multiset

/-!
# Mergeable integer-weighted Misra–Gries summaries

Two summaries are merged by adding corresponding counters and compressing the resulting
multiset to at most `k` distinct items. The executable compression repeatedly decrements every
positive counter until the support fits. Multiplicities encode nonnegative integer weights.

The proof uses the discarded-mass certificate from the sequential Misra–Gries development.
Every compression round removes at least `k + 1` items, while increasing the common pointwise
error budget by at most one. At a merge, the two input error budgets and the compression error
budget add. Consequently the same certificate holds after an arbitrary binary merge tree:
the error guarantee has no dependence on the tree depth.

This formalizes the error and counter-cap argument for the `MergeableMinError` branch of
[Agarwal, Cormode, Huang, Phillips, Wei, and Yi, *Mergeable Summaries*,
Theorem 2.2][AgarwalCormodeHuangPhillipsWeiYi2013], using the invariant of Lemma 2.1.
The implementation here is repeated integer cancellation; this file makes no machine-time
or native-storage claim for compression.

## Main definitions

* `Cslib.Streaming.MisraGries.compress`: discard complete layers of positive counters until
  at most `k` items remain.
* `Cslib.Streaming.MisraGries.merge`: add counters and compress.
* `Cslib.Streaming.MisraGries.mergeTree`: compress weighted batches at the leaves and merge
  their summaries along an arbitrary binary tree.

## Main results

* `Cslib.Streaming.MisraGries.isSummary_compress`: compression preserves the error certificate.
* `Cslib.Streaming.MisraGries.IsSummary.merge`: merging certified summaries preserves the
  certificate, including when the input counter budgets exceed the output budget.
* `Cslib.Streaming.MisraGries.isSummary_mergeTree`: arbitrary merge trees preserve the same
  discarded-mass error certificate.
* `Cslib.Streaming.MisraGries.mem_mergeTree_of_card_lt_mul_count`: every item heavier than
  the total weight divided by `k + 1` is retained.

## References

* [P. K. Agarwal, G. Cormode, Z. Huang, J. M. Phillips, Z. Wei, and K. Yi,
  *Mergeable Summaries*][AgarwalCormodeHuangPhillipsWeiYi2013]
-/

public section

namespace Cslib.Streaming.MisraGries

variable {α : Type*} [DecidableEq α]

private theorem card_sub_dedup_lt (c : Multiset α) (hc : 0 < c.toFinset.card) :
    (c - c.dedup).card < c.card := by
  rw [Multiset.card_sub (Multiset.dedup_le c)]
  have hd : 0 < c.dedup.card := by
    rwa [← Multiset.card_toFinset]
  have hle := Multiset.card_le_card (Multiset.dedup_le c)
  omega

/-- Repeatedly decrement all positive counters until at most `k` items have positive counters.
The multiset multiplicities are integer weights. Each recursive call removes a nonempty layer,
so the total counter mass strictly decreases. -/
@[expose] def compress (k : ℕ) (c : Multiset α) : Multiset α :=
  if c.toFinset.card ≤ k then c else compress k (c - c.dedup)
termination_by c.card
decreasing_by
  exact card_sub_dedup_lt c (by omega)

/-- Compression retains at most `k` counters and charges every unit of possible pointwise error
against at least `k + 1` discarded items. -/
theorem isSummary_compress (k : ℕ) (c : Multiset α) : IsSummary k (compress k c) c := by
  rw [compress]
  split_ifs with hc
  · exact IsSummary.refl hc
  · obtain ⟨hle, hcap, D, hD, hcount⟩ := isSummary_compress k (c - c.dedup)
    refine ⟨hle.trans tsub_le_self, hcap, D + 1, ?_, fun x => ?_⟩
    · have hcard := Multiset.card_le_card (Multiset.dedup_le c)
      have hk : k + 1 ≤ c.dedup.card := by
        rw [← Multiset.card_toFinset]
        omega
      rw [Multiset.card_sub (Multiset.dedup_le c)] at hD
      rw [mul_add, mul_one]
      omega
    · have hx := hcount x
      rw [Multiset.count_sub, Multiset.count_dedup] at hx
      split_ifs at hx <;> omega
termination_by c.card
decreasing_by
  exact card_sub_dedup_lt c (by omega)

/-- Merge two counter multisets by adding the weights and compressing to `k` counters. -/
@[expose] def merge (k : ℕ) (c₁ c₂ : Multiset α) : Multiset α :=
  compress k (c₁ + c₂)

/-- The discarded-mass certificate is preserved by an actual merge. Input summaries may have
larger counter budgets; the result satisfies the guarantee for the requested output budget. -/
theorem IsSummary.merge {k k₁ k₂ : ℕ} {c₁ c₂ S₁ S₂ : Multiset α}
    (h₁ : IsSummary k₁ c₁ S₁) (h₂ : IsSummary k₂ c₂ S₂)
    (hk₁ : k ≤ k₁) (hk₂ : k ≤ k₂) :
    IsSummary k (merge k c₁ c₂) (S₁ + S₂) := by
  obtain ⟨D₁, hD₁, hcount₁⟩ := h₁.decrements
  obtain ⟨D₂, hD₂, hcount₂⟩ := h₂.decrements
  have hc : IsSummary k (Cslib.Streaming.MisraGries.merge k c₁ c₂) (c₁ + c₂) :=
    isSummary_compress k (c₁ + c₂)
  obtain ⟨D, hD, hcount⟩ := hc.decrements
  refine ⟨hc.le.trans (add_le_add h₁.le h₂.le), hc.card_toFinset_le,
    D + D₁ + D₂, ?_, fun x => ?_⟩
  · have hD₁' : (k + 1) * D₁ + c₁.card ≤ S₁.card :=
      (Nat.add_le_add_right
        (Nat.mul_le_mul_right D₁ (Nat.add_le_add_right hk₁ 1)) c₁.card).trans hD₁
    have hD₂' : (k + 1) * D₂ + c₂.card ≤ S₂.card :=
      (Nat.add_le_add_right
        (Nat.mul_le_mul_right D₂ (Nat.add_le_add_right hk₂ 1)) c₂.card).trans hD₂
    rw [Multiset.card_add] at hD ⊢
    simp only [mul_add]
    omega
  · have hx := hcount x
    have hx₁ := hcount₁ x
    have hx₂ := hcount₂ x
    simp only [Multiset.count_add] at hx ⊢
    omega

/-- The total input multiset of a binary tree of weighted batches. -/
@[expose] def mergeTreeData : FreeMagma (Multiset α) → Multiset α
  | .of S => S
  | .mul l r => mergeTreeData l + mergeTreeData r

/-- Compress the weighted batches at the leaves and merge their summaries along the tree. -/
@[expose] def mergeTree (k : ℕ) : FreeMagma (Multiset α) → Multiset α
  | .of S => compress k S
  | .mul l r => merge k (mergeTree k l) (mergeTree k r)

/-- The error certificate holds for every binary merge tree, with the same counter budget
regardless of its shape or depth. -/
theorem isSummary_mergeTree (k : ℕ) (t : FreeMagma (Multiset α)) :
    IsSummary k (mergeTree k t) (mergeTreeData t) := by
  induction t using FreeMagma.rec with
  | of S => exact isSummary_compress k S
  | mul l r ihl ihr => exact ihl.merge ihr le_rfl le_rfl

/-- Every item heavier than the total input weight divided by `k + 1` survives an arbitrary
binary merge tree. The strict threshold is expressed without division. -/
theorem mem_mergeTree_of_card_lt_mul_count {k : ℕ} {t : FreeMagma (Multiset α)} {a : α}
    (ha : (mergeTreeData t).card < (k + 1) * (mergeTreeData t).count a) :
    a ∈ mergeTree k t :=
  (isSummary_mergeTree k t).mem_of_card_lt_mul_count ha

end Cslib.Streaming.MisraGries
