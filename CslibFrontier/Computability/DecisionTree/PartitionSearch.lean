/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.SubcubeSearch
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
import CslibFrontier.Computability.DecisionTree.ThreeBits
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.VariableBound

/-!
# Searching a partition near the variable bound

The first queries discard coordinates outside a set with search blocks. Each such
query can double the number of surviving rows. Inside that set a query either
splits the rows without duplication, or the family can already be identified
on at most three bits. The leaves of the resulting tree retain the original labels.

## Main results

* `IsPartition.exists_identifies_of_search_blocks` charges a factor of two for each
  coordinate outside the retained set.
* `IsPartition.exists_identifies_of_nonsingular` bounds this overhead by the slack
  in the variable bound. At equality the coefficient agrees with the exact optimum
  for selector trees.
-/

namespace Cslib.BitString.SubcubePartition

open Finset DecisionTree

variable {ι : Type*} {P Q : Finset (PartialAssignment ι)} {W U T : Finset ι}

/-- Every assignment of the free bits has a compatible row. -/
private def CoversOn (Q : Finset (PartialAssignment ι)) (W : Finset ι) : Prop :=
  ∀ x : ι → Bool, ∃ ρ ∈ Q, ∀ i ∈ W, ∀ b, ρ i = some b → x i = b

variable [DecidableEq ι]

private theorem CoversOn.queryBranch (h : CoversOn Q W) {i : ι} (hi : i ∈ W) (b : Bool) :
    CoversOn (queryBranch Q i b) (W.erase i) := by
  intro x
  obtain ⟨ρ, hr, hx⟩ := h (Function.update x i b)
  refine ⟨ρ, mem_filter.mpr ⟨hr, fun he => ?_⟩, fun j hj c hc => ?_⟩
  · simpa using hx i hi (!b) he
  · obtain ⟨hne, hjw⟩ := mem_erase.mp hj
    simpa [hne] using hx j hjw c hc

omit [DecidableEq ι] in
open Classical in
private theorem mem_patterns_iff {A : Set ι} {τ : PartialAssignment A} :
    τ ∈ patterns Q A ↔ ∃ ρ ∈ Q, (fun i : A => ρ i) = τ :=
  mem_image

omit [DecidableEq ι] in
open Classical in
private theorem projected_size (Q : Finset (PartialAssignment ι)) (A : Set ι) :
    (patterns Q A).card ≤ Q.card := card_image_le

omit [DecidableEq ι] in
private theorem projected_partition (hc : CoversOn Q W) (hT : T ⊆ W)
    (hs : SeparatesOn Q T) : IsPartition (patterns Q (T : Set ι)) := by
  classical
  intro x
  let y : ι → Bool := fun i => if h : i ∈ T then x ⟨i, h⟩ else false
  obtain ⟨ρ, hr, hy⟩ := hc y
  refine ⟨fun i => ρ i, ⟨mem_patterns_iff.mpr ⟨ρ, hr, rfl⟩, ?_⟩, ?_⟩
  · intro i b hb
    simpa [y, show i.val ∈ T from i.property] using hy i.val (hT i.property) b hb
  · rintro τ ⟨ht, ht'⟩
    obtain ⟨σ, hs', rfl⟩ := mem_patterns_iff.mp ht
    by_cases he : ρ = σ
    · rw [he]
    obtain ⟨j, hj, hrj, hsj, hne⟩ := hs ρ hr σ hs' he
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hrj
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hsj
    have heq : x ⟨j, hj⟩ = a := by simpa [y, hj] using hy j (hT hj) a ha
    have heq' := ht' ⟨j, hj⟩ b hb
    exact (hne (ha.trans ((congrArg some (heq.symm.trans heq')).trans hb.symm))).elim

omit [DecidableEq ι] in
/-- A tree on the projected cube can recover the original row since the projection
distinguishes all the surviving cells. -/
private theorem search_projection (hc : CoversOn Q W)
    (hT : T ⊆ W) (ht : T.card ≤ 3) (hs : SeparatesOn Q T) :
    ∃ t : DecisionTree ι (PartialAssignment ι),
      (∀ ρ ∈ Q, ∀ x, ρ.Agrees x → t.eval x = ρ) ∧ 5 * t.leafCount ≤ 6 * Q.card := by
  classical
  let R := patterns Q (T : Set ι)
  let f := fun ρ : PartialAssignment ι => fun i : (T : Set ι) => ρ i
  have hp : IsPartition R := projected_partition hc hT hs
  obtain ⟨t, h, hb⟩ := hp.exists_identifies_of_card_le_three (by
    simpa using ht)
  have hex (τ : PartialAssignment (T : Set ι)) : ∃ ρ, τ ∈ R → ρ ∈ Q ∧ f ρ = τ := by
    by_cases hτ : τ ∈ R
    · obtain ⟨ρ, hr, he⟩ := mem_patterns_iff.mp hτ
      exact ⟨ρ, fun _ => ⟨hr, he⟩⟩
    exact ⟨fun _ => none, fun he => (hτ he).elim⟩
  choose g hg using hex
  refine ⟨(t.mapQueries Subtype.val).map g, ?_, ?_⟩
  · intro ρ hr x ha
    rw [eval_map, eval_mapQueries]
    have hm : f ρ ∈ R := mem_patterns_iff.mpr ⟨ρ, hr, rfl⟩
    have he : t.eval (x ∘ Subtype.val) = f ρ :=
      (hp _).unique (h _) ⟨hm, fun i => ha i.val⟩
    rw [he]
    obtain ⟨hgQ, hgf⟩ := hg _ hm
    by_contra hne
    obtain ⟨j, hj, _, _, hdiff⟩ := hs _ hgQ _ hr hne
    exact hdiff (congrFun hgf ⟨j, hj⟩)
  · rw [leafCount_map, leafCount_mapQueries]
    exact hb.trans (Nat.mul_le_mul_left _ (projected_size Q _))

private theorem split_cost {i : ι} (hi : i ∈ W) (h : i ∉ U ∨ ∀ ρ ∈ Q, ρ i ≠ none) :
    2 ^ (W.erase i \ U).card * ((queryBranch Q i false).card + (queryBranch Q i true).card) ≤
      2 ^ (W \ U).card * Q.card := by
  rcases h with h | h
  · have he : (W.erase i \ U).card + 1 = (W \ U).card := by
      rw [erase_sdiff_comm]
      exact card_erase_add_one (mem_sdiff.mpr ⟨hi, h⟩)
    rw [← he, pow_succ, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [two_mul]
    exact Nat.add_le_add (card_filter_le ..) (card_filter_le ..)
  · rw [card_queryBranch_add_card_queryBranch, card_filter_eq_zero_iff.mpr h, add_zero]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (card_le_card (sdiff_subset_sdiff (erase_subset _ _) Subset.rfl)))

private theorem search_face (h : HasSearchBlocks P U)
    (hsub : Q ⊆ P) (hc : CoversOn Q W) (hs : SeparatesOn Q W) :
    ∃ t : DecisionTree ι (PartialAssignment ι),
      (∀ ρ ∈ Q, ∀ x, ρ.Agrees x → t.eval x = ρ) ∧
      5 * t.leafCount ≤ 6 * (2 ^ (W \ U).card * Q.card) := by
  induction W using Finset.eraseInduction generalizing Q with
  | _ W ih =>
    by_cases he : ∃ i ∈ W, i ∉ U ∨ ∀ ρ ∈ Q, ρ i ≠ none
    · obtain ⟨i, hi, ha⟩ := he
      have aux (b : Bool) := ih i hi ((filter_subset _ _).trans hsub) (hc.queryBranch hi b)
        (hs.queryBranch i b)
      obtain ⟨t₀, h₀, hb₀⟩ := aux false
      obtain ⟨t₁, h₁, hb₁⟩ := aux true
      refine ⟨.node i t₀ t₁, ?_, ?_⟩
      · intro ρ hr x hx
        have hb : ρ ∈ queryBranch Q i (x i) := by
          refine mem_filter.mpr ⟨hr, fun he => ?_⟩
          simpa using hx i _ he
        cases hi' : x i
        · rw [hi'] at hb
          simpa [hi'] using h₀ ρ hb x hx
        · rw [hi'] at hb
          simpa [hi'] using h₁ ρ hb x hx
      · have ha' := split_cost hi ha
        rw [mul_add] at ha'
        unfold queryBranch at ha'
        simp only [leafCount]
        omega
    have hW : W ⊆ U := fun i hi => by_contra fun hni => he ⟨i, hi, .inl hni⟩
    obtain ⟨T, hT, ht, hsT⟩ := (h.split_or_three hsub hW hs).resolve_left
      (fun ⟨i, hi, hi'⟩ => he ⟨i, hi, .inr hi'⟩)
    rw [sdiff_eq_empty_iff_subset.mpr hW, card_empty, pow_zero, one_mul]
    exact search_projection hc hT ht hsT

omit [DecidableEq ι] in
/-- Coordinates outside the search blocks cost at most a factor of two each.
No nonsingularity hypothesis is needed once the blocks are given. -/
public theorem IsPartition.exists_identifies_of_search_blocks [Fintype ι] (hp : IsPartition P)
    (h : HasSearchBlocks P U) :
    ∃ t, Identifies P t ∧ 5 * t.leafCount ≤ 6 * (2 ^ (Fintype.card ι - U.card) * P.card) := by
  classical
  have hc : CoversOn P univ := by
    intro x
    obtain ⟨ρ, ⟨hr, ha⟩, _⟩ := hp x
    exact ⟨ρ, hr, fun i _ => ha i⟩
  have hs : SeparatesOn P univ := by
    intro ρ hr σ hs hne
    obtain ⟨i, hi⟩ := hp.conflict hr hs hne
    exact ⟨i, mem_univ _, hi⟩
  obtain ⟨t, ht, hb⟩ := search_face h Subset.rfl hc hs
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at hb
  refine ⟨t, fun x => ?_, hb⟩
  obtain ⟨ρ, ⟨hr, ha⟩, _⟩ := hp x
  rw [ht ρ hr x ha]
  exact ⟨hr, ha⟩

omit [DecidableEq ι] in
/-- A nonsingular partition of deficiency `k` in dimension `n` can be searched
with at most `(6/5) * 2^s` leaves per cell, where `s = 4k - 5 - n` is truncated at zero. -/
public theorem IsPartition.exists_identifies_of_nonsingular [Fintype ι] (hp : IsPartition P)
    (hs : Nonsingular P) :
    ∃ t, Identifies P t ∧
      5 * t.leafCount ≤ 6 * (2 ^ (4 * P.card - (5 * Fintype.card ι + 5)) * P.card) := by
  obtain ⟨_, hu, h⟩ := hp.exists_search_blocks hs
  obtain ⟨t, ht, hb⟩ := hp.exists_identifies_of_search_blocks h
  exact ⟨t, ht, hb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) hu)))⟩

end Cslib.BitString.SubcubePartition
