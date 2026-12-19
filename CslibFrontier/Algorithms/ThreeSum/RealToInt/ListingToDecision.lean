/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.ThreeSets
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Ring

/-!
# Listing-to-Decision Reduction for Three-Set Integer 3SUM

This module formalizes Section 5.1 (Lemma 5.2, p. 25) of [FischerPolakSchmidt2026], reducing
listing up to `T` solutions of canonical three-set Integer 3SUM
(`Cslib.Algorithms.ThreeSum.HasThreeSetSolution`) to decision queries on blocks of size
`≤ ⌈n / (⌊√T⌋ + 1)⌉ + 1`:

1. **Sorted block partitioning & 3D diagonal antichain (`card_feasibleBlockTriples_le`):**
   partitioning sorted integer sets `A, B, C` into `k` consecutive blocks yields at most
   `3 * k ^ 2` feasible block triples whose min-sums are `≤ 0` and max-sums are `≥ 0`.
2. **Binary halving rounds (`halveIntSet`, `halveBoxStep`, `halveRound`, `runHalvingRounds`):**
   maintaining the disjoint-box invariant `BoxListInv` truncated to `T` surviving boxes, each
   round halves the left-set width using at most `2 * T` oracle calls (`halveRound_preserves`,
   `runHalvingRounds_preserves`).
3. **End-to-end listing-to-decision bound (`listing_to_decision_spec`,
   `listing_to_decision_exponent`):** lists at least `min T #solutions` valid triples in at most
   `3 * (Nat.sqrt T + 1) ^ 2 + 2 * T * Nat.clog 2 blkSize` decision-oracle queries, with exact
   real-exponent transfer `T * (n / √T) ^ (2 - ε) = n ^ (2 - ε) * T ^ (ε / 2)`.

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.IntThreeSumBox`: three-set Integer 3SUM subinstance box.
* `Cslib.Algorithms.ThreeSum.RealToInt.sortedBlock`: consecutive sorted block of `S : Finset ℤ`.
* `Cslib.Algorithms.ThreeSum.RealToInt.feasibleBlockTriples`: min/max-feasible block triples.
* `Cslib.Algorithms.ThreeSum.RealToInt.halveIntSet`,
  `Cslib.Algorithms.ThreeSum.RealToInt.halveBoxStep`,
  `Cslib.Algorithms.ThreeSum.RealToInt.halveRound`,
  `Cslib.Algorithms.ThreeSum.RealToInt.runHalvingRounds`: binary-halving oracle rounds.
* `Cslib.Algorithms.ThreeSum.RealToInt.BoxListInv`: disjoint-box round invariant.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.card_feasibleBlockTriples_le`: `≤ 3 * k ^ 2` feasible
  block triples.
* `Cslib.Algorithms.ThreeSum.RealToInt.halveBoxStep_spec`,
  `Cslib.Algorithms.ThreeSum.RealToInt.halveRound_preserves`,
  `Cslib.Algorithms.ThreeSum.RealToInt.runHalvingRounds_preserves`: round invariant and query
  bounds.
* `Cslib.Algorithms.ThreeSum.RealToInt.listing_to_decision_spec`,
  `Cslib.Algorithms.ThreeSum.RealToInt.listing_to_decision_exponent`: Lemma 5.2 listing-to-decision
  correctness, query bound, and real-exponent identity.

## References

* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], §5.1 (Lemma 5.2, p. 25).
-/

public section

namespace Cslib.Algorithms.ThreeSum.RealToInt

open Finset Cslib.Algorithms.ThreeSum

/-! ### List-Union Helpers -/

private theorem list_sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem disjoint_foldr_union {α : Type*} [DecidableEq α] {s : Finset α} :
    ∀ {l : List (Finset α)}, (∀ t ∈ l, Disjoint s t) → Disjoint s (l.foldr (· ∪ ·) ∅)
  | [], _ => disjoint_empty_right _
  | x :: _, h =>
      disjoint_union_right.mpr ⟨h x List.mem_cons_self,
        disjoint_foldr_union fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- Cardinality of a folded union of pairwise-disjoint finite sets equals the sum of their
cardinalities. -/
theorem card_foldr_union_of_pairwise {α : Type*} [DecidableEq α] :
    ∀ {l : List (Finset α)}, l.Pairwise Disjoint →
      #(l.foldr (· ∪ ·) ∅) = (l.map Finset.card).sum
  | [], _ => by simp
  | x :: xs, hpw => by
      obtain ⟨hrel, htl⟩ := List.pairwise_cons.mp hpw
      simp only [List.foldr_cons, List.map_cons, List.sum_cons,
        card_union_of_disjoint (disjoint_foldr_union hrel), card_foldr_union_of_pairwise htl]

/-- A folded union of subsets of `U` stays contained in `U`. -/
theorem foldr_union_subset {α : Type*} [DecidableEq α] {U : Finset α} :
    ∀ {l : List (Finset α)}, (∀ s ∈ l, s ⊆ U) → l.foldr (· ∪ ·) ∅ ⊆ U
  | [], _ => empty_subset _
  | x :: _, h =>
      union_subset (h x List.mem_cons_self)
        (foldr_union_subset fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Any element of a member set `s ∈ l` belongs to the folded union of `l`. -/
private theorem mem_foldr_union_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∈ s) : ∀ {l : List (Finset α)}, s ∈ l → a ∈ l.foldr (· ∪ ·) ∅
  | [], h => by cases h
  | _ :: _, h => by
      rcases List.mem_cons.mp h with rfl | ht
      · exact mem_union_left _ ha
      · exact mem_union_right _ (mem_foldr_union_of_mem ha ht)

/-! ### Sorted Blocks and the 3D Diagonal Antichain -/

/-- A three-set Integer 3SUM subinstance box `(left, mid, right)`. -/
structure IntThreeSumBox where
  /-- First integer set. -/
  left : Finset ℤ
  /-- Second integer set. -/
  mid : Finset ℤ
  /-- Third integer set. -/
  right : Finset ℤ
  deriving DecidableEq

/-- All zero-sum triples `(a, b, c) ∈ box.left × box.mid × box.right`. -/
@[expose] def IntThreeSumBox.sols (box : IntThreeSumBox) : Finset (ℤ × ℤ × ℤ) :=
  (box.left ×ˢ box.mid ×ˢ box.right).filter fun (a, b, c) => a + b + c = 0

/-- A box has nonempty solution set iff its three sets satisfy `HasThreeSetSolution`. -/
private theorem IntThreeSumBox.sols_nonempty_iff (box : IntThreeSumBox) :
    box.sols.Nonempty ↔ HasThreeSetSolution box.left box.mid box.right := by
  constructor
  · rintro ⟨⟨a, b, c⟩, h⟩
    obtain ⟨hmem, hsum⟩ := mem_filter.mp h
    obtain ⟨ha, hbc⟩ := mem_product.mp hmem
    obtain ⟨hb, hc⟩ := mem_product.mp hbc
    exact ⟨a, ha, b, hb, c, hc, hsum⟩
  · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    exact ⟨(a, b, c), mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, hc⟩⟩, hsum⟩⟩

/-- The `i`-th consecutive sorted block of size at most `blkSize` from `S : Finset ℤ`. -/
@[expose] def sortedBlock (S : Finset ℤ) (blkSize i : ℕ) : Finset ℤ :=
  (((S.sort (· ≤ ·)).drop (i * blkSize)).take blkSize).toFinset

/-- Every sorted block is a subset of `S`. -/
private theorem sortedBlock_subset (S : Finset ℤ) (blkSize i : ℕ) :
    sortedBlock S blkSize i ⊆ S := by
  intro x hx
  have h1 := List.mem_toFinset.mp hx
  have h2 := List.mem_of_mem_drop (List.mem_of_mem_take h1)
  exact (Finset.mem_sort (· ≤ ·)).mp h2

/-- Every sorted block has cardinality at most `blkSize`. -/
private theorem card_sortedBlock_le (S : Finset ℤ) (blkSize i : ℕ) :
    #(sortedBlock S blkSize i) ≤ blkSize := by
  unfold sortedBlock
  exact (List.toFinset_card_le _).trans (by simp [List.length_take])

/-- Elements of an earlier sorted block are strictly smaller than elements of a later block. -/
private theorem sortedBlock_lt_of_lt {S : Finset ℤ} {blkSize i₁ i₂ : ℕ} (hi : i₁ < i₂)
    {x y : ℤ} (hx : x ∈ sortedBlock S blkSize i₁) (hy : y ∈ sortedBlock S blkSize i₂) :
    x < y := by
  set L := S.sort (· ≤ ·)
  change x ∈ ((L.drop (i₁ * blkSize)).take blkSize).toFinset at hx
  change y ∈ ((L.drop (i₂ * blkSize)).take blkSize).toFinset at hy
  have hsort : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : L.Nodup := S.sort_nodup (· ≤ ·)
  obtain ⟨p, hp_lt, hp_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
  obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
  rw [List.length_take, List.length_drop] at hp_lt hq_lt
  rw [List.getElem_take, List.getElem_drop] at hp_eq hq_eq
  have hp_b : p < blkSize := lt_of_lt_of_le hp_lt (min_le_left _ _)
  have hp_len : i₁ * blkSize + p < L.length := by
    have := lt_of_lt_of_le hp_lt (min_le_right _ _)
    omega
  have hq_len : i₂ * blkSize + q < L.length := by
    have := lt_of_lt_of_le hq_lt (min_le_right _ _)
    omega
  have hidx_lt : i₁ * blkSize + p < i₂ * blkSize + q := by
    have hmul : (i₁ + 1) * blkSize ≤ i₂ * blkSize := Nat.mul_le_mul_right blkSize hi
    rw [add_mul, one_mul] at hmul
    omega
  have hle : L[i₁ * blkSize + p]'hp_len ≤ L[i₂ * blkSize + q]'hq_len :=
    List.pairwise_iff_getElem.mp hsort _ _ hp_len hq_len hidx_lt
  have hne : L[i₁ * blkSize + p]'hp_len ≠ L[i₂ * blkSize + q]'hq_len := fun heq => by
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  rw [← hp_eq, ← hq_eq]
  exact lt_of_le_of_ne hle hne

/-- Distinct sorted blocks of the same set are disjoint. -/
private theorem sortedBlock_disjoint {S : Finset ℤ} {blkSize i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) :
    Disjoint (sortedBlock S blkSize i₁) (sortedBlock S blkSize i₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (sortedBlock_lt_of_lt hlt hx₁ hx₂).ne rfl
  · exact (sortedBlock_lt_of_lt hgt hx₂ hx₁).ne rfl

/-- When `#S ≤ k * blkSize` and `1 ≤ blkSize`, every element of `S` lies in some sorted block
`i : Fin k`. -/
private theorem exists_sortedBlock_of_mem {S : Finset ℤ} {k blkSize : ℕ} (hblk : 1 ≤ blkSize)
    (hS : #S ≤ k * blkSize) {x : ℤ} (hx : x ∈ S) :
    ∃ i : Fin k, x ∈ sortedBlock S blkSize i.val := by
  set L := S.sort (· ≤ ·)
  have hxL : x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hx
  have hidx_lt : L.idxOf x < L.length := List.idxOf_lt_length_iff.mpr hxL
  have hlen : L.length = #S := Finset.length_sort (· ≤ ·)
  have hq_lt : L.idxOf x / blkSize < k :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  refine ⟨⟨L.idxOf x / blkSize, hq_lt⟩, List.mem_toFinset.mpr ?_⟩
  have hrem_lt :
      L.idxOf x % blkSize < ((L.drop (L.idxOf x / blkSize * blkSize)).take blkSize).length := by
    rw [List.length_take, List.length_drop]
    have hdiv := Nat.div_add_mod (L.idxOf x) blkSize
    have hmod := Nat.mod_lt (L.idxOf x) (by omega : 0 < blkSize)
    rw [mul_comm] at hdiv
    exact lt_min hmod (by omega)
  have hget : ((L.drop (L.idxOf x / blkSize * blkSize)).take blkSize)[L.idxOf x % blkSize]'hrem_lt =
      x := by
    rw [List.getElem_take, List.getElem_drop]
    have hdiv : L.idxOf x / blkSize * blkSize + L.idxOf x % blkSize = L.idxOf x := by
      rw [mul_comm]
      exact Nat.div_add_mod (L.idxOf x) blkSize
    simp only [hdiv, List.getElem_idxOf]
  change x ∈ (L.drop (L.idxOf x / blkSize * blkSize)).take blkSize
  exact List.mem_iff_getElem.mpr ⟨L.idxOf x % blkSize, hrem_lt, hget⟩

/-- Feasible block triples `(i, j, ℓ)` whose block min-sums are `≤ 0` and max-sums are `≥ 0`
([FischerPolakSchmidt2026], Lemma 5.2, p. 25). -/
@[expose] def feasibleBlockTriples (A B C : Finset ℤ) (k blkSize : ℕ) :
    Finset (Fin k × Fin k × Fin k) :=
  Finset.univ.filter fun (i, j, ℓ) =>
    ∃ (hA : (sortedBlock A blkSize i.val).Nonempty)
      (hB : (sortedBlock B blkSize j.val).Nonempty)
      (hC : (sortedBlock C blkSize ℓ.val).Nonempty),
      (sortedBlock A blkSize i.val).min' hA + (sortedBlock B blkSize j.val).min' hB +
        (sortedBlock C blkSize ℓ.val).min' hC ≤ 0 ∧
      0 ≤ (sortedBlock A blkSize i.val).max' hA + (sortedBlock B blkSize j.val).max' hB +
        (sortedBlock C blkSize ℓ.val).max' hC

/-- **3D diagonal antichain bound** ([FischerPolakSchmidt2026], Lemma 5.2, p. 25):
at most `3 * k ^ 2` block triples `(i, j, ℓ) ∈ (Fin k) ^ 3` are feasible. -/
theorem card_feasibleBlockTriples_le (A B C : Finset ℤ) (k blkSize : ℕ) :
    #(feasibleBlockTriples A B C k blkSize) ≤ 3 * k ^ 2 := by
  let proj (t : Fin k × Fin k × Fin k) : Fin k × Fin k × Fin k :=
    let m := min t.1.val (min t.2.1.val t.2.2.val)
    (⟨t.1.val - m, by omega⟩, ⟨t.2.1.val - m, by omega⟩, ⟨t.2.2.val - m, by omega⟩)
  set Faces := (Finset.univ : Finset (Fin k × Fin k × Fin k)).filter fun (i, j, ℓ) =>
    i.val = 0 ∨ j.val = 0 ∨ ℓ.val = 0
  have hmaps : ∀ t ∈ feasibleBlockTriples A B C k blkSize, proj t ∈ Faces := fun t _ => by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    dsimp only [proj]
    omega
  have hinj : Set.InjOn proj (feasibleBlockTriples A B C k blkSize) := by
    rintro ⟨i₁, j₁, l₁⟩ h₁ ⟨i₂, j₂, l₂⟩ h₂ heq
    simp only [proj, Prod.mk.injEq, Fin.mk.injEq] at heq
    set m₁ := min i₁.val (min j₁.val l₁.val)
    set m₂ := min i₂.val (min j₂.val l₂.val)
    obtain ⟨h1e, h2e, h3e⟩ :
        i₁.val - m₁ = i₂.val - m₂ ∧ j₁.val - m₁ = j₂.val - m₂ ∧ l₁.val - m₁ = l₂.val - m₂ := heq
    have contra : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : Fin k),
        a₁.val < a₂.val → b₁.val < b₂.val → c₁.val < c₂.val →
        (a₁, b₁, c₁) ∈ feasibleBlockTriples A B C k blkSize →
        (a₂, b₂, c₂) ∈ feasibleBlockTriples A B C k blkSize → False := by
      intro a₁ b₁ c₁ a₂ b₂ c₂ ha hb hc hfa hfb
      obtain ⟨hA1, hB1, hC1, -, hmax1⟩ := (mem_filter.mp hfa).2
      obtain ⟨hA2, hB2, hC2, hmin2, -⟩ := (mem_filter.mp hfb).2
      have h1 := sortedBlock_lt_of_lt ha (max'_mem _ hA1) (min'_mem _ hA2)
      have h2 := sortedBlock_lt_of_lt hb (max'_mem _ hB1) (min'_mem _ hB2)
      have h3 := sortedBlock_lt_of_lt hc (max'_mem _ hC1) (min'_mem _ hC2)
      omega
    have hm1 : m₁ ≤ i₁.val ∧ m₁ ≤ j₁.val ∧ m₁ ≤ l₁.val :=
      ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    have hm2 : m₂ ≤ i₂.val ∧ m₂ ≤ j₂.val ∧ m₂ ≤ l₂.val :=
      ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    rcases lt_trichotomy m₁ m₂ with hlt | hmeq | hgt
    · exact False.elim (contra i₁ j₁ l₁ i₂ j₂ l₂ (by omega) (by omega) (by omega) h₁ h₂)
    · have hi : i₁.val = i₂.val := by omega
      have hj : j₁.val = j₂.val := by omega
      have hl : l₁.val = l₂.val := by omega
      exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hj) (Fin.ext hl))
    · exact False.elim (contra i₂ j₂ l₂ i₁ j₁ l₁ (by omega) (by omega) (by omega) h₂ h₁)
  have hFaces : #Faces ≤ 3 * k ^ 2 := by
    set F1 := (Finset.univ : Finset (Fin k × Fin k × Fin k)).filter fun (i, _, _) => i.val = 0
    set F2 := (Finset.univ : Finset (Fin k × Fin k × Fin k)).filter fun (_, j, _) => j.val = 0
    set F3 := (Finset.univ : Finset (Fin k × Fin k × Fin k)).filter fun (_, _, ℓ) => ℓ.val = 0
    have hsub : Faces ⊆ F1 ∪ F2 ∪ F3 := fun ⟨i, j, ℓ⟩ h => by
      rcases (mem_filter.mp h).2 with h1 | h2 | h3
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h3⟩)
    have hF1 : #F1 ≤ k ^ 2 := by
      refine (Finset.card_le_card_of_injOn (fun t => (t.2.1, t.2.2))
        (fun _ _ => mem_univ _) ?_).trans (by simp [sq])
      rintro ⟨i₁, j₁, l₁⟩ h₁ ⟨i₂, j₂, l₂⟩ h₂ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm))
        (Prod.ext h.1 h.2)
    have hF2 : #F2 ≤ k ^ 2 := by
      refine (Finset.card_le_card_of_injOn (fun t => (t.1, t.2.2))
        (fun _ _ => mem_univ _) ?_).trans (by simp [sq])
      rintro ⟨i₁, j₁, l₁⟩ h₁ ⟨i₂, j₂, l₂⟩ h₂ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1
        (Prod.ext (Fin.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)) h.2)
    have hF3 : #F3 ≤ k ^ 2 := by
      refine (Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1))
        (fun _ _ => mem_univ _) ?_).trans (by simp [sq])
      rintro ⟨i₁, j₁, l₁⟩ h₁ ⟨i₂, j₂, l₂⟩ h₂ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1
        (Prod.ext h.2 (Fin.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)))
    have hu : #Faces ≤ #F1 + #F2 + #F3 := by finset_card
    omega
  exact (Finset.card_le_card_of_injOn proj hmaps hinj).trans hFaces

/-! ### Binary Halving Rounds -/

/-- Split a finite integer set `X` into two disjoint sorted halves of size `≤ (#X + 1) / 2`. -/
@[expose] def halveIntSet (X : Finset ℤ) : Finset ℤ × Finset ℤ :=
  let L := X.sort (· ≤ ·)
  ((L.take (#X / 2)).toFinset, (L.drop (#X / 2)).toFinset)

/-- `halveIntSet X` partitions `X` into two disjoint subsets of size at most `(#X + 1) / 2`. -/
private theorem halveIntSet_spec (X : Finset ℤ) :
    Disjoint (halveIntSet X).1 (halveIntSet X).2 ∧
    (halveIntSet X).1 ∪ (halveIntSet X).2 = X ∧
    #(halveIntSet X).1 ≤ (#X + 1) / 2 ∧
    #(halveIntSet X).2 ≤ (#X + 1) / 2 := by
  set L := X.sort (· ≤ ·)
  have hlen : L.length = #X := Finset.length_sort (· ≤ ·)
  have hnd : L.Nodup := X.sort_nodup (· ≤ ·)
  have hcat : L.take (#X / 2) ++ L.drop (#X / 2) = L := List.take_append_drop _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := List.mem_toFinset.mp hx1
    have h2 := List.mem_toFinset.mp hx2
    have hnd_app : (L.take (#X / 2) ++ L.drop (#X / 2)).Nodup := by rwa [hcat]
    exact (List.nodup_append.mp hnd_app).2.2 x h1 x h2 rfl
  · ext x
    change x ∈ (L.take (#X / 2)).toFinset ∪ (L.drop (#X / 2)).toFinset ↔ x ∈ X
    rw [mem_union, List.mem_toFinset, List.mem_toFinset, ← List.mem_append, hcat,
      Finset.mem_sort]
  · exact (List.toFinset_card_le _).trans (by rw [List.length_take, hlen]; omega)
  · exact (List.toFinset_card_le _).trans (by rw [List.length_drop, hlen]; omega)

/-- Single-box binary-halving step using a `HasThreeSetSolution` decision oracle. -/
@[expose] def halveBoxStep (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool)
    (b : IntThreeSumBox) : List IntThreeSumBox :=
  if #b.left ≤ 1 then [b]
  else
    let h := halveIntSet b.left
    let b1 : IntThreeSumBox := ⟨h.1, b.mid, b.right⟩
    let b2 : IntThreeSumBox := ⟨h.2, b.mid, b.right⟩
    (if oracle b1.left b1.mid b1.right then [b1] else []) ++
    (if oracle b2.left b2.mid b2.right then [b2] else [])

/-- Single binary-halving round over active boxes using a `HasThreeSetSolution` decision oracle,
returning surviving boxes (truncated to at most `T`) and the number of oracle queries made. -/
@[expose] def halveRound (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool) (T : ℕ)
    (boxes : List IntThreeSumBox) : List IntThreeSumBox × ℕ :=
  let step (b : IntThreeSumBox) : List IntThreeSumBox × ℕ :=
    (halveBoxStep oracle b, if #b.left ≤ 1 then 0 else 2)
  let pairs := boxes.map step
  ((pairs.flatMap Prod.fst).take T, (pairs.map Prod.snd).sum)

/-- Iterate `r` binary-halving rounds and sum all oracle calls. -/
@[expose] def runHalvingRounds (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool) (T : ℕ) :
    ℕ → List IntThreeSumBox → List IntThreeSumBox × ℕ
  | 0, boxes => (boxes, 0)
  | r + 1, boxes =>
    let res1 := halveRound oracle T boxes
    let res2 := runHalvingRounds oracle T r res1.1
    (res2.1, res1.2 + res2.2)

/-- Invariant carried across binary-halving rounds in Lemma 5.2. -/
@[expose] def BoxListInv (totalSols : Finset (ℤ × ℤ × ℤ)) (T width blkSize : ℕ)
    (boxes : List IntThreeSumBox) : Prop :=
  boxes.length ≤ T ∧
  boxes.Pairwise (fun b₁ b₂ => Disjoint b₁.sols b₂.sols) ∧
  (∀ b ∈ boxes, b.sols ⊆ totalSols ∧ b.sols.Nonempty ∧
    #b.left ≤ width ∧ #b.mid ≤ blkSize ∧ #b.right ≤ blkSize) ∧
  min T #totalSols ≤ (boxes.map fun b => #b.sols).sum

/-- Specification of a single-box binary-halving step `halveBoxStep`: preserves pairwise
disjointness, halves the left-set width, keeps only nonempty boxes, and conserves total
solution count. -/
theorem halveBoxStep_spec {oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool}
    (horacle : ∀ X Y Z, oracle X Y Z = true ↔ HasThreeSetSolution X Y Z)
    {width blkSize : ℕ} {b : IntThreeSumBox} (hne : b.sols.Nonempty)
    (hlw : #b.left ≤ width) (hmw : #b.mid ≤ blkSize) (hrw : #b.right ≤ blkSize) :
    (halveBoxStep oracle b).Pairwise (fun u v => Disjoint u.sols v.sols) ∧
    (∀ u ∈ halveBoxStep oracle b, u.sols ⊆ b.sols ∧ u.sols.Nonempty ∧
      #u.left ≤ (width + 1) / 2 ∧ #u.mid ≤ blkSize ∧ #u.right ≤ blkSize) ∧
    ((halveBoxStep oracle b).map fun u => #u.sols).sum = #b.sols := by
  unfold halveBoxStep
  split_ifs with h1
  · refine ⟨List.pairwise_singleton _ _, ?_, by simp⟩
    intro u hu
    rw [List.mem_singleton.mp hu]
    exact ⟨Subset.rfl, hne, by omega, hmw, hrw⟩
  · obtain ⟨hdj, hun, hc1, hc2⟩ := halveIntSet_spec b.left
    set b1 : IntThreeSumBox := ⟨(halveIntSet b.left).1, b.mid, b.right⟩
    set b2 : IntThreeSumBox := ⟨(halveIntSet b.left).2, b.mid, b.right⟩
    have hsol_dj : Disjoint b1.sols b2.sols := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y, z⟩ h1' h2'
      exact Finset.disjoint_left.mp hdj
        (mem_product.mp (mem_filter.mp h1').1).1 (mem_product.mp (mem_filter.mp h2').1).1
    have hsol_un : b1.sols ∪ b2.sols = b.sols := by
      ext ⟨x, y, z⟩
      simp only [IntThreeSumBox.sols, mem_union, mem_filter, mem_product, b1, b2]
      have hx : x ∈ (halveIntSet b.left).1 ∨ x ∈ (halveIntSet b.left).2 ↔ x ∈ b.left := by
        rw [← mem_union, hun]
      tauto
    have hcard_sum : #b1.sols + #b2.sols = #b.sols := by
      rw [← card_union_of_disjoint hsol_dj, hsol_un]
    have ho : ∀ u : IntThreeSumBox, oracle u.left u.mid u.right = false → #u.sols = 0 :=
      fun u hf => by
        rw [card_eq_zero, ← not_nonempty_iff_eq_empty, IntThreeSumBox.sols_nonempty_iff,
          ← horacle, hf]
        decide
    have hok : ∀ u : IntThreeSumBox, u.sols ⊆ b.sols → #u.left ≤ (#b.left + 1) / 2 →
        u.mid = b.mid → u.right = b.right → oracle u.left u.mid u.right = true →
        u.sols ⊆ b.sols ∧ u.sols.Nonempty ∧
          #u.left ≤ (width + 1) / 2 ∧ #u.mid ≤ blkSize ∧ #u.right ≤ blkSize :=
      fun u hsub hcl hm hr hor =>
        ⟨hsub, (IntThreeSumBox.sols_nonempty_iff _).mpr ((horacle _ _ _).mp hor),
          hcl.trans (Nat.div_le_div_right (by omega)), hm ▸ hmw, hr ▸ hrw⟩
    change ((if oracle b1.left b1.mid b1.right then [b1] else []) ++
        (if oracle b2.left b2.mid b2.right then [b2] else [])).Pairwise
          (fun u v => Disjoint u.sols v.sols) ∧
      (∀ u ∈ (if oracle b1.left b1.mid b1.right then [b1] else []) ++
          (if oracle b2.left b2.mid b2.right then [b2] else []),
        u.sols ⊆ b.sols ∧ u.sols.Nonempty ∧
          #u.left ≤ (width + 1) / 2 ∧ #u.mid ≤ blkSize ∧ #u.right ≤ blkSize) ∧
      (((if oracle b1.left b1.mid b1.right then [b1] else []) ++
        (if oracle b2.left b2.mid b2.right then [b2] else [])).map fun u => #u.sols).sum = #b.sols
    cases h1b : oracle b1.left b1.mid b1.right <;> cases h2b : oracle b2.left b2.mid b2.right
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.map_nil, List.sum_nil]
      exact ⟨List.Pairwise.nil, fun _ h => by simp at h,
        by rw [← hcard_sum, ho b1 h1b, ho b2 h2b, add_zero]⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      refine ⟨List.pairwise_singleton _ _, fun u hu => ?_,
        by rw [← hcard_sum, ho b1 h1b, zero_add]⟩
      rw [List.mem_singleton.mp hu]
      exact hok b2 (hsol_un ▸ subset_union_right) hc2 rfl rfl h2b
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      refine ⟨List.pairwise_singleton _ _, fun u hu => ?_,
        by rw [← hcard_sum, ho b2 h2b, add_zero]⟩
      rw [List.mem_singleton.mp hu]
      exact hok b1 (hsol_un ▸ subset_union_left) hc1 rfl rfl h1b
    · simp only [↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      refine ⟨List.pairwise_cons.mpr ⟨fun u hu => by rw [List.mem_singleton.mp hu]; exact hsol_dj,
        List.pairwise_singleton _ _⟩, fun u hu => ?_, hcard_sum⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hok b1 (hsol_un ▸ subset_union_left) hc1 rfl rfl h1b
      · rw [List.mem_singleton.mp hu']
        exact hok b2 (hsol_un ▸ subset_union_right) hc2 rfl rfl h2b

/-- One binary-halving round `halveRound` preserves `BoxListInv` (halving the left-set width to
`(width + 1) / 2`) while making at most `2 * T` oracle calls. -/
theorem halveRound_preserves {oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool}
    (horacle : ∀ X Y Z, oracle X Y Z = true ↔ HasThreeSetSolution X Y Z)
    {totalSols : Finset (ℤ × ℤ × ℤ)} {T width blkSize : ℕ}
    {boxes : List IntThreeSumBox} (hinv : BoxListInv totalSols T width blkSize boxes) :
    BoxListInv totalSols T ((width + 1) / 2) blkSize (halveRound oracle T boxes).1 ∧
    (halveRound oracle T boxes).2 ≤ 2 * T := by
  obtain ⟨hlen, hpw, hall, hsum_ge⟩ := hinv
  have hstep_props := fun b hb => halveBoxStep_spec horacle
    (hall b hb).2.1 (hall b hb).2.2.1 (hall b hb).2.2.2.1 (hall b hb).2.2.2.2
  set flat := boxes.flatMap (halveBoxStep oracle)
  have hflat_eq : (halveRound oracle T boxes).1 = flat.take T := by
    unfold halveRound
    dsimp only
    rw [List.flatMap_map]
  have hflat_all : ∀ u ∈ flat, u.sols ⊆ totalSols ∧ u.sols.Nonempty ∧
      #u.left ≤ (width + 1) / 2 ∧ #u.mid ≤ blkSize ∧ #u.right ≤ blkSize := by
    intro u hu
    obtain ⟨b, hb, hub⟩ := List.mem_flatMap.mp hu
    obtain ⟨hsub, hne, h1, h2, h3⟩ := (hstep_props b hb).2.1 u hub
    exact ⟨hsub.trans (hall b hb).1, hne, h1, h2, h3⟩
  have hflat_pw : flat.Pairwise (fun u v => Disjoint u.sols v.sols) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun b hb => (hstep_props b hb).1, List.Pairwise.imp_of_mem ?_ hpw⟩
    intro b₁ b₂ hb₁ hb₂ hdj u hu v hv
    exact Disjoint.mono ((hstep_props b₁ hb₁).2.1 u hu).1 ((hstep_props b₂ hb₂).2.1 v hv).1 hdj
  have hflat_sum : (flat.map fun u => #u.sols).sum = (boxes.map fun b => #b.sols).sum := by
    rw [list_sum_map_flatMap]
    congr 1
    exact List.map_congr_left fun b hb => (hstep_props b hb).2.2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hflat_eq, List.length_take]
    exact min_le_left _ _
  · rw [hflat_eq]
    exact hflat_pw.sublist (List.take_sublist _ _)
  · intro u hu
    rw [hflat_eq] at hu
    exact hflat_all u (List.mem_of_mem_take hu)
  · rw [hflat_eq]
    by_cases hfl : flat.length ≤ T
    · rw [List.take_of_length_le hfl, hflat_sum]
      exact hsum_ge
    · have hlen_t : (flat.take T).length = T := by
        rw [List.length_take]
        omega
      have hge1 : ∀ x ∈ (flat.take T).map fun u => #u.sols, 1 ≤ x := fun x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        exact card_pos.mpr (hflat_all u (List.mem_of_mem_take hu)).2.1
      have hsum_t := List.length_le_sum_of_one_le _ hge1
      rw [List.length_map, hlen_t] at hsum_t
      exact (min_le_left T #totalSols).trans hsum_t
  · unfold halveRound
    dsimp only
    rw [List.map_map]
    have hle2 : ∀ x ∈ boxes.map (fun b => if #b.left ≤ 1 then 0 else 2), x ≤ 2 := by
      intro x hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      split_ifs <;> omega
    have hsum_le : (boxes.map (fun b => if #b.left ≤ 1 then 0 else 2)).sum ≤ 2 * boxes.length := by
      simpa only [List.length_map, smul_eq_mul, mul_comm] using List.sum_le_length_nsmul _ 2 hle2
    exact hsum_le.trans (Nat.mul_le_mul_left 2 hlen)

/-- Iterating `r` binary-halving rounds shrinks the width to `(width + 2 ^ r - 1) / 2 ^ r`
using at most `2 * T * r` oracle queries. -/
theorem runHalvingRounds_preserves {oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool}
    (horacle : ∀ X Y Z, oracle X Y Z = true ↔ HasThreeSetSolution X Y Z)
    {totalSols : Finset (ℤ × ℤ × ℤ)} {T blkSize : ℕ} :
    ∀ (r width : ℕ) (boxes : List IntThreeSumBox),
      BoxListInv totalSols T width blkSize boxes →
      BoxListInv totalSols T ((width + 2 ^ r - 1) / 2 ^ r) blkSize
        (runHalvingRounds oracle T r boxes).1 ∧
      (runHalvingRounds oracle T r boxes).2 ≤ 2 * T * r := by
  intro r
  induction r with
  | zero =>
    intro width boxes hinv
    refine ⟨?_, by simp [runHalvingRounds]⟩
    simpa only [pow_zero, Nat.add_sub_cancel, Nat.div_one, runHalvingRounds] using hinv
  | succ r ih =>
    intro width boxes hinv
    obtain ⟨h1, hc1⟩ := halveRound_preserves horacle hinv
    obtain ⟨h2, hc2⟩ := ih ((width + 1) / 2) _ h1
    have hdiv_eq : ((width + 1) / 2 + 2 ^ r - 1) / 2 ^ r =
        (width + 2 ^ (r + 1) - 1) / 2 ^ (r + 1) := by
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hnum : (width + 1) / 2 + 2 ^ r - 1 = (width + 2 * 2 ^ r - 1) / 2 := by omega
      rw [hnum, Nat.div_div_eq_div_mul, pow_succ, mul_comm 2 (2 ^ r)]
    rw [hdiv_eq] at h2
    refine ⟨h2, ?_⟩
    simp only [runHalvingRounds]
    have hmul : 2 * T * (r + 1) = 2 * T + 2 * T * r := by ring
    omega

/-- Initial feasible-block cover for Lemma 5.2: filtering `feasibleBlockTriples` through the
decision oracle yields a pairwise-disjoint list of nonempty boxes of size `≤ blkSize` covering all
zero-sum triples in `A × B × C`. -/
private theorem feasibleBoxes_cover_spec (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool)
    (horacle : ∀ X Y Z, oracle X Y Z = true ↔ HasThreeSetSolution X Y Z)
    {k blkSize : ℕ} (hblk : 1 ≤ blkSize) {A B C : Finset ℤ}
    (hA : #A ≤ k * blkSize) (hB : #B ≤ k * blkSize) (hC : #C ≤ k * blkSize) :
    let feas := feasibleBlockTriples A B C k blkSize
    let totalSols := (A ×ˢ B ×ˢ C).filter fun (a, b, c) => a + b + c = 0
    let initList : List IntThreeSumBox :=
      (feas.toList.map fun (i, j, ℓ) =>
        ⟨sortedBlock A blkSize i.val, sortedBlock B blkSize j.val, sortedBlock C blkSize ℓ.val⟩)
        |>.filter fun b => oracle b.left b.mid b.right
    initList.Pairwise (fun b₁ b₂ => Disjoint b₁.sols b₂.sols) ∧
    (∀ b ∈ initList, b.sols ⊆ totalSols ∧ b.sols.Nonempty ∧
      #b.left ≤ blkSize ∧ #b.mid ≤ blkSize ∧ #b.right ≤ blkSize) ∧
    #totalSols ≤ (initList.map fun b => #b.sols).sum := by
  classical
  dsimp only
  set feas := feasibleBlockTriples A B C k blkSize
  set totalSols := (A ×ˢ B ×ˢ C).filter fun (a, b, c) => a + b + c = 0
  set initList : List IntThreeSumBox :=
    (feas.toList.map fun (i, j, ℓ) =>
      ⟨sortedBlock A blkSize i.val, sortedBlock B blkSize j.val, sortedBlock C blkSize ℓ.val⟩)
      |>.filter fun b => oracle b.left b.mid b.right
  have hinit_all : ∀ b ∈ initList, b.sols ⊆ totalSols ∧ b.sols.Nonempty ∧
      #b.left ≤ blkSize ∧ #b.mid ≤ blkSize ∧ #b.right ≤ blkSize := by
    intro b hb
    obtain ⟨hmem, hor⟩ := List.mem_filter.mp hb
    obtain ⟨⟨i, j, ℓ⟩, _, rfl⟩ := List.mem_map.mp hmem
    refine ⟨?_, (IntThreeSumBox.sols_nonempty_iff _).mpr ((horacle _ _ _).mp hor),
      card_sortedBlock_le _ _ _, card_sortedBlock_le _ _ _, card_sortedBlock_le _ _ _⟩
    rintro ⟨a, b', c⟩ hs
    obtain ⟨hp, hsum⟩ := mem_filter.mp hs
    obtain ⟨ha, hbc⟩ := mem_product.mp hp
    obtain ⟨hb', hc⟩ := mem_product.mp hbc
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sortedBlock_subset _ _ _ ha,
      mem_product.mpr ⟨sortedBlock_subset _ _ _ hb', sortedBlock_subset _ _ _ hc⟩⟩, hsum⟩
  have hinit_pw : initList.Pairwise (fun b₁ b₂ => Disjoint b₁.sols b₂.sols) := by
    refine List.Pairwise.filter _ (List.pairwise_map.mpr
      (List.Pairwise.imp ?_ (Finset.nodup_toList feas)))
    rintro ⟨i₁, j₁, l₁⟩ ⟨i₂, j₂, l₂⟩ hne
    rw [Finset.disjoint_left]
    rintro ⟨a, b', c⟩ h1 h2
    have h1p := mem_product.mp (mem_filter.mp h1).1
    have h2p := mem_product.mp (mem_filter.mp h2).1
    have hi : i₁ = i₂ := by
      by_contra h
      exact Finset.disjoint_left.mp (sortedBlock_disjoint (Fin.val_ne_of_ne h)) h1p.1 h2p.1
    have hj : j₁ = j₂ := by
      by_contra h
      exact Finset.disjoint_left.mp (sortedBlock_disjoint (Fin.val_ne_of_ne h))
        (mem_product.mp h1p.2).1 (mem_product.mp h2p.2).1
    have hl : l₁ = l₂ := by
      by_contra h
      exact Finset.disjoint_left.mp (sortedBlock_disjoint (Fin.val_ne_of_ne h))
        (mem_product.mp h1p.2).2 (mem_product.mp h2p.2).2
    exact hne (by rw [hi, hj, hl])
  have hcov : totalSols ⊆ (initList.map IntThreeSumBox.sols).foldr (· ∪ ·) ∅ := by
    rintro ⟨a, b', c⟩ hs
    obtain ⟨hp, hsum⟩ := mem_filter.mp hs
    obtain ⟨ha, hbc⟩ := mem_product.mp hp
    obtain ⟨hb', hc⟩ := mem_product.mp hbc
    obtain ⟨i, hi⟩ := exists_sortedBlock_of_mem hblk hA ha
    obtain ⟨j, hj⟩ := exists_sortedBlock_of_mem hblk hB hb'
    obtain ⟨ℓ, hℓ⟩ := exists_sortedBlock_of_mem hblk hC hc
    have hfeas : (i, j, ℓ) ∈ feas := by
      refine mem_filter.mpr ⟨mem_univ _, ⟨a, hi⟩, ⟨b', hj⟩, ⟨c, hℓ⟩, ?_, ?_⟩
      · have h1 := min'_le _ a hi
        have h2 := min'_le _ b' hj
        have h3 := min'_le _ c hℓ
        omega
      · have h1 := le_max' _ a hi
        have h2 := le_max' _ b' hj
        have h3 := le_max' _ c hℓ
        omega
    let box : IntThreeSumBox := ⟨sortedBlock A blkSize i.val, sortedBlock B blkSize j.val,
      sortedBlock C blkSize ℓ.val⟩
    have hmem_box : (a, b', c) ∈ box.sols :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hj, hℓ⟩⟩, hsum⟩
    have hbox_in : box ∈ initList := List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨(i, j, ℓ), Finset.mem_toList.mpr hfeas, rfl⟩,
        (horacle _ _ _).mpr ((IntThreeSumBox.sols_nonempty_iff _).mp ⟨_, hmem_box⟩)⟩
    exact mem_foldr_union_of_mem hmem_box (List.mem_map_of_mem hbox_in)
  have hinit_sum : #totalSols ≤ (initList.map fun b => #b.sols).sum := by
    have hc := card_foldr_union_of_pairwise (List.pairwise_map.mpr hinit_pw)
    rw [List.map_map] at hc
    exact (card_le_card hcov).trans_eq hc
  exact ⟨hinit_pw, hinit_all, hinit_sum⟩

/-- **Listing-to-Decision Reduction for Integer 3SUM** ([FischerPolakSchmidt2026], Lemma 5.2,
p. 25): given `A, B, C : Finset ℤ` of size `≤ n`, listing target `T`, and a canonical
`HasThreeSetSolution` decision oracle, lists at least `min T #solutions` valid triples using
at most `3 * (Nat.sqrt T + 1) ^ 2 + 2 * T * Nat.clog 2 blkSize` oracle queries, every query on
sets of size `≤ blkSize = (n + k - 1) / k + 1`. -/
theorem listing_to_decision_spec (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool)
    (horacle : ∀ X Y Z, oracle X Y Z = true ↔ HasThreeSetSolution X Y Z)
    {n T : ℕ} {A B C : Finset ℤ} (hA : #A ≤ n) (hB : #B ≤ n) (hC : #C ≤ n) :
    let k := Nat.sqrt T + 1
    let blkSize := (n + k - 1) / k + 1
    let totalSols := (A ×ˢ B ×ˢ C).filter fun (a, b, c) => a + b + c = 0
    ∃ (out : Finset (ℤ × ℤ × ℤ)) (calls : ℕ),
      out ⊆ totalSols ∧
      min T #totalSols ≤ #out ∧
      calls ≤ 3 * k ^ 2 + 2 * T * Nat.clog 2 blkSize := by
  classical
  set k := Nat.sqrt T + 1
  set blkSize := (n + k - 1) / k + 1
  set totalSols := (A ×ˢ B ×ˢ C).filter fun (a, b, c) => a + b + c = 0
  have hblk_pos : 1 ≤ blkSize := Nat.succ_le_succ (Nat.zero_le _)
  have hn_le : n ≤ k * blkSize := by
    have h1 := Nat.div_add_mod (n + k - 1) k
    have h2 := Nat.mod_lt (n + k - 1) (by omega : 0 < k)
    dsimp only [blkSize]
    rw [mul_add, mul_one]
    omega
  set feas := feasibleBlockTriples A B C k blkSize
  set initList : List IntThreeSumBox :=
    (feas.toList.map fun (i, j, ℓ) =>
      ⟨sortedBlock A blkSize i.val, sortedBlock B blkSize j.val, sortedBlock C blkSize ℓ.val⟩)
      |>.filter fun b => oracle b.left b.mid b.right
  obtain ⟨hinit_pw, hinit_all, hinit_sum⟩ :=
    feasibleBoxes_cover_spec oracle horacle hblk_pos (hA.trans hn_le) (hB.trans hn_le)
      (hC.trans hn_le)
  set startBoxes := initList.take T
  have hstart_inv : BoxListInv totalSols T blkSize blkSize startBoxes := by
    refine ⟨by rw [List.length_take]; exact min_le_left _ _,
      hinit_pw.sublist (List.take_sublist _ _),
      fun b hb => hinit_all b (List.mem_of_mem_take hb), ?_⟩
    by_cases hl : initList.length ≤ T
    · rw [show startBoxes = initList from List.take_of_length_le hl]
      exact (min_le_right T #totalSols).trans hinit_sum
    · have hlen_t : startBoxes.length = T := by
        rw [List.length_take]
        omega
      have hge1 : ∀ x ∈ startBoxes.map fun u => #u.sols, 1 ≤ x := fun x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        exact card_pos.mpr (hinit_all u (List.mem_of_mem_take hu)).2.1
      have hT_le := List.length_le_sum_of_one_le _ hge1
      rw [List.length_map, hlen_t] at hT_le
      exact (min_le_left T #totalSols).trans hT_le
  obtain ⟨hfin_inv, hcalls_le⟩ :=
    runHalvingRounds_preserves horacle (Nat.clog 2 blkSize) blkSize startBoxes hstart_inv
  set finalBoxes := (runHalvingRounds oracle T (Nat.clog 2 blkSize) startBoxes).1
  refine ⟨(finalBoxes.map IntThreeSumBox.sols).foldr (· ∪ ·) ∅,
    #feas + (runHalvingRounds oracle T (Nat.clog 2 blkSize) startBoxes).2, ?_, ?_, ?_⟩
  · exact foldr_union_subset fun s hs => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
      exact (hfin_inv.2.2.1 b hb).1
  · rw [card_foldr_union_of_pairwise (List.pairwise_map.mpr hfin_inv.2.1), List.map_map]
    exact hfin_inv.2.2.2
  · exact Nat.add_le_add (card_feasibleBlockTriples_le A B C k blkSize) hcalls_le

/-- Exact real-exponent identity for Lemma 5.2:
`T * (n / √T) ^ (2 - ε) = n ^ (2 - ε) * T ^ (ε / 2)`. -/
theorem listing_to_decision_exponent {n T ε : ℝ} (hn : 0 < n) (hT : 0 < T) :
    T * (n / Real.sqrt T) ^ (2 - ε) = n ^ (2 - ε) * T ^ (ε / 2) := by
  have hsqrt : Real.sqrt T = T ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow T
  rw [hsqrt, Real.div_rpow hn.le (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le,
    div_eq_mul_inv, ← Real.rpow_neg hT.le]
  calc T * (n ^ (2 - ε) * T ^ (-((1 / 2) * (2 - ε))))
      = n ^ (2 - ε) * (T ^ (1 : ℝ) * T ^ (-((1 / 2) * (2 - ε)))) := by rw [Real.rpow_one]; ring
    _ = n ^ (2 - ε) * T ^ (1 + -((1 / 2) * (2 - ε))) := by rw [← Real.rpow_add hT]
    _ = n ^ (2 - ε) * T ^ (ε / 2) := by congr 2; ring

/-! ### Inline Non-Vacuity Example -/

private example :
    #(feasibleBlockTriples ({1} : Finset ℤ) ({2} : Finset ℤ) ({-3} : Finset ℤ) 2 1) ≤ 12 :=
  card_feasibleBlockTriples_le {1} {2} {-3} 2 1

end Cslib.Algorithms.ThreeSum.RealToInt
