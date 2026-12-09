/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Fin-indexed list counting, sums, and permutation ranks

Bridges between list-based counting, products, sums, and `List.Perm` on `List.ofFn` and finite
index sets over `Fin n`.

## Main results

* `List.countP_range_eq_card_filter_fin`: counting a Boolean predicate over `List.range n` matches
  the filtered cardinality over `Fin n`.
* `List.countP_eq_card_filter_fin_getElem`: counting a Boolean predicate over a list matches the
  filtered cardinality of its `Fin xs.length` indices.
* `List.prod_map_range_eq_fin`, `List.sum_map_range_eq_fin`: list products and sums mapped over
  `List.range n` equal `Fin n` products and sums.
* `List.Perm.ofFn_exists_iff`, `List.Perm.ofFn_card_filter_eq`, `List.Perm.ofFn_existsUnique_iff`:
  permutations of `List.ofFn` preserve existence, filtered counts, and unique existence of indices.
* `List.Perm.ofFn_apply_eq_of_rank`: sorting a `List.ofFn` places any element with a unique key at
  the index equal to its strict-predecessor rank.
-/

public section

open Finset

/-! ### Range and list counting bridges to `Fin` -/

/-- The number of elements in `List.range n` satisfying a Boolean predicate `p` equals the
cardinality of `{j : Fin n | p j = true}`. -/
theorem List.countP_range_eq_card_filter_fin (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = #{j : Fin n | p j = true} := by
  have hrange : List.range n = List.ofFn fun j : Fin n => (j : ℕ) := by
    refine List.ext_getElem (by simp only [List.length_range, List.length_ofFn]) fun i hi _ => ?_
    simp only [List.getElem_range, List.getElem_ofFn]
  rw [hrange, List.countP_ofFn]

/-- The number of elements in `xs` satisfying a Boolean predicate `p` equals the cardinality of the
indices `i : Fin xs.length` with `p xs[i] = true`. -/
theorem List.countP_eq_card_filter_fin_getElem {α : Type*} (xs : List α) (p : α → Bool) :
    xs.countP p = #{i : Fin xs.length | p xs[i] = true} := by
  conv_lhs => rw [← List.ofFn_getElem (xs := xs)]
  exact List.countP_ofFn (f := fun i : Fin xs.length => xs[i]) (p := p)

/-! ### Products and sums over `List.range` -/

/-- The list product of `f` mapped over `List.range n` equals `∏ i : Fin n, f i`. -/
@[to_additive
  /-- The list sum of `f` mapped over `List.range n` equals `∑ i : Fin n, f i`. -/]
theorem List.prod_map_range_eq_fin {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i := by
  have hmap : (List.range n).map f = List.ofFn fun i : Fin n => f i := by
    refine List.ext_getElem
      (by simp only [List.length_map, List.length_range, List.length_ofFn]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [hmap, List.prod_ofFn]

/-! ### Predicate transport and sorted rank under `List.Perm` on `List.ofFn` -/

/-- A permutation between `List.ofFn f` and `List.ofFn g` preserves existence of an index
satisfying `p`. -/
theorem List.Perm.ofFn_exists_iff {α : Type*} {m n : ℕ} {f : Fin m → α} {g : Fin n → α}
    (perm : (List.ofFn f).Perm (List.ofFn g)) (p : α → Prop) :
    (∃ i, p (f i)) ↔ ∃ i, p (g i) := by
  constructor
  · rintro ⟨i, hi⟩
    have hmem : f i ∈ List.ofFn g := perm.mem_iff.mp (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rcases List.mem_ofFn.mp hmem with ⟨j, hj⟩
    exact ⟨j, hj.symm ▸ hi⟩
  · rintro ⟨j, hj⟩
    have hmem : g j ∈ List.ofFn f := perm.mem_iff.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rcases List.mem_ofFn.mp hmem with ⟨i, hi⟩
    exact ⟨i, hi.symm ▸ hj⟩

/-- A permutation between `List.ofFn f` and `List.ofFn g` preserves the count of indices satisfying
a decidable predicate `p`. -/
theorem List.Perm.ofFn_card_filter_eq {α : Type*} {n : ℕ} {f g : Fin n → α}
    (perm : (List.ofFn f).Perm (List.ofFn g)) (p : α → Prop) [DecidablePred p] :
    #{i | p (f i)} = #{i | p (g i)} := by
  have hcount := perm.countP_eq (fun x => decide (p x))
  simpa only [List.countP_ofFn, decide_eq_true_eq] using hcount

/-- A permutation between `List.ofFn f` and `List.ofFn g` preserves unique existence of an index
satisfying `p`. -/
theorem List.Perm.ofFn_existsUnique_iff {α : Type*} {n : ℕ} {f g : Fin n → α}
    (perm : (List.ofFn f).Perm (List.ofFn g)) (p : α → Prop) :
    (∃! i, p (f i)) ↔ ∃! i, p (g i) := by
  classical
  have hcard : #{i | p (f i)} = 1 ↔ #{i | p (g i)} = 1 := by
    rw [perm.ofFn_card_filter_eq p]
  simpa only [Finset.card_eq_one_iff_existsUnique, Finset.mem_filter, Finset.mem_univ,
    true_and] using hcard

private theorem card_filter_lt_of_monotone_unique {α : Type*} [PartialOrder α] [DecidableLT α]
    {n : ℕ} {f : Fin n → α} (sorted : Monotone f) (j : Fin n)
    (unique : ∀ i, f i = f j → i = j) : #{i | f i < f j} = j.val := by
  have hset : Finset.univ.filter (fun i : Fin n => f i < f j) = Finset.Iio j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · intro hlt
      by_contra hnot
      exact (not_lt_of_ge (sorted (le_of_not_gt hnot))) hlt
    · intro hlt
      refine lt_of_le_of_ne (sorted (le_of_lt hlt)) ?_
      intro heq
      exact ne_of_lt hlt (unique i heq)
  rw [hset, Fin.card_Iio]

private theorem ofFn_key_eq_of_rank {α β : Type*} [PartialOrder β] [DecidableLT β] {n : ℕ}
    {f g : Fin n → α} (perm : (List.ofFn f).Perm (List.ofFn g))
    (key : α → β) (sorted : Monotone (key ∘ g)) (target : β)
    (unique : ∃! i, key (f i) = target) (j : Fin n)
    (rank : #{i | key (f i) < target} = j.val) : key (g j) = target := by
  rcases (perm.ofFn_existsUnique_iff (fun x => key x = target)).mp unique with ⟨k, hk, hk_uniq⟩
  have hcard : #{i | key (g i) < target} = k.val := by
    rw [← hk]
    exact card_filter_lt_of_monotone_unique sorted k fun i hi => hk_uniq i (hi.trans hk)
  have hkj : k = j := Fin.ext <| by
    rw [← hcard, ← perm.ofFn_card_filter_eq (fun x => key x < target), rank]
  exact hkj ▸ hk

/-- If `List.ofFn f` permutes `List.ofFn g` with `key ∘ g` monotone, an element `f source` with a
unique key of rank `j.val` lands at `g j`. -/
theorem List.Perm.ofFn_apply_eq_of_rank {α β : Type*} [PartialOrder β] [DecidableLT β] {n : ℕ}
    {f g : Fin n → α} (perm : (List.ofFn f).Perm (List.ofFn g))
    (key : α → β) (sorted : Monotone (key ∘ g)) (source j : Fin n)
    (unique : ∀ i, key (f i) = key (f source) → i = source)
    (rank : #{i | key (f i) < key (f source)} = j.val) : g j = f source := by
  have hkey : key (g j) = key (f source) :=
    ofFn_key_eq_of_rank perm key sorted (key (f source)) ⟨source, rfl, unique⟩ j rank
  have hmem : g j ∈ List.ofFn f := perm.mem_iff.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
  rcases List.mem_ofFn.mp hmem with ⟨i, hi⟩
  have hisrc : i = source := unique i (by rw [hi, hkey])
  exact hi.symm.trans (congrArg f hisrc)
