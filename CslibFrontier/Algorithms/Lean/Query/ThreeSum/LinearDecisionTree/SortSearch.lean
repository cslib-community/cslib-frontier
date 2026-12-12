/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Model
public import Mathlib.Data.Nat.Log
import CslibFrontier.Algorithms.Lean.Query.BinarySearch
import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound

/-!
# Tie-Cycle Monotonicity, Ternary/Filtered Binary Search, and Linear-Form Sorting

This module provides the sorting and binary-search primitives used by the Grønlund–Pettie
block-difference search engine and the 4-linear 3SUM, Convolution-3SUM, and `k`-SUM decision trees.

## Main definitions

* `Cslib.Query.ThreeSum.pureMergeSort`: pure mergesort under an arbitrary Boolean comparator,
  used for zero-query sorting of block sumsets from precomputed difference ranks.
* `Cslib.Query.ThreeSum.ternarySearchSorted`: ternary binary search on a sorted list for an item
  satisfying `(key a).eval x + target.eval x = 0`.
* `Cslib.Query.ThreeSum.searchSortedFiltered`: filtered binary search finding the first qualifying
  item `a` (`good a = true`) at or after the lower bound for `-target.eval x`.
* `Cslib.Query.ThreeSum.sortIndicesByLinear`: merge sort of `Fin m` by linear forms `f` using
  `List.mergeSortM`.

## Main results

* `Cslib.Query.ThreeSum.pureMergeSort_perm`,
  `Cslib.Query.ThreeSum.pairwise_pureMergeSort_of_strict`: Tie-Cycle Monotonicity Lemma —
  `pureMergeSort cmp xs` is sorted non-decreasingly by `val` whenever `cmp` agrees with `val` on
  all strict inequalities, without requiring transitivity or antisymmetry on tied values.
* `Cslib.Query.ThreeSum.eval_ternarySearchSorted`,
  `Cslib.Query.ThreeSum.countQueries_ternarySearchSorted_le`: correctness and `⌊log₂ |xs|⌋ + 1`
  query bound for `ternarySearchSorted`.
* `Cslib.Query.ThreeSum.eval_searchSortedFiltered`,
  `Cslib.Query.ThreeSum.countQueries_searchSortedFiltered_le`: correctness and `⌊log₂ |xs|⌋ + 2`
  query bound for `searchSortedFiltered`.
* `Cslib.Query.ThreeSum.eval_sortIndicesByLinear`,
  `Cslib.Query.ThreeSum.countQueries_sortIndicesByLinear_le`: correctness and `m * ⌈log₂ m⌉`
  query bound for `sortIndicesByLinear`.

## Implementation notes

`pureMergeSort` is kept purely functional (no oracle queries) so block sumsets are sorted offline
from Fredman's rank ordering at zero query cost. `searchSortedFiltered` delegates lower-bound
discovery to `Cslib.Query.lowerBoundBy` and performs at most one equality verification query on
the first surviving `good` entry, which suffices for duplicate-free distinct-position 3SUM.
-/

public section

namespace Cslib.Query.ThreeSum

section PureMergeSort

/-- Pure merge of two lists under an arbitrary Boolean comparator `cmp`. -/
private def pureMerge {α : Type*} (cmp : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if cmp x y then x :: pureMerge cmp xs (y :: ys)
    else y :: pureMerge cmp (x :: xs) ys

/-- Pure mergesort under an arbitrary Boolean comparator `cmp` (used for zero-query sorting
of block sumsets from pre-computed difference ranks). -/
def pureMergeSort {α : Type*} (cmp : α → α → Bool) : List α → List α
  | [] => []
  | [a] => [a]
  | x :: y :: zs =>
    let half := (x :: y :: zs).length / 2
    let left := (x :: y :: zs).take half
    let right := (x :: y :: zs).drop half
    pureMerge cmp (pureMergeSort cmp left) (pureMergeSort cmp right)
termination_by l => l.length
decreasing_by
  · simp only [List.length_take, List.length_cons]
    omega
  · simp only [List.length_drop, List.length_cons]
    omega

private lemma pureMerge_perm {α : Type*} (cmp : α → α → Bool) (xs ys : List α) :
    (pureMerge cmp xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp only [pureMerge, List.nil_append, List.Perm.refl]
  | cons x xs ihx =>
    induction ys with
    | nil => simp only [pureMerge, List.append_nil, List.Perm.refl]
    | cons y ys ihy =>
      rw [pureMerge]
      split_ifs
      · exact (ihx (y :: ys)).cons x
      · exact (ihy.cons y).trans (List.perm_middle.symm.trans (List.Perm.refl _))

/-- `pureMergeSort cmp xs` is always a permutation of `xs`. -/
theorem pureMergeSort_perm {α : Type*} (cmp : α → α → Bool) (xs : List α) :
    (pureMergeSort cmp xs).Perm xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    match xs with
    | [] => rw [pureMergeSort]
    | [a] => rw [pureMergeSort]
    | x :: y :: zs =>
      rw [pureMergeSort]
      set l := x :: y :: zs
      set half := l.length / 2
      have hl : (l.take half).length < n := by
        simp only [List.length_take, half, l, List.length_cons] at hn ⊢
        omega
      have hr : (l.drop half).length < n := by
        simp only [List.length_drop, half, l, List.length_cons] at hn ⊢
        omega
      have hp1 := ih _ hl (l.take half) rfl
      have hp2 := ih _ hr (l.drop half) rfl
      refine (pureMerge_perm cmp _ _).trans ?_
      refine (hp1.append hp2).trans ?_
      rw [List.take_append_drop]

private lemma pairwise_pureMerge_of_strict_on {α G : Type*} [Preorder G]
    (P : α → Prop) (val : α → G) (cmp : α → α → Bool)
    (hcmp_true : ∀ a b, P a → P b → cmp a b = true → val a ≤ val b)
    (hcmp_false : ∀ a b, P a → P b → cmp a b = false → val b ≤ val a)
    (xs ys : List α)
    (hPxs : ∀ a ∈ xs, P a) (hPys : ∀ a ∈ ys, P a)
    (hxs : xs.Pairwise fun a b => val a ≤ val b)
    (hys : ys.Pairwise fun a b => val a ≤ val b) :
    (pureMerge cmp xs ys).Pairwise fun a b => val a ≤ val b := by
  induction xs generalizing ys with
  | nil => simpa only [pureMerge] using hys
  | cons x xs ihx =>
    induction ys with
    | nil => simpa only [pureMerge] using hxs
    | cons y ys ihy =>
      rw [pureMerge]
      have hxs' := List.pairwise_cons.mp hxs
      have hys' := List.pairwise_cons.mp hys
      have hPx : P x := hPxs x List.mem_cons_self
      have hPy : P y := hPys y List.mem_cons_self
      cases h : cmp x y
      · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        have hyx : val y ≤ val x := hcmp_false x y hPx hPy h
        refine ⟨fun z hz => ?_, ihy (fun a ha => hPys a (List.mem_cons_of_mem y ha)) hys'.2⟩
        have hz' : z ∈ (x :: xs) ++ ys := (pureMerge_perm cmp (x :: xs) ys).subset hz
        rcases List.mem_append.mp hz' with hzx | hzy
        · rcases List.mem_cons.mp hzx with rfl | hzx'
          · exact hyx
          · exact hyx.trans (hxs'.1 z hzx')
        · exact hys'.1 z hzy
      · simp only [↓reduceIte, List.pairwise_cons]
        have hxy : val x ≤ val y := hcmp_true x y hPx hPy h
        refine ⟨fun z hz => ?_, ihx (y :: ys)
          (fun a ha => hPxs a (List.mem_cons_of_mem x ha)) hPys hxs'.2 hys⟩
        have hz' : z ∈ xs ++ (y :: ys) := (pureMerge_perm cmp xs (y :: ys)).subset hz
        rcases List.mem_append.mp hz' with hzx | hzy
        · exact hxs'.1 z hzx
        · rcases List.mem_cons.mp hzy with rfl | hzy'
          · exact hxy
          · exact hxy.trans (hys'.1 z hzy')

/-- **Tie-Cycle Monotonicity Lemma:** `pureMergeSort cmp xs` produces a list monotonically
non-decreasing in `val` whenever `cmp` agrees with `val` on all strict inequalities on elements
satisfying `P`, without requiring transitivity or antisymmetry of `cmp` on tied values. -/
theorem pairwise_pureMergeSort_of_strict {α G : Type*} [Preorder G]
    (P : α → Prop) (val : α → G) (cmp : α → α → Bool)
    (hcmp_true : ∀ a b, P a → P b → cmp a b = true → val a ≤ val b)
    (hcmp_false : ∀ a b, P a → P b → cmp a b = false → val b ≤ val a)
    (xs : List α) (hP : ∀ a ∈ xs, P a) :
    (pureMergeSort cmp xs).Pairwise fun a b => val a ≤ val b := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    match xs with
    | [] =>
      rw [pureMergeSort]
      exact List.Pairwise.nil
    | [_] =>
      rw [pureMergeSort]
      exact List.pairwise_singleton _ _
    | x :: y :: zs =>
      rw [pureMergeSort]
      set l := x :: y :: zs
      set half := l.length / 2
      have hl : (l.take half).length < n := by
        simp only [List.length_take, half, l, List.length_cons] at hn ⊢
        omega
      have hr : (l.drop half).length < n := by
        simp only [List.length_drop, half, l, List.length_cons] at hn ⊢
        omega
      have hPl : ∀ a ∈ l.take half, P a := fun a ha => hP a (List.mem_of_mem_take ha)
      have hPr : ∀ a ∈ l.drop half, P a := fun a ha => hP a (List.mem_of_mem_drop ha)
      exact pairwise_pureMerge_of_strict_on P val cmp hcmp_true hcmp_false _ _
        (fun a ha => hPl a ((pureMergeSort_perm cmp _).subset ha))
        (fun a ha => hPr a ((pureMergeSort_perm cmp _).subset ha))
        (ih _ hl (l.take half) hPl rfl) (ih _ hr (l.drop half) hPr rfl)

/-- Index-wise monotonicity extracted from a `Pairwise` non-decreasing list. -/
lemma getElem_le_of_pairwise_le {α G : Type*} [Preorder G] {val : α → G} {xs : List α}
    (hxs : xs.Pairwise fun a b => val a ≤ val b) {i j : ℕ}
    (hi : i < xs.length) (hj : j < xs.length) (hij : i ≤ j) :
    val xs[i] ≤ val xs[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hxs i j hi hj hlt

end PureMergeSort

section BinarySearch

variable {α : Type} {n s₁ s₂ s : ℕ}

/-- Ternary binary search on a sorted list `xs` over interval `[lo, hi)`, testing whether any
item `a` in `xs[lo..hi)` satisfies `(key a).eval x + target.eval x = 0`. -/
private def ternarySearchRange (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁)
    (target : LinearQuery n s₂) (xs : List α) (lo hi : ℕ) : FreeM (LinearSignQuery n s) Bool :=
  if hlt : lo < hi then
    let mid := (lo + hi) / 2
    if hmid : mid < xs.length then do
      let ord ← LinearSignQuery.askM (((key xs[mid]).add target).weaken hs)
      match ord with
      | .eq => pure true
      | .lt => ternarySearchRange hs key target xs (mid + 1) hi
      | .gt => ternarySearchRange hs key target xs lo mid
    else
      pure false
  else
    pure false
termination_by hi - lo
decreasing_by all_goals omega

/-- Ternary binary search over all of `xs`. -/
def ternarySearchSorted (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁)
    (target : LinearQuery n s₂) (xs : List α) : FreeM (LinearSignQuery n s) Bool :=
  ternarySearchRange hs key target xs 0 xs.length

private lemma log_halving_bound {q a b d : ℕ} (h2 : 2 * (b - a) ≤ d)
    (hq : q ≤ if a < b then Nat.log 2 (b - a) + 1 else 0) :
    1 + q ≤ Nat.log 2 d + 1 := by
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte] at hq
    have hlog : Nat.log 2 (2 * (b - a)) ≤ Nat.log 2 d := Nat.log_mono_right (b := 2) h2
    rw [Nat.mul_comm 2 (b - a), Nat.log_mul_base (by decide : 1 < 2) (by omega)] at hlog
    omega
  · simp only [hab, ↓reduceIte] at hq
    omega

private lemma eval_ternarySearchRange {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁)
    (target : LinearQuery n s₂) (xs : List α) (x : Fin n → G)
    (hxs : xs.Pairwise fun a b => (key a).eval x ≤ (key b).eval x) :
    ∀ lo hi, hi ≤ xs.length →
      ((ternarySearchRange hs key target xs lo hi).eval (honestLinearOracle x) = true ↔
        ∃ j : ℕ, ∃ (_hj : j < xs.length), lo ≤ j ∧ j < hi ∧
          (key xs[j]).eval x + target.eval x = 0) := by
  intro lo hi hhi
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    unfold ternarySearchRange
    by_cases hlt : lo < hi
    · set mid := (lo + hi) / 2
      have hmid : mid < xs.length := by omega
      simp only [hlt, hmid, ↓reduceDIte, FreeM.eval_bind, eval_askM,
        LinearQuery.eval_weaken, LinearQuery.eval_add]
      -- Trichotomy on the midpoint value `(key xs[mid]).eval x + target.eval x`.
      rcases lt_trichotomy ((key xs[mid]).eval x + target.eval x) 0 with hsm | hsm | hsm
      · rw [compare_lt_iff_lt.mpr hsm]
        dsimp only
        rw [ih (hi - (mid + 1)) (by omega) (mid + 1) hi hhi rfl]
        constructor
        · rintro ⟨j, hj, hj1, hj2, hjeq⟩
          exact ⟨j, hj, by omega, hj2, hjeq⟩
        · rintro ⟨j, hj, hj1, hj2, hjeq⟩
          have hjm : mid < j := by
            by_contra hle
            push Not at hle
            have hle_val := getElem_le_of_pairwise_le hxs hj hmid hle
            exact ne_of_lt (lt_of_le_of_lt (add_le_add_left hle_val _) hsm) hjeq
          exact ⟨j, hj, by omega, hj2, hjeq⟩
      · rw [compare_eq_iff_eq.mpr hsm]
        dsimp only
        simp only [FreeM.eval_pure, true_iff]
        exact ⟨mid, hmid, by omega, by omega, hsm⟩
      · rw [compare_gt_iff_gt.mpr hsm]
        dsimp only
        rw [ih (mid - lo) (by omega) lo mid (by omega) rfl]
        constructor
        · rintro ⟨j, hj, hj1, hj2, hjeq⟩
          exact ⟨j, hj, hj1, by omega, hjeq⟩
        · rintro ⟨j, hj, hj1, hj2, hjeq⟩
          have hjm : j < mid := by
            by_contra hge
            push Not at hge
            have hle_val := getElem_le_of_pairwise_le hxs hmid hj hge
            exact ne_of_gt (lt_of_lt_of_le hsm (add_le_add_left hle_val _)) hjeq
          exact ⟨j, hj, hj1, hjm, hjeq⟩
    · simp only [hlt, ↓reduceDIte, FreeM.eval_pure, Bool.false_eq_true, false_iff, not_exists]
      rintro j _ ⟨hj1, hj2, _⟩
      omega

private lemma countQueries_ternarySearchRange_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁) (target : LinearQuery n s₂)
    (xs : List α) (x : Fin n → G) :
    ∀ lo hi, hi ≤ xs.length →
      (ternarySearchRange hs key target xs lo hi).countQueries (honestLinearOracle x) ≤
        if lo < hi then Nat.log 2 (hi - lo) + 1 else 0 := by
  intro lo hi hhi
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    unfold ternarySearchRange
    by_cases hlt : lo < hi
    · set mid := (lo + hi) / 2
      have hmid : mid < xs.length := by omega
      simp only [hlt, hmid, ↓reduceDIte, ↓reduceIte, FreeM.countQueries_bind, eval_askM,
        countQueries_askM, LinearQuery.eval_weaken, LinearQuery.eval_add]
      cases compare ((key xs[mid]).eval x + target.eval x) 0 with
      | lt =>
        exact log_halving_bound (by omega) (ih (hi - (mid + 1)) (by omega) (mid + 1) hi hhi rfl)
      | eq =>
        simp only [FreeM.countQueries_pure, add_zero]
        omega
      | gt =>
        exact log_halving_bound (by omega) (ih (mid - lo) (by omega) lo mid (by omega) rfl)
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, FreeM.countQueries_pure, Nat.zero_le]

/-- Correctness of `ternarySearchSorted` on a list sorted non-decreasingly by `(key ·).eval x`. -/
theorem eval_ternarySearchSorted {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁) (target : LinearQuery n s₂) (xs : List α)
    (x : Fin n → G) (hxs : xs.Pairwise fun a b => (key a).eval x ≤ (key b).eval x) :
    (ternarySearchSorted hs key target xs).eval (honestLinearOracle x) = true ↔
      ∃ a ∈ xs, (key a).eval x + target.eval x = 0 := by
  rw [ternarySearchSorted, eval_ternarySearchRange hs key target xs x hxs 0 xs.length le_rfl]
  constructor
  · rintro ⟨j, hj, _, _, hjeq⟩
    exact ⟨xs[j], List.getElem_mem hj, hjeq⟩
  · rintro ⟨a, ha, haeq⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨j, hj, Nat.zero_le _, hj, haeq⟩

/-- Query bound for `ternarySearchSorted`: at most `Nat.log 2 xs.length + 1` queries for nonempty
`xs` and `0` queries for `xs = []`. -/
theorem countQueries_ternarySearchSorted_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁)
    (target : LinearQuery n s₂) (xs : List α) (x : Fin n → G) :
    (ternarySearchSorted hs key target xs).countQueries (honestLinearOracle x) ≤
      if 0 < xs.length then Nat.log 2 xs.length + 1 else 0 := by
  simpa only [ternarySearchSorted, Nat.sub_zero] using
    countQueries_ternarySearchRange_le hs key target xs x 0 xs.length le_rfl

/-- Filtered binary search on a sorted list `xs`: finds the lower bound `lo` via
`Cslib.Query.lowerBoundBy`, selects the first item `a` in `xs.drop lo` satisfying `good a`
(zero queries), and tests `(key a).eval x + target.eval x = 0` with one query. -/
def searchSortedFiltered (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁)
    (target : LinearQuery n s₂) (good : α → Bool) (xs : List α) :
    FreeM (LinearSignQuery n s) Bool := do
  let lo ← Cslib.Query.lowerBoundBy
    (fun idx =>
      if h : idx < xs.length then do
        let ord ← LinearSignQuery.askM (((key xs[idx]).add target).weaken hs)
        return (ord == Ordering.lt)
      else
        pure false)
    0 xs.length
  match (xs.drop lo).find? good with
  | none => pure false
  | some a => do
    let ord ← LinearSignQuery.askM (((key a).add target).weaken hs)
    return (ord == Ordering.eq)

/-- Correctness of `searchSortedFiltered` on a list sorted non-decreasingly by `(key ·).eval x`. -/
theorem eval_searchSortedFiltered {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁)
    (target : LinearQuery n s₂) (good : α → Bool) (xs : List α) (x : Fin n → G)
    (hxs : xs.Pairwise fun a b => (key a).eval x ≤ (key b).eval x) :
    (searchSortedFiltered hs key target good xs).eval (honestLinearOracle x) = true ↔
      ∃ a ∈ xs, good a = true ∧ (key a).eval x + target.eval x = 0 := by
  unfold searchSortedFiltered
  rw [FreeM.eval_bind, Cslib.Query.eval_lowerBoundBy]
  set probe : ℕ → Bool := fun idx =>
    (if h : idx < xs.length then do
      let ord ← LinearSignQuery.askM (((key xs[idx]).add target).weaken hs)
      return (ord == Ordering.lt)
    else pure false).eval (honestLinearOracle x)
  have hprobe_eq : ∀ (idx : ℕ) (hidx : idx < xs.length),
      probe idx = true ↔ (key xs[idx]).eval x + target.eval x < 0 := fun idx hidx => by
    simp only [probe, hidx, ↓reduceDIte, FreeM.eval_bind, eval_askM, FreeM.eval_pure]
    simp only [beq_iff_eq, LinearQuery.eval_weaken, LinearQuery.eval_add, compare_lt_iff_lt]
  -- Establish antitonicity of the `< 0` probe to apply `lowerBound_spec`.
  have hanti : ∀ m m', 0 ≤ m → m ≤ m' → m' < xs.length → probe m' = true → probe m = true := by
    intro m m' _ hmm' hm' hpm'
    have hm : m < xs.length := lt_of_le_of_lt hmm' hm'
    rw [hprobe_eq m hm]
    rw [hprobe_eq m' hm'] at hpm'
    exact lt_of_le_of_lt (add_le_add_left (getElem_le_of_pairwise_le hxs hm hm' hmm') _) hpm'
  obtain ⟨_, hlo_le, hlo_lt, hlo_ge⟩ := Cslib.Algorithms.Lean.lowerBound_spec probe hanti
  set lo := Cslib.Algorithms.Lean.lowerBound probe 0 xs.length
  -- Case split on whether `xs.drop lo` contains any element satisfying `good`.
  cases hfind : (xs.drop lo).find? good with
  | none =>
    dsimp only
    simp only [FreeM.eval_pure, Bool.false_eq_true, false_iff, not_exists]
    intro a ⟨ha, hga, ha0⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    by_cases hjlo : j < lo
    · exact ne_of_lt ((hprobe_eq j hj).mp (hlo_lt j (Nat.zero_le _) hjlo)) ha0
    · have hmem_drop : xs[j] ∈ xs.drop lo := by
        rw [List.mem_iff_getElem]
        refine ⟨j - lo, by simp only [List.length_drop]; omega, ?_⟩
        rw [List.getElem_drop]
        congr 1
        omega
      exact List.find?_eq_none.mp hfind xs[j] hmem_drop hga
  | some a =>
    dsimp only
    simp only [FreeM.eval_bind, eval_askM, FreeM.eval_pure, beq_iff_eq]
    simp only [LinearQuery.eval_weaken, LinearQuery.eval_add, compare_eq_iff_eq]
    have hgood_a : good a = true := List.find?_some hfind
    have hmem_xs : a ∈ xs := List.mem_of_mem_drop (List.mem_of_find?_eq_some hfind)
    constructor
    · intro heq
      exact ⟨a, hmem_xs, hgood_a, heq⟩
    · rintro ⟨b, hb, hgb, hb0⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      have hlo_le_j : lo ≤ j := by
        by_contra hlt
        push Not at hlt
        exact ne_of_lt ((hprobe_eq j hj).mp (hlo_lt j (Nat.zero_le _) hlt)) hb0
      -- `a` is the first element of `xs.drop lo` with `good = true`, so its index is `≤ j`.
      obtain ⟨_, t, ht_len, ht_get, ht_prev⟩ := List.find?_eq_some_iff_getElem.mp hfind
      have hlo_t : lo + t < xs.length := by
        simp only [List.length_drop] at ht_len
        omega
      have ha_eq : xs[lo + t] = a := by simpa only [List.getElem_drop] using ht_get
      have hge0 : 0 ≤ (key a).eval x + target.eval x := by
        rw [← ha_eq]
        have hfalse := hlo_ge (lo + t) (by omega) hlo_t
        by_contra hneg
        push Not at hneg
        have htrue := (hprobe_eq (lo + t) hlo_t).mpr hneg
        rw [hfalse] at htrue
        exact Bool.false_ne_true htrue
      have ht_le_j : lo + t ≤ j := by
        by_contra hgt
        push Not at hgt
        have hbad := ht_prev (j - lo) (by omega)
        have heq_idx : lo + (j - lo) = j := by omega
        simp only [List.getElem_drop, heq_idx, hgb, Bool.not_true, Bool.false_eq_true] at hbad
      have hle0 : (key a).eval x + target.eval x ≤ 0 := by
        rw [← ha_eq, ← hb0]
        exact add_le_add_left (getElem_le_of_pairwise_le hxs hlo_t hj ht_le_j) _
      exact le_antisymm hle0 hge0

/-- Query bound for `searchSortedFiltered`: at most `Nat.log 2 xs.length + 2` queries for nonempty
`xs` and `0` queries for `xs = []`. -/
theorem countQueries_searchSortedFiltered_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁) (target : LinearQuery n s₂) (good : α → Bool)
    (xs : List α) (x : Fin n → G) :
    (searchSortedFiltered hs key target good xs).countQueries (honestLinearOracle x) ≤
      if 0 < xs.length then Nat.log 2 xs.length + 2 else 0 := by
  unfold searchSortedFiltered
  rw [FreeM.countQueries_bind]
  by_cases hlen : 0 < xs.length
  · simp only [hlen, ↓reduceIte]
    have hlb := Cslib.Query.countQueries_lowerBoundBy_le (honestLinearOracle x)
      (fun idx =>
        if h : idx < xs.length then do
          let ord ← LinearSignQuery.askM (((key xs[idx]).add target).weaken hs)
          return (ord == .lt)
        else pure false)
      (c := 1) (lo := 0) (hi := xs.length) fun m _ hm => by
        simp only [hm, ↓reduceDIte, FreeM.countQueries_bind, countQueries_askM,
          FreeM.countQueries_pure, add_zero, le_refl]
    simp only [Nat.sub_zero, one_mul] at hlb
    set lo := (Cslib.Query.lowerBoundBy
      (fun idx =>
        if h : idx < xs.length then do
          let ord ← LinearSignQuery.askM (((key xs[idx]).add target).weaken hs)
          return (ord == Ordering.lt)
        else pure false)
      0 xs.length).eval (honestLinearOracle x)
    have htail : (match (xs.drop lo).find? good with
        | none => (pure false : FreeM _ Bool)
        | some a => do
          let ord ← LinearSignQuery.askM (((key a).add target).weaken hs)
          return (ord == Ordering.eq)).countQueries (honestLinearOracle x) ≤ 1 := by
      cases (xs.drop lo).find? good with
      | none => exact Nat.zero_le 1
      | some a =>
        simp only [FreeM.countQueries_bind, countQueries_askM, FreeM.countQueries_pure,
          add_zero, le_refl]
    omega
  · have hxs0 : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hlen)
    subst hxs0
    simp [Cslib.Query.countQueries_lowerBoundBy_of_le _ _ le_rfl]

end BinarySearch

section SortByLinear

variable {n r m : ℕ}

/-- One-query `≤` comparator for linear forms `f`: compares `(f i).eval x - (f j).eval x`
against `0`, returning `true` on `.lt` or `.eq`. -/
private def compareLeQ (f : Fin m → LinearQuery n r) (i j : Fin m) :
    FreeM (LinearSignQuery n (r + r)) Bool := do
  let ord ← LinearSignQuery.askM ((f i).sub (f j))
  match ord with
  | .gt => return false
  | _ => return true

private theorem eval_compareLeQ {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    (compareLeQ f i j).eval (honestLinearOracle x) = true ↔ (f i).eval x ≤ (f j).eval x := by
  unfold compareLeQ
  simp only [FreeM.eval_bind, eval_askM, LinearQuery.eval_sub]
  rcases lt_trichotomy ((f i).eval x) ((f j).eval x) with hlt | heq | hgt
  · rw [compare_lt_iff_lt.mpr (sub_lt_zero.mpr hlt), FreeM.eval_pure]
    exact ⟨fun _ => le_of_lt hlt, fun _ => rfl⟩
  · rw [compare_eq_iff_eq.mpr (sub_eq_zero.mpr heq), FreeM.eval_pure]
    exact ⟨fun _ => le_of_eq heq, fun _ => rfl⟩
  · rw [compare_gt_iff_gt.mpr (sub_pos.mpr hgt), FreeM.eval_pure]
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h (not_le.mpr hgt)⟩

private theorem countQueries_compareLeQ {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    (compareLeQ f i j).countQueries (honestLinearOracle x) = 1 := by
  unfold compareLeQ
  rw [FreeM.countQueries_bind, countQueries_askM, eval_askM]
  cases compare (((f i).sub (f j)).eval x) 0 <;> rfl

/-- Sort `Fin m` by linear forms `f` using `List.mergeSortM` and `compareLeQ`. -/
def sortIndicesByLinear (f : Fin m → LinearQuery n r) :
    FreeM (LinearSignQuery n (r + r)) (List (Fin m)) :=
  List.mergeSortM (List.finRange m) (compareLeQ f)

/-- Correctness of `sortIndicesByLinear`: returns a permutation of `List.finRange m` sorted
non-decreasingly by `(f ·).eval x`. -/
theorem eval_sortIndicesByLinear {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) :
    ((sortIndicesByLinear f).eval (honestLinearOracle x)).Pairwise
        (fun a b => (f a).eval x ≤ (f b).eval x) ∧
    ((sortIndicesByLinear f).eval (honestLinearOracle x)).Perm (List.finRange m) := by
  unfold sortIndicesByLinear
  rw [Cslib.Query.eval_mergeSortM]
  refine ⟨?_, List.mergeSort_perm _ _⟩
  have htrans : ∀ a b c : Fin m,
      (compareLeQ f a b).eval (honestLinearOracle x) = true →
      (compareLeQ f b c).eval (honestLinearOracle x) = true →
      (compareLeQ f a c).eval (honestLinearOracle x) = true := fun a b c hab hbc =>
    (eval_compareLeQ f x a c).mpr
      (((eval_compareLeQ f x a b).mp hab).trans ((eval_compareLeQ f x b c).mp hbc))
  have htot : ∀ a b : Fin m,
      ((compareLeQ f a b).eval (honestLinearOracle x) ||
      (compareLeQ f b a).eval (honestLinearOracle x)) = true := fun a b => by
    rw [Bool.or_eq_true]
    rcases le_total ((f a).eval x) ((f b).eval x) with h | h
    · exact Or.inl ((eval_compareLeQ f x a b).mpr h)
    · exact Or.inr ((eval_compareLeQ f x b a).mpr h)
  exact (List.pairwise_mergeSort htrans htot _).imp fun h => (eval_compareLeQ f x _ _).mp h

/-- Query bound for `sortIndicesByLinear`: at most `m * Nat.clog 2 m` queries. -/
theorem countQueries_sortIndicesByLinear_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) :
    (sortIndicesByLinear f).countQueries (honestLinearOracle x) ≤ m * Nat.clog 2 m := by
  unfold sortIndicesByLinear
  have h := Cslib.Query.mergeSortM_countQueries_le (honestLinearOracle x) (List.finRange m)
    (compareLeQ f) fun a b => (countQueries_compareLeQ f x a b).le
  simpa only [List.length_finRange] using h

end SortByLinear

end Cslib.Query.ThreeSum
