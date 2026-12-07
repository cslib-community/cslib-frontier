/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.SubcubicEquivalences
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mergesort-based `O(n^{2.5} √log n)` comparison `(min, +)` product and APSP (after Fredman 1976)

This module formalizes a mergesort-based `O(n^{2.5} √log n)` comparison-only variant—after
Fredman (1976) [Fredman1976]—for the `(min, +)` matrix product and all-pairs shortest paths (APSP)
over `MinTropical (WithTop ℤ)`.

Unlike [Fredman1976, Theorem 1], which uses a non-uniform decision-tree sorting theorem to obtain
`O(n^{5/2})` comparisons and additions in the linear decision tree model, the program here sorts
each block's difference list explicitly using `List.mergeSortM` in CSLib's comparison-query model
`FreeM (LEQuery (WithTop ℤ))`, incurring an extra `√(log₂ n)` factor and charging only scalar `≤`
comparisons (arithmetic differences `ar - as_`, `bs - br`, sums `A i k * B k j`, and rank-list
indexing are pure code and uncharged).

* **Comparison query model (`Cslib.Query.LEQuery (WithTop ℤ)`):** every comparison of matrix
  weights—finiteness (`⊤`) checks, `List.mergeSortM` comparisons on Fredman differences
  `A i k - A i k'` and `B k' j - B k j`, merging block winners, and the Kleene entrywise `min`
  matrix additions `D + CAB` and `As + ABA`—is executed explicitly through `LEQuery.ask` and
  counted by `FreeM.countQueries`.
* **Block-partitioned `(min, +)` product (`Cslib.Query.fredmanMinPlus`):** partitions `Fin n` into
  `q = ⌈n / d⌉` blocks of size `d = max 1 ⌊√(n / (⌈log₂ (2 n)⌉ + 1))⌋`. Within each block and for
  each pair `r < s`, sorts the `≤ 2 n` differences `{A i k_r - A i k_s, B k_s j - B k_r j}` using
  `List.mergeSortM` (`mergeSortM_countQueries_le`, cost `≤ m ⌈log₂ m⌉`), determines each block's
  exact winner via a zero-comparison rank tournament (handling ties and `⊤` entries faithfully),
  and merges the `q` block winners with `q` comparisons per `(i, j)`.
* **Exact bounds:**
  - `Cslib.Query.eval_fredmanMinPlus`: `(fredmanMinPlus n A B).eval oracle = A * B` for every
    honest `≤` oracle on `WithTop ℤ`.
  - `Cslib.Query.countQueries_fredmanMinPlus_le`: at most `12 * n ^ (5 / 2) * √(⌈log₂ (2 n)⌉ + 1)`
    comparisons for every `n` and every oracle.
  - `Cslib.Query.isShortestDistances_fredmanAPSP` and `Cslib.Query.countQueries_fredmanAPSP_le`:
    combining `fredmanMinPlus` and comparison-counted matrix addition with log-free Kleene
    block-APSP (`apspViaMinPlus`) solves APSP in at most `208 * n ^ (5 / 2) * √(⌈log₂ (4 n)⌉ + 1)`
    comparisons for every `n` with no extra `log n` factor and zero uncharged comparisons.

## Main definitions

* `Cslib.Query.fredmanMinPlus`: mergesort-based block-partitioned `(min, +)` matrix product in
  `FreeM (LEQuery (WithTop ℤ))`.
* `Cslib.Query.fredmanAPSP`: APSP via Kleene block recursion with `fredmanMinPlus` and
  comparison-counted matrix addition.

## Main results

* `Cslib.Query.eval_fredmanMinPlus`, `Cslib.Query.countQueries_fredmanMinPlus_le`
* `Cslib.Query.isShortestDistances_fredmanAPSP`, `Cslib.Query.countQueries_fredmanAPSP_le`

## References

* [M. L. Fredman, *New Bounds on the Complexity of the Shortest Path Problem*,
  SIAM J. Comput. 5(1), 83–89][Fredman1976]
-/

public section

open MinTropical Cslib.Algorithms.ShortestPaths

namespace Cslib.Query

/-! ### Section 1: Keyed mergesort via `List.mergeSortM` and `CountBound.lean` -/

/-- Compare two `(key, value)` pairs by their `WithTop ℤ` value via one `LEQuery` query. -/
private def comparePairLe {α : Type} (x y : α × WithTop ℤ) : FreeM (LEQuery (WithTop ℤ)) Bool :=
  LEQuery.ask x.2 y.2

private lemma eval_mergeSortM_perm {α : Type}
    (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι) (xs : List (α × WithTop ℤ)) :
    ((List.mergeSortM xs comparePairLe).eval oracle).Perm xs := by
  rw [eval_mergeSortM]
  exact List.mergeSort_perm xs _

private lemma eval_mergeSortM_pairwise {α : Type}
    (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b))
    (xs : List (α × WithTop ℤ)) :
    ((List.mergeSortM xs comparePairLe).eval oracle).Pairwise (fun a b => a.2 ≤ b.2) := by
  rw [eval_mergeSortM]
  have hcmp (a b : α × WithTop ℤ) : (comparePairLe a b).eval oracle = decide (a.2 ≤ b.2) := by
    simp [comparePairLe, horacle]
  refine (List.pairwise_mergeSort ?_ ?_ xs).imp (fun {a b} h => ?_)
  · intro a b c hab hbc
    simp only [hcmp, decide_eq_true_eq] at hab hbc ⊢
    exact hab.trans hbc
  · intro a b
    simp only [hcmp, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total a.2 b.2
  · simpa only [hcmp, decide_eq_true_eq] using h

private lemma countQueries_mergeSortM_pair_le {α : Type}
    (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι) (xs : List (α × WithTop ℤ)) :
    (List.mergeSortM xs comparePairLe).countQueries oracle ≤ xs.length * Nat.clog 2 xs.length :=
  mergeSortM_countQueries_le oracle xs comparePairLe fun _ _ => le_rfl

/-! ### Section 2: Zero-comparison rank lookup & Fredman's block tournament -/

/-- Position of key `a` in an association list (pure, zero comparisons). -/
private def indexOfKey {α : Type} [DecidableEq α] (a : α) : List (α × WithTop ℤ) → ℕ
  | [] => 0
  | (b, _) :: tl => if a = b then 0 else indexOfKey a tl + 1

private lemma indexOfKey_spec {α : Type} [DecidableEq α] :
    ∀ {xs : List (α × WithTop ℤ)} {a : α} {v : WithTop ℤ},
      (xs.map Prod.fst).Nodup → (a, v) ∈ xs →
      ∃ hlt : indexOfKey a xs < xs.length, (xs[indexOfKey a xs]'hlt).2 = v
  | [], _, _, _, hmem => by simp at hmem
  | (b, w) :: tl, a, v, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hmem with heq | htl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨by simp [indexOfKey], by simp [indexOfKey]⟩
    · have hne : a ≠ b := by
        rintro rfl
        exact hnd.1 (List.mem_map.2 ⟨(a, v), htl, rfl⟩)
      obtain ⟨hlt, hval⟩ := indexOfKey_spec hnd.2 htl
      refine ⟨by simp [indexOfKey, hne]; omega, ?_⟩
      simp only [indexOfKey, hne, ↓reduceIte, List.getElem_cons_succ, hval]

private lemma val_le_of_indexOfKey_le {α : Type} [DecidableEq α]
    {xs : List (α × WithTop ℤ)} {a b : α} {va vb : WithTop ℤ}
    (hnd : (xs.map Prod.fst).Nodup) (hpw : xs.Pairwise (fun p q => p.2 ≤ q.2))
    (ha : (a, va) ∈ xs) (hb : (b, vb) ∈ xs)
    (hle : indexOfKey a xs ≤ indexOfKey b xs) : va ≤ vb := by
  obtain ⟨hlta, hvala⟩ := indexOfKey_spec hnd ha
  obtain ⟨hltb, hvalb⟩ := indexOfKey_spec hnd hb
  rcases eq_or_lt_of_le hle with heq | hlt
  · generalize hia : indexOfKey a xs = ia at hlta hvala heq
    subst heq
    rw [← hvala, ← hvalb]
  · rw [← hvala, ← hvalb]
    exact List.pairwise_iff_getElem.1 hpw _ _ hlta hltb hlt

/-- Block size `d = max 1 ⌊√(n / (⌈log₂ (2 n)⌉ + 1))⌋` for the mergesort-based block `(min, +)`
product. -/
private def fredmanBlockSize (n : ℕ) : ℕ :=
  max 1 (Nat.sqrt (n / (Nat.clog 2 (2 * n) + 1)))

/-- Number of blocks `q = (n + d - 1) / d` covering `Fin n`. -/
private def fredmanNumBlocks (n : ℕ) : ℕ :=
  (n + fredmanBlockSize n - 1) / fredmanBlockSize n

private lemma fredmanBlockSize_pos (n : ℕ) : 1 ≤ fredmanBlockSize n :=
  le_max_left 1 _

/-- Optional finite difference `u - v` gated by finiteness flags `fu, fv`. -/
private def optDiff (fu fv : Bool) (u v : MinTropical (WithTop ℤ)) : Option (WithTop ℤ) :=
  if !fu && !fv then
    match untrop u, untrop v with
    | (a : ℤ), (b : ℤ) => some ((a - b : ℤ) : WithTop ℤ)
    | _, _ => none
  else none

/-- Construct the tagged difference list `{A i k_r - A i k_s, B k_s j - B k_r j}` of length
`≤ 2 * n` with pairwise-distinct tags in `Fin n ⊕ Fin n`. -/
private def diffList {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)))
    (finA finB : Matrix (Fin n) (Fin n) Bool)
    (kr ks : Fin n) : List ((Fin n ⊕ Fin n) × WithTop ℤ) :=
  let lefts := (List.finRange n).filterMap fun i =>
    (optDiff (finA i kr) (finA i ks) (A i kr) (A i ks)).map (Sum.inl i, ·)
  let rights := (List.finRange n).filterMap fun j =>
    (optDiff (finB kr j) (finB ks j) (B ks j) (B kr j)).map (Sum.inr j, ·)
  lefts ++ rights

private lemma length_diffList_le {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)))
    (finA finB : Matrix (Fin n) (Fin n) Bool) (kr ks : Fin n) :
    (diffList A B finA finB kr ks).length ≤ 2 * n := by
  unfold diffList
  rw [List.length_append]
  refine (Nat.add_le_add (List.length_filterMap_le _ _) (List.length_filterMap_le _ _)).trans ?_
  simp only [List.length_finRange]
  omega

private lemma nodup_fst_filterMap_tag {α β γ : Type*} (tag : α → β)
    (htag : Function.Injective tag) {l : List α} (hnd : l.Nodup) (f : α → Option γ) :
    ((l.filterMap fun i => (f i).map (tag i, ·)).map Prod.fst).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    cases f a with
    | none => exact ih hnd.2
    | some v =>
      simp only [Option.map_some, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hnd.2⟩
      obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hmem
      obtain ⟨b, hb, hfb⟩ := List.mem_filterMap.1 hq
      obtain ⟨w, _, hpair⟩ := Option.map_eq_some_iff.1 hfb
      rw [← hpair] at hqe
      exact hnd.1 (htag hqe ▸ hb)

private lemma nodup_fst_diffList {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)))
    (finA finB : Matrix (Fin n) (Fin n) Bool) (kr ks : Fin n) :
    ((diffList A B finA finB kr ks).map Prod.fst).Nodup := by
  unfold diffList
  rw [List.map_append, List.nodup_append]
  refine ⟨nodup_fst_filterMap_tag Sum.inl Sum.inl_injective (List.nodup_finRange n) _,
    nodup_fst_filterMap_tag Sum.inr Sum.inr_injective (List.nodup_finRange n) _, ?_⟩
  intro x hx y hy hxy
  subst hxy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨q, hq, hpq⟩ := List.mem_map.1 hy
  obtain ⟨i, -, hfi⟩ := List.mem_filterMap.1 hp
  obtain ⟨j, -, hfj⟩ := List.mem_filterMap.1 hq
  obtain ⟨_, _, hp_eq⟩ := Option.map_eq_some_iff.1 hfi
  obtain ⟨_, _, hq_eq⟩ := Option.map_eq_some_iff.1 hfj
  rw [← hp_eq, ← hq_eq] at hpq
  exact Sum.inl_ne_inr hpq.symm

/-- Minimum of a `Fin q → MinTropical (WithTop ℤ)` vector computed via `q` explicit `LEQuery.ask`
comparisons. -/
private def minVecQ :
    {q : ℕ} → (Fin q → MinTropical (WithTop ℤ)) →
      FreeM (LEQuery (WithTop ℤ)) (MinTropical (WithTop ℤ))
  | 0, _ => pure 0
  | q + 1, v => do
    let rest ← minVecQ (fun i : Fin q => v i.succ)
    let b ← LEQuery.ask (untrop (v 0)) (untrop rest)
    return if b then v 0 else rest

private lemma eval_minVecQ (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b)) :
    ∀ {q : ℕ} (v : Fin q → MinTropical (WithTop ℤ)),
      (minVecQ v).eval oracle = ∑ i : Fin q, v i
  | 0, _ => by simp [minVecQ]
  | q + 1, v => by
    rw [minVecQ, FreeM.eval_bind, eval_minVecQ oracle horacle, FreeM.eval_bind, FreeM.eval_pure,
      Fin.sum_univ_succ, LEQuery.eval_ask, horacle]
    by_cases h : untrop (v 0) ≤ untrop (∑ i : Fin q, v i.succ)
    · simp only [decide_eq_true h, ↓reduceIte]
      exact (add_eq_left (untrop_le_iff.1 h)).symm
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      exact (add_eq_right (untrop_le_iff.1 (le_of_not_ge h))).symm

private lemma countQueries_minVecQ_le (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι) :
    ∀ {q : ℕ} (v : Fin q → MinTropical (WithTop ℤ)),
      (minVecQ v).countQueries oracle ≤ q
  | 0, _ => by simp [minVecQ]
  | q + 1, v => by
    rw [minVecQ, FreeM.countQueries_bind, FreeM.countQueries_bind, LEQuery.ask,
      FreeM.countQueries_lift, FreeM.countQueries_pure, add_zero]
    have hih := countQueries_minVecQ_le oracle (fun i : Fin q => v i.succ)
    omega

/-- Pure zero-comparison rank tournament on block `b` (using the pre-sorted difference lists
`sorted r s` for `r < s` and finiteness flags `finA, finB`). -/
private def blockBestIdx {n d : ℕ} (b : ℕ)
    (finA finB : Matrix (Fin n) (Fin n) Bool)
    (sorted : Fin d → Fin d → List ((Fin n ⊕ Fin n) × WithTop ℤ))
    (i j : Fin n) : Option (Fin d) :=
  Fin.foldl d (fun cur r =>
    if hr : b * d + r.val < n then
      let kr : Fin n := ⟨b * d + r.val, hr⟩
      if !finA i kr && !finB kr j then
        match cur with
        | none => some r
        | some best =>
          if indexOfKey (Sum.inl i) (sorted best r) ≤ indexOfKey (Sum.inr j) (sorted best r) then
            some best
          else
            some r
      else cur
    else cur) none

/-- **Mergesort-based block-partitioned `(min, +)` matrix product** in
`FreeM (LEQuery (WithTop ℤ))` (after [Fredman1976]): computes `A * B` using at most
`12 * n ^ (5 / 2) * √(⌈log₂ (2 n)⌉ + 1)` scalar comparisons, with difference lists sorted via
`List.mergeSortM`. -/
def fredmanMinPlus (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    FreeM (LEQuery (WithTop ℤ)) (Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) := do
  let d := fredmanBlockSize n
  let q := fredmanNumBlocks n
  let finA ← FreeM.tabulateMatrix n n fun i k => LEQuery.ask ⊤ (untrop (A i k))
  let finB ← FreeM.tabulateMatrix n n fun k j => LEQuery.ask ⊤ (untrop (B k j))
  let blockSorted ← FreeM.tabulate q fun b =>
    FreeM.tabulateMatrix d d fun r s =>
      if r.val < s.val then
        if hr : b.val * d + r.val < n then
          if hs : b.val * d + s.val < n then
            List.mergeSortM
              (diffList A B finA finB ⟨b.val * d + r.val, hr⟩ ⟨b.val * d + s.val, hs⟩)
              comparePairLe
          else pure []
        else pure []
      else pure []
  FreeM.tabulateMatrix n n fun i j =>
    minVecQ fun b : Fin q =>
      match blockBestIdx b.val finA finB (blockSorted b) i j with
      | none => 0
      | some r =>
        if hr : b.val * d + r.val < n then
          A i ⟨b.val * d + r.val, hr⟩ * B ⟨b.val * d + r.val, hr⟩ j
        else 0

/-- Comparing the sorted positions of `inl i` and `inr j` in the sorted Fredman difference list
decides whether `A i k₁ * B k₁ j ≤ A i k₂ * B k₂ j` or the reverse. -/
private lemma diffList_rank_cmp {n : ℕ}
    (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b))
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)))
    (finA finB : Matrix (Fin n) (Fin n) Bool)
    (hfinA : ∀ i k, (!finA i k) = true ↔ ∃ a : ℤ, untrop (A i k) = a)
    (hfinB : ∀ k j, (!finB k j) = true ↔ ∃ b : ℤ, untrop (B k j) = b)
    {i j k₁ k₂ : Fin n}
    (h₁ : (!finA i k₁ && !finB k₁ j) = true) (h₂ : (!finA i k₂ && !finB k₂ j) = true) :
    let sorted := (List.mergeSortM (diffList A B finA finB k₁ k₂) comparePairLe).eval oracle
    (indexOfKey (Sum.inl i) sorted ≤ indexOfKey (Sum.inr j) sorted →
      A i k₁ * B k₁ j ≤ A i k₂ * B k₂ j) ∧
    (¬ indexOfKey (Sum.inl i) sorted ≤ indexOfKey (Sum.inr j) sorted →
      A i k₂ * B k₂ j ≤ A i k₁ * B k₁ j) := by
  intro sorted
  obtain ⟨hA₁, hB₁⟩ := Bool.and_eq_true_iff.1 h₁
  obtain ⟨hA₂, hB₂⟩ := Bool.and_eq_true_iff.1 h₂
  obtain ⟨a₁, ha₁⟩ := (hfinA i k₁).1 hA₁
  obtain ⟨b₁, hb₁⟩ := (hfinB k₁ j).1 hB₁
  obtain ⟨a₂, ha₂⟩ := (hfinA i k₂).1 hA₂
  obtain ⟨b₂, hb₂⟩ := (hfinB k₂ j).1 hB₂
  have hperm := eval_mergeSortM_perm oracle (diffList A B finA finB k₁ k₂)
  have hpw := eval_mergeSortM_pairwise oracle horacle (diffList A B finA finB k₁ k₂)
  have hnd : (sorted.map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.2 (nodup_fst_diffList A B finA finB k₁ k₂)
  have hmemL : (Sum.inl i, ((a₁ - a₂ : ℤ) : WithTop ℤ)) ∈ sorted :=
    hperm.mem_iff.2 (List.mem_append_left _ (List.mem_filterMap.2
      ⟨i, List.mem_finRange i, by simp [optDiff, hA₁, hA₂, ha₁, ha₂]⟩))
  have hmemR : (Sum.inr j, ((b₂ - b₁ : ℤ) : WithTop ℤ)) ∈ sorted :=
    hperm.mem_iff.2 (List.mem_append_right _ (List.mem_filterMap.2
      ⟨j, List.mem_finRange j, by simp [optDiff, hB₁, hB₂, hb₁, hb₂]⟩))
  constructor
  · intro hcmp
    have hdiff := WithTop.coe_le_coe.1 (val_le_of_indexOfKey_le hnd hpw hmemL hmemR hcmp)
    rw [← untrop_le_iff, untrop_mul, untrop_mul, ha₁, hb₁, ha₂, hb₂, ← WithTop.coe_add,
      ← WithTop.coe_add, WithTop.coe_le_coe]
    omega
  · intro hcmp
    have hdiff := WithTop.coe_le_coe.1 (val_le_of_indexOfKey_le hnd hpw hmemR hmemL (by omega))
    rw [← untrop_le_iff, untrop_mul, untrop_mul, ha₁, hb₁, ha₂, hb₂, ← WithTop.coe_add,
      ← WithTop.coe_add, WithTop.coe_le_coe]
    omega

/-- Exact specification of `blockBestIdx`: it attains the tropical sum (minimum) over block `b`. -/
private lemma blockBestIdx_spec {n d : ℕ}
    (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b))
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)))
    (finA finB : Matrix (Fin n) (Fin n) Bool)
    (hfinA : ∀ i k, (!finA i k) = true ↔ ∃ a : ℤ, untrop (A i k) = a)
    (hfinB : ∀ k j, (!finB k j) = true ↔ ∃ b : ℤ, untrop (B k j) = b)
    (b : ℕ) (sorted : Fin d → Fin d → List ((Fin n ⊕ Fin n) × WithTop ℤ))
    (hsorted : ∀ r s : Fin d, r.val < s.val → ∀ (hr : b * d + r.val < n) (hs : b * d + s.val < n),
      sorted r s = (List.mergeSortM
        (diffList A B finA finB ⟨b * d + r.val, hr⟩ ⟨b * d + s.val, hs⟩) comparePairLe).eval oracle)
    (i j : Fin n) :
    (match blockBestIdx b finA finB sorted i j with
      | none => 0
      | some r => if hr : b * d + r.val < n then
          A i ⟨b * d + r.val, hr⟩ * B ⟨b * d + r.val, hr⟩ j else 0) =
      ∑ r : Fin d, if hr : b * d + r.val < n then
        A i ⟨b * d + r.val, hr⟩ * B ⟨b * d + r.val, hr⟩ j else 0 := by
  let val : Option (Fin d) → MinTropical (WithTop ℤ)
    | none => 0
    | some r => if hr : b * d + r.val < n then
        A i ⟨b * d + r.val, hr⟩ * B ⟨b * d + r.val, hr⟩ j else 0
  let step : Option (Fin d) → Fin d → Option (Fin d) := fun cur r =>
    if hr : b * d + r.val < n then
      let kr : Fin n := ⟨b * d + r.val, hr⟩
      if !finA i kr && !finB kr j then
        match cur with
        | none => some r
        | some best =>
          if indexOfKey (Sum.inl i) (sorted best r) ≤ indexOfKey (Sum.inr j) (sorted best r) then
            some best
          else some r
      else cur
    else cur
  have hfold : ∀ (m : ℕ) (hm : m ≤ d),
      let cur := Fin.foldl m (fun c (r : Fin m) => step c ⟨r.val, by omega⟩) none
      (∀ r : Fin d, cur = some r → r.val < m ∧
        ∃ hr : b * d + r.val < n,
          (!finA i ⟨b * d + r.val, hr⟩ && !finB ⟨b * d + r.val, hr⟩ j) = true) ∧
      (val cur = ∑ r : Fin m, if hr : b * d + r.val < n then
        A i ⟨b * d + r.val, hr⟩ * B ⟨b * d + r.val, hr⟩ j else 0) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun r hr => by simp at hr, by simp [val]⟩
    | succ m ih =>
      intro hm
      obtain ⟨hcur_lt, hcur_val⟩ := ih (by omega)
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      set cur := Fin.foldl m (fun c (r : Fin m) => step c ⟨r.val, by omega⟩) none
      let rm : Fin d := ⟨m, hm⟩
      by_cases hrm : b * d + m < n
      · let km : Fin n := ⟨b * d + m, hrm⟩
        by_cases hfinm : (!finA i km && !finB km j) = true
        · dsimp only [step]
          simp only [hrm, ↓reduceDIte]
          rw [ite_eq_left hfinm]
          cases hcur : cur with
          | none =>
            dsimp only
            rw [hcur] at hcur_val
            refine ⟨fun r hr => ?_, ?_⟩
            · injection hr with hr'
              subst hr'
              exact ⟨Nat.lt_succ_self m, hrm, hfinm⟩
            · simp only [val, hrm, ↓reduceDIte, ← hcur_val, zero_add]
          | some best =>
            dsimp only
            obtain ⟨hbest_lt, hbest_hr, hbest_fin⟩ := hcur_lt best hcur
            have hcmp := diffList_rank_cmp oracle horacle A B finA finB hfinA hfinB
              hbest_fin hfinm
            rw [← hsorted best rm hbest_lt hbest_hr hrm] at hcmp
            have hbest_eq : val (some best) =
                A i ⟨b * d + best.val, hbest_hr⟩ * B ⟨b * d + best.val, hbest_hr⟩ j := by
              simp [val, hbest_hr]
            by_cases hle : indexOfKey (Sum.inl i) (sorted best rm) ≤
                indexOfKey (Sum.inr j) (sorted best rm)
            · rw [ite_eq_left hle]
              refine ⟨fun r hr => ?_, ?_⟩
              · injection hr with hr'
                subst hr'
                exact ⟨by omega, hbest_hr, hbest_fin⟩
              · rw [← hcur_val, hcur, hbest_eq]
                exact (add_eq_left (hcmp.1 hle)).symm
            · rw [ite_eq_right hle]
              refine ⟨fun r hr => ?_, ?_⟩
              · injection hr with hr'
                subst hr'
                exact ⟨Nat.lt_succ_self m, hrm, hfinm⟩
              · rw [← hcur_val, hcur, hbest_eq]
                simpa only [val, hrm, ↓reduceDIte] using (add_eq_right (hcmp.2 hle)).symm
        · have htop : A i km * B km j = 0 := by
            have hnot : ¬ ((!finA i km) = true ∧ (!finB km j) = true) :=
              fun h => hfinm (Bool.and_eq_true_iff.2 h)
            rw [hfinA, hfinB] at hnot
            cases ha : untrop (A i km) with
            | top => exact untrop_injective (by rw [untrop_mul, ha, top_add, untrop_zero])
            | coe a =>
              cases hb : untrop (B km j) with
              | top => exact untrop_injective (by rw [untrop_mul, hb, add_top, untrop_zero])
              | coe b' => exact absurd ⟨⟨a, ha⟩, ⟨b', hb⟩⟩ hnot
          dsimp only [step]
          simp only [hrm, ↓reduceDIte]
          rw [ite_eq_right hfinm, htop, add_zero]
          exact ⟨fun r hr => let ⟨hlt, h1, h2⟩ := hcur_lt r hr; ⟨by omega, h1, h2⟩, hcur_val⟩
      · dsimp only [step]
        simp only [hrm, ↓reduceDIte, add_zero]
        exact ⟨fun r hr => let ⟨hlt, h1, h2⟩ := hcur_lt r hr; ⟨by omega, h1, h2⟩, hcur_val⟩
  exact (hfold d le_rfl).2

/-- Reindex a padded `q × d` block sum (`n ≤ q * d`) back to `∑ k : Fin n, f k`. -/
private lemma sum_blocks_eq_sum_fin {M : Type*} [AddCommMonoid M] {n q d : ℕ} (hcover : n ≤ q * d)
    (f : Fin n → M) :
    (∑ b : Fin q, ∑ r : Fin d,
      if hr : b.val * d + r.val < n then f ⟨b.val * d + r.val, hr⟩ else 0) =
      ∑ k : Fin n, f k := by
  rw [← Fintype.sum_prod_type']
  have h1 : (∑ p : Fin q × Fin d,
      if hr : p.1.val * d + p.2.val < n then f ⟨p.1.val * d + p.2.val, hr⟩ else 0) =
      ∑ idx : Fin (q * d), if hr : idx.val < n then f ⟨idx.val, hr⟩ else 0 := by
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
    have hval : (finProdFinEquiv p).val = p.1.val * d + p.2.val := by
      dsimp [finProdFinEquiv]; ring
    simp only [hval]
  rw [h1]
  let eSum : Fin (q * d) ≃ Fin n ⊕ Fin (q * d - n) :=
    (finCongr (Nat.add_sub_cancel' hcover).symm).trans finSumFinEquiv.symm
  rw [← Fintype.sum_equiv eSum.symm _ _ (fun _ => rfl), Fintype.sum_sum_type]
  have hL : (∑ k : Fin n,
      if hr : (eSum.symm (.inl k)).val < n then f ⟨(eSum.symm (.inl k)).val, hr⟩ else 0) =
      ∑ k : Fin n, f k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (eSum.symm (.inl k)).val = k.val := by simp [eSum]
    simp only [hk, k.isLt, ↓reduceDIte, Fin.eta]
  have hR : (∑ k : Fin (q * d - n),
      if hr : (eSum.symm (.inr k)).val < n then f ⟨(eSum.symm (.inr k)).val, hr⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : (eSum.symm (.inr k)).val = n + k.val := by simp [eSum]
    rw [dite_eq_right (by omega)]
  rw [hL, hR, add_zero]

/-- Exact correctness of `fredmanMinPlus` under any honest `≤` oracle on `WithTop ℤ`, for all `n`
and all `MinTropical (WithTop ℤ)` matrices (including `⊤` entries and ties). -/
theorem eval_fredmanMinPlus (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b)) (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (fredmanMinPlus n A B).eval oracle = A * B := by
  set d := fredmanBlockSize n
  set q := fredmanNumBlocks n
  have hd_pos : 1 ≤ d := fredmanBlockSize_pos n
  let finA : Matrix (Fin n) (Fin n) Bool := Matrix.of fun i k => decide (⊤ ≤ untrop (A i k))
  let finB : Matrix (Fin n) (Fin n) Bool := Matrix.of fun k j => decide (⊤ ≤ untrop (B k j))
  have hfinA_eq : (FreeM.tabulateMatrix n n fun i k => LEQuery.ask ⊤ (untrop (A i k))).eval
      oracle = finA := by
    rw [FreeM.eval_tabulateMatrix]
    ext i k
    simp [finA, horacle]
  have hfinB_eq : (FreeM.tabulateMatrix n n fun k j => LEQuery.ask ⊤ (untrop (B k j))).eval
      oracle = finB := by
    rw [FreeM.eval_tabulateMatrix]
    ext k j
    simp [finB, horacle]
  have hfinA_false (i k : Fin n) : (!finA i k) = true ↔ ∃ a : ℤ, untrop (A i k) = a := by
    simp only [finA, Matrix.of_apply, Bool.not_eq_true', decide_eq_false_iff_not, top_le_iff]
    cases untrop (A i k) <;> simp
  have hfinB_false (k j : Fin n) : (!finB k j) = true ↔ ∃ b : ℤ, untrop (B k j) = b := by
    simp only [finB, Matrix.of_apply, Bool.not_eq_true', decide_eq_false_iff_not, top_le_iff]
    cases untrop (B k j) <;> simp
  let blockSorted : Fin q → Fin d → Fin d → List ((Fin n ⊕ Fin n) × WithTop ℤ) :=
    fun b r s =>
      if r.val < s.val then
        if hr : b.val * d + r.val < n then
          if hs : b.val * d + s.val < n then
            (List.mergeSortM (diffList A B finA finB ⟨b.val * d + r.val, hr⟩
              ⟨b.val * d + s.val, hs⟩) comparePairLe).eval oracle
          else []
        else []
      else []
  have htab_sorted :
      (FreeM.tabulate q fun b => FreeM.tabulateMatrix d d fun r s =>
        if r.val < s.val then
          if hr : b.val * d + r.val < n then
            if hs : b.val * d + s.val < n then
              List.mergeSortM (diffList A B finA finB ⟨b.val * d + r.val, hr⟩
                ⟨b.val * d + s.val, hs⟩) comparePairLe
            else pure []
          else pure []
        else pure []).eval oracle = blockSorted := by
    rw [FreeM.eval_tabulate]
    funext b
    rw [FreeM.eval_tabulateMatrix]
    ext r s
    dsimp only [Matrix.of_apply, blockSorted]
    split_ifs <;> rfl
  have hcover : n ≤ q * d := by
    have hdm : d * q + (n + d - 1) % d = n + d - 1 := Nat.div_add_mod _ _
    have hmod : (n + d - 1) % d < d := Nat.mod_lt _ (by omega)
    rw [mul_comm]
    omega
  rw [fredmanMinPlus, FreeM.eval_bind, hfinA_eq, FreeM.eval_bind, hfinB_eq, FreeM.eval_bind,
    htab_sorted, FreeM.eval_tabulateMatrix]
  ext i j
  rw [Matrix.of_apply, eval_minVecQ oracle horacle, Matrix.mul_apply]
  exact (Finset.sum_congr rfl fun b _ =>
    blockBestIdx_spec oracle horacle A B finA finB hfinA_false hfinB_false b.val (blockSorted b)
      (fun r s hlt hr hs => by simp only [blockSorted, hlt, hr, hs, ↓reduceIte, ↓reduceDIte])
      i j).trans (sum_blocks_eq_sum_fin hcover fun k => A i k * B k j)

/-- Exact discrete comparison-query bound for `fredmanMinPlus`. -/
private lemma countQueries_fredmanMinPlus_nat_le
    (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι) (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    let d := fredmanBlockSize n
    let q := fredmanNumBlocks n
    (fredmanMinPlus n A B).countQueries oracle ≤
      2 * n ^ 2 + q * d ^ 2 * (2 * n * Nat.clog 2 (2 * n)) + n ^ 2 * q := by
  dsimp only
  rw [fredmanMinPlus, FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_bind]
  set d := fredmanBlockSize n
  set q := fredmanNumBlocks n
  have hfin (M : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
      (FreeM.tabulateMatrix n n fun i k => LEQuery.ask ⊤ (untrop (M i k))).countQueries
        oracle = n ^ 2 := by
    rw [FreeM.countQueries_eq_cost_one, FreeM.cost_tabulateMatrix]
    simp [LEQuery.ask, sq]
  have hsort :
      (FreeM.tabulate q fun b => FreeM.tabulateMatrix d d fun r s =>
        if r.val < s.val then
          if hr : b.val * d + r.val < n then
            if hs : b.val * d + s.val < n then
              List.mergeSortM
                (diffList A B
                  ((FreeM.tabulateMatrix n n fun i k => LEQuery.ask ⊤ (untrop (A i k))).eval oracle)
                  ((FreeM.tabulateMatrix n n fun k j => LEQuery.ask ⊤ (untrop (B k j))).eval oracle)
                  ⟨b.val * d + r.val, hr⟩ ⟨b.val * d + s.val, hs⟩)
                comparePairLe
            else pure []
          else pure []
        else pure []).countQueries oracle ≤
      q * d ^ 2 * (2 * n * Nat.clog 2 (2 * n)) := by
    rw [FreeM.countQueries_eq_cost_one, FreeM.cost_tabulate]
    calc ∑ b : Fin q, (FreeM.tabulateMatrix d d _).cost oracle (fun _ => 1)
        ≤ ∑ _b : Fin q, d ^ 2 * (2 * n * Nat.clog 2 (2 * n)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [FreeM.cost_tabulateMatrix]
          calc ∑ r : Fin d, ∑ s : Fin d, _
              ≤ ∑ _r : Fin d, ∑ _s : Fin d, (2 * n * Nat.clog 2 (2 * n)) := by
                refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
                rw [← FreeM.countQueries_eq_cost_one]
                split_ifs with _ hr hs
                · refine (countQueries_mergeSortM_pair_le oracle _).trans ?_
                  have hlen := length_diffList_le A B
                    ((FreeM.tabulateMatrix n n fun i k =>
                      LEQuery.ask ⊤ (untrop (A i k))).eval oracle)
                    ((FreeM.tabulateMatrix n n fun k j =>
                      LEQuery.ask ⊤ (untrop (B k j))).eval oracle)
                    ⟨b.val * d + r.val, hr⟩ ⟨b.val * d + s.val, hs⟩
                  exact Nat.mul_le_mul hlen (Nat.clog_mono_right 2 hlen)
                all_goals simp
            _ = d ^ 2 * (2 * n * Nat.clog 2 (2 * n)) := by simp [sq, mul_assoc]
      _ = q * d ^ 2 * (2 * n * Nat.clog 2 (2 * n)) := by simp [mul_assoc]
  have hmin (f : Fin n → Fin n → Fin q → MinTropical (WithTop ℤ)) :
      (FreeM.tabulateMatrix n n fun i j => minVecQ (f i j)).countQueries oracle ≤ n ^ 2 * q := by
    rw [FreeM.countQueries_eq_cost_one, FreeM.cost_tabulateMatrix]
    calc ∑ i : Fin n, ∑ j : Fin n, (minVecQ (f i j)).cost oracle (fun _ => 1)
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, q :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
            rw [← FreeM.countQueries_eq_cost_one]
            exact countQueries_minVecQ_le oracle _
      _ = n ^ 2 * q := by simp [sq, mul_assoc]
  rw [hfin A, hfin B]
  refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hsort (hmin _)) _) _).trans ?_
  omega

/-- Real-valued block-balance bound for `n ≥ 1` turning `countQueries_fredmanMinPlus_nat_le` into
`12 * n ^ (5 / 2) * √(⌈log₂ (2 n)⌉ + 1)`. -/
private lemma fredmanMinPlus_real_balance {n : ℕ} (hn : 1 ≤ n) :
    let d := fredmanBlockSize n
    let q := fredmanNumBlocks n
    let L := Nat.clog 2 (2 * n) + 1
    2 * (n : ℝ) ^ 2 + (q : ℝ) * (d : ℝ) ^ 2 * (2 * (n : ℝ) * (L : ℝ)) + (n : ℝ) ^ 2 * (q : ℝ) ≤
      12 * (n : ℝ) ^ ((5 : ℝ) / 2) * √(L : ℝ) := by
  dsimp only
  set d := fredmanBlockSize n
  set q := fredmanNumBlocks n
  set L := Nat.clog 2 (2 * n) + 1
  have hd_pos : 1 ≤ d := fredmanBlockSize_pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow52 : (n : ℝ) ^ ((5 : ℝ) / 2) = (n : ℝ) ^ 2 * √(n : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_add hn_pos]
    congr 1; norm_num
  rw [hpow52]
  have hsqrtL1 : (1 : ℝ) ≤ √(L : ℝ) := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ L) : (1 : ℝ) ≤ L)
  have hsqrtn1 : (1 : ℝ) ≤ √(n : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have hterm1 : 2 * (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) ^ 2 * √(n : ℝ)) * √(L : ℝ) := by
    nlinarith [mul_le_mul hsqrtn1 hsqrtL1 zero_le_one (by positivity)]
  by_cases hnL : n < L
  · have hd1 : d = 1 := by
      simp [d, fredmanBlockSize, L, Nat.div_eq_of_lt hnL]
    have hq1 : q = n := by
      simp [q, fredmanNumBlocks, show fredmanBlockSize n = 1 from hd1]
    have hsqrt_le : √(n : ℝ) ≤ √(L : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hnL.le)
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hL_le : L ≤ 4 * n := by
      have hclog : Nat.clog 2 (2 * n) ≤ 2 * n :=
        (Nat.clog_le_iff_le_pow one_lt_two).2 (Nat.lt_two_pow_self (n := 2 * n)).le
      omega
    have hn_le_prod : (n : ℝ) ≤ √(n : ℝ) * √(L : ℝ) := by nlinarith
    have hL_le_prod : (L : ℝ) ≤ 4 * (√(n : ℝ) * √(L : ℝ)) := by cast_linarith [hL_le, hn_le_prod]
    rw [hd1, hq1]
    cast_nlinarith [hterm1, hn_le_prod, hL_le_prod]
  · have hdiv_pos : 1 ≤ n / L := Nat.div_pos (by omega) (by omega)
    have hd_eq : d = Nat.sqrt (n / L) := max_eq_right (Nat.sqrt_pos.2 hdiv_pos)
    have hd_sq_le : d ^ 2 ≤ n / L := by rw [sq, hd_eq]; exact Nat.sqrt_le (n / L)
    have hdiv_lt : n / L < (d + 1) ^ 2 := by rw [sq, hd_eq]; exact Nat.lt_succ_sqrt (n / L)
    have hd_sq_real : (d : ℝ) ^ 2 * (L : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right L hd_sq_le).trans (Nat.div_mul_le_self n L)
    have hn_le_4d2L : n ≤ 4 * d ^ 2 * L := by
      have h1 : n < (n / L + 1) * L := by
        have hdm := Nat.div_add_mod n L
        have hmod := Nat.mod_lt n (by omega : 0 < L)
        have hexp : (n / L + 1) * L = L * (n / L) + L := by ring
        omega
      have h2 : n / L + 1 ≤ (d + 1) ^ 2 := hdiv_lt
      have h3 : (d + 1) ^ 2 ≤ 4 * d ^ 2 := by nlinarith
      have := Nat.mul_le_mul_right L (h2.trans h3)
      omega
    have hqd_nat : q * d ≤ 2 * n := by
      have h1 : q * d ≤ n + d - 1 := by
        simpa [q, fredmanNumBlocks] using Nat.div_mul_le_self (n + d - 1) d
      have hdn : d ≤ n := (Nat.le_self_pow (by norm_num) d).trans
        (hd_sq_le.trans (Nat.div_le_self n L))
      omega
    have hqd_le : (q : ℝ) * (d : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hqd_nat
    have hd_le_sqrt : (d : ℝ) * √(L : ℝ) ≤ √(n : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hd_sq_real
    have hq_le_sqrt : (q : ℝ) ≤ 6 * √(n : ℝ) * √(L : ℝ) := by
      have hsqrt_lb : √(n : ℝ) ≤ 3 * (d : ℝ) * √(L : ℝ) := by
        have h1 : (n : ℝ) ≤ (3 * (d : ℝ) * √(L : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          cast_nlinarith [hn_le_4d2L]
        exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
      have hmul : (q : ℝ) * √(n : ℝ) ≤ 6 * (n : ℝ) * √(L : ℝ) := by
        calc (q : ℝ) * √(n : ℝ)
            ≤ (q : ℝ) * (3 * (d : ℝ) * √(L : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_lb (by positivity)
          _ = 3 * ((q : ℝ) * (d : ℝ)) * √(L : ℝ) := by ring
          _ ≤ 3 * (2 * (n : ℝ)) * √(L : ℝ) := by gcongr
          _ = 6 * (n : ℝ) * √(L : ℝ) := by ring
      have hsqrt_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith
    have hterm2 : (q : ℝ) * (d : ℝ) ^ 2 * (2 * (n : ℝ) * (L : ℝ)) ≤
        4 * ((n : ℝ) ^ 2 * √(n : ℝ)) * √(L : ℝ) := by
      have hLsq : √(L : ℝ) * √(L : ℝ) = (L : ℝ) := Real.mul_self_sqrt (by positivity)
      calc (q : ℝ) * (d : ℝ) ^ 2 * (2 * (n : ℝ) * (L : ℝ))
          = 2 * ((q : ℝ) * (d : ℝ)) * (n : ℝ) * ((d : ℝ) * √(L : ℝ)) * √(L : ℝ) := by
            conv_lhs => rw [← hLsq]
            ring
        _ ≤ 2 * (2 * (n : ℝ)) * (n : ℝ) * √(n : ℝ) * √(L : ℝ) := by gcongr
        _ = 4 * ((n : ℝ) ^ 2 * √(n : ℝ)) * √(L : ℝ) := by ring
    have hterm3 : (n : ℝ) ^ 2 * (q : ℝ) ≤ 6 * ((n : ℝ) ^ 2 * √(n : ℝ)) * √(L : ℝ) := by
      calc (n : ℝ) ^ 2 * (q : ℝ)
          ≤ (n : ℝ) ^ 2 * (6 * √(n : ℝ) * √(L : ℝ)) :=
            mul_le_mul_of_nonneg_left hq_le_sqrt (by positivity)
        _ = 6 * ((n : ℝ) ^ 2 * √(n : ℝ)) * √(L : ℝ) := by ring
    linarith

/-- **Comparison-complexity upper bound for the mergesort-based `(min, +)` product**
(after [Fredman1976]; comparison-only variant using `List.mergeSortM`, as opposed to the
`O(n^{5/2})` non-uniform decision-tree bound with additions in [Fredman1976, Theorem 1]): for every
`n`, every oracle, and all `A, B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))`,
`fredmanMinPlus n A B` makes at most `12 * n ^ (5 / 2) * √(⌈log₂ (2 n)⌉ + 1)` scalar comparisons. -/
theorem countQueries_fredmanMinPlus_le (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (n : ℕ) (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (((fredmanMinPlus n A B).countQueries oracle : ℕ) : ℝ) ≤
      12 * (n : ℝ) ^ ((5 : ℝ) / 2) * √((Nat.clog 2 (2 * n) + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (fredmanMinPlus 0 A B).countQueries oracle = 0 := by
      rw [FreeM.countQueries_eq_cost_one]
      simp [fredmanMinPlus, fredmanNumBlocks, FreeM.cost_tabulateMatrix, FreeM.cost_tabulate]
    rw [h0]
    simp only [Nat.cast_zero, Real.zero_rpow (by norm_num : (5 : ℝ) / 2 ≠ 0), mul_zero, zero_mul,
      le_refl]
  · have hnat := countQueries_fredmanMinPlus_nat_le oracle n A B
    have h1 : (((fredmanMinPlus n A B).countQueries oracle : ℕ) : ℝ) ≤
        2 * (n : ℝ) ^ 2 + (fredmanNumBlocks n : ℝ) * (fredmanBlockSize n : ℝ) ^ 2 *
          (2 * (n : ℝ) * (Nat.clog 2 (2 * n) : ℝ)) + (n : ℝ) ^ 2 * (fredmanNumBlocks n : ℝ) := by
      exact_mod_cast hnat
    have hclogL : (Nat.clog 2 (2 * n) : ℝ) ≤ ((Nat.clog 2 (2 * n) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ _
    have hnonneg : (0 : ℝ) ≤ (fredmanNumBlocks n : ℝ) * (fredmanBlockSize n : ℝ) ^ 2 *
        (2 * (n : ℝ)) := by positivity
    have hreal : (((fredmanMinPlus n A B).countQueries oracle : ℕ) : ℝ) ≤
        2 * (n : ℝ) ^ 2 + (fredmanNumBlocks n : ℝ) * (fredmanBlockSize n : ℝ) ^ 2 *
          (2 * (n : ℝ) * ((Nat.clog 2 (2 * n) + 1 : ℕ) : ℝ)) +
          (n : ℝ) ^ 2 * (fredmanNumBlocks n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hclogL hnonneg
      nlinarith
    exact hreal.trans (fredmanMinPlus_real_balance hn)

/-! ### Section 3: Comparison-counted APSP via log-free Kleene block recursion -/

/-- Entrywise tropical matrix addition (`min`) charging `m ^ 2` explicit `LEQuery.ask` comparisons,
so Kleene block-APSP (`D + CAB` and `As + ABA`) performs zero uncharged comparisons. -/
private def minMatQ (m : ℕ)
    (A B : Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ))) :
    FreeM (LEQuery (WithTop ℤ)) (Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ))) :=
  FreeM.tabulateMatrix m m fun i j => do
    let b ← LEQuery.ask (untrop (A i j)) (untrop (B i j))
    return if b then A i j else B i j

private lemma eval_minMatQ (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b)) (m : ℕ)
    (A B : Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ))) :
    (minMatQ m A B).eval oracle = A + B := by
  rw [minMatQ, FreeM.eval_tabulateMatrix]
  ext i j
  rw [Matrix.of_apply, Matrix.add_apply, FreeM.eval_bind, FreeM.eval_pure, LEQuery.eval_ask,
    horacle]
  by_cases h : untrop (A i j) ≤ untrop (B i j)
  · simp only [decide_eq_true h, ↓reduceIte]
    exact (add_eq_left (untrop_le_iff.1 h)).symm
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    exact (add_eq_right (untrop_le_iff.1 (le_of_not_ge h))).symm

private lemma countQueries_minMatQ (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι) (m : ℕ)
    (A B : Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ))) :
    (minMatQ m A B).countQueries oracle = m ^ 2 := by
  rw [minMatQ, FreeM.countQueries_eq_cost_one, FreeM.cost_tabulateMatrix]
  simp [LEQuery.ask, FreeM.cost_lift, sq]

/-- Comparison-query count bound for `apspViaMinPlus mp minMatQ W` from any `(min, +)` product
subroutine `mp` whose query-count bound `τ` is nonnegative, monotone, and scales by at least `4×`
per doubling. -/
private lemma countQueries_apspViaMinPlus_minMatQ_le
    (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    {mp : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      FreeM (LEQuery (WithTop ℤ)) (Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)))}
    {τ : ℕ → ℝ} (hτ0 : ∀ m, 0 ≤ τ m) (hmono : Monotone τ)
    (hdoubleτ : ∀ m, 1 ≤ m → 4 * τ m ≤ τ (2 * m))
    (hmp : ∀ m A B, (((mp m A B).countQueries oracle : ℕ) : ℝ) ≤ τ m)
    {n : ℕ} (hn : 1 ≤ n) (W : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (((apspViaMinPlus mp minMatQ W).countQueries oracle : ℕ) : ℝ) ≤
      3 * τ (2 * n) + 4 * (n : ℝ) ^ 2 := by
  let σ : ℕ → ℝ := fun m => (m : ℝ) ^ 2
  have hσ0 (m : ℕ) : 0 ≤ σ m := by dsimp only [σ]; positivity
  have hdoubleσ (m : ℕ) (_hm : 1 ≤ m) : 4 * σ m ≤ σ (2 * m) := by
    dsimp only [σ]; cast_linarith
  have hgen : ∀ {α : Type} (p : FreeM (LEQuery (WithTop ℤ)) α),
      ((p.countQueries oracle : ℕ) : ℝ) = p.cost oracle (fun _ => (1 : ℝ)) := by
    intro α p
    induction p with
    | pure _ => simp
    | lift_bind q k ih =>
      change (((FreeM.lift q >>= k).countQueries oracle : ℕ) : ℝ) =
        (FreeM.lift q >>= k).cost oracle (fun _ => (1 : ℝ))
      rw [FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.cost_bind, FreeM.cost_lift]
      simp [ih]
  have hmp_real (m : ℕ) (A B : Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ))) :
      (mp m A B).cost oracle (fun _ => (1 : ℝ)) ≤ τ m := by
    rw [← hgen]; exact hmp m A B
  have hadd_real (m : ℕ) (A B : Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ))) :
      (minMatQ m A B).cost oracle (fun _ => (1 : ℝ)) ≤ σ m := by
    rw [← hgen, countQueries_minMatQ]; dsimp only [σ]; exact_mod_cast le_rfl
  rw [hgen]
  refine (cost_apspViaMinPlus_le oracle (fun _ => (1 : ℝ)) hτ0 hσ0 hdoubleτ hdoubleσ
    hmp_real hadd_real W).trans ?_
  set k := Nat.clog 2 (max n 1)
  have hk_le : 2 ^ k ≤ 2 * n := by
    rw [show k = Nat.clog 2 n by simp [k, max_eq_left hn]]
    rcases eq_or_lt_of_le hn with rfl | hgt
    · norm_num
    · have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two hgt
      have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 hgt
      calc 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hpos]
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 hlt.le
  have hτ_le : τ (2 ^ k) ≤ τ (2 * n) := hmono hk_le
  have h2k_real : ((2 ^ k : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hk_le
  have hσ_le : σ (2 ^ k) ≤ 4 * (n : ℝ) ^ 2 := by
    dsimp only [σ]; nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ k)]
  linarith

/-- **Comparison-complexity APSP algorithm** in `FreeM (LEQuery (WithTop ℤ))` (after
[Fredman1976]): combines `fredmanMinPlus` and comparison-counted matrix addition with log-free
Kleene block-APSP (`apspViaMinPlus`), charging every comparison of matrix weights. -/
def fredmanAPSP {n : ℕ} (W : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    FreeM (LEQuery (WithTop ℤ)) (Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :=
  apspViaMinPlus fredmanMinPlus minMatQ W

/-- Correctness of `fredmanAPSP`: computes shortest distances for every matrix `W` with no
negative-weight cycle under any honest `≤` oracle on `WithTop ℤ`. -/
theorem isShortestDistances_fredmanAPSP (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b)) {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))} (hW : NoNegCycle W) :
    IsShortestDistances W ((fredmanAPSP W).eval oracle) :=
  isShortestDistances_apspViaMinPlus oracle (eval_fredmanMinPlus oracle horacle)
    (eval_minMatQ oracle horacle) hW

/-- **Comparison-complexity APSP upper bound** (after [Fredman1976]; mergesort-based
comparison-only variant with comparison-counted Kleene matrix additions): for every `n` and every
oracle, `fredmanAPSP W` makes at most `208 * n ^ (5 / 2) * √(⌈log₂ (4 n)⌉ + 1)` scalar comparisons
(no extra `log n` factor). -/
theorem countQueries_fredmanAPSP_le (oracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι)
    {n : ℕ} (W : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (((fredmanAPSP W).countQueries oracle : ℕ) : ℝ) ≤
      208 * (n : ℝ) ^ ((5 : ℝ) / 2) * √((Nat.clog 2 (4 * n) + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hblk0 : ∀ (k : ℕ) (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical (WithTop ℤ))),
        k = 0 → (apspBlockRec fredmanMinPlus minMatQ k M).countQueries oracle = 0 := by
      rintro _ M rfl
      simp [apspBlockRec]
    have h0 : (fredmanAPSP W).countQueries oracle = 0 := by
      rw [fredmanAPSP, apspViaMinPlus, FreeM.countQueries_bind]
      simp [hblk0 _ _ (by decide : Nat.clog 2 (max 0 1) = 0)]
    rw [h0]
    simp only [Nat.cast_zero, Real.zero_rpow (by norm_num : (5 : ℝ) / 2 ≠ 0), mul_zero, zero_mul,
      le_refl]
  let τ : ℕ → ℝ := fun m =>
    12 * (m : ℝ) ^ ((5 : ℝ) / 2) * √((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ)
  have hτ0 (m : ℕ) : 0 ≤ τ m := by dsimp [τ]; positivity
  have hmono : Monotone τ := by
    intro a b hab
    dsimp only [τ]
    have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hpow := Real.rpow_le_rpow (by positivity) hab_r (by positivity : (0 : ℝ) ≤ 5 / 2)
    have hclog : √((Nat.clog 2 (2 * a) + 1 : ℕ) : ℝ) ≤ √((Nat.clog 2 (2 * b) + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt
        (by exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)
    gcongr
  have hdoubleτ (m : ℕ) (_hm : 1 ≤ m) : 4 * τ m ≤ τ (2 * m) := by
    dsimp only [τ]
    have hpow : ((2 * m : ℕ) : ℝ) ^ ((5 : ℝ) / 2) =
        (2 : ℝ) ^ ((5 : ℝ) / 2) * (m : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
    have h2_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (2 : ℝ) ≤ 5 / 2)
      have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith
    have hclog : √((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) ≤
        √((Nat.clog 2 (2 * (2 * m)) + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt
        (by exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)
    rw [hpow]
    calc 4 * (12 * (m : ℝ) ^ ((5 : ℝ) / 2) * √((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ))
        = 12 * (4 * (m : ℝ) ^ ((5 : ℝ) / 2)) * √((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) := by ring
      _ ≤ 12 * ((2 : ℝ) ^ ((5 : ℝ) / 2) * (m : ℝ) ^ ((5 : ℝ) / 2)) *
            √((Nat.clog 2 (2 * (2 * m)) + 1 : ℕ) : ℝ) := by gcongr
  refine (countQueries_apspViaMinPlus_minMatQ_le oracle hτ0 hmono hdoubleτ
    (countQueries_fredmanMinPlus_le oracle) hn W).trans ?_
  dsimp only [τ]
  rw [show 2 * (2 * n) = 4 * n by ring]
  have h252 : (2 : ℝ) ^ ((5 : ℝ) / 2) ≤ 17 / 3 := by
    have h1 : ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = 32 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
    nlinarith [Real.rpow_nonneg zero_le_two ((5 : ℝ) / 2)]
  have hpow : ((2 * n : ℕ) : ℝ) ^ ((5 : ℝ) / 2) ≤ (17 / 3) * (n : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right h252 (by positivity)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrtn1 : (1 : ℝ) ≤ √(n : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have hsqrtL1 : (1 : ℝ) ≤ √((Nat.clog 2 (4 * n) + 1 : ℕ) : ℝ) := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ Nat.clog 2 (4 * n) + 1) : (1 : ℝ) ≤ _)
  have hpow52 : (n : ℝ) ^ ((5 : ℝ) / 2) = (n : ℝ) ^ 2 * √(n : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_add hn_pos]
    congr 1; norm_num
  have hsq_term : 4 * (n : ℝ) ^ 2 ≤
      4 * (n : ℝ) ^ ((5 : ℝ) / 2) * √((Nat.clog 2 (4 * n) + 1 : ℕ) : ℝ) := by
    rw [hpow52]
    nlinarith [mul_le_mul hsqrtn1 hsqrtL1 zero_le_one (by positivity)]
  have htau_term :
      3 * (12 * ((2 * n : ℕ) : ℝ) ^ ((5 : ℝ) / 2) * √((Nat.clog 2 (4 * n) + 1 : ℕ) : ℝ)) ≤
        204 * (n : ℝ) ^ ((5 : ℝ) / 2) * √((Nat.clog 2 (4 * n) + 1 : ℕ) : ℝ) := by
    calc 3 * (12 * ((2 * n : ℕ) : ℝ) ^ ((5 : ℝ) / 2) * √((Nat.clog 2 (4 * n) + 1 : ℕ) : ℝ))
        ≤ 3 * (12 * ((17 / 3) * (n : ℝ) ^ ((5 : ℝ) / 2)) *
            √((Nat.clog 2 (4 * n) + 1 : ℕ) : ℝ)) := by gcongr
      _ = 204 * (n : ℝ) ^ ((5 : ℝ) / 2) * √((Nat.clog 2 (4 * n) + 1 : ℕ) : ℝ) := by ring
  linarith

end Cslib.Query
