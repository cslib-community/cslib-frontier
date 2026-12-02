/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.BPlusTree.NodeAccess.Query
public import CslibFrontier.DataStructure.BPlusTree.Range

/-!
# Linked-leaf closed-interval range queries on B+-trees

Closed-interval range queries (`rangeR`) over the linked-leaf `PFunctor.FreeM` page-read oracle of
`Cslib.DataStructure.BPlusTree.NodeAccess`, implementing the classic B+-tree index-descent plus
sequential leaf-chain scan of [Comer][Comer1979], Section 3 ("B+-Trees", Figure 13, pp. 129–130).

Unlike a classic B-tree range walk (which traverses two root-to-leaf boundary paths for up to
`2 * height + K / (t - 1)` page reads), `rangeR heightFuel leafFuel lo hi root`:
1. Returns `[]` with `0` page reads when `¬ lo ≤ hi`.
2. Descends **once** from `root` to the leaf for `lo` via `locateLeafR heightFuel lo root`
   (`≤ tr.height` page reads), scanning that landing leaf in memory.
3. Follows `NodeView.leaf _ next` links via `scanLeafChain lo hi leafFuel next` only while every
   entry in the current leaf satisfies `p.1 ≤ hi`, stopping immediately upon hitting a key `> hi`
   or `none`.

Because every leaf strictly after the landing leaf has all keys `> lo` and (except possibly the
final stopping leaf) all keys `≤ hi`, every non-final linked leaf contributes all of its at least
`t - 1` entries to `BPlusTree.range lo hi tr`. Consequently, on any well-formed `IsWF t tr` with
`Denotes s root tr`, `tr.height ≤ heightFuel`, and `tr.leaves.length - 1 ≤ leafFuel`:
* `eval s (rangeR heightFuel leafFuel lo hi root) = BPlusTree.range lo hi tr`, and
* `countQueries s (rangeR heightFuel leafFuel lo hi root) ≤ tr.height + (BPlusTree.range lo hi
  tr).length / (t - 1) + 1 ≤ Nat.log t tr.size + (BPlusTree.range lo hi tr).length / (t - 1) + 2`.

## Main definitions

* `Cslib.DataStructure.BPlusTree.NodeAccess.scanLeafChain`: sequential scan along linked leaf
  pages until encountering a key strictly above `hi`, `none`, or `fuel = 0`.
* `Cslib.DataStructure.BPlusTree.NodeAccess.rangeR`: linked-leaf closed-interval query `[lo, hi]`.

## Main results

* `Cslib.DataStructure.BPlusTree.NodeAccess.countQueries_rangeR_le_fuel`: universal
  `≤ heightFuel + leafFuel` page-read bound over arbitrary stores.
* `Cslib.DataStructure.BPlusTree.NodeAccess.eval_rangeR`: exact agreement with `BPlusTree.range`.
* `Cslib.DataStructure.BPlusTree.NodeAccess.countQueries_rangeR_le`,
  `Cslib.DataStructure.BPlusTree.NodeAccess.countQueries_rangeR_le_log`: sharp single-descent
  `tr.height + K / (t - 1) + 1` and `O(log_t N + K / t)` page-read bounds.

## References

* [D. Comer, *The Ubiquitous B-Tree*][Comer1979], Section 3 ("B-Tree Variants", "B+-Trees",
  Figure 13), pp. 129–130.
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*,
  Chapter 18][CLRS2009]

The formal statements and exact constants here are original to this repository, formalizing the
linked-leaf sequential scan of [Comer1979], Section 3, pp. 129–130.
-/

public section

namespace Cslib.DataStructure.BPlusTree.NodeAccess

open PFunctor.FreeM Cslib.DataStructure

variable {α β H : Type} [LinearOrder α]

/-- Follow linked leaf pages starting at `cur`, collecting entries in `[lo, hi]` until `cur` is
`none`, a leaf contains a key strictly above `hi`, or `fuel` reaches `0`. -/
@[expose] def scanLeafChain (lo hi : α) : ℕ → Option H → NodeM α β H (List (α × β))
  | 0, _ => pure []
  | _, none => pure []
  | fuel + 1, some h => do
    match ← readNode h with
    | .leaf entries next =>
      let here := SortedAssoc.range lo hi entries
      if entries.all fun p => decide (p.1 ≤ hi) then
        return here ++ (← scanLeafChain lo hi fuel next)
      else
        pure here
    | .node _ _ => pure []

/-- Linked-leaf closed-interval query `[lo, hi]` on a B+-tree: descends once to the leaf for `lo`
via `locateLeafR` (budget `heightFuel`) and scans linked leaf pages via `scanLeafChain` (budget
`leafFuel`) ([Comer1979], Section 3, pp. 129–130). -/
@[expose] def rangeR (heightFuel leafFuel : ℕ) (lo hi : α) (root : H) :
    NodeM α β H (List (α × β)) :=
  if lo ≤ hi then do
    match ← locateLeafR heightFuel lo root with
    | none => pure []
    | some (entries, next) =>
      let here := SortedAssoc.range lo hi entries
      if entries.all fun p => decide (p.1 ≤ hi) then
        return here ++ (← scanLeafChain lo hi leafFuel next)
      else
        pure here
  else
    pure []

/-! ### Universal fuel bound -/

private theorem countQueries_scanLeafChain_le_fuel (s : Store α β H) (lo hi : α) (fuel : ℕ)
    (cur : Option H) :
    countQueries s (scanLeafChain lo hi fuel cur) ≤ fuel := by
  induction fuel generalizing cur with
  | zero => exact le_rfl
  | succ fuel ih =>
    cases cur with
    | none => simp only [scanLeafChain, countQueries_pure, Nat.zero_le]
    | some h =>
      simp only [scanLeafChain, countQueries_bind, countQueries_readNode, eval_readNode]
      cases s h with
      | node _ _ => dsimp only; simp only [countQueries_pure]; omega
      | leaf entries next =>
        dsimp only
        split_ifs
        · simp only [countQueries_bind, countQueries_pure]
          have := ih next
          omega
        · simp only [countQueries_pure]; omega

/-- Under every store `s` (even cyclic or malformed), `rangeR heightFuel leafFuel` issues at most
`heightFuel + leafFuel` page reads. -/
theorem countQueries_rangeR_le_fuel (s : Store α β H) (heightFuel leafFuel : ℕ)
    (lo hi : α) (root : H) :
    countQueries s (rangeR heightFuel leafFuel lo hi root) ≤ heightFuel + leafFuel := by
  simp only [rangeR]
  split_ifs
  · simp only [countQueries_bind]
    have h1 := countQueries_locateLeafR_le_fuel s heightFuel lo root
    cases eval s (locateLeafR heightFuel lo root) with
    | none => dsimp only; simp only [countQueries_pure]; omega
    | some p =>
      dsimp only
      split_ifs
      · simp only [countQueries_bind, countQueries_pure]
        have h2 := countQueries_scanLeafChain_le_fuel s lo hi leafFuel p.2
        omega
      · simp only [countQueries_pure]; omega
  · simp only [countQueries_pure, Nat.zero_le]

/-! ### Leaf-chain scan exactness and `K / (t - 1) + 1` bound -/

private def leafChainVisits (hi : α) : List (List (α × β)) → ℕ
  | [] => 0
  | entries :: rest =>
    1 + if entries.all fun p => decide (p.1 ≤ hi) then leafChainVisits hi rest else 0

private theorem range_append_of_not_all_le_hi {lo hi : α} {entries tail : List (α × β)}
    (hs : (entries ++ tail).IsSortedAssoc)
    (hnot : (entries.all fun p => decide (p.1 ≤ hi)) = false) :
    SortedAssoc.range lo hi (entries ++ tail) = SortedAssoc.range lo hi entries := by
  rw [SortedAssoc.range_append]
  have hgt : ∃ p ∈ entries, hi < p.1 := by
    rw [List.all_eq_false] at hnot
    obtain ⟨p, hp, hnp⟩ := hnot
    exact ⟨p, hp, not_le.mp (by simpa using hnp)⟩
  obtain ⟨p, hp, hphi⟩ := hgt
  have hlt := (List.isSortedAssoc_append_iff.mp hs).2.2
  have hnil : SortedAssoc.range lo hi tail = [] :=
    SortedAssoc.range_eq_nil_iff.mpr fun q hq => Or.inr (hphi.trans (hlt p hp q hq))
  rw [hnil, List.append_nil]

private theorem scanLeafChain_spec {s : Store α β H} {lo hi : α} {fuel : ℕ} {cur : Option H}
    {ls : List (List (α × β))} (hlc : LeafChain s cur ls none) (hs : ls.flatten.IsSortedAssoc)
    (hf : ls.length ≤ fuel) :
    eval s (scanLeafChain lo hi fuel cur) = SortedAssoc.range lo hi ls.flatten ∧
      countQueries s (scanLeafChain lo hi fuel cur) = leafChainVisits hi ls := by
  induction ls generalizing fuel cur with
  | nil =>
    have hnone : cur = none := hlc
    subst hnone
    cases fuel <;> simp [scanLeafChain, leafChainVisits]
  | cons entries rest ih =>
    cases fuel with
    | zero => simp only [List.length_cons] at hf; omega
    | succ fuel =>
      cases cur with
      | none => exact hlc.elim
      | some h =>
        obtain ⟨nxt, hsh, hlc'⟩ := hlc
        have hs' : (entries ++ rest.flatten).IsSortedAssoc := by
          simpa only [List.flatten_cons] using hs
        have hsr : rest.flatten.IsSortedAssoc := (List.isSortedAssoc_append_iff.mp hs').2.1
        simp only [scanLeafChain, eval_bind, countQueries_bind, eval_readNode,
          countQueries_readNode, hsh, leafChainVisits, List.flatten_cons]
        cases hall : entries.all fun p => decide (p.1 ≤ hi)
        · simp only [Bool.false_eq_true, ↓reduceIte, eval_pure, countQueries_pure, Nat.add_zero]
          exact ⟨(range_append_of_not_all_le_hi hs' hall).symm, trivial⟩
        · obtain ⟨hev, hq⟩ :=
            ih (fuel := fuel) hlc' hsr (by simp only [List.length_cons] at hf; omega)
          simp only [↓reduceIte, eval_bind, countQueries_bind, eval_pure, countQueries_pure,
            hev, hq, SortedAssoc.range_append, Nat.add_zero]
          exact ⟨trivial, trivial⟩

private theorem leafChainVisits_mul_le {t : ℕ} {lo hi : α} {ls : List (List (α × β))}
    (hlen : ∀ l ∈ ls, t - 1 ≤ l.length) (hlo : ∀ p ∈ ls.flatten, lo ≤ p.1) :
    (t - 1) * (leafChainVisits hi ls - 1) ≤ (SortedAssoc.range lo hi ls.flatten).length := by
  induction ls with
  | nil => simp [leafChainVisits]
  | cons entries rest ih =>
    simp only [leafChainVisits, List.flatten_cons, SortedAssoc.range_append, List.length_append]
    cases hall : entries.all fun p => decide (p.1 ≤ hi)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_self, Nat.mul_zero,
        Nat.zero_le]
    · simp only [↓reduceIte]
      have hent : SortedAssoc.range lo hi entries = entries := by
        rw [SortedAssoc.range_def, List.filter_eq_self]
        intro p hp
        have h1 : lo ≤ p.1 := hlo p (List.mem_append_left _ hp)
        have h2 : p.1 ≤ hi := by
          have := (List.all_eq_true.mp hall) p hp
          simpa using this
        simp [h1, h2]
      have hge : t - 1 ≤ entries.length := hlen entries List.mem_cons_self
      have hih := ih (fun l hl => hlen l (List.mem_cons_of_mem _ hl))
        (fun p hp => hlo p (List.mem_append_right _ hp))
      rw [hent]
      cases rest with
      | nil => simp [leafChainVisits]
      | cons r rs =>
        have hpos : 1 ≤ leafChainVisits hi (r :: rs) := by simp only [leafChainVisits]; omega
        have hsub : 1 + leafChainVisits hi (r :: rs) - 1 =
            1 + (leafChainVisits hi (r :: rs) - 1) := by omega
        rw [hsub, Nat.mul_add, Nat.mul_one]
        omega

private theorem leafChainVisits_le_div {t : ℕ} (ht : 2 ≤ t) {lo hi : α} {ls : List (List (α × β))}
    (hlen : ∀ l ∈ ls, t - 1 ≤ l.length) (hlo : ∀ p ∈ ls.flatten, lo ≤ p.1) :
    leafChainVisits hi ls ≤ (SortedAssoc.range lo hi ls.flatten).length / (t - 1) + 1 := by
  have hmul := leafChainVisits_mul_le (hi := hi) hlen hlo
  have hpos : 0 < t - 1 := by omega
  have hdiv := Nat.div_add_mod (SortedAssoc.range lo hi ls.flatten).length (t - 1)
  have hmod := Nat.mod_lt (SortedAssoc.range lo hi ls.flatten).length hpos
  have hlt : (t - 1) * (leafChainVisits hi ls - 1) <
      (t - 1) * ((SortedAssoc.range lo hi ls.flatten).length / (t - 1) + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hle : leafChainVisits hi ls - 1 ≤
      (SortedAssoc.range lo hi ls.flatten).length / (t - 1) :=
    Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
  omega

/-! ### Exact `rangeR` agreement and single-descent `height + K / (t - 1) + 1` bound -/

private theorem rangeR_spec {t : ℕ} {s : Store α β H} {heightFuel leafFuel : ℕ} {root : H}
    {tr : BPlusTree α β} (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr)
    (hh : tr.height ≤ heightFuel) (hl : tr.leaves.length - 1 ≤ leafFuel) (lo hi : α) :
    eval s (rangeR heightFuel leafFuel lo hi root) = BPlusTree.range lo hi tr ∧
      countQueries s (rangeR heightFuel leafFuel lo hi root) ≤
        tr.height + (BPlusTree.range lo hi tr).length / (t - 1) + 1 := by
  by_cases hlohi : lo ≤ hi
  · obtain ⟨_, hdl⟩ := hd
    obtain ⟨⟨entries, nxt, pre, post, hev, hlv, hlc, hpre, hpost, hlen⟩, hq⟩ :=
      locateLeafR_spec (fuel := heightFuel) (k := lo) hdl hwf.searchInvariant hh
    have hto : tr.toList = pre.flatten ++ (entries ++ post.flatten) := by
      simp only [BPlusTree.toList, hlv, List.flatten_append, List.flatten_cons]
    have hs : (entries ++ post.flatten).IsSortedAssoc :=
      (List.isSortedAssoc_append_iff.mp (hto ▸ hwf.sorted)).2.1
    have hrange : BPlusTree.range lo hi tr = SortedAssoc.range lo hi (entries ++ post.flatten) := by
      rw [BPlusTree.range_eq hwf, hto, SortedAssoc.range_append,
        SortedAssoc.range_eq_nil_iff.mpr fun p hp => Or.inl (hpre p hp), List.nil_append]
    simp only [rangeR, hlohi, ↓reduceIte, eval_bind, countQueries_bind, hev, hrange]
    cases hall : entries.all fun p => decide (p.1 ≤ hi)
    · simp only [Bool.false_eq_true, ↓reduceIte, eval_pure, countQueries_pure, Nat.add_zero]
      exact ⟨(range_append_of_not_all_le_hi hs hall).symm,
        hq.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 1))⟩
    · have hpf : post.length ≤ leafFuel := by
        rw [hlv, List.length_append, List.length_cons] at hl; omega
      have hsr : post.flatten.IsSortedAssoc := (List.isSortedAssoc_append_iff.mp hs).2.1
      obtain ⟨hev', hq'⟩ := scanLeafChain_spec (lo := lo) (hi := hi) hlc hsr hpf
      have hv := leafChainVisits_le_div hwf.two_le (lo := lo) (hi := hi) hlen
        (fun p hp => (hpost p hp).le)
      have hlen_le : (SortedAssoc.range lo hi post.flatten).length ≤
          (SortedAssoc.range lo hi (entries ++ post.flatten)).length := by
        rw [SortedAssoc.range_append, List.length_append]; omega
      have hdiv_le := Nat.div_le_div_right (c := t - 1) hlen_le
      simp only [↓reduceIte, eval_bind, countQueries_bind, eval_pure, countQueries_pure,
        hev', hq', Nat.add_zero]
      exact ⟨SortedAssoc.range_append.symm, by omega⟩
  · have hnil : BPlusTree.range lo hi tr = [] := by
      rw [BPlusTree.range_eq hwf, SortedAssoc.range_eq_nil_iff]
      intro p _
      by_cases h : p.1 < lo
      · exact Or.inl h
      · exact Or.inr (lt_of_lt_of_le (not_le.mp hlohi) (not_lt.mp h))
    simp only [rangeR, hlohi, ↓reduceIte, eval_pure, countQueries_pure, hnil,
      Nat.zero_le, and_self]

/-- On a well-formed B+-tree, `rangeR` evaluates to `BPlusTree.range` whenever `Denotes s root tr`,
`tr.height ≤ heightFuel`, and `tr.leaves.length - 1 ≤ leafFuel`. -/
theorem eval_rangeR {t : ℕ} {s : Store α β H} {heightFuel leafFuel : ℕ} {root : H}
    {tr : BPlusTree α β} (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr)
    (hh : tr.height ≤ heightFuel) (hl : tr.leaves.length - 1 ≤ leafFuel) (lo hi : α) :
    eval s (rangeR heightFuel leafFuel lo hi root) = BPlusTree.range lo hi tr :=
  (rangeR_spec hwf hd hh hl lo hi).1

/-- Sharp single-descent linked-leaf page-read bound for `rangeR` on a well-formed B+-tree:
`countQueries s (rangeR heightFuel leafFuel lo hi root) ≤ tr.height + (BPlusTree.range lo hi
tr).length / (t - 1) + 1`. -/
theorem countQueries_rangeR_le {t : ℕ} {s : Store α β H} {heightFuel leafFuel : ℕ} {root : H}
    {tr : BPlusTree α β} (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr)
    (hh : tr.height ≤ heightFuel) (hl : tr.leaves.length - 1 ≤ leafFuel) (lo hi : α) :
    countQueries s (rangeR heightFuel leafFuel lo hi root) ≤
      tr.height + (BPlusTree.range lo hi tr).length / (t - 1) + 1 :=
  (rangeR_spec hwf hd hh hl lo hi).2

/-- Sharp logarithmic `O(log_t N + K / t)` page-read bound for linked-leaf `rangeR` on a
well-formed B+-tree. -/
theorem countQueries_rangeR_le_log {t : ℕ} {s : Store α β H} {heightFuel leafFuel : ℕ} {root : H}
    {tr : BPlusTree α β} (hwf : BPlusTree.IsWF t tr) (hd : Denotes s root tr)
    (hh : tr.height ≤ heightFuel) (hl : tr.leaves.length - 1 ≤ leafFuel) (lo hi : α) :
    countQueries s (rangeR heightFuel leafFuel lo hi root) ≤
      Nat.log t tr.size + (BPlusTree.range lo hi tr).length / (t - 1) + 2 :=
  (countQueries_rangeR_le hwf hd hh hl lo hi).trans (by have := hwf.height_le_log; omega)

end Cslib.DataStructure.BPlusTree.NodeAccess
