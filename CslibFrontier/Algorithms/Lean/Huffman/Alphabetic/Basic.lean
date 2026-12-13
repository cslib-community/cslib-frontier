/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import CslibFrontier.Algorithms.Lean.OptimalBST.Basic

/-!
# Optimal Alphabetic Binary Trees, Optimal-BST Bridge, and Phase 2 Reconstruction

An *alphabetic binary tree* for a nonempty leaf sequence `xs : List α` is a full binary
`CodeTree α` whose left-to-right fringe satisfies `t.leaves = xs`. Unlike unconstrained Huffman
coding (which may permute leaves freely), alphabetic coding fixes the left-to-right leaf order.

This module provides:
1. **Alphabetic optimality (`IsAlphabeticOptimal`)** over `CodeTree α`.
2. **Exact bijection with `OptimalBST.IsBST`** (`toBST`, `ofBST`): alphabetic `CodeTree ℕ`s on
   `List.range (n + 1)` correspond bijectively to `OptimalBST.IsBST 0 n` with identical cost under
   zero internal key weights `p = fun _ => 0` (`treeCost_toBST`, `weightedPathLength_ofBST`), so
   minimum alphabetic cost equals `OptimalBST.optCost (OptimalBST.knuthWeight (fun _ => 0) q) 0 n`
   (`weightedPathLength_eq_optCost_of_isAlphabeticOptimal`) and an optimal alphabetic tree exists
   for every nonempty leaf sequence (`exists_isAlphabeticOptimal`).
3. **Strict separation from unconstrained Huffman coding**
   (`exists_huffman_strictly_lt_alphabetic`): on weights `[1, 2, 1]`, the optimal unconstrained
   Huffman tree achieves `weightedPathLength ≤ 6`, strictly smaller than `7` attained by every
   alphabetic tree on `[0, 1, 2]`.
4. **Phase 2 linear-step alphabetic reconstruction from leaf depths** (`buildFromDepths`): a
   stack-based left-to-right merge algorithm that reconstructs the unique alphabetic `CodeTree`
   with a given `(symbol, depth)` list whenever one exists (`buildFromDepths_eq_some_iff`), in
   exact `2 * ds.length - 1` `pushMerge` calls (`ds.length - 1` merges)
   (`buildFromDepths_steps_eq`).

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.IsAlphabeticOptimal`: optimality among alphabetic `CodeTree`s
  preserving the left-to-right leaf list `xs`.
* `Cslib.Algorithms.Lean.Huffman.toBST`, `ofBST`: exact bijection between alphabetic `CodeTree`s
  and `OptimalBST.IsBST i j`.
* `Cslib.Algorithms.Lean.Huffman.buildFromDepths`: stack-based Phase 2 alphabetic tree
  reconstruction from `(symbol, depth)` pairs.
* `Cslib.Algorithms.Lean.Huffman.buildStackSteps`: exact `pushMerge` call count of Phase 2
  reconstruction.

## Main results

* `Cslib.Algorithms.Lean.Huffman.isBST_toBST`, `leaves_ofBST`, `ofBST_toBST`, `toBST_ofBST`:
  bijection between alphabetic `CodeTree ℕ`s and `OptimalBST.IsBST`.
* `Cslib.Algorithms.Lean.Huffman.treeCost_toBST`, `weightedPathLength_ofBST`,
  `weightedPathLength_eq_optCost_of_isAlphabeticOptimal`: exact cost equivalence with
  `OptimalBST.optCost` for zero internal key weights (`p = 0`).
* `Cslib.Algorithms.Lean.Huffman.CodeTree.weightedPathLength_map`: mapping leaf labels preserves
  `weightedPathLength` when weights agree along the map.
* `Cslib.Algorithms.Lean.Huffman.exists_isAlphabeticOptimal`: existence of an optimal alphabetic
  `CodeTree` for every nonempty leaf sequence.
* `Cslib.Algorithms.Lean.Huffman.exists_huffman_strictly_lt_alphabetic`: strict separation between
  unconstrained Huffman coding (`≤ 6`) and optimal alphabetic coding (`7`) on weights `[1, 2, 1]`.
* `Cslib.Algorithms.Lean.Huffman.buildFromDepths_eq_some_iff`: `buildFromDepths ds = some t` if and
  only if `t.leafDepths = ds`.
* `Cslib.Algorithms.Lean.Huffman.buildFromDepths_steps_eq`: exact linear `2 * ds.length - 1`
  `pushMerge` call count for Phase 2 reconstruction.

## References

* [GarsiaWachs1977] Adriano M. Garsia and Michelle L. Wachs, *A New Algorithm for Minimum Cost
  Binary Trees*, SIAM Journal on Computing 6(4), pp. 622–642, 1977.
* [Knuth1971] Donald E. Knuth, *Optimum Binary Search Trees*, Acta Informatica 1, pp. 14–25, 1971.
-/

public section

namespace Cslib.Algorithms.Lean.Huffman

open Cslib.Algorithms.Lean.OptimalBST

/-! ## Alphabetic optimality -/

/-- `t` is an optimal alphabetic binary code tree for leaf sequence `xs` and weight function `w`:
its left-to-right leaves are `xs`, and no `CodeTree` with leaves `xs` has smaller weighted external
path length. -/
@[expose] def IsAlphabeticOptimal {α β : Type*} [Add β] [Zero β] [LE β]
    (w : α → β) (xs : List α) (t : CodeTree α) : Prop :=
  t.leaves = xs ∧
    ∀ t' : CodeTree α, t'.leaves = xs → t.weightedPathLength w ≤ t'.weightedPathLength w

/-! ## Exact bijection with `OptimalBST.IsBST` for zero internal weights -/

/-- Convert any `CodeTree α` covering `j - i + 1` gaps starting at `i` into a `BinaryTree ℕ` whose
internal nodes carry the split keys `i + l.leaves.length`. -/
@[expose] def toBST {α : Type*} (i : ℕ) : CodeTree α → BinaryTree ℕ
  | .leaf _ => .nil
  | .branch l r =>
    let k := i + l.leaves.length
    .node k (toBST i l) (toBST k r)

/-- Convert a `BinaryTree ℕ` satisfying `OptimalBST.IsBST i j` into an alphabetic `CodeTree ℕ`
whose leaves are `List.range' i (j - i + 1)`. -/
@[expose] def ofBST : ℕ → BinaryTree ℕ → CodeTree ℕ
  | i, .nil => .leaf i
  | i, .node k l r => .branch (ofBST i l) (ofBST k r)

private theorem range'_eq_append_iff {i m : ℕ} {l r : List ℕ}
    (h : l ++ r = List.range' i m) :
    l = List.range' i l.length ∧ r = List.range' (i + l.length) r.length ∧
      l.length + r.length = m := by
  have hlen : l.length + r.length = m := by
    simpa [List.length_append, List.length_range'] using congrArg List.length h
  have hsplit : List.range' i m =
      List.range' i l.length ++ List.range' (i + l.length) r.length := by
    rw [← hlen, List.range'_append_1]
  rw [hsplit] at h
  have hlr := List.append_inj h (by simp [List.length_range'])
  exact ⟨hlr.1, hlr.2, hlen⟩

theorem isBST_toBST {α : Type*} {i j : ℕ} (hij : i ≤ j) {t : CodeTree α}
    (ht : t.leaves.length = j - i + 1) :
    IsBST i j (toBST i t) := by
  induction t generalizing i j with
  | leaf a =>
    simp only [CodeTree.leaves_leaf, List.length_singleton] at ht
    obtain rfl : i = j := by omega
    exact .nil i
  | branch l r ihl ihr =>
    simp only [CodeTree.leaves_branch, List.length_append] at ht
    have h1l := l.one_le_length_leaves
    have h1r := r.one_le_length_leaves
    exact .node (by omega) (by omega)
      (ihl (by omega) (by omega)) (ihr (by omega) (by omega))

theorem leaves_ofBST {i j : ℕ} {b : BinaryTree ℕ} (hb : IsBST i j b) :
    (ofBST i b).leaves = List.range' i (j - i + 1) := by
  induction hb with
  | nil i => simp [ofBST]
  | @node i j k l r hik hkj hl hr ihl ihr =>
    have h1 := hl.le
    have h2 := hr.le
    rw [ofBST, CodeTree.leaves_branch, ihl, ihr]
    have hlen : (k - 1 - i + 1) + (j - k + 1) = j - i + 1 := by omega
    have ha : i + (k - 1 - i + 1) = k := by omega
    simpa only [ha, hlen] using
      (List.range'_append_1 (s := i) (m := k - 1 - i + 1) (n := j - k + 1))

theorem ofBST_toBST {i m : ℕ} {t : CodeTree ℕ} (ht : t.leaves = List.range' i m) :
    ofBST i (toBST i t) = t := by
  induction t generalizing i m with
  | leaf a =>
    cases m with
    | zero => simp at ht
    | succ m =>
      simp only [CodeTree.leaves_leaf, List.range'_succ, List.cons.injEq] at ht
      exact congrArg CodeTree.leaf ht.1.symm
  | branch l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := range'_eq_append_iff ht
    simp only [toBST, ofBST, ihl hl, ihr hr]

theorem toBST_ofBST {i j : ℕ} {b : BinaryTree ℕ} (hb : IsBST i j b) :
    toBST i (ofBST i b) = b := by
  induction hb with
  | nil i => rfl
  | @node i j k l r hik hkj hl hr ihl ihr =>
    have hlen : (ofBST i l).leaves.length = k - i := by
      rw [leaves_ofBST hl, List.length_range']
      have := hl.le
      omega
    have hk : i + (ofBST i l).leaves.length = k := by omega
    simp only [ofBST, toBST, hk, ihl, ihr]

private theorem sum_map_range'_eq_sum_Icc {β : Type*} [AddCommMonoid β]
    (q : ℕ → β) (i m : ℕ) :
    ((List.range' i (m + 1)).map q).sum = ∑ g ∈ Finset.Icc i (i + m), q g := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range'_concat, Nat.one_mul, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, ← Nat.add_assoc,
      Finset.sum_Icc_succ_top (by omega : i ≤ i + m + 1)]

private theorem knuthWeight_zero_eq_weight_of_map {α β : Type*} [AddCommMonoid β]
    (w : α → β) (q : ℕ → β) {i j : ℕ} (hij : i ≤ j) {t : CodeTree α}
    (ht : t.leaves.map w = (List.range' i (j - i + 1)).map q) :
    knuthWeight (fun _ => 0) q i j = t.weight w := by
  rw [knuthWeight, Finset.sum_const_zero, zero_add, CodeTree.weight_eq_sum_leaves, ht,
    sum_map_range'_eq_sum_Icc, Nat.add_sub_of_le hij]

private theorem treeCost_toBST_of_map {α β : Type*} [AddCommMonoid β]
    (w : α → β) (q : ℕ → β) {i j : ℕ} (hij : i ≤ j) {t : CodeTree α}
    (ht : t.leaves.map w = (List.range' i (j - i + 1)).map q) :
    treeCost (knuthWeight (fun _ => 0) q) i j (toBST i t) = t.weightedPathLength w := by
  induction t generalizing i j with
  | leaf a => rfl
  | branch l r ihl ihr =>
    have hlen : l.leaves.length + r.leaves.length = j - i + 1 := by
      simpa [List.length_map, List.length_append, List.length_range'] using congrArg List.length ht
    have h1l := l.one_le_length_leaves
    have h1r := r.one_le_length_leaves
    have hsplit : List.range' i (j - i + 1) =
        List.range' i l.leaves.length ++ List.range' (i + l.leaves.length) r.leaves.length := by
      rw [← hlen, List.range'_append_1]
    rw [CodeTree.leaves_branch, List.map_append, hsplit, List.map_append] at ht
    have hlr := List.append_inj ht (by simp [List.length_range'])
    have hkl : i + l.leaves.length - 1 - i + 1 = l.leaves.length := by omega
    have hkr : j - (i + l.leaves.length) + 1 = r.leaves.length := by omega
    have ht_orig : (CodeTree.branch l r).leaves.map w = (List.range' i (j - i + 1)).map q := by
      rw [CodeTree.leaves_branch, List.map_append, hsplit, List.map_append, hlr.1, hlr.2]
    rw [toBST, treeCost, knuthWeight_zero_eq_weight_of_map w q hij ht_orig, CodeTree.weight_branch,
      ihl (by omega) (hkl.symm ▸ hlr.1), ihr (by omega) (hkr.symm ▸ hlr.2),
      CodeTree.weightedPathLength_branch]
    ac_rfl

/-- Exact cost identity: for zero internal key weights `p = fun _ => 0`, `OptimalBST.treeCost` of
`toBST i t` equals `t.weightedPathLength q`. -/
theorem treeCost_toBST {β : Type*} [AddCommMonoid β] (q : ℕ → β) {i j : ℕ} (hij : i ≤ j)
    {t : CodeTree ℕ} (ht : t.leaves = List.range' i (j - i + 1)) :
    treeCost (knuthWeight (fun _ => 0) q) i j (toBST i t) = t.weightedPathLength q :=
  treeCost_toBST_of_map q q hij (congrArg (List.map q) ht)

/-- Exact cost identity in the reverse direction: `OptimalBST.treeCost` of any `b` satisfying
`IsBST i j b` equals `(ofBST i b).weightedPathLength q`. -/
theorem weightedPathLength_ofBST {β : Type*} [AddCommMonoid β] (q : ℕ → β) {i j : ℕ}
    {b : BinaryTree ℕ} (hb : IsBST i j b) :
    (ofBST i b).weightedPathLength q = treeCost (knuthWeight (fun _ => 0) q) i j b := by
  rw [← treeCost_toBST q hb.le (leaves_ofBST hb), toBST_ofBST hb]

/-- Bridge to `OptimalBST.optCost`: any optimal alphabetic `CodeTree` on `List.range (n + 1)`
with leaf weights `q` attains exact cost `OptimalBST.optCost (knuthWeight (fun _ => 0) q) 0 n`. -/
theorem weightedPathLength_eq_optCost_of_isAlphabeticOptimal {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    (q : ℕ → β) (n : ℕ) {t : CodeTree ℕ}
    (hopt : IsAlphabeticOptimal q (List.range (n + 1)) t) :
    t.weightedPathLength q = optCost (knuthWeight (fun _ => 0) q) 0 n := by
  have hr : List.range (n + 1) = List.range' 0 (n - 0 + 1) := by
    simp [List.range_eq_range']
  have ht_bst : IsBST 0 n (toBST 0 t) :=
    isBST_toBST (Nat.zero_le n) (by rw [hopt.1, List.length_range]; omega)
  have hge : optCost (knuthWeight (fun _ => 0) q) 0 n ≤ t.weightedPathLength q := by
    rw [← treeCost_toBST q (Nat.zero_le n) (hr ▸ hopt.1)]
    exact optCost_le_treeCost _ ht_bst
  have hopt_tree : IsBST 0 n (optTree (knuthWeight (fun _ => 0) q) 0 n) :=
    isBST_optTree _ (Nat.zero_le n)
  have hle : t.weightedPathLength q ≤ optCost (knuthWeight (fun _ => 0) q) 0 n := by
    rw [← treeCost_optTree (knuthWeight (fun _ => 0) q) (Nat.zero_le n),
      ← weightedPathLength_ofBST q hopt_tree]
    exact hopt.2 _ (hr.symm ▸ leaves_ofBST hopt_tree)
  exact le_antisymm hle hge

/-- Mapping leaf symbols along `f` preserves `weightedPathLength` whenever `w₂ ∘ f = w₁`. -/
theorem CodeTree.weightedPathLength_map {α γ β : Type*} [Add β] [Zero β]
    {w₁ : α → β} {w₂ : γ → β} {f : α → γ} (t : CodeTree α) (hw : ∀ a, w₂ (f a) = w₁ a) :
    (t.map f).weightedPathLength w₂ = t.weightedPathLength w₁ := by
  induction t with
  | leaf a => rfl
  | branch l r ihl ihr =>
    simp [CodeTree.map, CodeTree.weightedPathLength_branch, CodeTree.weight_map _ hw, ihl, ihr]

/-- Existence of an optimal alphabetic `CodeTree` for every nonempty leaf sequence `xs`, obtained
by lifting `OptimalBST.optTree` through `ofBST`. -/
theorem exists_isAlphabeticOptimal {α β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    (w : α → β) {xs : List α} (hne : xs ≠ []) :
    ∃ t : CodeTree α, IsAlphabeticOptimal w xs t := by
  let n := xs.length - 1
  have hlen : xs.length = n + 1 := by
    have := List.length_pos_of_ne_nil hne
    omega
  let fb := xs.head hne
  let q : ℕ → β := fun i => w (xs.getD i fb)
  let b := optTree (knuthWeight (fun _ => 0) q) 0 n
  have hb : IsBST 0 n b := isBST_optTree _ (Nat.zero_le n)
  have hb_leaves : (ofBST 0 b).leaves = List.range (n + 1) := by
    simpa [List.range_eq_range'] using leaves_ofBST hb
  let t : CodeTree α := (ofBST 0 b).map (fun i => xs.getD i fb)
  have hmap_xs : (List.range (n + 1)).map (fun i => xs.getD i fb) = xs := by
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
    simp [List.getD_eq_getElem?_getD, hi₂]
  have ht_leaves : t.leaves = xs := by
    rw [CodeTree.leaves_map, hb_leaves, hmap_xs]
  have ht_wpl : t.weightedPathLength w = optCost (knuthWeight (fun _ => 0) q) 0 n := by
    rw [CodeTree.weightedPathLength_map (w₁ := q) (f := fun i => xs.getD i fb) (ofBST 0 b)
        (fun _ => rfl),
      weightedPathLength_ofBST q hb, treeCost_optTree _ (Nat.zero_le n)]
  refine ⟨t, ht_leaves, fun t' ht' => ?_⟩
  have hlen' : t'.leaves.length = n - 0 + 1 := by rw [ht', hlen]; omega
  have hmap' : t'.leaves.map w = (List.range' 0 (n - 0 + 1)).map q := by
    rw [ht', ← hmap_xs, List.map_map, ← List.range_eq_range']
    rfl
  rw [ht_wpl, ← treeCost_toBST_of_map w q (Nat.zero_le n) hmap']
  exact optCost_le_treeCost _ (isBST_toBST (Nat.zero_le n) hlen')

/-! ## Strict separation from unconstrained Huffman coding -/

private theorem alphabetic_cost_three_eq_seven {T : CodeTree (Fin 3)}
    (hleaves : T.leaves = [0, 1, 2]) :
    T.weightedPathLength (![1, 2, 1] : Fin 3 → ℕ) = 7 := by
  cases T with
  | leaf a => simp at hleaves
  | branch l r =>
    cases l with
    | leaf a =>
      cases r with
      | leaf b => simp at hleaves
      | branch rl rr =>
        cases rl with
        | leaf b =>
          cases rr with
          | leaf c =>
            simp only [CodeTree.leaves_branch, CodeTree.leaves_leaf, List.cons_append,
              List.nil_append, List.cons.injEq, and_true] at hleaves
            rcases hleaves with ⟨rfl, rfl, rfl⟩
            decide
          | branch rrl rrr =>
            have h := congrArg List.length hleaves
            have := rrl.one_le_length_leaves
            have := rrr.one_le_length_leaves
            simp at h; omega
        | branch rll rlr =>
          have h := congrArg List.length hleaves
          have := rll.one_le_length_leaves
          have := rlr.one_le_length_leaves
          have := rr.one_le_length_leaves
          simp at h; omega
    | branch ll lr =>
      cases ll with
      | leaf a =>
        cases lr with
        | leaf b =>
          cases r with
          | leaf c =>
            simp only [CodeTree.leaves_branch, CodeTree.leaves_leaf, List.cons_append,
              List.nil_append, List.cons.injEq, and_true] at hleaves
            rcases hleaves with ⟨rfl, rfl, rfl⟩
            decide
          | branch rl rr =>
            have h := congrArg List.length hleaves
            have := rl.one_le_length_leaves
            have := rr.one_le_length_leaves
            simp at h; omega
        | branch lrl lrr =>
          have h := congrArg List.length hleaves
          have := lrl.one_le_length_leaves
          have := lrr.one_le_length_leaves
          have := r.one_le_length_leaves
          simp at h; omega
      | branch lll llr =>
        have h := congrArg List.length hleaves
        have := lll.one_le_length_leaves
        have := llr.one_le_length_leaves
        have := lr.one_le_length_leaves
        have := r.one_le_length_leaves
        simp at h; omega

/-- **Strict separation between unconstrained Huffman coding and alphabetic coding**: on leaf order
`[0, 1, 2]` with weights `![1, 2, 1]`, the optimal unconstrained Huffman tree merges leaves `0` and
`2` first for `weightedPathLength ≤ 6` (in fact `= 6`), strictly less than `7` attained by every
alphabetic `CodeTree` with leaves `[0, 1, 2]`. -/
theorem exists_huffman_strictly_lt_alphabetic :
    let w : Fin 3 → ℕ := ![1, 2, 1]
    ∃ T_h : CodeTree (Fin 3),
      huffman w [0, 1, 2] = some T_h ∧
      T_h.weightedPathLength w ≤ 6 ∧
      ∀ T_a : CodeTree (Fin 3), T_a.leaves = [0, 1, 2] →
        T_h.weightedPathLength w < T_a.weightedPathLength w := by
  intro w
  obtain ⟨T_h, hT_h, _, _⟩ :=
    huffman_spec (w := w) (syms := [0, 1, 2]) (by decide) (fun _ _ => Nat.zero_le _)
  let T_wit : CodeTree (Fin 3) := .branch (.leaf 1) (.branch (.leaf 0) (.leaf 2))
  have hperm : T_wit.leaves.Perm [0, 1, 2] := by
    have : T_wit.leaves = [1, 0, 2] := rfl
    rw [this]
    exact List.Perm.swap 0 1 [2]
  have hle : T_h.weightedPathLength w ≤ 6 :=
    (huffman_optimal (fun _ _ => Nat.zero_le _) hT_h T_wit hperm).trans_eq (by decide)
  exact ⟨T_h, hT_h, hle, fun T_a hleaves => by
    rw [alphabetic_cost_three_eq_seven hleaves]; omega⟩

/-! ## Phase 2: Linear-step stack reconstruction from `(symbol, depth)` pairs -/

/-- Push subtree `t` at target depth `d` onto the right-to-left reconstruction stack `st`,
repeatedly combining adjacent equal-depth siblings of positive depth. -/
private def pushMerge {α : Type*} :
    List (CodeTree α × ℕ) → CodeTree α → ℕ → List (CodeTree α × ℕ)
  | (t₁, d₁) :: st, t₂, d₂ =>
    if d₁ = d₂ ∧ 0 < d₂ then
      pushMerge st (.branch t₁ t₂) (d₂ - 1)
    else
      (t₂, d₂) :: (t₁, d₁) :: st
  | [], t₂, d₂ => [(t₂, d₂)]

/-- Final reconstruction stack after feeding all `(symbol, depth)` pairs `ds` left-to-right. -/
private def buildStack {α : Type*} (ds : List (α × ℕ)) : List (CodeTree α × ℕ) :=
  ds.foldl (fun st p => pushMerge st (.leaf p.1) p.2) []

/-- Phase 2 of Garsia–Wachs: reconstruct the unique alphabetic `CodeTree α` whose `leafDepths`
equals `ds`, or `none` if no such alphabetic tree exists. -/
def buildFromDepths {α : Type*} (ds : List (α × ℕ)) : Option (CodeTree α) :=
  match buildStack ds with
  | [(t, 0)] => some t
  | _ => none

/-- Exact number of `pushMerge` calls performed when pushing `(t, d)` onto `st` (1 initial push
plus 1 per sibling merge). -/
private def pushMergeSteps {α : Type*} :
    List (CodeTree α × ℕ) → CodeTree α → ℕ → ℕ
  | (t₁, d₁) :: st, t₂, d₂ =>
    if d₁ = d₂ ∧ 0 < d₂ then
      1 + pushMergeSteps st (.branch t₁ t₂) (d₂ - 1)
    else
      1
  | [], _, _ => 1

/-- Exact total number of `pushMerge` calls performed by Phase 2 stack reconstruction on `ds`. -/
def buildStackSteps {α : Type*} (ds : List (α × ℕ)) : ℕ :=
  (ds.foldl (fun (acc : List (CodeTree α × ℕ) × ℕ) p =>
    (pushMerge acc.1 (.leaf p.1) p.2, acc.2 + pushMergeSteps acc.1 (.leaf p.1) p.2)) ([], 0)).2

private def stackDepths {α : Type*} (st : List (CodeTree α × ℕ)) : List (α × ℕ) :=
  (st.reverse.map fun p => p.1.leafDepths.map fun q => (q.1, q.2 + p.2)).flatten

private theorem stackDepths_pushMerge {α : Type*} (st : List (CodeTree α × ℕ))
    (t : CodeTree α) (d : ℕ) :
    stackDepths (pushMerge st t d) =
      stackDepths st ++ t.leafDepths.map fun q => (q.1, q.2 + d) := by
  induction st generalizing t d with
  | nil => simp [pushMerge, stackDepths]
  | cons p st ih =>
    rcases p with ⟨t₁, d₁⟩
    simp only [pushMerge]
    split_ifs with h
    · obtain ⟨hdeq, hpos⟩ := h
      subst hdeq
      rw [ih]
      have hbr : ((CodeTree.branch t₁ t).leafDepths.map fun q => (q.1, q.2 + (d₁ - 1))) =
          (t₁.leafDepths.map fun q => (q.1, q.2 + d₁)) ++
            (t.leafDepths.map fun q => (q.1, q.2 + d₁)) := by
        simp only [CodeTree.leafDepths, List.map_append, List.map_map, Function.comp_def]
        congr 1 <;> refine List.map_congr_left fun q _ => ?_ <;>
          simp only [Prod.mk.injEq, true_and] <;> omega
      rw [hbr, ← List.append_assoc]
      simp [stackDepths, List.reverse_cons, List.map_append, List.flatten_append]
    · simp [stackDepths, List.reverse_cons, List.map_append, List.flatten_append]

private theorem stackDepths_foldl_pushMerge {α : Type*} (ds : List (α × ℕ))
    (st : List (CodeTree α × ℕ)) :
    stackDepths (ds.foldl (fun s p => pushMerge s (.leaf p.1) p.2) st) =
      stackDepths st ++ ds := by
  induction ds generalizing st with
  | nil => simp
  | cons p ds ih =>
    simp only [List.foldl_cons, ih, stackDepths_pushMerge, CodeTree.leafDepths, List.map_cons,
      List.map_nil, zero_add, List.append_assoc, List.singleton_append]

private theorem foldl_pushMerge_leafDepths {α : Type*} (t : CodeTree α) :
    ∀ (k : ℕ) (st : List (CodeTree α × ℕ)),
      (∀ p ∈ st.head?, p.2 ≤ k) →
      (t.leafDepths.map fun p => (p.1, p.2 + k)).foldl
        (fun s p => pushMerge s (.leaf p.1) p.2) st = pushMerge st t k := by
  induction t with
  | leaf a =>
    intro k st _
    simp [CodeTree.leafDepths]
  | branch l r ihl ihr =>
    intro k st hst
    have hmap : ((CodeTree.branch l r).leafDepths.map fun p => (p.1, p.2 + k)) =
        (l.leafDepths.map fun p => (p.1, p.2 + (k + 1))) ++
          (r.leafDepths.map fun p => (p.1, p.2 + (k + 1))) := by
      simp only [CodeTree.leafDepths, List.map_append, List.map_map, Function.comp_def]
      congr 1 <;> refine List.map_congr_left fun q _ => ?_ <;>
        simp only [Prod.mk.injEq, true_and] <;> omega
    rw [hmap, List.foldl_append, ihl (k + 1) st (fun p hp => Nat.le_succ_of_le (hst p hp))]
    have hpush_l : pushMerge st l (k + 1) = (l, k + 1) :: st := by
      cases st with
      | nil => rfl
      | cons p st' =>
        have hp : p.2 ≤ k := hst p rfl
        simp only [pushMerge]
        rw [ite_eq_right (by omega)]
    rw [hpush_l, ihr (k + 1) ((l, k + 1) :: st) (fun p hp => by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
      exact hp ▸ le_rfl)]
    simp [pushMerge]

/-- **Exact characterization of Phase 2 reconstruction**: `buildFromDepths ds = some t` if and only
if `t.leafDepths = ds`. In particular, whenever an alphabetic `CodeTree` with depth list `ds`
exists, `buildFromDepths` recovers it uniquely. -/
theorem buildFromDepths_eq_some_iff {α : Type*} {ds : List (α × ℕ)} {t : CodeTree α} :
    buildFromDepths ds = some t ↔ t.leafDepths = ds := by
  constructor
  · intro h
    unfold buildFromDepths at h
    split at h
    · next t' hst =>
      obtain rfl := Option.some.inj h
      have hsd := stackDepths_foldl_pushMerge ds []
      change stackDepths (buildStack ds) = stackDepths [] ++ ds at hsd
      rw [hst] at hsd
      simpa [stackDepths] using hsd
    · cases h
  · rintro rfl
    have hfold := foldl_pushMerge_leafDepths t 0 [] (by simp)
    have hmap : (t.leafDepths.map fun p => (p.1, p.2 + 0)) = t.leafDepths := by simp
    rw [hmap] at hfold
    simp [buildFromDepths, buildStack, hfold, pushMerge]

private theorem pushMergeSteps_add_length {α : Type*} (st : List (CodeTree α × ℕ))
    (t : CodeTree α) (d : ℕ) :
    pushMergeSteps st t d + (pushMerge st t d).length = st.length + 2 := by
  induction st generalizing t d with
  | nil => simp [pushMergeSteps, pushMerge]
  | cons p st ih =>
    rcases p with ⟨t₁, d₁⟩
    simp only [pushMergeSteps, pushMerge]
    split_ifs
    · have := ih (.branch t₁ t) (d - 1)
      simp only [List.length_cons] at this ⊢
      omega
    · simp; omega

private theorem foldl_buildStackSteps_spec {α : Type*} (ds : List (α × ℕ))
    (st : List (CodeTree α × ℕ)) (c : ℕ) :
    let res := ds.foldl (fun (acc : List (CodeTree α × ℕ) × ℕ) p =>
      (pushMerge acc.1 (.leaf p.1) p.2, acc.2 + pushMergeSteps acc.1 (.leaf p.1) p.2)) (st, c)
    res.1 = ds.foldl (fun s p => pushMerge s (.leaf p.1) p.2) st ∧
      res.2 + res.1.length = c + st.length + 2 * ds.length := by
  induction ds generalizing st c with
  | nil => simp
  | cons p ds ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, h2⟩ := ih (pushMerge st (.leaf p.1) p.2) (c + pushMergeSteps st (.leaf p.1) p.2)
    have hstep := pushMergeSteps_add_length st (.leaf p.1) p.2
    exact ⟨h1, by omega⟩

/-- Exact linear `pushMerge` call-count invariant for Phase 2 (`buildFromDepths`): for every
`(symbol, depth)` list `ds`, `buildStackSteps ds + (buildStack ds).length = 2 * ds.length`. -/
private theorem buildStackSteps_add_length {α : Type*} (ds : List (α × ℕ)) :
    buildStackSteps ds + (buildStack ds).length = 2 * ds.length := by
  obtain ⟨h1, h2⟩ := foldl_buildStackSteps_spec ds [] 0
  simp only [buildStackSteps, buildStack]
  rw [← h1]
  simpa using h2

/-- When `buildFromDepths ds = some t`, Phase 2 terminates with a singleton stack `[(t, 0)]` after
exact `2 * ds.length - 1` calls to `pushMerge` (`ds.length` leaf pushes and `ds.length - 1`
sibling merges). -/
theorem buildFromDepths_steps_eq {α : Type*} {ds : List (α × ℕ)} {t : CodeTree α}
    (h : buildFromDepths ds = some t) :
    buildStackSteps ds = 2 * ds.length - 1 := by
  have hst : buildStack ds = [(t, 0)] := by
    unfold buildFromDepths at h
    split at h
    · next t' hst => exact Option.some.inj h ▸ hst
    · cases h
  have hsum := buildStackSteps_add_length ds
  rw [hst, List.length_singleton] at hsum
  omega

end Cslib.Algorithms.Lean.Huffman
