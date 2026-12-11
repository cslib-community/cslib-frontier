/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Alphabetic Code-Tree Surgery, Level Cuts, and Depth Equalization

This module provides the pure `CodeTree` geometric primitives underlying the Garsia–Wachs
optimality proof ([GarsiaWachs1977], [Kingston1988]):

1. **Depth sequences and leaf replacement** (`depths`, `replaceLeaves`).
2. **Depth-`d` level-cut skeletons and uniform-depth slice replacement** (`cutAtDepth`,
   `flatLeaves`, `flatDepths`, `forestLeaves`, `forestDepths`, `forestWpl`,
   `replaceUniformSlice`).
3. **Mirror reflection symmetry** (`mirror`, `isAlphabeticOptimal_mirror`).
4. **Leaf insertion without cost increase** (`insertAfterPrefix_le`).
5. **Step A0 depth equalization** (`exists_equal_depth_optimal`): equalizing the depths of an
   adjacent locally minimal pair in an optimal alphabetic tree by grafting/deleting across the
   splitting branch.
6. **Shallow subtree characterizations** at relative depth `0` and `1`
   (`eq_leaf_of_depth_zero`, `eq_branch_leaf_right_of_nonlast_depth_one`,
   `eq_branch_leaf_leaf_of_adj_depth_one`, `eq_branch_leaf_right_of_first_depth_one`,
   `eq_branch_left_leaf_of_last_depth_one`).

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.depths`: left-to-right leaf depth sequence.
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.replaceLeaves`: replace leaves while keeping tree
  shape and depths unchanged.
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.cutAtDepth`: cut a tree at depth `d` into a
  skeleton of subtrees.
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.flatLeaves`, `flatDepths`, `forestLeaves`,
  `forestDepths`, `forestWpl`: flattened leaf, depth, and cost aggregates over skeleton slices
  and uniform-depth forests.
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.mirror`: left-right reflection of a `CodeTree`.

## Main results

* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.replaceUniformSlice`: replacing a uniform-depth
  slice of `cutAtDepth d T` by a same-length, same-total-weight forest preserves outer depths and
  shifts total cost by the exact difference in `forestWpl`.
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.insertAfterPrefix_le`: inserting a leaf `z` after a
  prefix `X` with `z ≤ X.getLast` into a forest without increasing `forestWpl` or the last tree's
  weight.
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.exists_equal_depth_optimal`: Step A0 depth
  equalization for a locally minimal adjacent pair.

## Implementation notes

All surgery definitions live under `Cslib.Algorithms.Lean.Huffman.GarsiaWachs` so generic names
such as `depths` and `mirror` do not pollute `Cslib.Algorithms.Lean.Huffman`. The flattening
combinators (`flatLeaves`, `flatDepths`, `forestLeaves`, `forestDepths`, `forestWpl`) carry
`@[simp]` equation lemmas for `nil`, `cons`, `append`, and `map (·, d)` so downstream proofs
avoid multi-lemma `simp only` walls. The local grafting and deletion helpers (`graftRightmost`,
`deleteLeftmost`, `levelRight_cross`, `levelRight_le`) stay private to this module, exposing only
`exists_equal_depth_optimal`.

## References

* [GarsiaWachs1977] Adriano M. Garsia and Michelle L. Wachs, *A New Algorithm for Minimum Cost
  Binary Trees*, SIAM Journal on Computing 6(4), pp. 622–642, 1977.
* [Kingston1988] Jeffrey H. Kingston, *A New Proof of the Garsia–Wachs Algorithm*, Journal of
  Algorithms 9(1), pp. 129–136, 1988.
-/

public section

namespace Cslib.Algorithms.Lean.Huffman.GarsiaWachs

/-! ## Depth sequences, leaf replacement, and level-cut skeletons -/

section TreeBasics

variable {α γ : Type*}

/-- Sequence of root-to-leaf depths of `t` in left-to-right order. -/
def depths (t : CodeTree α) : List ℕ :=
  t.leafDepths.map Prod.snd

@[simp]
theorem length_depths (t : CodeTree α) : (depths t).length = t.leaves.length := by
  rw [depths, List.length_map, ← CodeTree.map_fst_leafDepths, List.length_map]

theorem leafDepths_eq_zip_depths (t : CodeTree α) :
    t.leafDepths = t.leaves.zip (depths t) := by
  rw [← CodeTree.map_fst_leafDepths, depths, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]

@[simp]
theorem depths_leaf (a : α) : depths (.leaf a) = [0] := by
  rfl

theorem depths_branch (l r : CodeTree α) :
    depths (.branch l r) = (depths l).map (· + 1) ++ (depths r).map (· + 1) := by
  simp [depths, CodeTree.leafDepths, List.map_map, Function.comp_def]

private theorem depths_join (S : CodeTree (CodeTree α)) :
    depths S.join = (S.leafDepths.map fun p => (depths p.1).map (· + p.2)).flatten := by
  induction S with
  | leaf t => simp [CodeTree.join, depths, CodeTree.leafDepths]
  | branch l r ihl ihr =>
    rw [CodeTree.join, depths_branch, ihl, ihr]
    simp only [CodeTree.leafDepths, List.map_append, List.flatten_append, List.map_flatten,
      List.map_map, Function.comp_def]
    congr 1

theorem depths_branch_leaf_map (a : α) (R : CodeTree α) (d : ℕ) :
    (depths (.branch (.leaf a) R)).map (· + d) = (d + 1) :: (depths R).map (· + (d + 1)) := by
  rw [depths_branch, depths_leaf, List.map_append, List.map_map, List.map_map]
  simp only [List.map_singleton, List.singleton_append, Function.comp_def, zero_add]
  exact congrArg₂ List.cons (by omega) (List.map_congr_left fun _ _ => by omega)

theorem getElem_depths_branch_left (l r : CodeTree α) {i : ℕ}
    (hi : i < l.leaves.length)
    (hbr : i < (depths (.branch l r)).length := by
      rw [length_depths, CodeTree.leaves_branch, List.length_append]
      omega) :
    (depths (.branch l r))[i]'hbr = (depths l)[i]'(by rwa [length_depths]) + 1 := by
  simp only [depths_branch]
  rw [List.getElem_append_left (by rwa [List.length_map, length_depths]), List.getElem_map]

theorem getElem_depths_branch_right (l r : CodeTree α) {i : ℕ}
    (hge : l.leaves.length ≤ i) (hi : i - l.leaves.length < r.leaves.length)
    (hbr : i < (depths (.branch l r)).length := by
      rw [length_depths, CodeTree.leaves_branch, List.length_append]
      omega) :
    (depths (.branch l r))[i]'hbr =
      (depths r)[i - l.leaves.length]'(by rwa [length_depths]) + 1 := by
  simp only [depths_branch]
  rw [List.getElem_append_right (by rwa [List.length_map, length_depths]), List.getElem_map]
  simp only [List.length_map, length_depths]

theorem getElem_leaves_branch_left (l r : CodeTree α) {i : ℕ}
    (hi : i < l.leaves.length)
    (hbr : i < (CodeTree.branch l r).leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]
      omega) :
    (CodeTree.branch l r).leaves[i]'hbr = l.leaves[i]'hi := by
  simp only [CodeTree.leaves_branch, List.getElem_append_left hi]

theorem getElem_leaves_branch_right (l r : CodeTree α) {i : ℕ}
    (hge : l.leaves.length ≤ i) (hi : i - l.leaves.length < r.leaves.length)
    (hbr : i < (CodeTree.branch l r).leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]
      omega) :
    (CodeTree.branch l r).leaves[i]'hbr = r.leaves[i - l.leaves.length]'hi := by
  simp only [CodeTree.leaves_branch, List.getElem_append_right hge]

theorem pos_of_mem_depths_of_two_le {t : CodeTree α}
    (h2 : 2 ≤ t.leaves.length) {d : ℕ} (hd : d ∈ depths t) : 1 ≤ d := by
  cases t with
  | leaf _ => simp at h2
  | branch l r =>
    simp only [depths_branch, List.mem_append, List.mem_map] at hd
    rcases hd with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega

/-- Replace the leaves of `t` left-to-right by `xs` (when `xs.length = t.leaves.length`). -/
def replaceLeaves :
    (t : CodeTree α) → (xs : List γ) → xs.length = t.leaves.length → CodeTree γ
  | .leaf _, [a], _ => .leaf a
  | .leaf _, [], h => absurd h (by simp)
  | .leaf _, _ :: _ :: _, h => absurd h (by simp)
  | .branch l r, xs, h =>
    .branch
      (replaceLeaves l (xs.take l.leaves.length) (by
        simp only [CodeTree.leaves_branch, List.length_append] at h
        simp only [List.length_take]
        omega))
      (replaceLeaves r (xs.drop l.leaves.length) (by
        simp only [CodeTree.leaves_branch, List.length_append] at h
        simp only [List.length_drop]
        omega))

theorem leaves_replaceLeaves (t : CodeTree α) (xs : List γ)
    (h : xs.length = t.leaves.length) :
    (replaceLeaves t xs h).leaves = xs := by
  induction t generalizing xs with
  | leaf _ =>
    rcases xs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp [replaceLeaves] at h ⊢
  | branch l r ihl ihr =>
    simp only [replaceLeaves, CodeTree.leaves_branch, ihl, ihr, List.take_append_drop]

theorem leafDepths_replaceLeaves (t : CodeTree α) (xs : List γ)
    (h : xs.length = t.leaves.length) :
    (replaceLeaves t xs h).leafDepths = xs.zip (depths t) := by
  induction t generalizing xs with
  | leaf _ =>
    rcases xs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp [replaceLeaves, depths, CodeTree.leafDepths] at h ⊢
  | branch l r ihl ihr =>
    simp only [replaceLeaves, CodeTree.leafDepths, ihl, ihr, depths, List.map_append]
    have hmap_succ (L : List (α × ℕ)) :
        (L.map fun p => (p.1, p.2 + 1)).map Prod.snd = (L.map Prod.snd).map (· + 1) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap_succ, hmap_succ]
    have hlen₁ : (xs.take l.leaves.length).length =
        ((l.leafDepths.map Prod.snd).map (· + 1)).length := by
      simp only [CodeTree.leaves_branch, List.length_append] at h
      have hl : l.leaves.length = l.leafDepths.length := by
        rw [← CodeTree.map_fst_leafDepths, List.length_map]
      simp only [List.length_take, List.length_map]
      omega
    conv_rhs => rw [← List.take_append_drop l.leaves.length xs]
    rw [List.zip_append hlen₁]
    simp [List.zip_map_right, List.map_map, Function.comp_def, Prod.map_def]

/-- Cut `t` at depth `d`: every node at depth `d` becomes a leaf subtree in the returned skeleton,
while any leaf already at depth `< d` remains `.leaf (.leaf a)`. -/
def cutAtDepth : ℕ → CodeTree α → CodeTree (CodeTree α)
  | 0, t => .leaf t
  | _ + 1, .leaf a => .leaf (.leaf a)
  | d + 1, .branch l r => .branch (cutAtDepth d l) (cutAtDepth d r)

private theorem join_cutAtDepth (d : ℕ) (t : CodeTree α) :
    (cutAtDepth d t).join = t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    cases t with
    | leaf _ => rfl
    | branch l r => simp [cutAtDepth, CodeTree.join, ih]

theorem cutAtDepth_spec (d : ℕ) (t : CodeTree α) :
    ∀ p ∈ (cutAtDepth d t).leafDepths, p.2 ≤ d ∧ (p.2 < d → ∃ a, p.1 = .leaf a) := by
  induction d generalizing t with
  | zero =>
    intro p hp
    simp only [cutAtDepth, CodeTree.leafDepths, List.mem_singleton] at hp
    subst hp
    exact ⟨le_rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ d ih =>
    cases t with
    | leaf a =>
      intro p hp
      simp only [cutAtDepth, CodeTree.leafDepths, List.mem_singleton] at hp
      subst hp
      exact ⟨Nat.zero_le _, fun _ => ⟨a, rfl⟩⟩
    | branch l r =>
      intro p hp
      simp only [cutAtDepth, CodeTree.leafDepths, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨hle, hlt⟩ := ih l q hq
        exact ⟨Nat.succ_le_succ hle, fun h => hlt (Nat.lt_of_succ_lt_succ h)⟩
      · obtain ⟨hle, hlt⟩ := ih r q hq
        exact ⟨Nat.succ_le_succ hle, fun h => hlt (Nat.lt_of_succ_lt_succ h)⟩

/-- Total cost of `S.join` written directly as a sum over `S.leafDepths`. -/
private theorem weightedPathLength_join_eq_sum {β : Type*} [AddCommMonoid β]
    (w : α → β) (S : CodeTree (CodeTree α)) :
    S.join.weightedPathLength w =
      (S.leafDepths.map fun p => p.2 • p.1.weight w + p.1.weightedPathLength w).sum := by
  rw [CodeTree.weightedPathLength_join, CodeTree.weightedPathLength_eq_sum_leafDepths,
    ← CodeTree.map_fst_leafDepths S, List.map_map, Function.comp_def, List.sum_map_add]

/-! ## Skeleton-slice and uniform-depth forest aggregates -/

/-- Flattened left-to-right leaves of a list of `(subtree, depth)` skeleton blocks. -/
def flatLeaves (L : List (CodeTree α × ℕ)) : List α :=
  (L.map fun p => p.1.leaves).flatten

/-- Flattened left-to-right total leaf depths of a list of `(subtree, depth)` skeleton blocks. -/
def flatDepths (L : List (CodeTree α × ℕ)) : List ℕ :=
  (L.map fun p => (depths p.1).map (· + p.2)).flatten

/-- Flattened left-to-right leaves of a forest of subtrees. -/
def forestLeaves (U : List (CodeTree α)) : List α :=
  (U.map CodeTree.leaves).flatten

/-- Flattened left-to-right total leaf depths of a forest of subtrees rooted at uniform depth
`d`. -/
def forestDepths (d : ℕ) (U : List (CodeTree α)) : List ℕ :=
  (U.map fun u => (depths u).map (· + d)).flatten

/-- Total internal `weightedPathLength id` across a weighted forest of subtrees. -/
def forestWpl {β : Type*} [AddCommMonoid β] (U : List (CodeTree β)) : β :=
  (U.map (CodeTree.weightedPathLength id)).sum

@[simp]
theorem flatLeaves_nil : flatLeaves ([] : List (CodeTree α × ℕ)) = [] := by
  rfl

@[simp]
theorem flatLeaves_cons (p : CodeTree α × ℕ) (L : List (CodeTree α × ℕ)) :
    flatLeaves (p :: L) = p.1.leaves ++ flatLeaves L := by
  rfl

@[simp]
theorem flatLeaves_append (L₁ L₂ : List (CodeTree α × ℕ)) :
    flatLeaves (L₁ ++ L₂) = flatLeaves L₁ ++ flatLeaves L₂ := by
  simp [flatLeaves]

@[simp]
theorem flatDepths_nil : flatDepths ([] : List (CodeTree α × ℕ)) = [] := by
  rfl

@[simp]
theorem flatDepths_cons (p : CodeTree α × ℕ) (L : List (CodeTree α × ℕ)) :
    flatDepths (p :: L) = (depths p.1).map (· + p.2) ++ flatDepths L := by
  rfl

@[simp]
theorem flatDepths_append (L₁ L₂ : List (CodeTree α × ℕ)) :
    flatDepths (L₁ ++ L₂) = flatDepths L₁ ++ flatDepths L₂ := by
  simp [flatDepths]

@[simp]
theorem forestLeaves_nil : forestLeaves ([] : List (CodeTree α)) = [] := by
  rfl

@[simp]
theorem forestLeaves_cons (u : CodeTree α) (U : List (CodeTree α)) :
    forestLeaves (u :: U) = u.leaves ++ forestLeaves U := by
  rfl

@[simp]
theorem forestLeaves_append (U₁ U₂ : List (CodeTree α)) :
    forestLeaves (U₁ ++ U₂) = forestLeaves U₁ ++ forestLeaves U₂ := by
  simp [forestLeaves]

@[simp]
theorem forestDepths_nil (d : ℕ) : forestDepths d ([] : List (CodeTree α)) = [] := by
  rfl

@[simp]
theorem forestDepths_cons (d : ℕ) (u : CodeTree α) (U : List (CodeTree α)) :
    forestDepths d (u :: U) = (depths u).map (· + d) ++ forestDepths d U := by
  rfl

@[simp]
theorem forestDepths_append (d : ℕ) (U₁ U₂ : List (CodeTree α)) :
    forestDepths d (U₁ ++ U₂) = forestDepths d U₁ ++ forestDepths d U₂ := by
  simp [forestDepths]

@[simp]
theorem forestWpl_nil {β : Type*} [AddCommMonoid β] :
    forestWpl ([] : List (CodeTree β)) = 0 := by
  rfl

@[simp]
theorem forestWpl_cons {β : Type*} [AddCommMonoid β] (u : CodeTree β) (U : List (CodeTree β)) :
    forestWpl (u :: U) = u.weightedPathLength id + forestWpl U := by
  rfl

@[simp]
theorem forestWpl_append {β : Type*} [AddCommMonoid β] (U₁ U₂ : List (CodeTree β)) :
    forestWpl (U₁ ++ U₂) = forestWpl U₁ + forestWpl U₂ := by
  simp [forestWpl]

@[simp]
theorem flatLeaves_map_pair (U : List (CodeTree α)) (d : ℕ) :
    flatLeaves (U.map (·, d)) = forestLeaves U := by
  simp [flatLeaves, forestLeaves, List.map_map, Function.comp_def]

@[simp]
theorem flatDepths_map_pair (U : List (CodeTree α)) (d : ℕ) :
    flatDepths (U.map (·, d)) = forestDepths d U := by
  simp [flatDepths, forestDepths, List.map_map, Function.comp_def]

@[simp]
theorem length_flatDepths (L : List (CodeTree α × ℕ)) :
    (flatDepths L).length = (flatLeaves L).length := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [length_depths, ih]

@[simp]
theorem length_forestDepths (d : ℕ) (U : List (CodeTree α)) :
    (forestDepths d U).length = (forestLeaves U).length := by
  simpa using length_flatDepths (U.map (·, d))

private theorem sum_weight_eq_sum_forestLeaves {β : Type*} [AddCommMonoid β]
    (L : List (CodeTree β)) :
    (L.map (CodeTree.weight id)).sum = (forestLeaves L).sum := by
  induction L with
  | nil => simp
  | cons t ts ih => simp [ih, CodeTree.weight_eq_sum_leaves]

theorem depths_eq_flatDepths_cutAtDepth (d : ℕ) (T : CodeTree α) :
    depths T = flatDepths (cutAtDepth d T).leafDepths := by
  conv_lhs => rw [← join_cutAtDepth d T]
  rw [depths_join]
  rfl

theorem leaves_eq_flatLeaves_cutAtDepth (d : ℕ) (T : CodeTree α) :
    T.leaves = flatLeaves (cutAtDepth d T).leafDepths := by
  conv_lhs => rw [← join_cutAtDepth d T]
  rw [CodeTree.leaves_join, ← CodeTree.map_fst_leafDepths (cutAtDepth d T)]
  simp only [flatLeaves, List.map_map, Function.comp_def]

end TreeBasics

/-! ## Uniform-depth slice replacement -/

private theorem zip_replicate_eq_map_pair {α : Type*} (V : List α) (d : ℕ) :
    V.zip (List.replicate V.length d) = V.map (·, d) := by
  induction V with
  | nil => rfl
  | cons v vs ih => simp [List.replicate_succ, ih]

private theorem sum_map_uniform_slice {β : Type*} [AddCommMonoid β]
    (d : ℕ) (W : List (CodeTree β)) :
    ((W.map (·, d)).map fun p => p.2 • p.1.weight id + p.1.weightedPathLength id).sum =
      d • (forestLeaves W).sum + forestWpl W := by
  rw [← sum_weight_eq_sum_forestLeaves]
  simp only [List.map_map, Function.comp_def, List.sum_map_add, forestWpl]
  congr 1
  induction W with
  | nil => simp
  | cons u us ih => simp [ih]

/-- Workhorse uniform-depth slice replacement: given `cutAtDepth d T` whose `leafDepths` decomposes
as `ldP ++ U.map (·, d) ++ ldQ`, replacing `U` by any same-length, same-total-weight list `V`
preserves the depth `d` of every replaced slot and yields exact formulas for leaves, depths, and
cost relative to a shared baseline `C₀`. -/
theorem replaceUniformSlice {β : Type*} [AddCommMonoid β]
    {T : CodeTree β} {d : ℕ} {ldP ldQ : List (CodeTree β × ℕ)} {U V : List (CodeTree β)}
    (hld : (cutAtDepth d T).leafDepths = ldP ++ U.map (·, d) ++ ldQ)
    (hlen : V.length = U.length) (hsum : (forestLeaves V).sum = (forestLeaves U).sum) :
    ∃ T' : CodeTree β,
      T'.leaves = flatLeaves ldP ++ forestLeaves V ++ flatLeaves ldQ ∧
      depths T' = flatDepths ldP ++ forestDepths d V ++ flatDepths ldQ ∧
      ∃ C₀ : β,
        T'.weightedPathLength id = C₀ + forestWpl V ∧
        T.weightedPathLength id = C₀ + forestWpl U := by
  let S := cutAtDepth d T
  let xs : List (CodeTree β) := ldP.map Prod.fst ++ V ++ ldQ.map Prod.fst
  have hxs_len : xs.length = S.leaves.length := by
    rw [← CodeTree.map_fst_leafDepths S, hld]
    simp [xs, hlen]
  let S' := replaceLeaves S xs hxs_len
  -- Phase 1: show the replaced skeleton `S'` has leaf-depths `ldP ++ V.map (·, d) ++ ldQ`.
  have hS'_ld : S'.leafDepths = ldP ++ V.map (·, d) ++ ldQ := by
    rw [leafDepths_replaceLeaves]
    have hds : depths S = ldP.map Prod.snd ++ List.replicate U.length d ++ ldQ.map Prod.snd := by
      simp [S, depths, hld, List.map_map, Function.comp_def, List.map_const']
    have hzip_self (L : List (CodeTree β × ℕ)) : (L.map Prod.fst).zip (L.map Prod.snd) = L := by
      rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
    have hxs_assoc : xs = ldP.map Prod.fst ++ (V ++ ldQ.map Prod.fst) := by
      simp [xs, List.append_assoc]
    rw [hds, hxs_assoc, List.append_assoc, List.zip_append (by simp),
      List.zip_append (by simp [hlen]), hzip_self ldP, hzip_self ldQ, ← hlen,
      zip_replicate_eq_map_pair, ← List.append_assoc]
  -- Phase 2: join `S'` and compare costs against `S.join = T` using `hsum`.
  refine ⟨S'.join, ?_, ?_,
    (ldP.map fun p => p.2 • p.1.weight id + p.1.weightedPathLength id).sum +
      d • (forestLeaves U).sum +
      (ldQ.map fun p => p.2 • p.1.weight id + p.1.weightedPathLength id).sum, ?_, ?_⟩
  · rw [CodeTree.leaves_join, ← CodeTree.map_fst_leafDepths S', hS'_ld]
    simp [flatLeaves, forestLeaves, List.map_map, Function.comp_def]
  · rw [depths_join, hS'_ld]
    simp [flatDepths, forestDepths, List.map_map, Function.comp_def]
  · rw [weightedPathLength_join_eq_sum id S', hS'_ld]
    simp only [List.map_append, List.sum_append, sum_map_uniform_slice, hsum]
    ac_rfl
  · rw [← join_cutAtDepth d T, weightedPathLength_join_eq_sum id S, hld]
    simp only [List.map_append, List.sum_append, sum_map_uniform_slice]
    ac_rfl

/-! ## Mirror reflection symmetry -/

section Mirror

variable {α β : Type*}

/-- Mirror reflection of a `CodeTree`, swapping left and right subtrees recursively. -/
def mirror : CodeTree α → CodeTree α
  | .leaf a => .leaf a
  | .branch l r => .branch (mirror r) (mirror l)

@[simp]
theorem mirror_leaf (a : α) : mirror (.leaf a) = .leaf a := by
  rfl

@[simp]
theorem mirror_branch (l r : CodeTree α) :
    mirror (.branch l r) = .branch (mirror r) (mirror l) := by
  rfl

@[simp]
theorem mirror_mirror (t : CodeTree α) : mirror (mirror t) = t := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ihl ihr => simp [ihl, ihr]

private theorem leafDepths_mirror (t : CodeTree α) :
    (mirror t).leafDepths = t.leafDepths.reverse := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ihl ihr => simp [CodeTree.leafDepths, ihl, ihr, List.map_reverse]

theorem leaves_mirror (t : CodeTree α) :
    (mirror t).leaves = t.leaves.reverse := by
  rw [← CodeTree.map_fst_leafDepths, leafDepths_mirror, List.map_reverse,
    CodeTree.map_fst_leafDepths]

private theorem depths_mirror (t : CodeTree α) :
    depths (mirror t) = (depths t).reverse := by
  simp [depths, leafDepths_mirror]

theorem getElem_mirror_depths (t : CodeTree α) {i : ℕ}
    (hi : i < (depths (mirror t)).length) :
    (depths (mirror t))[i]'hi =
      (depths t)[t.leaves.length - 1 - i]'(by
        rw [length_depths] at hi ⊢
        rw [leaves_mirror, List.length_reverse] at hi
        omega) := by
  simp only [depths_mirror, List.getElem_reverse, length_depths]

theorem getElem_mirror_leaves (t : CodeTree α) {i : ℕ}
    (hi : i < (mirror t).leaves.length) :
    (mirror t).leaves[i]'hi =
      t.leaves[t.leaves.length - 1 - i]'(by
        rw [leaves_mirror, List.length_reverse] at hi
        omega) := by
  simp only [leaves_mirror, List.getElem_reverse]

variable [AddCommMonoid β]

private theorem weight_mirror (w : α → β) (t : CodeTree α) :
    (mirror t).weight w = t.weight w := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ihl ihr => simp [ihl, ihr, add_comm]

private theorem weightedPathLength_mirror (w : α → β) (t : CodeTree α) :
    (mirror t).weightedPathLength w = t.weightedPathLength w := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ihl ihr =>
    simp only [mirror_branch, CodeTree.weightedPathLength_branch, ihl, ihr, weight_mirror]
    ac_rfl

theorem isAlphabeticOptimal_mirror [LE β]
    {w : α → β} {xs : List α} {T : CodeTree α} (hopt : IsAlphabeticOptimal w xs T) :
    IsAlphabeticOptimal w xs.reverse (mirror T) := by
  refine ⟨by rw [leaves_mirror, hopt.1], fun t' ht' => ?_⟩
  rw [weightedPathLength_mirror, ← weightedPathLength_mirror w t']
  exact hopt.2 (mirror t') (by rw [leaves_mirror, ht', List.reverse_reverse])

end Mirror

/-! ## Tree and forest leaf-insertion surgery -/

section LeafInsertion

variable {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]

/-- Tree-split lemma: for any `U : CodeTree β` whose leaves split into `X ++ Y` with `X ≠ []`,
nonnegative weights, and `z ≤ X.getLast hX`, there exist `U_L, U_R` with `U_L.leaves = X`,
`U_R.leaves = z :: Y`, `U_R.weight id ≤ U.weight id`, and
`U_L.wpl + U_R.wpl ≤ U.wpl`. -/
private theorem splitInsert_le (U : CodeTree β) {X Y : List β} (z : β)
    (hXY : U.leaves = X ++ Y) (hX : X ≠ [])
    (hnonneg : ∀ a ∈ U.leaves, 0 ≤ a) (hz : z ≤ X.getLast hX) :
    ∃ U_L U_R : CodeTree β,
      U_L.leaves = X ∧ U_R.leaves = z :: Y ∧
      U_R.weight id ≤ U.weight id ∧
      U_L.weightedPathLength id + U_R.weightedPathLength id ≤ U.weightedPathLength id := by
  induction U generalizing X Y with
  | leaf a =>
    rcases X with _ | ⟨x, xs⟩
    · exact absurd rfl hX
    · simp only [CodeTree.leaves_leaf, List.cons_append, List.cons.injEq,
        List.nil_eq, List.append_eq_nil_iff] at hXY
      obtain ⟨rfl, rfl, rfl⟩ := hXY
      exact ⟨.leaf a, .leaf z, rfl, rfl, by simpa using hz, by simp⟩
  | branch A B ihA ihB =>
    simp only [CodeTree.leaves_branch] at hXY
    have hnnA : ∀ a ∈ A.leaves, 0 ≤ a := fun a ha =>
      hnonneg a (CodeTree.leaves_branch A B ▸ List.mem_append_left _ ha)
    have hnnB : ∀ a ∈ B.leaves, 0 ≤ a := fun a ha =>
      hnonneg a (CodeTree.leaves_branch A B ▸ List.mem_append_right _ ha)
    have hcases : (∃ Y₁, A.leaves = X ++ Y₁ ∧ Y = Y₁ ++ B.leaves) ∨
        (∃ X₂, X₂ ≠ [] ∧ X = A.leaves ++ X₂ ∧ B.leaves = X₂ ++ Y) := by
      rcases List.append_eq_append_iff.mp hXY with ⟨_ | ⟨a, as⟩, h1, h2⟩ | ⟨Y₁, h1, h2⟩
      · exact Or.inl ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
      · exact Or.inr ⟨a :: as, List.cons_ne_nil _ _, h1, h2⟩
      · exact Or.inl ⟨Y₁, h1, h2⟩
    rcases hcases with ⟨Y₁, hA_split, hY_eq⟩ | ⟨X₂, hX₂_ne, hX_split, hB_split⟩
    · -- Split lies within the left subtree `A`.
      obtain ⟨A_L, A_R, hAL, hAR, hAR_wt, hAwpl⟩ := ihA hA_split hX hnnA hz
      refine ⟨A_L, .branch A_R B, hAL, by simp [hAR, hY_eq], ?_, ?_⟩
      · simp only [CodeTree.weight_branch]
        exact add_le_add hAR_wt le_rfl
      · simp only [CodeTree.weightedPathLength_branch]
        have hle := add_le_add (add_le_add hAwpl (le_refl (B.weightedPathLength id)))
          (add_le_add hAR_wt (le_refl (B.weight id)))
        simpa only [add_assoc, add_comm, add_left_comm] using hle
    · -- Split lies within the right subtree `B`.
      have hz₂ : z ≤ X₂.getLast hX₂_ne := by
        have hlast : X.getLast hX = X₂.getLast hX₂_ne :=
          (by simp [hX_split] : X.getLast hX = (A.leaves ++ X₂).getLast (by simp [hX₂_ne])).trans
            (List.getLast_append_right hX₂_ne)
        exact hlast ▸ hz
      obtain ⟨B_L, B_R, hBL, hBR, hBR_wt, hBwpl⟩ := ihB hB_split hX₂_ne hnnB hz₂
      have hBL_wt : B_L.weight id ≤ B.weight id := by
        rw [CodeTree.weight_eq_sum_leaves, CodeTree.weight_eq_sum_leaves, hBL, hB_split,
          List.map_id, List.map_id, List.sum_append]
        exact le_add_of_nonneg_right
          (List.sum_nonneg fun y hy => hnnB y (hB_split ▸ List.mem_append_right _ hy))
      have hA_nn : 0 ≤ A.weight id := by
        rw [CodeTree.weight_eq_sum_leaves, List.map_id]
        exact List.sum_nonneg hnnA
      refine ⟨.branch A B_L, B_R, by simp [hBL, hX_split], hBR, ?_, ?_⟩
      · simp only [CodeTree.weight_branch]
        exact hBR_wt.trans (le_add_of_nonneg_left hA_nn)
      · simp only [CodeTree.weightedPathLength_branch]
        have hle := add_le_add (add_le_add (le_refl (A.weightedPathLength id)) hBwpl)
          (add_le_add (le_refl (A.weight id)) hBL_wt)
        simpa only [add_assoc, add_comm, add_left_comm] using hle

/-- Insert a new leaf `z` immediately after prefix `X` in a forest `M` whose leaves are `X ++ B`
(with `X` fitting inside the head tree of `M` whenever `X ≠ []`), increasing forest length by `1`
without increasing total weighted path length or the weight of the last tree. -/
theorem insertAfterPrefix_le {M : List (CodeTree β)} {X B : List β} {z : β}
    (hM_flat : forestLeaves M = X ++ B)
    (hnn : ∀ a ∈ X ++ B, 0 ≤ a)
    (hz : ∀ hX : X ≠ [], z ≤ X.getLast hX)
    (hhead : ∀ u₀ Ms, M = u₀ :: Ms → X ≠ [] → X.length ≤ u₀.leaves.length) :
    ∃ M' : List (CodeTree β),
      M'.length = M.length + 1 ∧
      forestLeaves M' = X ++ [z] ++ B ∧
      forestWpl M' ≤ forestWpl M ∧
      ∀ hM : M ≠ [], ∃ hM' : M' ≠ [], (M'.getLast hM').weight id ≤ (M.getLast hM).weight id := by
  by_cases hX : X = []
  · refine ⟨.leaf z :: M, rfl, by simpa [hX] using hM_flat, by simp, fun hM =>
      ⟨List.cons_ne_nil _ _, by rw [List.getLast_cons hM]⟩⟩
  · rcases M with _ | ⟨u₀, Ms⟩
    · exact absurd (List.append_eq_nil_iff.mp hM_flat.symm).1 hX
    have hX_le := hhead u₀ Ms rfl hX
    set Y := u₀.leaves.drop X.length
    have hflat' : u₀.leaves ++ forestLeaves Ms = X ++ B := by simpa using hM_flat
    have hu₀_eq : u₀.leaves = X ++ Y := by
      have ht := congrArg (List.take X.length) hflat'
      rw [List.take_append_of_le_length hX_le, List.take_left] at ht
      exact (List.take_append_drop X.length u₀.leaves).symm.trans (congrArg (· ++ Y) ht)
    obtain ⟨u_L, u_R, huL, huR, huR_wt, hwpl⟩ :=
      splitInsert_le u₀ z hu₀_eq hX
        (fun a ha => hnn a (hflat' ▸ List.mem_append_left _ ha)) (hz hX)
    have hYB : Y ++ forestLeaves Ms = B :=
      List.append_cancel_left (as := X) (by simpa [hu₀_eq, List.append_assoc] using hflat')
    refine ⟨u_L :: u_R :: Ms, rfl, ?_, ?_, fun _ => ⟨List.cons_ne_nil _ _, ?_⟩⟩
    · simp [huL, huR, List.append_assoc, hYB]
    · simp only [forestWpl_cons]
      simpa only [add_assoc] using add_le_add hwpl (le_refl (forestWpl Ms))
    · cases Ms with
      | nil => simpa using huR_wt
      | cons m ms => simp [List.getLast_cons (List.cons_ne_nil m ms)]

end LeafInsertion

/-! ## Step A0: Equalizing depths of an adjacent locally minimal pair -/

section DepthEqualization

/-- Graft a new leaf `y` as the right sibling of the rightmost leaf of `t`. -/
private def graftRightmost {α : Type*} (y : α) : CodeTree α → CodeTree α
  | .leaf a => .branch (.leaf a) (.leaf y)
  | .branch l r => .branch l (graftRightmost y r)

private theorem graftRightmost_spec {β : Type*} [AddCommMonoid β] (t : CodeTree β) (y : β)
    {d : ℕ} {x : β}
    (hd : (depths t)[t.leaves.length - 1]'(by
      rw [length_depths]
      have := t.one_le_length_leaves
      omega) = d)
    (hx : t.leaves[t.leaves.length - 1]'(by
      have := t.one_le_length_leaves
      omega) = x) :
    (graftRightmost y t).leaves = t.leaves ++ [y] ∧
      depths (graftRightmost y t) = (depths t).dropLast ++ [d + 1, d + 1] ∧
      (graftRightmost y t).weight id = t.weight id + y ∧
      (graftRightmost y t).weightedPathLength id =
        t.weightedPathLength id + (d + 1) • y + x := by
  induction t generalizing d x with
  | leaf a =>
    simp only [depths_leaf, CodeTree.leaves_leaf, List.length_singleton, Nat.sub_self,
      List.getElem_singleton] at hd hx
    subst hd
    subst hx
    simp [graftRightmost, depths_branch, add_comm]
  | branch l r _ ihr =>
    have h1r := r.one_le_length_leaves
    have hlen_br : (CodeTree.branch l r).leaves.length = l.leaves.length + r.leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]
    have hsub :
        (CodeTree.branch l r).leaves.length - 1 - l.leaves.length = r.leaves.length - 1 := by
      omega
    set dr := (depths r)[r.leaves.length - 1]'(by
      rw [length_depths]
      omega)
    set xr := r.leaves[r.leaves.length - 1]'(by omega)
    have hd_eq : d = dr + 1 := by
      rw [← hd, getElem_depths_branch_right l r (by omega) (by omega)]
      simp only [hsub, dr]
    have hx_eq : x = xr := by
      rw [← hx, getElem_leaves_branch_right l r (by omega) (by omega)]
      simp only [hsub, xr]
    obtain ⟨hr_l, hr_d, hr_wt, hr_wpl⟩ := ihr rfl rfl
    refine ⟨by simp [graftRightmost, hr_l], ?_, by simp [graftRightmost, hr_wt, add_assoc], ?_⟩
    · rw [hd_eq, graftRightmost, depths_branch, depths_branch, hr_d, List.map_append,
        List.map_cons, List.map_cons, List.map_nil]
      have hne_r : (depths r).map (· + 1) ≠ [] :=
        List.ne_nil_of_length_pos (by
          rw [List.length_map, length_depths]
          omega)
      rw [List.dropLast_append_of_ne_nil hne_r, List.map_dropLast, List.append_assoc]
    · rw [graftRightmost, CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_branch,
        hr_wpl, hr_wt, hd_eq, hx_eq]
      dsimp only [xr]
      simp only [add_nsmul, one_nsmul]
      ac_rfl

/-- Delete the leftmost leaf of a non-leaf tree `t = branch l r`, replacing `branch (leaf y) S`
with `S`. -/
private def deleteLeftmost {α : Type*} : CodeTree α → CodeTree α
  | .leaf a => .leaf a
  | .branch (.leaf _) r => r
  | .branch (.branch l₁ l₂) r => .branch (deleteLeftmost (.branch l₁ l₂)) r

private theorem deleteLeftmost_spec {β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] (t : CodeTree β) (h2 : 2 ≤ t.leaves.length)
    (hnn : ∀ a ∈ t.leaves, 0 ≤ a)
    {d : ℕ} {y c : β}
    (hd : (depths t)[0]'(by rw [length_depths]; omega) = d)
    (hy : t.leaves[0]'(by omega) = y)
    (hc : t.leaves[1]'(by omega) = c) :
    ∃ S_wt : β,
      c ≤ S_wt ∧
      (deleteLeftmost t).leaves = t.leaves.tail ∧
      (deleteLeftmost t).weight id + y = t.weight id ∧
      t.weightedPathLength id = (deleteLeftmost t).weightedPathLength id + d • y + S_wt := by
  induction t generalizing d y c with
  | leaf _ => simp at h2
  | branch l r ihl _ =>
    cases l with
    | leaf a =>
      have hr_nn : ∀ b ∈ r.leaves, 0 ≤ b := fun b hb =>
        hnn b (CodeTree.leaves_branch _ _ ▸ List.mem_append_right _ hb)
      have h1r := r.one_le_length_leaves
      have hd1 : d = 1 := by
        rw [← hd, getElem_depths_branch_left (.leaf a) r (by simp)]
        rfl
      have hya : y = a := by
        rw [← hy]
        rfl
      have hcr : c = r.leaves[0]'(by omega) := by
        rw [← hc]
        simp [CodeTree.leaves_branch, CodeTree.leaves_leaf]
      have hc_le : c ≤ r.weight id := by
        rw [hcr, CodeTree.weight_eq_sum_leaves, List.map_id]
        exact List.single_le_sum hr_nn _ (List.getElem_mem _)
      refine ⟨r.weight id, hc_le, by simp [deleteLeftmost],
        by simp [deleteLeftmost, hya, add_comm], ?_⟩
      rw [deleteLeftmost, hd1, hya, one_nsmul, CodeTree.weightedPathLength_branch,
        CodeTree.weightedPathLength_leaf, CodeTree.weight_leaf, zero_add, id_eq]
      ac_rfl
    | branch l₁ l₂ =>
      have h2l : 2 ≤ (CodeTree.branch l₁ l₂).leaves.length :=
        CodeTree.two_le_length_leaves_of_branch l₁ l₂
      have hl_nn : ∀ a ∈ (CodeTree.branch l₁ l₂).leaves, 0 ≤ a := fun a ha =>
        hnn a (CodeTree.leaves_branch _ _ ▸ List.mem_append_left _ ha)
      have hlen_br : (CodeTree.branch (.branch l₁ l₂) r).leaves.length =
          (CodeTree.branch l₁ l₂).leaves.length + r.leaves.length := by
        rw [CodeTree.leaves_branch, List.length_append]
      set dl := (depths (.branch l₁ l₂))[0]'(by rw [length_depths]; omega)
      have hd0 : d = dl + 1 := by
        rw [← hd, getElem_depths_branch_left (.branch l₁ l₂) r (by omega)]
      have hy0 : (CodeTree.branch l₁ l₂).leaves[0]'(by omega) = y := by
        rw [← hy, getElem_leaves_branch_left (.branch l₁ l₂) r (by omega)]
      have hc1 : (CodeTree.branch l₁ l₂).leaves[1]'(by omega) = c := by
        rw [← hc, getElem_leaves_branch_left (.branch l₁ l₂) r (by omega)]
      obtain ⟨S_wt, hc_le, hl_leaves, hl_wt, hl_wpl⟩ := ihl h2l hl_nn rfl hy0 hc1
      refine ⟨S_wt, hc_le, ?_, ?_, ?_⟩
      · rw [deleteLeftmost, CodeTree.leaves_branch, CodeTree.leaves_branch, hl_leaves,
          List.tail_append_of_ne_nil (List.ne_nil_of_length_pos (by omega))]
      · rw [deleteLeftmost, CodeTree.weight_branch, CodeTree.weight_branch, ← hl_wt]
        ac_rfl
      · rw [deleteLeftmost, hd0, CodeTree.weightedPathLength_branch id (.branch l₁ l₂) r,
          CodeTree.weightedPathLength_branch id (deleteLeftmost (.branch l₁ l₂)) r,
          hl_wpl, ← hl_wt, succ_nsmul]
        ac_rfl

/-- Boundary case of `levelRight_le`: when `k` is the rightmost leaf of `l` and `k + 1` is the
leftmost leaf of `r` with `depths l (last) < depths r 0` and `l.leaves (last) ≤ r.leaves 1`,
grafting `r.leaves 0` onto `l` and deleting it from `r` equalizes the depths of `k` and `k + 1`
without increasing `weightedPathLength`. -/
private theorem levelRight_cross {β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] (l r : CodeTree β) {k : ℕ}
    (heq_m : k + 1 = l.leaves.length)
    (hnn_r : ∀ a ∈ r.leaves, 0 ≤ a)
    (hlt : (depths (.branch l r))[k]'(by
        rw [length_depths, CodeTree.leaves_branch, List.length_append]
        have := r.one_le_length_leaves
        omega) <
      (depths (.branch l r))[k + 1]'(by
        rw [length_depths, CodeTree.leaves_branch, List.length_append]
        have := r.one_le_length_leaves
        omega))
    (hle : ∀ h2 : k + 2 < (CodeTree.branch l r).leaves.length,
      (CodeTree.branch l r).leaves[k]'(by omega) ≤ (CodeTree.branch l r).leaves[k + 2]'h2) :
    ∃ t' : CodeTree β,
      t'.leaves = (CodeTree.branch l r).leaves ∧
      t'.weightedPathLength id ≤ (CodeTree.branch l r).weightedPathLength id ∧
      (depths t')[k]? = (depths t')[k + 1]? := by
  have h1l := l.one_le_length_leaves
  have h1r := r.one_le_length_leaves
  have hlen_br : (CodeTree.branch l r).leaves.length = l.leaves.length + r.leaves.length := by
    rw [CodeTree.leaves_branch, List.length_append]
  have hk_eq : k = l.leaves.length - 1 := by omega
  have hsub0 : k + 1 - l.leaves.length = 0 := by omega
  set dl := (depths l)[l.leaves.length - 1]'(by rw [length_depths]; omega)
  set dr := (depths r)[0]'(by rw [length_depths]; omega)
  have hlt_lr : dl < dr := by
    rw [getElem_depths_branch_left l r (by omega),
      getElem_depths_branch_right l r (by omega) (by omega)] at hlt
    simp only [hsub0] at hlt
    simp only [hk_eq] at hlt
    exact Nat.lt_of_succ_lt_succ hlt
  have h2r : 2 ≤ r.leaves.length := by
    cases r with
    | leaf _ => simp [dr] at hlt_lr
    | branch r₁ r₂ => exact CodeTree.two_le_length_leaves_of_branch r₁ r₂
  set y := r.leaves[0]'(by omega)
  obtain ⟨hl'_leaves, hl'_depths, hl'_wt, hl'_wpl⟩ := graftRightmost_spec l y rfl rfl
  obtain ⟨S_wt, hc_le, hr'_leaves, hr'_wt, hr'_wpl⟩ := deleteLeftmost_spec r h2r hnn_r rfl rfl rfl
  have hx_le_S : l.leaves[l.leaves.length - 1]'(by omega) ≤ S_wt := by
    have h' := hle (by rw [hlen_br]; omega)
    rw [getElem_leaves_branch_left l r (by omega),
      getElem_leaves_branch_right l r (by omega) (by omega)] at h'
    have hsub1 : k + 2 - l.leaves.length = 1 := by omega
    simp only [hsub1] at h'
    simp only [hk_eq] at h'
    exact h'.trans hc_le
  refine ⟨.branch (graftRightmost y l) (deleteLeftmost r), ?_, ?_, ?_⟩
  · rw [CodeTree.leaves_branch, CodeTree.leaves_branch, hl'_leaves, hr'_leaves,
      List.append_assoc, List.singleton_append]
    cases hr : r.leaves with
    | nil => simp [hr] at h2r
    | cons a as => simp [y, hr]
  · have hwt_eq : (graftRightmost y l).weight id + (deleteLeftmost r).weight id =
        l.weight id + r.weight id := by
      rw [hl'_wt, ← hr'_wt]
      dsimp only [y]
      ac_rfl
    have hnsmul : (dl + 1) • y ≤ dr • y :=
      nsmul_le_nsmul_left (hnn_r y (List.getElem_mem _)) (by omega)
    rw [CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_branch, hwt_eq,
      hl'_wpl, hr'_wpl]
    refine add_le_add ?_ le_rfl
    calc l.weightedPathLength id + (dl + 1) • y + l.leaves[l.leaves.length - 1]'(by omega) +
            (deleteLeftmost r).weightedPathLength id
        = (l.weightedPathLength id + (deleteLeftmost r).weightedPathLength id) +
            ((dl + 1) • y + l.leaves[l.leaves.length - 1]'(by omega)) := by
              dsimp only [dl, y]
              ac_rfl
      _ ≤ (l.weightedPathLength id + (deleteLeftmost r).weightedPathLength id) +
            (dr • y + S_wt) := add_le_add le_rfl (add_le_add hnsmul hx_le_S)
      _ = l.weightedPathLength id +
            ((deleteLeftmost r).weightedPathLength id + dr • y + S_wt) := by
              dsimp only [dr, y]
              ac_rfl
  · have hlen_dl : ((depths l).dropLast.map (· + 1)).length = k := by
      rw [List.length_map, List.length_dropLast, length_depths]
      omega
    rw [depths_branch, hl'_depths, List.map_append, List.append_assoc]
    conv_lhs => rw [List.getElem?_append_right (by omega), hlen_dl]
    conv_rhs => rw [List.getElem?_append_right (by omega), hlen_dl]
    rw [Nat.sub_self, Nat.add_sub_cancel_left]
    rfl

/-- If adjacent leaves `k, k + 1` satisfy `depths[k] < depths[k + 1]` and
`ws[k] ≤ ws[k + 2]` (whenever `k + 2 < ws.length`), there is a tree `t'` with the same leaves,
`t'.wpl ≤ t.wpl`, and `(depths t')[k]? = (depths t')[k + 1]?`. -/
private theorem levelRight_le {β : Type*} [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    (t : CodeTree β) {k : ℕ} (hk : k + 1 < t.leaves.length)
    (hnn : ∀ a ∈ t.leaves, 0 ≤ a)
    (hlt : (depths t)[k]'(by rw [length_depths]; omega) <
      (depths t)[k + 1]'(by rw [length_depths]; omega))
    (hle : ∀ h2 : k + 2 < t.leaves.length, t.leaves[k]'(by omega) ≤ t.leaves[k + 2]'h2) :
    ∃ t' : CodeTree β,
      t'.leaves = t.leaves ∧
      t'.weightedPathLength id ≤ t.weightedPathLength id ∧
      (depths t')[k]? = (depths t')[k + 1]? := by
  induction t generalizing k with
  | leaf _ => simp at hk
  | branch l r ihl ihr =>
    have hnn_l : ∀ a ∈ l.leaves, 0 ≤ a := fun a ha =>
      hnn a (CodeTree.leaves_branch l r ▸ List.mem_append_left _ ha)
    have hnn_r : ∀ a ∈ r.leaves, 0 ≤ a := fun a ha =>
      hnn a (CodeTree.leaves_branch l r ▸ List.mem_append_right _ ha)
    have hlen_l : ((depths l).map (· + 1)).length = l.leaves.length := by
      rw [List.length_map, length_depths]
    have hlen_br : (CodeTree.branch l r).leaves.length = l.leaves.length + r.leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]
    rcases lt_trichotomy (k + 1) l.leaves.length with hlt_m | heq_m | hgt_m
    · -- Both `k` and `k + 1` lie in the left subtree `l`.
      have hlt_l : (depths l)[k]'(by rw [length_depths]; omega) <
          (depths l)[k + 1]'(by rw [length_depths]; omega) := by
        rw [getElem_depths_branch_left l r (by omega),
          getElem_depths_branch_left l r (by omega)] at hlt
        omega
      have hle_l : ∀ h2 : k + 2 < l.leaves.length,
          l.leaves[k]'(by omega) ≤ l.leaves[k + 2]'h2 := by
        intro h2
        have h' := hle (by rw [hlen_br]; omega)
        rwa [getElem_leaves_branch_left l r (by omega), getElem_leaves_branch_left l r h2] at h'
      obtain ⟨l', hl'_leaves, hl'_wpl, hl'_eq⟩ := ihl hlt_m hnn_l hlt_l hle_l
      have hwt : l'.weight id = l.weight id := by
        rw [CodeTree.weight_eq_sum_leaves, CodeTree.weight_eq_sum_leaves, hl'_leaves]
      have hlen_l' : ((depths l').map (· + 1)).length = l.leaves.length := by
        rw [List.length_map, length_depths, hl'_leaves]
      refine ⟨.branch l' r, by simp [hl'_leaves], ?_, ?_⟩
      · simp only [CodeTree.weightedPathLength_branch, hwt]
        exact add_le_add (add_le_add hl'_wpl le_rfl) le_rfl
      · rw [depths_branch, List.getElem?_append_left (by omega),
          List.getElem?_append_left (by omega), List.getElem?_map, List.getElem?_map, hl'_eq]
    · -- `k` and `k + 1` straddle the root branch between `l` and `r`.
      exact levelRight_cross l r heq_m hnn_r hlt hle
    · -- Both `k` and `k + 1` lie in the right subtree `r`.
      set k' := k - l.leaves.length
      have hk' : k' + 1 < r.leaves.length := by omega
      have hsub1 : k + 1 - l.leaves.length = k' + 1 := by omega
      have hlt_r : (depths r)[k']'(by rw [length_depths]; omega) <
          (depths r)[k' + 1]'(by rw [length_depths]; omega) := by
        rw [getElem_depths_branch_right l r (by omega) (by omega),
          getElem_depths_branch_right l r (by omega) (by omega)] at hlt
        simp only [hsub1] at hlt
        exact Nat.lt_of_succ_lt_succ hlt
      have hle_r : ∀ h2 : k' + 2 < r.leaves.length,
          r.leaves[k']'(by omega) ≤ r.leaves[k' + 2]'h2 := by
        intro h2
        have h' := hle (by rw [hlen_br]; omega)
        rw [getElem_leaves_branch_right l r (by omega) (by omega),
          getElem_leaves_branch_right l r (by omega) (by omega)] at h'
        have hsub2 : k + 2 - l.leaves.length = k' + 2 := by omega
        simpa only [hsub2] using h'
      obtain ⟨r', hr'_leaves, hr'_wpl, hr'_eq⟩ := ihr hk' hnn_r hlt_r hle_r
      have hwt : r'.weight id = r.weight id := by
        rw [CodeTree.weight_eq_sum_leaves, CodeTree.weight_eq_sum_leaves, hr'_leaves]
      refine ⟨.branch l r', by simp [hr'_leaves], ?_, ?_⟩
      · simp only [CodeTree.weightedPathLength_branch, hwt]
        exact add_le_add (add_le_add le_rfl hr'_wpl) le_rfl
      · rw [depths_branch, List.getElem?_append_right (by omega),
          List.getElem?_append_right (by omega), hlen_l, List.getElem?_map, List.getElem?_map,
          hsub1, hr'_eq]

/-- **Step A0**: given an optimal alphabetic tree `T` on `ws` and an index `k` with
`k + 1 < ws.length`, `k + 2 < ws.length → ws[k] ≤ ws[k + 2]`, and
`0 < k → ws[k + 1] ≤ ws[k - 1]`, there exists an optimal alphabetic tree `T₁` on `ws` whose leaves
at `k` and `k + 1` have equal depth `d' + 1`. -/
theorem exists_equal_depth_optimal {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {ws : List β} {T : CodeTree β} (hopt : IsAlphabeticOptimal id ws T)
    (hnn : ∀ a ∈ ws, 0 ≤ a) {k : ℕ} (hk : k + 1 < ws.length)
    (hright : ∀ h2 : k + 2 < ws.length, ws[k]'(by omega) ≤ ws[k + 2]'h2)
    (hleft : ∀ h1 : 0 < k, ws[k + 1]'hk ≤ ws[k - 1]'(by omega)) :
    ∃ T₁ : CodeTree β, IsAlphabeticOptimal id ws T₁ ∧ ∃ d' : ℕ,
      (depths T₁)[k]? = some (d' + 1) ∧ (depths T₁)[k + 1]? = some (d' + 1) := by
  have hT_leaves : T.leaves = ws := hopt.1
  have hT_len : T.leaves.length = ws.length := by rw [hT_leaves]
  have hT_dlen : (depths T).length = ws.length := by rw [length_depths, hT_len]
  have hmk : ∀ T₁ : CodeTree β, T₁.leaves = ws →
      T₁.weightedPathLength id ≤ T.weightedPathLength id →
      (depths T₁)[k]? = (depths T₁)[k + 1]? →
      ∃ T₁' : CodeTree β, IsAlphabeticOptimal id ws T₁' ∧ ∃ d' : ℕ,
        (depths T₁')[k]? = some (d' + 1) ∧ (depths T₁')[k + 1]? = some (d' + 1) := by
    intro T₁ hL hW hE
    have hT₁_len : T₁.leaves.length = ws.length := by rw [hL]
    have hT₁_dlen : (depths T₁).length = ws.length := by rw [length_depths, hT₁_len]
    have hpos : 1 ≤ (depths T₁)[k]'(by omega) :=
      pos_of_mem_depths_of_two_le (by omega) (List.getElem_mem _)
    have hqk : (depths T₁)[k]? = some (((depths T₁)[k]'(by omega) - 1) + 1) := by
      rw [List.getElem?_eq_getElem (by omega)]
      congr 1
      omega
    exact ⟨T₁, ⟨hL, fun t' ht' => hW.trans (hopt.2 t' ht')⟩,
      (depths T₁)[k]'(by omega) - 1, hqk, hE.symm.trans hqk⟩
  rcases lt_trichotomy
      ((depths T)[k]'(by omega))
      ((depths T)[k + 1]'(by omega)) with hlt | heq | hgt
  · -- Case 1: `depths[k] < depths[k + 1]`; equalize directly via `levelRight_le`.
    obtain ⟨T₁, hL, hW, hE⟩ := levelRight_le T (by omega) (hT_leaves ▸ hnn) hlt
      (fun h2 => by simpa only [hT_leaves] using hright (by omega))
    exact hmk T₁ (hL.trans hT_leaves) hW hE
  · -- Case 2: already equal depth.
    refine hmk T hT_leaves le_rfl ?_
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), heq]
  · -- Case 3: `depths[k] > depths[k + 1]`; reflect via `mirror`, apply `levelRight_le`, reflect.
    let M := mirror T
    have hM_leaves : M.leaves = ws.reverse := by rw [leaves_mirror, hT_leaves]
    have hM_len : M.leaves.length = ws.length := by rw [hM_leaves, List.length_reverse]
    have hM_dlen : (depths M).length = ws.length := by rw [length_depths, hM_len]
    let m := ws.length - 2 - k
    have hm0 : T.leaves.length - 1 - m = k + 1 := by omega
    have hm1 : T.leaves.length - 1 - (m + 1) = k := by omega
    have hlt_M : (depths M)[m]'(by omega) < (depths M)[m + 1]'(by omega) := by
      rw [getElem_mirror_depths, getElem_mirror_depths]
      simpa only [hm0, hm1] using hgt
    have hle_M : ∀ h2 : m + 2 < M.leaves.length,
        M.leaves[m]'(by omega) ≤ M.leaves[m + 2]'h2 := by
      intro h2
      rw [getElem_mirror_leaves, getElem_mirror_leaves]
      have hm0' : ws.length - 1 - m = k + 1 := by omega
      have hm2' : ws.length - 1 - (m + 2) = k - 1 := by omega
      have h' := hleft (by omega)
      simp only [hT_leaves]
      simpa only [hm0', hm2'] using h'
    have hM_nn : ∀ a ∈ M.leaves, 0 ≤ a := fun a ha =>
      hnn a (List.mem_reverse.mp (hM_leaves ▸ ha))
    obtain ⟨M', hM'_leaves, hM'_wpl, hM'_eq⟩ := levelRight_le M (by omega) hM_nn hlt_M hle_M
    let T₁ := mirror M'
    have hT₁_leaves : T₁.leaves = ws := by
      rw [leaves_mirror, hM'_leaves, hM_leaves, List.reverse_reverse]
    have hT₁_wpl : T₁.weightedPathLength id ≤ T.weightedPathLength id := by
      simpa [T₁, M, weightedPathLength_mirror] using hM'_wpl
    have hM'_len : M'.leaves.length = ws.length := by rw [hM'_leaves, hM_len]
    have hM'_dlen : (depths M').length = ws.length := by rw [length_depths, hM'_len]
    have hk0 : M'.leaves.length - 1 - k = m + 1 := by omega
    have hk1 : M'.leaves.length - 1 - (k + 1) = m := by omega
    have hT₁_eq : (depths T₁)[k]? = (depths T₁)[k + 1]? := by
      rw [depths_mirror, List.getElem?_reverse (by omega), List.getElem?_reverse (by omega),
        length_depths, hk0, hk1]
      exact hM'_eq.symm
    exact hmk T₁ hT₁_leaves hT₁_wpl hT₁_eq

end DepthEqualization

/-! ## Shallow subtree characterizations (relative depth `0` and `1`) -/

section ShallowSubtrees

variable {α : Type*}

theorem eq_leaf_of_depth_zero {u : CodeTree α} {j : ℕ}
    (hj : j < u.leaves.length) (hd : (depths u)[j]'(by rwa [length_depths]) = 0) :
    u = .leaf (u.leaves[j]'hj) ∧ j = 0 := by
  cases u with
  | leaf a =>
    simp only [CodeTree.leaves_leaf, List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    exact ⟨rfl, rfl⟩
  | branch l r =>
    have hpos := pos_of_mem_depths_of_two_le (CodeTree.two_le_length_leaves_of_branch l r)
      (List.getElem_mem (by rwa [length_depths]))
    omega

theorem eq_branch_leaf_right_of_nonlast_depth_one {u : CodeTree α} {j : ℕ}
    (hj : j + 1 < u.leaves.length)
    (hd : (depths u)[j]'(by rw [length_depths]; omega) = 1) :
    j = 0 ∧ ∃ r : CodeTree α,
      u = .branch (.leaf (u.leaves[0]'(by omega))) r := by
  cases u with
  | leaf _ => simp at hj
  | branch l r =>
    have h1l := l.one_le_length_leaves
    have hlen_br : (CodeTree.branch l r).leaves.length = l.leaves.length + r.leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]
    by_cases hlt : j < l.leaves.length
    · have hdl : (depths l)[j]'(by rwa [length_depths]) = 0 := by
        rw [getElem_depths_branch_left l r hlt] at hd
        omega
      obtain ⟨hl, hj0⟩ := eq_leaf_of_depth_zero hlt hdl
      subst hj0
      cases l with
      | branch _ _ => simp at hl
      | leaf a => exact ⟨rfl, r, rfl⟩
    · have hpos := pos_of_mem_depths_of_two_le (by omega : 2 ≤ r.leaves.length)
        (List.getElem_mem (l := depths r) (n := j - l.leaves.length)
          (by rw [length_depths]; omega))
      rw [getElem_depths_branch_right l r (by omega) (by omega)] at hd
      omega

theorem eq_branch_leaf_leaf_of_adj_depth_one {u : CodeTree α} {j : ℕ}
    (hj : j + 1 < u.leaves.length)
    (hd0 : (depths u)[j]'(by rw [length_depths]; omega) = 1)
    (hd1 : (depths u)[j + 1]'(by rwa [length_depths]) = 1) :
    j = 0 ∧ u = .branch (.leaf (u.leaves[j]'(by omega))) (.leaf (u.leaves[j + 1]'hj)) := by
  obtain ⟨rfl, r, hu⟩ := eq_branch_leaf_right_of_nonlast_depth_one hj hd0
  set a := u.leaves[0]'(by omega)
  have h1r := r.one_le_length_leaves
  have hdr : (depths r)[0]'(by rw [length_depths]; omega) = 0 := by
    simp only [hu] at hd1
    rw [getElem_depths_branch_right (.leaf a) r (by simp) (by simp; omega)
      (hbr := by
        rw [length_depths, CodeTree.leaves_branch, CodeTree.leaves_leaf,
          List.length_append, List.length_singleton]
        omega)] at hd1
    simp only [CodeTree.leaves_leaf, List.length_singleton, Nat.sub_self] at hd1
    omega
  obtain ⟨hr, _⟩ := eq_leaf_of_depth_zero (by omega) hdr
  refine ⟨rfl, ?_⟩
  have h1 : u.leaves[1]'hj = r.leaves[0]'(by omega) := by
    simp only [hu, CodeTree.leaves_branch, CodeTree.leaves_leaf, List.cons_append, List.nil_append,
      List.getElem_cons_succ]
  rw [h1, ← hr]
  exact hu

theorem eq_branch_leaf_right_of_first_depth_one {u : CodeTree α}
    (hd0 : (depths u)[0]'(by
      rw [length_depths]
      have := u.one_le_length_leaves
      omega) = 1) :
    ∃ r : CodeTree α,
      u = .branch (.leaf (u.leaves[0]'(by
        have := u.one_le_length_leaves
        omega))) r := by
  have h2u : 1 < u.leaves.length := by
    cases u with
    | leaf _ => simp at hd0
    | branch l r =>
      have := CodeTree.two_le_length_leaves_of_branch l r
      omega
  exact (eq_branch_leaf_right_of_nonlast_depth_one h2u hd0).2

theorem eq_branch_left_leaf_of_last_depth_one {u : CodeTree α}
    (hd : (depths u)[u.leaves.length - 1]'(by
      rw [length_depths]
      have := u.one_le_length_leaves
      omega) = 1) :
    ∃ l : CodeTree α,
      u = .branch l
        (.leaf (u.leaves[u.leaves.length - 1]'(by
          have := u.one_le_length_leaves
          omega))) := by
  have h1u := u.one_le_length_leaves
  have hd0 : (depths (mirror u))[0]'(by
      rw [length_depths, leaves_mirror, List.length_reverse]
      omega) = 1 := by
    rw [getElem_mirror_depths]
    simpa using hd
  obtain ⟨r, hr⟩ := eq_branch_leaf_right_of_first_depth_one hd0
  refine ⟨mirror r, ?_⟩
  have hu := congrArg mirror hr
  rw [mirror_mirror, mirror_branch, mirror_leaf, getElem_mirror_leaves] at hu
  simpa using hu

end ShallowSubtrees

end Cslib.Algorithms.Lean.Huffman.GarsiaWachs
