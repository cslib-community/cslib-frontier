/-
Copyright (c) 2027 Jesse Alama, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.BPlusTree.Comparisons.Query
public import CslibFrontier.DataStructure.BPlusTree.Insert
import CslibFrontier.DataStructure.BPlusTree.Height

/-!
# Comparison costs of B+-tree insertion

`insertQ` instantiates `insertM` in CSLib's query-complexity framework, at `FreeM (LEQuery α)`
with the comparison query `LEQuery.ask` and the trivial `visit := pure ()`, so that every key
comparison is a query and node visits are free. Applied to `FreeM.isMonadHom_pure_eval`, the
transfer lemma `map_insertM` gives `eval_insertQ`: under `BTree.orderOracle`, `insertQ`
evaluates to the pure `insert`.

## The constants

A leaf has height `1`, so a descent in a tree of height `h` passes `h - 1` interior nodes and
ends in one leaf.

* At an interior node, `insertRestM` scans separators with one comparison per separator passed
  and one where it stops, with no equality test: at most one comparison per separator.
* In a leaf, `SortedAssoc.insertM` asks one comparison per entry up to the first key not below
  the inserted key and one more to test that key for equality: at most one per entry and one
  more.
* Splits on the way back up (`InsertResult.ofLeaf`, `InsertResult.ofNode`) and growing a new
  root (`InsertResult.toTree`) are pure structural rebuilds and compare no keys.

`le_mul_height_add_of_scan` turns these per-node counts into `(2 * t - 1) * height + 1` from the
root width bound and occupied children alone (with no key-order assumption), under every oracle,
matching `countQueries_lookupQ_le` (unlike classic B-trees' `2 * t * height`, where every
interior node may test for equality). Composing with `Balanced.height_le_log` gives the
logarithmic bound `(2 * t - 1) * (Nat.log t size + 1) + 1` from shape and degree alone.

The bound is attained: `CslibFrontierTests.BPlusTreeComparisons` checks that inserting key `6`
into `full` (`t = 2`, height `2`) asks `7 = (2 * 2 - 1) * 2 + 1` comparisons, replacing the
last entry of a full root leaf asks `4 = (2 * 2 - 1) * 1 + 1` comparisons, and splitting an
overflowing root leaf adds no extra comparisons.

## Main definitions

* `insertQ`: B+-tree insertion counting key comparisons.

## Main results

* `eval_insertQ`: under `BTree.orderOracle`, `insertQ` evaluates to `insert`.
* `countQueries_insertQ_le`: insertion into a tree with bounded root width and occupied children
  makes at most `(2 * t - 1) * height + 1` comparisons under every oracle.
* `countQueries_insertQ_le_log`: logarithmic comparison bound via `Balanced.height_le_log`.
* `insertQ_upperBound`: `Cslib.Query.UpperBound` packaging over `WFInput`.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 18][CLRS2009]. Chapter 18 analyses classic B-trees; the B+-tree counts here are
  original to this repository.
-/

public section

open Cslib (FreeM)
open Cslib.Query (LEQuery UpperBound)

namespace Cslib.DataStructure.BPlusTree

section Comparisons

variable {α β : Type} {t : ℕ} {k : α} {v : β} {tr : BPlusTree α β}

/-- Insertion into a B+-tree, issuing one query per key comparison. -/
def insertQ (t : ℕ) (k : α) (v : β) (tr : BPlusTree α β) :
    FreeM (LEQuery α) (BPlusTree α β) :=
  insertM t LEQuery.ask (pure ()) k v tr

/-- `insertQ` is `insertM` with the comparison query and free visits. -/
theorem insertQ_def : insertQ t k v tr = insertM t LEQuery.ask (pure ()) k v tr := (rfl)

/-- Bottom-up subtree insertion, issuing one query per key comparison. -/
private def insertOrSplitQ (t : ℕ) (k : α) (v : β) (tr : BPlusTree α β) :
    FreeM (LEQuery α) (InsertResult α β) :=
  insertOrSplitM t LEQuery.ask (pure ()) k v tr

/-- Insertion among the branches of a node, issuing one query per key comparison. -/
private def insertRestQ (t : ℕ) (k : α) (v : β) (rest : List (Branch α β)) :
    FreeM (LEQuery α) (Option (List (Branch α β))) :=
  insertRestM t LEQuery.ask (pure ()) k v rest

section Transfer

variable [LinearOrder α]

/-- Under the order's oracle, `insertQ` evaluates to the pure `insert`. -/
@[simp] theorem eval_insertQ :
    (insertQ t k v tr).eval BTree.orderOracle = insert t k v tr := by
  simpa [insert_def, insertQ] using
    Id.ext_iff.1
      (map_insertM (FreeM.isMonadHom_pure_eval BTree.orderOracle) t LEQuery.ask (pure ()) k v tr)

end Transfer

/-! ### Comparison counts -/

variable (oracle : {ι : Type} → LEQuery α ι → ι)

/-- Insertion into the empty leaf makes no comparisons. -/
@[simp] theorem countQueries_insertQ_leaf_nil :
    (insertQ t k v (.leaf [] : BPlusTree α β)).countQueries oracle = 0 := by
  simp [insertQ, insertM, insertOrSplitM, SortedAssoc.insertM]

/-- Insertion into a leaf makes at most one comparison per entry and one more to test equality;
splitting the leaf compares no keys. -/
private theorem countQueries_insertOrSplitQ_leaf_le (entries : List (α × β)) :
    (insertOrSplitQ t k v (.leaf entries)).countQueries oracle ≤ entries.length + 1 := by
  rw [insertOrSplitQ, insertOrSplitM_leaf, pure_bind, bind_pure_comp, FreeM.countQueries_map]
  exact countQueries_sortedAssoc_scan_le oracle k ⟨[(k, v)], rfl⟩
    (fun k' v' l => ⟨(k, v) :: l, (k, v) :: (k', v') :: l, ((k', v') :: ·), by
      simp [SortedAssoc.insertM, bind_pure_comp]⟩) entries

/-- When `insertRestQ` defers to the preceding child, it made zero comparisons on an empty branch
list and one comparison on a nonempty one. -/
private theorem countQueries_insertRestQ_le_of_eval_none (rest : List (Branch α β))
    (hnone : (insertRestQ t k v rest).eval oracle = none) :
    (insertRestQ t k v rest).countQueries oracle ≤ rest.length := by
  cases rest with
  | nil => simp [insertRestQ, insertRestM]
  | cons head tail =>
    obtain ⟨s, c⟩ := head
    by_cases hk : oracle (.le s k) = true
    · simp only [insertRestQ, insertRestM_cons, bind_pure_comp, FreeM.eval_bind, FreeM.eval_lift,
        hk, ↓reduceIte] at hnone
      cases hev : (insertRestM t LEQuery.ask (pure ()) k v tail).eval oracle <;>
        simp [hev, FreeM.eval_map] at hnone
    · simp [insertRestQ, insertRestM_cons, hk]

/-- Scanning the branches of a node for insertion makes at most one comparison per separator
beyond a bound `B` on descending into a child. -/
private theorem countQueries_insertRestQ_le (rest : List (Branch α β)) (B : ℕ)
    (hB : ∀ e ∈ rest, (insertOrSplitQ t k v e.child).countQueries oracle ≤ B) :
    (insertRestQ t k v rest).countQueries oracle ≤ rest.length + B := by
  induction rest with
  | nil => simp [insertRestQ, insertRestM]
  | cons head tail ih =>
    obtain ⟨s, c⟩ := head
    by_cases hk : oracle (.le s k) = true
    · simp only [insertRestQ, insertRestM_cons, bind_pure_comp, FreeM.countQueries_bind,
        FreeM.countQueries_lift, ↓FreeM.countQueries_ite, FreeM.eval_lift, hk,
        ↓reduceIte, List.length_cons]
      cases hev : (insertRestM t LEQuery.ask (pure ()) k v tail).eval oracle <;>
        simp only [FreeM.countQueries_map, FreeM.countQueries_pure]
      · have hc := hB (s, c) List.mem_cons_self
        have hnone := countQueries_insertRestQ_le_of_eval_none (t := t) (k := k) (v := v)
          oracle tail hev
        simp only [insertRestQ, insertOrSplitQ, Branch.child_mk] at hc hnone ⊢
        omega
      · have htail := ih fun e he => hB e (List.mem_cons_of_mem _ he)
        simp only [insertRestQ] at htail ⊢
        omega
    · simp [insertRestQ, insertRestM_cons, hk]
      omega

/-- Insertion at an interior node makes at most one comparison per separator beyond what it makes
in the child it descends into; splitting the node compares no keys. -/
private theorem countQueries_insertOrSplitQ_node_le (first : BPlusTree α β)
    (rest : List (Branch α β)) (B : ℕ)
    (hB : ∀ c ∈ (node first rest).children, (insertOrSplitQ t k v c).countQueries oracle ≤ B) :
    (insertOrSplitQ t k v (.node first rest)).countQueries oracle ≤ rest.length + B := by
  simp only [insertOrSplitQ, insertOrSplitM_node, pure_bind, bind_pure_comp,
    FreeM.countQueries_bind]
  cases hev : (insertRestM t LEQuery.ask (pure ()) k v rest).eval oracle <;>
    simp only [FreeM.countQueries_map, FreeM.countQueries_pure]
  · have hfirst := hB first List.mem_cons_self
    have hnone := countQueries_insertRestQ_le_of_eval_none (t := t) (k := k) (v := v)
      oracle rest hev
    simp only [insertRestQ, insertOrSplitQ] at hfirst hnone ⊢
    omega
  · have hsome := countQueries_insertRestQ_le (t := t) (k := k) (v := v) oracle rest B
      fun e he => hB e.child (List.mem_cons_of_mem _ (List.mem_map_of_mem he))
    simp only [insertRestQ] at hsome ⊢
    omega

/-- Insertion into a tree whose root has width at most `2 * t - 1` and whose children are
occupied makes at most `(2 * t - 1) * height + 1` comparisons under every oracle; splits
compare no keys. -/
theorem countQueries_insertQ_le (hw : tr.width ≤ 2 * t - 1)
    (ho : ∀ c ∈ tr.children, Occupied t c) :
    (insertQ t k v tr).countQueries oracle ≤ (2 * t - 1) * tr.height + 1 := by
  simp only [insertQ, insertM_def, bind_pure_comp, FreeM.countQueries_map]
  exact le_mul_height_add_of_scan (f := fun c => (insertOrSplitQ t k v c).countQueries oracle)
    (countQueries_insertOrSplitQ_leaf_le (t := t) (k := k) (v := v) oracle)
    (fun first rest B hB =>
      countQueries_insertOrSplitQ_node_le (t := t) (k := k) (v := v) oracle first rest B hB)
    hw ho

/-- Insertion into a balanced tree of minimum degree at least `2` whose root has width at most
`2 * t - 1` and whose children are occupied makes logarithmically many comparisons, under every
oracle. -/
theorem countQueries_insertQ_le_log (hb : Balanced tr) (ht : 2 ≤ t)
    (hw : tr.width ≤ 2 * t - 1) (ho : ∀ c ∈ tr.children, Occupied t c) :
    (insertQ t k v tr).countQueries oracle ≤ (2 * t - 1) * (Nat.log t tr.size + 1) + 1 := by
  cases tr with
  | leaf entries =>
    exact (countQueries_insertQ_le oracle hw ho).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (hb.height_le_log ht (fun h => absurd rfl (h entries)) ho)) 1)
  | node first rest =>
    cases rest with
    | nil =>
      have hfirst : Occupied t first := ho first List.mem_cons_self
      have hch : ∀ c ∈ first.children, Occupied t c := fun _ hd => hfirst.of_mem_children hd
      have hlog : first.height ≤ Nat.log t (node first []).size + 1 := by
        simpa [size_node] using
          hb.first.height_le_log ht (fun _ => by have := hfirst.le_width; omega) hch
      have hq : (insertQ t k v (.node first [])).countQueries oracle =
          (insertQ t k v first).countQueries oracle := by
        simp [insertQ, insertM_def, insertOrSplitM_node, insertRestM]
      rw [hq]
      exact (countQueries_insertQ_le oracle hfirst.width_le hch).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlog) 1)
    | cons e rest =>
      exact (countQueries_insertQ_le oracle hw ho).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _
          (hb.height_le_log ht (fun _ => by simp [width_node]) ho)) 1)

end Comparisons

/-! ### Upper bounds over all oracles -/

section UpperBounds

variable {α β : Type} [LinearOrder α] {t : ℕ}

/-- Insertion makes at most `2 * t - 1` comparisons at each of `height` levels, and one more. -/
theorem insertQ_upperBound (v : β) :
    UpperBound (fun p : WFInput α β t => insertQ t p.key v p.tree) (fun p => p.tree.height)
      (fun h => (2 * t - 1) * h + 1) :=
  UpperBound.of_pointwise (fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 1)
    fun oracle p => countQueries_insertQ_le oracle p.isWF.width_le p.isWF.occupied_of_mem_children

end UpperBounds

end Cslib.DataStructure.BPlusTree
