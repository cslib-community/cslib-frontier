/-
Copyright (c) 2027 Jesse Alama, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.BPlusTree.Comparisons.Query
public import CslibFrontier.DataStructure.BPlusTree.Erase.MinMax
import CslibFrontier.DataStructure.BPlusTree.Height

/-!
# Comparison costs of B+-tree erasure

`eraseQ`, `eraseMinQ` and `eraseMaxQ` instantiate `eraseM`, `eraseMinM` and `eraseMaxM` in
CSLib's query-complexity framework, at `FreeM (LEQuery α)` with the comparison query
`LEQuery.ask` and the trivial `visit := pure ()`, so that every key comparison is a query and
node visits are free. Applied to `FreeM.isMonadHom_pure_eval`, the transfer lemmas `map_eraseM`,
`map_eraseMinM` and `map_eraseMaxM` give `eval_eraseQ`, `eval_eraseMinQ` and `eval_eraseMaxQ`:
under `BTree.orderOracle`, the three operations evaluate to `erase`, `eraseMin?` and `eraseMax?`.

## The constants

A leaf has height `1`, so a descent in a tree of height `h` passes `h - 1` interior nodes and
ends in one leaf.

* At an interior node, `eraseRestM` scans separators with one comparison per separator passed
  and one where it stops, with no equality test: at most one comparison per separator.
* In a leaf, `SortedAssoc.eraseM` asks one comparison per entry up to the first key not below
  the erased key and one more to test that key for equality: at most one per entry and one more.
* Everything else compares no keys: the repairs `rebalanceRightM` and `rebalanceLastM` (and
  `mergeSplit`), root collapse (`collapse`), and the extreme-entry searches `minM` and `maxM`
  take no comparator.

`le_mul_height_add_of_scan` turns these per-node counts into `(2 * t - 1) * height + 1` for all
three operations from the root width bound and occupied children alone (with no key-order
assumption), under every oracle, matching `countQueries_lookupQ_le` and
`countQueries_insertQ_le` (unlike classic B-trees' `2 * t * height`, where every interior node
may test for equality). Composing with `Balanced.height_le_log` gives the logarithmic bound
`(2 * t - 1) * (Nat.log t size + 1) + 1` from shape and degree alone.

The bound is attained: `CslibFrontierTests.BPlusTreeComparisons` checks that `eraseQ 2 6 full`
and `eraseMaxQ 2 full` ask `7 = (2 * 2 - 1) * 2 + 1` comparisons under `BTree.orderOracle`, and
checks `eraseMinQ` under both `BTree.orderOracle` and non-order oracles (including an oracle
where `eraseMinQ 2 full` attains `7`).

## Main definitions

* `eraseQ`, `eraseMinQ`, `eraseMaxQ`: B+-tree erasure operations counting key comparisons.

## Main results

* `eval_eraseQ`, `eval_eraseMinQ`, `eval_eraseMaxQ`: under `BTree.orderOracle`, the operations
  evaluate to `erase`, `eraseMin?` and `eraseMax?`.
* `countQueries_eraseQ_le`, `countQueries_eraseMinQ_le`, `countQueries_eraseMaxQ_le`: at most
  `(2 * t - 1) * height + 1` comparisons from root width and occupied children, under every
  oracle.
* `countQueries_eraseQ_le_log`, `countQueries_eraseMinQ_le_log`,
  `countQueries_eraseMaxQ_le_log`: logarithmic comparison bounds via `Balanced.height_le_log`.
* `eraseQ_upperBound`, `eraseMinQ_upperBound`, `eraseMaxQ_upperBound`: `Cslib.Query.UpperBound`
  packaging over well-formed trees.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 18][CLRS2009]
* [N. Mündler, *A Verified Imperative Implementation of B-Trees*][Mundler2021]

The B+-tree comparison bounds here are original to this repository.
-/

public section

open Cslib (FreeM)
open Cslib.Query (LEQuery UpperBound)

namespace Cslib.DataStructure.BPlusTree

section Comparisons

variable {α β : Type} {t : ℕ} {k : α} {tr : BPlusTree α β}

/-- Erasure from a B+-tree, issuing one query per key comparison. -/
def eraseQ (t : ℕ) (k : α) (tr : BPlusTree α β) : FreeM (LEQuery α) (BPlusTree α β) :=
  eraseM t LEQuery.ask (pure ()) k tr

/-- `eraseQ` is `eraseM` with the comparison query and free visits. -/
theorem eraseQ_def : eraseQ t k tr = eraseM t LEQuery.ask (pure ()) k tr := (rfl)

/-- Removal of the least entry, issuing one query per key comparison. -/
def eraseMinQ (t : ℕ) (tr : BPlusTree α β) :
    FreeM (LEQuery α) (Option ((α × β) × BPlusTree α β)) :=
  eraseMinM t LEQuery.ask (pure ()) tr

/-- `eraseMinQ` is `eraseMinM` with the comparison query and free visits. -/
theorem eraseMinQ_def : eraseMinQ t tr = eraseMinM t LEQuery.ask (pure ()) tr := (rfl)

/-- Removal of the greatest entry, issuing one query per key comparison. -/
def eraseMaxQ (t : ℕ) (tr : BPlusTree α β) :
    FreeM (LEQuery α) (Option ((α × β) × BPlusTree α β)) :=
  eraseMaxM t LEQuery.ask (pure ()) tr

/-- `eraseMaxQ` is `eraseMaxM` with the comparison query and free visits. -/
theorem eraseMaxQ_def : eraseMaxQ t tr = eraseMaxM t LEQuery.ask (pure ()) tr := (rfl)

section Transfer

variable [LinearOrder α]

/-- Under the order's oracle, `eraseQ` evaluates to the pure `erase`. -/
@[simp] theorem eval_eraseQ : (eraseQ t k tr).eval BTree.orderOracle = erase t k tr := by
  simpa [erase_def, eraseQ] using
    Id.ext_iff.1
      (map_eraseM (FreeM.isMonadHom_pure_eval BTree.orderOracle) t LEQuery.ask (pure ()) k tr)

/-- Under the order's oracle, `eraseMinQ` evaluates to `eraseMin?`. -/
@[simp] theorem eval_eraseMinQ :
    (eraseMinQ t tr).eval BTree.orderOracle = eraseMin? t tr := by
  simpa [eraseMin?_def, eraseMinQ] using
    Id.ext_iff.1
      (map_eraseMinM (FreeM.isMonadHom_pure_eval BTree.orderOracle) t LEQuery.ask (pure ()) tr)

/-- Under the order's oracle, `eraseMaxQ` evaluates to `eraseMax?`. -/
@[simp] theorem eval_eraseMaxQ :
    (eraseMaxQ t tr).eval BTree.orderOracle = eraseMax? t tr := by
  simpa [eraseMax?_def, eraseMaxQ] using
    Id.ext_iff.1
      (map_eraseMaxM (FreeM.isMonadHom_pure_eval BTree.orderOracle) t LEQuery.ask (pure ()) tr)

end Transfer

/-! ### Comparison counts -/

variable (oracle : {ι : Type} → LEQuery α ι → ι)

/-- Repair against the right sibling compares no keys. -/
private theorem countQueries_rebalanceRightM (c : BPlusTree α β) (s : α) (r : BPlusTree α β)
    (rest : List (Branch α β)) :
    (rebalanceRightM t (pure () : FreeM (LEQuery α) Unit) c s r rest).countQueries oracle = 0 := by
  rw [rebalanceRightM_def]
  split <;> simp

/-- Repair against the left sibling compares no keys. -/
private theorem countQueries_rebalanceLastM (prev : BPlusTree α β) (s : α) (c : BPlusTree α β) :
    (rebalanceLastM t (pure () : FreeM (LEQuery α) Unit) prev s c).countQueries oracle = 0 := by
  rw [rebalanceLastM_def]
  split <;> simp

/-- Erasure from the empty leaf makes no comparisons. -/
@[simp] theorem countQueries_eraseQ_leaf_nil :
    (eraseQ t k (.leaf [] : BPlusTree α β)).countQueries oracle = 0 := by
  simp [eraseQ, eraseM_def, eraseSubtreeM_leaf, SortedAssoc.eraseM]

/-- Removing the least entry of the empty leaf makes no comparisons. -/
@[simp] theorem countQueries_eraseMinQ_leaf_nil :
    (eraseMinQ t (.leaf [] : BPlusTree α β)).countQueries oracle = 0 := by
  simp [eraseMinQ, eraseMinM_def, minM]

/-- Removing the greatest entry of the empty leaf makes no comparisons. -/
@[simp] theorem countQueries_eraseMaxQ_leaf_nil :
    (eraseMaxQ t (.leaf [] : BPlusTree α β)).countQueries oracle = 0 := by
  simp [eraseMaxQ, eraseMaxM_def, maxM]

/-- Erasure from a leaf makes at most one comparison per entry and one more to test equality. -/
private theorem countQueries_eraseSubtreeM_leaf_le (entries : List (α × β)) :
    (eraseSubtreeM t LEQuery.ask (pure ()) k (.leaf entries)).countQueries oracle ≤
      entries.length + 1 := by
  rw [eraseSubtreeM_leaf, pure_bind, bind_pure_comp, FreeM.countQueries_map]
  exact countQueries_sortedAssoc_scan_le oracle k (f := SortedAssoc.eraseM LEQuery.ask k) ⟨[], rfl⟩
    (fun k' v' l => ⟨l, (k', v') :: l, ((k', v') :: ·), by
      simp [SortedAssoc.eraseM, bind_pure_comp]⟩) entries

/-- Scanning the branches of a node for erasure makes at most one comparison per separator
beyond a bound `B` on descending into a child; sibling repairs compare no keys. -/
private theorem countQueries_eraseRestM_le (B : ℕ) (rest : List (Branch α β))
    (prev : BPlusTree α β) (prevErased : Unit → FreeM (LEQuery α) (BPlusTree α β))
    (hpe : (prevErased ()).countQueries oracle ≤ B)
    (hc : ∀ e ∈ rest,
      (eraseSubtreeM t LEQuery.ask (pure ()) k e.child).countQueries oracle ≤ B) :
    (eraseRestM t LEQuery.ask (pure ()) k prev prevErased rest).countQueries oracle ≤
      rest.length + B := by
  induction rest generalizing prev prevErased with
  | nil =>
    simp only [eraseRestM_nil, bind_pure_comp, FreeM.countQueries_map, List.length_nil]
    omega
  | cons head tail ih =>
    obtain ⟨s, c⟩ := head
    have hcc : (eraseSubtreeM t LEQuery.ask (pure ()) k c).countQueries oracle ≤ B :=
      hc (s, c) List.mem_cons_self
    rw [eraseRestM_cons]
    by_cases hk : oracle (.le s k) = true
    · cases tail with
      | nil =>
        simp [hk, countQueries_rebalanceLastM]
        omega
      | cons e tail' =>
        have htail := ih c (fun _ => eraseSubtreeM t LEQuery.ask (pure ()) k c) hcc
          fun e' he' => hc e' (List.mem_cons_of_mem _ he')
        simp only [List.length_cons] at htail
        simp [hk]
        omega
    · simp [hk, countQueries_rebalanceRightM]
      omega

/-- Erasure from a subtree whose root has width at most `2 * t - 1` and whose children are
occupied makes at most `(2 * t - 1) * height + 1` comparisons under every oracle. -/
private theorem countQueries_eraseSubtreeM_le (hw : tr.width ≤ 2 * t - 1)
    (ho : ∀ c ∈ tr.children, Occupied t c) :
    (eraseSubtreeM t LEQuery.ask (pure ()) k tr).countQueries oracle ≤
      (2 * t - 1) * tr.height + 1 :=
  le_mul_height_add_of_scan
    (f := fun c => (eraseSubtreeM t LEQuery.ask (pure ()) k c).countQueries oracle)
    (countQueries_eraseSubtreeM_leaf_le (t := t) (k := k) oracle)
    (fun first rest B hB => by
      have hrest := countQueries_eraseRestM_le (t := t) (k := k) oracle B rest first
        (fun _ => eraseSubtreeM t LEQuery.ask (pure ()) k first) (hB first List.mem_cons_self)
        fun e he => hB e.child (List.mem_cons_of_mem _ (List.mem_map_of_mem he))
      simp only [eraseSubtreeM_node, pure_bind, FreeM.countQueries_bind, FreeM.countQueries_pure]
      omega)
    hw ho

/-- Erasure from a tree whose root has width at most `2 * t - 1` and whose children are occupied
makes at most `(2 * t - 1) * height + 1` comparisons under every oracle; repairs and root
collapse compare no keys. -/
theorem countQueries_eraseQ_le (hw : tr.width ≤ 2 * t - 1)
    (ho : ∀ c ∈ tr.children, Occupied t c) :
    (eraseQ t k tr).countQueries oracle ≤ (2 * t - 1) * tr.height + 1 := by
  simpa [eraseQ, eraseM_def] using countQueries_eraseSubtreeM_le (k := k) oracle hw ho

/-- Finding an extreme entry with zero comparisons and then erasing its key inherits any uniform
comparison bound `B` on `eraseQ`. -/
private theorem countQueries_eraseExtremeQ_le {B : ℕ}
    (hB : ∀ k, (eraseQ t k tr).countQueries oracle ≤ B)
    {q : FreeM (LEQuery α) (Option (α × β))} (hq0 : q.countQueries oracle = 0) :
    (do match ← q with
        | none => pure none
        | some p => return some (p, ← eraseQ t p.1 tr)).countQueries oracle ≤ B := by
  simp only [FreeM.countQueries_bind, hq0, zero_add]
  cases q.eval oracle with
  | none => simp
  | some p => simpa using hB p.1

/-- Removing the least entry of a tree whose root has width at most `2 * t - 1` and whose
children are occupied makes at most `(2 * t - 1) * height + 1` comparisons under every oracle:
finding it compares no keys, and the rest is erasing its key. -/
theorem countQueries_eraseMinQ_le (hw : tr.width ≤ 2 * t - 1)
    (ho : ∀ c ∈ tr.children, Occupied t c) :
    (eraseMinQ t tr).countQueries oracle ≤ (2 * t - 1) * tr.height + 1 :=
  countQueries_eraseExtremeQ_le oracle (fun _ => countQueries_eraseQ_le oracle hw ho)
    (minQ_def ▸ countQueries_minQ oracle tr)

/-- Removing the greatest entry of a tree whose root has width at most `2 * t - 1` and whose
children are occupied makes at most `(2 * t - 1) * height + 1` comparisons under every oracle:
finding it compares no keys, and the rest is erasing its key. -/
theorem countQueries_eraseMaxQ_le (hw : tr.width ≤ 2 * t - 1)
    (ho : ∀ c ∈ tr.children, Occupied t c) :
    (eraseMaxQ t tr).countQueries oracle ≤ (2 * t - 1) * tr.height + 1 :=
  countQueries_eraseExtremeQ_le oracle (fun _ => countQueries_eraseQ_le oracle hw ho)
    (maxQ_def ▸ countQueries_maxQ oracle tr)

/-- Erasure from a balanced tree of minimum degree at least `2` whose root has width at most
`2 * t - 1` and whose children are occupied makes logarithmically many comparisons, under every
oracle. -/
theorem countQueries_eraseQ_le_log (hb : Balanced tr) (ht : 2 ≤ t)
    (hw : tr.width ≤ 2 * t - 1) (ho : ∀ c ∈ tr.children, Occupied t c) :
    (eraseQ t k tr).countQueries oracle ≤ (2 * t - 1) * (Nat.log t tr.size + 1) + 1 := by
  cases tr with
  | leaf entries =>
    exact (countQueries_eraseQ_le oracle hw ho).trans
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
      have hq : (eraseQ t k (.node first [])).countQueries oracle =
          (eraseQ t k first).countQueries oracle := by
        simp [eraseQ, eraseM_def, eraseSubtreeM_node, eraseRestM]
      rw [hq]
      exact (countQueries_eraseQ_le oracle hfirst.width_le hch).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlog) 1)
    | cons e rest =>
      exact (countQueries_eraseQ_le oracle hw ho).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _
          (hb.height_le_log ht (fun _ => by simp [width_node]) ho)) 1)

/-- Removing the least entry of a balanced tree of minimum degree at least `2` whose root has
width at most `2 * t - 1` and whose children are occupied makes logarithmically many comparisons,
under every oracle. -/
theorem countQueries_eraseMinQ_le_log (hb : Balanced tr) (ht : 2 ≤ t)
    (hw : tr.width ≤ 2 * t - 1) (ho : ∀ c ∈ tr.children, Occupied t c) :
    (eraseMinQ t tr).countQueries oracle ≤ (2 * t - 1) * (Nat.log t tr.size + 1) + 1 :=
  countQueries_eraseExtremeQ_le oracle (fun _ => countQueries_eraseQ_le_log oracle hb ht hw ho)
    (minQ_def ▸ countQueries_minQ oracle tr)

/-- Removing the greatest entry of a balanced tree of minimum degree at least `2` whose root has
width at most `2 * t - 1` and whose children are occupied makes logarithmically many comparisons,
under every oracle. -/
theorem countQueries_eraseMaxQ_le_log (hb : Balanced tr) (ht : 2 ≤ t)
    (hw : tr.width ≤ 2 * t - 1) (ho : ∀ c ∈ tr.children, Occupied t c) :
    (eraseMaxQ t tr).countQueries oracle ≤ (2 * t - 1) * (Nat.log t tr.size + 1) + 1 :=
  countQueries_eraseExtremeQ_le oracle (fun _ => countQueries_eraseQ_le_log oracle hb ht hw ho)
    (maxQ_def ▸ countQueries_maxQ oracle tr)

end Comparisons

/-! ### Upper bounds over all oracles -/

section UpperBounds

variable {α β : Type} [LinearOrder α] {t : ℕ}

/-- Erasure makes at most `2 * t - 1` comparisons at each of `height` levels, and one more. -/
theorem eraseQ_upperBound :
    UpperBound (fun p : WFInput α β t => eraseQ t p.key p.tree) (fun p => p.tree.height)
      (fun h => (2 * t - 1) * h + 1) :=
  UpperBound.of_pointwise (fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 1)
    fun oracle p => countQueries_eraseQ_le oracle p.isWF.width_le p.isWF.occupied_of_mem_children

/-- Removing the least entry makes at most `2 * t - 1` comparisons at each of `height` levels,
and one more. -/
theorem eraseMinQ_upperBound :
    UpperBound (fun p : {tr : BPlusTree α β // IsWF t tr} => eraseMinQ t p.val)
      (fun p => p.val.height) (fun h => (2 * t - 1) * h + 1) :=
  UpperBound.of_pointwise (fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 1)
    fun oracle p =>
      countQueries_eraseMinQ_le oracle p.property.width_le p.property.occupied_of_mem_children

/-- Removing the greatest entry makes at most `2 * t - 1` comparisons at each of `height` levels,
and one more. -/
theorem eraseMaxQ_upperBound :
    UpperBound (fun p : {tr : BPlusTree α β // IsWF t tr} => eraseMaxQ t p.val)
      (fun p => p.val.height) (fun h => (2 * t - 1) * h + 1) :=
  UpperBound.of_pointwise (fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 1)
    fun oracle p =>
      countQueries_eraseMaxQ_le oracle p.property.width_le p.property.occupied_of_mem_children

end UpperBounds

end Cslib.DataStructure.BPlusTree
