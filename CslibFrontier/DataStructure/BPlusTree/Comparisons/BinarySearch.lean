/-
Copyright (c) 2027 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.BPlusTree.BinarySearch
public import CslibFrontier.DataStructure.BPlusTree.Comparisons.Query
import CslibFrontier.DataStructure.BPlusTree.Height
import CslibFrontier.Foundations.Data.List.BisectCount

/-!
# Comparison costs of B+-tree queries with binary in-node search

This file instantiates `lookupBinM` and `rankBinM` in CSLib's query-complexity framework, at
`FreeM (LEQuery α)` with the comparison query `LEQuery.ask`, as `Comparisons.Query` does for the
linear scans. Every key comparison is a query.

Bisecting `n` elements takes at most `⌈log₂ (n + 1)⌉` tests, on any list and under any oracle
(`Cslib.countQueries_bisectM_le`). Every node of a well-formed tree of minimum degree `t`, the root
and the leaves included, holds at most `2 * t - 1` separators or entries, so the search costs at
most `⌈log₂ (2 * t)⌉` comparisons per level. Rank needs nothing more. Lookup spends one further
comparison, once, to test the key found in the leaf for equality.
`le_mul_height_add_of_node_le` sums the per-level cost along the descent. The bounds hold for
every oracle, since the shape of the tree does not depend on the answers. Under
`BTree.orderOracle` the programs evaluate to the pure `lookupBin` and `rankBin`, which are
`lookup` and `rank` under the search invariant (`lookupBin_eq_lookup`, `rankBin_eq_rank`).

The linear scans of `Comparisons.Query` are bounded by `(2 * t - 1) * height + 1` comparisons
for lookup and `(2 * t - 1) * height` for rank, so bisection replaces the factor `2 * t - 1` by
`⌈log₂ (2 * t)⌉`.

Composed with the height bound `IsWF.height_le_log`, the counts become bounds in the number `n`
of entries: at most `⌈log₂ (2 * t)⌉ * (log_t n + 1) + 1` comparisons for lookup and
`⌈log₂ (2 * t)⌉ * (log_t n + 1)` for rank, with the dependence on `t` explicit.

The statements are original to this development; no lower bound is proved here.

## Main definitions

* `lookupBinQ`, `rankBinQ`: lookup and rank by binary in-node search, counting comparisons.

## Main results

* `eval_lookupBinQ`, `eval_rankBinQ`: at the order's oracle the programs return `lookupBin` and
  `rankBin`.
* `countQueries_slotBinM_le`, `countQueries_leafSlotBinM_le`: bisecting `n` separators or entries
  makes at most `⌈log₂ (n + 1)⌉` comparisons.
* `countQueries_lookupBinQ_le`, `lookupBinQ_upperBound`: `lookupBinQ` makes at most
  `⌈log₂ (2 * t)⌉ * height + 1` comparisons on a well-formed tree.
* `countQueries_rankBinQ_le`, `rankBinQ_upperBound`: `rankBinQ` makes at most
  `⌈log₂ (2 * t)⌉ * height` comparisons on a well-formed tree.
* `countQueries_lookupBinQ_le_of_occupied`, `countQueries_rankBinQ_le_of_occupied`: the same
  counts from the shape of the tree alone, without sorted keys.
* `countQueries_lookupBinQ_le_log`, `countQueries_rankBinQ_le_log`, `lookupBinQ_upperBound_size`,
  `rankBinQ_upperBound_size`: the counts in the number of entries, through `IsWF.height_le_log`.
-/

public section

open Cslib (FreeM)
open Cslib.Query (LEQuery UpperBound)

namespace Cslib.DataStructure.BPlusTree

section Comparisons

variable {α β : Type} {t : ℕ} {tr : BPlusTree α β}

/-- Lookup by binary in-node search, issuing one query per key comparison. -/
def lookupBinQ (k : α) (tr : BPlusTree α β) : FreeM (LEQuery α) (Option β) :=
  lookupBinM LEQuery.ask k tr

/-- `lookupBinQ` is the `FreeM (LEQuery α)` instantiation of `lookupBinM`. -/
theorem lookupBinQ_def (k : α) : lookupBinQ k tr = lookupBinM LEQuery.ask k tr := (rfl)

/-- Rank by binary in-node search, issuing one query per key comparison. -/
def rankBinQ (k : α) (tr : BPlusTree α β) : FreeM (LEQuery α) ℕ := rankBinM LEQuery.ask k tr

/-- `rankBinQ` is the `FreeM (LEQuery α)` instantiation of `rankBinM`. -/
theorem rankBinQ_def (k : α) : rankBinQ k tr = rankBinM LEQuery.ask k tr := (rfl)

section Transfer

variable [LinearOrder α]

/-- Under the order's oracle, `lookupBinQ` evaluates to the pure `lookupBin`. -/
@[simp] theorem eval_lookupBinQ (k : α) :
    (lookupBinQ k tr).eval BTree.orderOracle = lookupBin k tr := by
  simpa [lookupBinQ, lookupBin_def] using
    Id.ext_iff.1 (map_lookupBinM (FreeM.isMonadHom_pure_eval BTree.orderOracle) LEQuery.ask k tr)

/-- Under the order's oracle, `rankBinQ` evaluates to the pure `rankBin`. -/
@[simp] theorem eval_rankBinQ (k : α) :
    (rankBinQ k tr).eval BTree.orderOracle = rankBin k tr := by
  simpa [rankBinQ, rankBin_def] using
    Id.ext_iff.1 (map_rankBinM (FreeM.isMonadHom_pure_eval BTree.orderOracle) LEQuery.ask k tr)

end Transfer

/-! ### Comparison counts -/

variable (oracle : {ι : Type} → LEQuery α ι → ι)

/-- The binary separator search makes at most `⌈log₂ (n + 1)⌉` comparisons on `n` separators. -/
theorem countQueries_slotBinM_le (k : α) (rest : List (Branch α β)) :
    (slotBinM LEQuery.ask k rest).countQueries oracle ≤ Nat.clog 2 (rest.length + 1) :=
  countQueries_bisectM_le oracle _ (fun _ => by simp) rest

/-- The binary search of a leaf makes at most `⌈log₂ (n + 1)⌉` comparisons on `n` entries. -/
theorem countQueries_leafSlotBinM_le (k : α) (entries : List (α × β)) :
    (leafSlotBinM LEQuery.ask k entries).countQueries oracle ≤
      Nat.clog 2 (entries.length + 1) :=
  countQueries_bisectM_le oracle _ (fun _ => by simp) entries

/-- `⌈log₂ (n + 1)⌉` is at most `⌈log₂ (2 * t)⌉` for the width `n` of a node of minimum degree
`t`. -/
private theorem clog_succ_le {n : ℕ} (ht : 0 < t) (hn : n ≤ 2 * t - 1) :
    Nat.clog 2 (n + 1) ≤ Nat.clog 2 (2 * t) :=
  Nat.clog_mono_right 2 (by omega)

/-- Lookup by binary in-node search makes at most `⌈log₂ (2 * t)⌉` comparisons per level and one
more, under every oracle, in a tree whose root has width at most `2 * t - 1` and whose children
are occupied. The keys need not be sorted. -/
theorem countQueries_lookupBinQ_le_of_occupied (ht : 0 < t) (hw : tr.width ≤ 2 * t - 1)
    (hc : ∀ c ∈ tr.children, Occupied t c) (k : α) :
    (lookupBinQ k tr).countQueries oracle ≤ Nat.clog 2 (2 * t) * tr.height + 1 :=
  le_mul_height_add_of_node_le (f := fun tr => (lookupBinQ k tr).countQueries oracle)
    (fun entries hl => by
      have hs := (countQueries_leafSlotBinM_le oracle k entries).trans (clog_succ_le ht hl)
      simp only [lookupBinQ, lookupBinM_leaf, FreeM.countQueries_bind]
      rcases entries[(leafSlotBinM LEQuery.ask k entries).eval oracle]? with _ | e
      · simp; omega
      · by_cases hk : oracle (.le e.1 k) = true <;> simp [hk] <;> omega)
    (fun first rest B hl hB => by
      have hs := (countQueries_slotBinM_le oracle k rest).trans (clog_succ_le ht hl)
      simp only [lookupBinQ, lookupBinM_node, FreeM.countQueries_bind]
      rcases hc' : (node first rest).children[(slotBinM LEQuery.ask k rest).eval oracle]? with
        _ | c
      · simp; omega
      · have := hB c (List.mem_of_getElem? hc')
        simp only [lookupBinQ] at this
        simp
        omega)
    hw hc

/-- Rank by binary in-node search makes at most `⌈log₂ (2 * t)⌉` comparisons per level, under
every oracle, in a tree whose root has width at most `2 * t - 1` and whose children are
occupied. The keys need not be sorted. -/
theorem countQueries_rankBinQ_le_of_occupied (ht : 0 < t) (hw : tr.width ≤ 2 * t - 1)
    (hc : ∀ c ∈ tr.children, Occupied t c) (k : α) :
    (rankBinQ k tr).countQueries oracle ≤ Nat.clog 2 (2 * t) * tr.height :=
  le_mul_height_add_of_node_le (c := 0) (f := fun tr => (rankBinQ k tr).countQueries oracle)
    (fun entries hl => by
      simpa only [rankBinQ, rankBinM_leaf, Nat.add_zero] using
        (countQueries_leafSlotBinM_le oracle k entries).trans (clog_succ_le ht hl))
    (fun first rest B hl hB => by
      have hs := (countQueries_slotBinM_le oracle k rest).trans (clog_succ_le ht hl)
      simp only [rankBinQ, rankBinM_node, FreeM.countQueries_bind, FreeM.countQueries_pure]
      rcases hc' : (node first rest).children[(slotBinM LEQuery.ask k rest).eval oracle]? with
        _ | c
      · simp; omega
      · have := hB c (List.mem_of_getElem? hc')
        simp only [rankBinQ] at this
        simp
        omega)
    hw hc

variable [LinearOrder α]

/-- Lookup by binary in-node search in a well-formed tree makes at most `⌈log₂ (2 * t)⌉`
comparisons per level and one more, under every oracle. -/
theorem countQueries_lookupBinQ_le (h : IsWF t tr) (k : α) :
    (lookupBinQ k tr).countQueries oracle ≤ Nat.clog 2 (2 * t) * tr.height + 1 :=
  countQueries_lookupBinQ_le_of_occupied oracle (by have := h.two_le; omega) h.width_le
    h.occupied_of_mem_children k

/-- Rank by binary in-node search in a well-formed tree makes at most `⌈log₂ (2 * t)⌉`
comparisons per level, under every oracle. -/
theorem countQueries_rankBinQ_le (h : IsWF t tr) (k : α) :
    (rankBinQ k tr).countQueries oracle ≤ Nat.clog 2 (2 * t) * tr.height :=
  countQueries_rankBinQ_le_of_occupied oracle (by have := h.two_le; omega) h.width_le
    h.occupied_of_mem_children k

/-! ### Bounds in the number of entries -/

/-- Lookup by binary in-node search in a well-formed tree of `n` entries makes at most
`⌈log₂ (2 * t)⌉ * (log_t n + 1) + 1` comparisons, under every oracle. -/
theorem countQueries_lookupBinQ_le_log (h : IsWF t tr) (k : α) :
    (lookupBinQ k tr).countQueries oracle ≤
      Nat.clog 2 (2 * t) * (Nat.log t tr.size + 1) + 1 :=
  (countQueries_lookupBinQ_le oracle h k).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ h.height_le_log) 1)

/-- Rank by binary in-node search in a well-formed tree of `n` entries makes at most
`⌈log₂ (2 * t)⌉ * (log_t n + 1)` comparisons, under every oracle. -/
theorem countQueries_rankBinQ_le_log (h : IsWF t tr) (k : α) :
    (rankBinQ k tr).countQueries oracle ≤ Nat.clog 2 (2 * t) * (Nat.log t tr.size + 1) :=
  (countQueries_rankBinQ_le oracle h k).trans (Nat.mul_le_mul_left _ h.height_le_log)

end Comparisons

/-! ### Upper bounds over all oracles -/

section UpperBounds

variable {α β : Type} [LinearOrder α] {t : ℕ}

/-- Lookup by binary in-node search makes at most `⌈log₂ (2 * t)⌉` comparisons at each of
`height` levels, and one more. -/
theorem lookupBinQ_upperBound :
    UpperBound (fun p : WFInput α β t => lookupBinQ p.key p.tree) (fun p => p.tree.height)
      (fun h => Nat.clog 2 (2 * t) * h + 1) :=
  UpperBound.of_pointwise (fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 1)
    fun oracle p => countQueries_lookupBinQ_le oracle p.isWF p.key

/-- Rank by binary in-node search makes at most `⌈log₂ (2 * t)⌉` comparisons at each of `height`
levels. -/
theorem rankBinQ_upperBound :
    UpperBound (fun p : WFInput α β t => rankBinQ p.key p.tree) (fun p => p.tree.height)
      (fun h => Nat.clog 2 (2 * t) * h) :=
  UpperBound.of_pointwise (fun _ _ h => Nat.mul_le_mul_left _ h)
    fun oracle p => countQueries_rankBinQ_le oracle p.isWF p.key

/-- Lookup by binary in-node search in a well-formed tree of at most `n` entries makes at most
`⌈log₂ (2 * t)⌉ * (log_t n + 1) + 1` comparisons. -/
theorem lookupBinQ_upperBound_size :
    UpperBound (fun p : WFInput α β t => lookupBinQ p.key p.tree) (fun p => p.tree.size)
      (fun n => Nat.clog 2 (2 * t) * (Nat.log t n + 1) + 1) :=
  UpperBound.of_pointwise
    (fun _ _ h => Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right h))) 1)
    fun oracle p => countQueries_lookupBinQ_le_log oracle p.isWF p.key

/-- Rank by binary in-node search in a well-formed tree of at most `n` entries makes at most
`⌈log₂ (2 * t)⌉ * (log_t n + 1)` comparisons. -/
theorem rankBinQ_upperBound_size :
    UpperBound (fun p : WFInput α β t => rankBinQ p.key p.tree) (fun p => p.tree.size)
      (fun n => Nat.clog 2 (2 * t) * (Nat.log t n + 1)) :=
  UpperBound.of_pointwise
    (fun _ _ h => Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right h)))
    fun oracle p => countQueries_rankBinQ_le_log oracle p.isWF p.key

end UpperBounds

end Cslib.DataStructure.BPlusTree
