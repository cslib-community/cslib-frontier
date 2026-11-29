/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.BPlusTree.Comparisons.Query
public import CslibFrontier.DataStructure.BPlusTree.Range

/-!
# Comparison cost of B+-tree closed-interval queries
-/

public section

open Cslib (FreeM)
open Cslib.Query (LEQuery)
open Cslib.SortedAssoc (leI)

namespace Cslib.DataStructure.BPlusTree

section Comparisons

variable {α β : Type} {t : ℕ} {tr : BPlusTree α β}

/-- Closed-interval query, issuing one query per key comparison. -/
def rangeQ (lo hi : α) (tr : BPlusTree α β) : FreeM (LEQuery α) (List (α × β)) :=
  rangeM LEQuery.ask (pure ()) lo hi tr

/-- `rangeQ` is `rangeM` with the comparison query and free visits. -/
theorem rangeQ_def (lo hi : α) : rangeQ lo hi tr = rangeM LEQuery.ask (pure ()) lo hi tr := (rfl)

variable [LinearOrder α]

/-- Under the order's oracle, `rangeQ` evaluates to `range`. -/
@[simp] theorem eval_rangeQ (lo hi : α) :
    (rangeQ lo hi tr).eval BTree.orderOracle = range lo hi tr := by
  simpa [range_def, rangeQ] using
    Id.ext_iff.1
      (map_rangeM (FreeM.isMonadHom_pure_eval BTree.orderOracle) LEQuery.ask (pure ()) lo hi tr)

/-! ### Comparison counts -/

/-- A node without separators costs what its only child costs. -/
@[simp] theorem countQueries_rangeQ_node_nil (lo hi : α) (first : BPlusTree α β) :
    (rangeQ lo hi (.node first [])).countQueries BTree.orderOracle =
      (rangeQ lo hi first).countQueries BTree.orderOracle := by
  simp [rangeQ, rangeM]

/-- The first separator is compared with both bounds. The child before it is searched unless the
separator is at most `lo`, and the walk goes on, as on the node without its first child and
separator, when the separator is at most `hi`. -/
@[simp] theorem countQueries_rangeQ_node_cons (lo hi s : α) (first c : BPlusTree α β)
    (rest : List (Branch α β)) :
    (rangeQ lo hi (.node first ((s, c) :: rest))).countQueries BTree.orderOracle =
      2 + (if s ≤ lo then 0 else (rangeQ lo hi first).countQueries BTree.orderOracle) +
        (if s ≤ hi then (rangeQ lo hi (.node c rest)).countQueries BTree.orderOracle else 0) := by
  by_cases hlo : s ≤ lo <;> by_cases hhi : s ≤ hi <;>
    simp [rangeQ, rangeM, hlo, hhi] <;> omega

/-- Taking the keys up to `hi` asks one comparison per entry taken and at most one more, for the
key that stops the scan. -/
private theorem countQueries_takeUpToM_le (hi : α) (l : List (α × β)) :
    (SortedAssoc.takeUpToM LEQuery.ask hi l).countQueries BTree.orderOracle ≤
      (Id.run (SortedAssoc.takeUpToM leI hi l)).length + 1 := by
  induction l with
  | nil => simp [SortedAssoc.takeUpToM]
  | cons p l ih =>
    by_cases h : p.1 ≤ hi <;> simp [SortedAssoc.takeUpToM, leI, h]
    omega

/-- Taking the keys up to `hi` asks at most one comparison per entry. -/
private theorem countQueries_takeUpToM_le_length (hi : α) (l : List (α × β)) :
    (SortedAssoc.takeUpToM LEQuery.ask hi l).countQueries BTree.orderOracle ≤ l.length := by
  induction l with
  | nil => simp [SortedAssoc.takeUpToM]
  | cons p l ih =>
    by_cases h : p.1 ≤ hi <;> simp [SortedAssoc.takeUpToM, h]
    omega

/-- The empty leaf costs no comparison. -/
private theorem countQueries_rangeQ_leaf_nil (lo hi : α) :
    (rangeQ lo hi (.leaf [] : BPlusTree α β)).countQueries BTree.orderOracle = 0 := by
  simp [rangeQ, rangeM, SortedAssoc.rangeM]

/-- A leaf costs at most one comparison per entry and one more: the first key that is not below
`lo` is compared with both bounds. -/
private theorem countQueries_rangeQ_leaf_le (lo hi : α) (entries : List (α × β)) :
    (rangeQ lo hi (.leaf entries)).countQueries BTree.orderOracle ≤ entries.length + 1 := by
  rw [rangeQ, rangeM, pure_bind]
  induction entries with
  | nil => simp [SortedAssoc.rangeM]
  | cons p l ih =>
    have := countQueries_takeUpToM_le_length hi (p :: l)
    rw [List.length_cons] at this
    by_cases h : lo ≤ p.1 <;> simp [SortedAssoc.rangeM, h] <;> omega

/-- A leaf whose keys are all at least `lo` costs at most two comparisons beyond one per entry
returned: the first key is compared with `lo`, and the key that stops the scan with `hi`. -/
private theorem countQueries_rangeQ_leaf_le_of_forall_lo_le {lo hi : α} {entries : List (α × β)}
    (hlo : ∀ p ∈ entries, lo ≤ p.1) :
    (rangeQ lo hi (.leaf entries)).countQueries BTree.orderOracle ≤
      (range lo hi (.leaf entries)).length + 2 := by
  rw [rangeQ, rangeM, pure_bind, range_leaf]
  cases entries with
  | nil => simp [SortedAssoc.rangeM]
  | cons p l =>
    have h : lo ≤ p.1 := hlo p List.mem_cons_self
    have := countQueries_takeUpToM_le hi (p :: l)
    rw [SortedAssoc.idRun_rangeM_cons, ite_eq_left h]
    simp [SortedAssoc.rangeM, h]
    omega

end Comparisons

end Cslib.DataStructure.BPlusTree
