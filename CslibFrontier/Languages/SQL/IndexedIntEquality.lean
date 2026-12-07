/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.BPlusTree.Lookup
import CslibFrontier.DataStructure.BPlusTree.Insert
public import CslibFrontier.Languages.SQL.Query

/-!
# Indexed SQL selection on an integer column

For a query of the form `SELECT * FROM table WHERE column = key`, with an integer key and a
nullable integer column, a B+-tree can find all matching rows in one lookup. Each key's entry
holds the list of rows with that key. Building the tree from right to left preserves the
table's row order inside each entry, including repeated copies of the same row. NULL keys are
absent because SQL equality with NULL does not keep the row.

This is an original refinement between the existing B+-tree and SQL semantics. It covers a
static, in-memory index of minimum degree at least two, built from the queried table. On a column
containing only integers and NULL, the query succeeds and returns exactly the indexed rows. A value
of another type can make the SQL evaluator fail, so the refinement assumes the selected column has
integer type.

## Main definitions

* `buildIntEqIndex`: construct integer-keyed buckets that preserve table order and duplicates.

## Main results

* `buildIntEqIndex_spec`: the index is well formed and each bucket is the corresponding filter.
* `Query.eval_select_int_eq`: evaluating an integer equality selection returns exactly one bucket
  of the constructed index.
-/

public section

namespace Cslib.SQL

variable {n : ℕ}

open Cslib.DataStructure

/-- Build an index from integer keys to their rows, in the order the rows occur in the table.
Cells that are NULL or have a different type do not contribute an index entry. -/
def buildIntEqIndex (degree : ℕ) (column : Fin n) :
    List (Row n) → BPlusTree ℤ (List (Row n))
  | [] => .leaf []
  | row :: rows =>
      let index := buildIntEqIndex degree column rows
      match row column with
      | some (.int k) => BPlusTree.insert degree k (row :: (index.lookup k).getD []) index
      | _ => index

/-- For minimum degree at least two, the built index is well formed and each lookup returns
exactly the rows whose selected cell is that integer, in their original order. -/
theorem buildIntEqIndex_spec {degree : ℕ} (hDegree : 2 ≤ degree) (column : Fin n)
    (rows : List (Row n)) :
    BPlusTree.IsWF degree (buildIntEqIndex degree column rows) ∧
      ∀ key, ((buildIntEqIndex degree column rows).lookup key).getD [] =
        rows.filter (fun row => decide (row column = some (.int key))) := by
  induction rows with
  | nil =>
      refine ⟨⟨hDegree, by simp [buildIntEqIndex], ?_, by simp [buildIntEqIndex],
        .leaf, .leaf, by simp [buildIntEqIndex]⟩, ?_⟩
      · intro noLeaf
        exact False.elim (noLeaf [] rfl)
      · intro key
        simp [buildIntEqIndex, BPlusTree.lookup_leaf, SortedAssoc.lookupM]
  | cons row rows ih =>
      obtain ⟨wellFormed, lookupRows⟩ := ih
      cases hCell : row column with
      | none => simp [buildIntEqIndex, hCell, wellFormed, lookupRows]
      | some value =>
          cases value with
          | text => simp [buildIntEqIndex, hCell, wellFormed, lookupRows]
          | bool => simp [buildIntEqIndex, hCell, wellFormed, lookupRows]
          | int stored =>
              simp only [buildIntEqIndex, hCell]
              refine ⟨wellFormed.insert _ _, ?_⟩
              intro key
              rw [BPlusTree.lookup_eq (wellFormed.insert _ _), BPlusTree.toList_insert wellFormed]
              by_cases sameKey : key = stored
              · subst key
                simp [hCell, lookupRows]
              · rw [SortedAssoc.lookup_insert_of_ne sameKey, ← BPlusTree.lookup_eq wellFormed]
                simp [hCell, lookupRows, Ne.symm sameKey]

private theorem evalTruth_intEquality (row : Row n) (column : Fin n) (key : ℤ) :
    (Expr.binary (.cmp .eq) (Expr.col column) (Expr.lit (.int key))).evalTruth row =
      CmpOp.eq.eval (row column) (some (.int key)) := by
  simp only [Expr.evalTruth, Expr.eval_binary, Expr.eval_col, Expr.eval_lit,
    Except.ok_bind, evalBinOp]
  cases CmpOp.eq.eval (row column) (some (.int key)) with
  | error => rfl
  | ok truth => exact Datum.toTruth_toDatum truth

private theorem filterRows_intEquality (column : Fin n) (key : ℤ) (rows : List (Row n))
    (hTyped : ∀ row ∈ rows, (row column).HasType .int) :
    (Expr.binary (.cmp .eq) (Expr.col column) (Expr.lit (.int key))).filterRows rows =
      .ok (rows.filter (fun row => decide (row column = some (.int key)))) := by
  apply Except.toOption_eq_some_iff.mp
  rw [Expr.toOption_filterRows]
  have succeeds : ∀ row ∈ rows,
      ((Expr.binary (.cmp .eq) (Expr.col column) (Expr.lit (.int key))).evalTruth
        row).toOption.isSome := by
    intro row hRow
    obtain ⟨truth, hTruth⟩ := CmpOp.exists_eval_eq_ok (op := .eq) (hTyped row hRow)
      (show Datum.HasType (some (.int key)) .int from rfl)
    simp [evalTruth_intEquality, hTruth]
  rw [ite_eq_left succeeds]
  congr 1
  apply List.filter_congr
  intro row _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, evalTruth_intEquality, Except.toOption_eq_some_iff,
    CmpOp.eval_eq_ok_true_iff]
  exact ⟨And.right, fun eqKey => ⟨by simp [eqKey], eqKey⟩⟩

/-- On a nullable integer column, looking up a literal key in the built index gives exactly
the result of evaluating `SELECT * FROM table WHERE column = key`, including row order and
multiplicity. Only the chosen column needs a typing hypothesis. -/
theorem Query.eval_select_int_eq (degree : ℕ) (hDegree : 2 ≤ degree) {S : DbSchema}
    (D : Database S) (table : S.Table) (column : Fin (S.arity table)) (key : ℤ)
    (hTyped : ∀ row ∈ D table, (row column).HasType .int) :
    (Query.select (Expr.binary (.cmp .eq) (Expr.col column) (Expr.lit (.int key)))
      (.table table)).eval D =
        .ok (((buildIntEqIndex degree column (D table)).lookup key).getD []) := by
  rw [Query.eval_select, Query.eval_table, Except.ok_bind, filterRows_intEquality _ _ _ hTyped,
    (buildIntEqIndex_spec hDegree column (D table)).2 key]

end Cslib.SQL
