/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.Basic
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotAccounting
import CslibFrontier.DataStructure.SplayTree.Geometry.PatternLinear

/-!
# Marked row traces and tied-visit amortized counting

This module provides generic geometric trace accounting for BST executions with
amortized tied visits:

1. `colHeightBelow_add_visit`: adding a batch row at time `t` updates the
   column height below `t + 1` to `t` on touched columns and leaves untouched
   columns unchanged.
2. `MarkedRow`, `MarkedRow.Certified`, and `MarkedRow.exists_linear_cost`:
   rowwise certification of weak and amortized strict previous-date records,
   yielding a uniform `O_s(rows.length)` total mark bound on pattern-avoiding
   access sequences of length `n` (allowing repeated keys).

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.MarkedRow`: one recorded operation
  together with the marks eligible to pay for tied visits.
* `Cslib.DataStructure.SplayTree.Geometry.MarkedRow.history`,
  `MarkedRow.Certified`: accumulated trace history and potential-certified
  visibility invariant.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.colHeightBelow_add_visit`:
  single-row column-height update identity.
* `Cslib.DataStructure.SplayTree.Geometry.MarkedRow.height_before`: future rows
  added at or after `t` do not alter column heights strictly below `t`.
* `Cslib.DataStructure.SplayTree.Geometry.MarkedRow.exists_linear_cost`:
  uniform linear mark bound for certified row traces.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-! ### Half-tied weakly visible bound -/

/-- If at most half the marks in a weakly visible history `G` tie with a positive
previous date on the request ray, strictly visible points still yield a uniform
linear bound depending only on `s`. -/
private theorem exists_card_le_mul_length_of_half_tied (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ) (X : List (Fin n)) (G : History n),
      X.length = n → WeaklyVisible X G → AvoidsPermutation π (initialGrid X) →
      2 * (tiedMarks X G).card ≤ G.card → G.card ≤ C * X.length := by
  obtain ⟨C, hC⟩ :=
    exists_card_le_mul_length_of_mul_profile_budget_of_length_eq s 6
  refine ⟨C, fun π n X G hlen hweak hav ht => hC π n X G hlen hweak hav ?_⟩
  have hc := card_grid_le_length_add_keyCount_add_representatives_add_tiedMarks (X := X)
    fun p hp => (hweak.row_bounds hp).1
  have hrep := card_representatives_le_length_add_twoDirectionProfile_one X G
  omega

/-! ### Column-height update on batch row insertion -/

/-- Recording one batch row at time `t` sets each visited column's height below
`t + 1` to `t` and preserves every other column's height. -/
theorem colHeightBelow_add_visit {n : ℕ} {past : History n} {t : ℕ}
    (hb : HistoryBelow past t) (marks : Finset (Fin n)) (x : Fin n) :
    colHeightBelow (addRow past marks t) x (t + 1 : ℕ) =
      if x ∈ marks then (t : ℤ) else colHeightBelow past x t := by
  split_ifs with hx
  · apply le_antisymm
    · unfold colHeightBelow
      rw [Finset.fold_max_le]
      exact ⟨Int.natCast_nonneg _, fun d hd => by
        change d ≤ t
        have := (mem_colRowsBelow.mp hd).2
        omega⟩
    · exact le_colHeightBelow_of_mem (mem_addRow.mpr (.inr ⟨hx, rfl⟩)) (by omega)
  · unfold colHeightBelow
    congr 1
    ext d
    simp only [mem_colRowsBelow, mem_addRow, hx, false_and, or_false]
    constructor
    · exact fun ⟨hp, _⟩ => ⟨hp, hb _ hp⟩
    · exact fun ⟨hp, _⟩ => ⟨hp, by omega⟩

/-! ### Certified marked-row traces -/

/-- A recorded operation together with the keys eligible to pay for a tied visit
on this row. -/
structure MarkedRow (n : ℕ) where
  /-- Key accessed on this row. -/
  request : Fin n
  /-- All columns touched on this row. -/
  marks : Finset (Fin n)
  /-- Subset of columns paying for tied non-representative visits. -/
  charged : Finset (Fin n)

namespace MarkedRow

variable {n : ℕ}

/-- Accumulated 2D grid history produced by a list of marked rows starting from
`past` at row `t`. -/
@[expose] def history (past : History n) (t : ℕ) (rows : List (MarkedRow n)) :
    History n :=
  historyFromTrace past t (rows.map marks)

/-- Rowwise potential-certified visibility invariant: each non-request mark is
a weak previous-date record, and every positive-height untied mark not in
`charged` is a strict previous-date record, while `marks` plus `2 * credit`
pays for `2 * (charged.card + available)`. -/
@[expose] def Certified (past : History n) (t credit : ℕ) :
    List (MarkedRow n) → Prop
  | [] => True
  | r :: rs =>
    (∀ x ∈ r.marks, x ≠ r.request → WeakPreviousRecord past r.request x t) ∧
    (∀ x ∈ r.marks, x ≠ r.request → 0 < colHeightBelow past x t →
      x ∉ r.charged → StrictPreviousRecord past r.request x t) ∧
    ∃ available, 2 * (r.charged.card + available) ≤ r.marks.card + 2 * credit ∧
      Certified (addRow past r.marks t) (t + 1) available rs

private theorem mem_historyFromTrace_iff_of_lt (past : History n) (t : ℕ)
    (trace : List (Finset (Fin n))) {p : Point n} (hlt : p.2 < (t : ℤ)) :
    p ∈ historyFromTrace past t trace ↔ p ∈ past := by
  rw [mem_historyFromTrace]
  constructor
  · rintro (hp | ⟨_, _, _, hrow⟩)
    · exact hp
    · omega
  · exact .inl

/-- Future rows added at or after `t` do not affect column heights strictly below `t`. -/
theorem height_before (past : History n) (t : ℕ) (rows : List (MarkedRow n))
    (x : Fin n) :
    colHeightBelow (history past t rows) x t = colHeightBelow past x t := by
  unfold colHeightBelow
  congr 1
  ext d
  rw [mem_colRowsBelow, mem_colRowsBelow]
  constructor <;> rintro ⟨h, hlt⟩
  · exact ⟨(mem_historyFromTrace_iff_of_lt past t _ hlt).mp h, hlt⟩
  · exact ⟨(mem_historyFromTrace_iff_of_lt past t _ hlt).mpr h, hlt⟩

private theorem records {past : History n} {t credit : ℕ}
    {rows : List (MarkedRow n)} (h : Certified past t credit rows) (k : ℕ)
    (hk : k < rows.length) {x : Fin n} (hx : x ∈ rows[k].marks)
    (hn : x ≠ rows[k].request) :
    let G := history past t rows
    let r := rows[k]
    WeakPreviousRecord G r.request x (t + k : ℕ) ∧
      (0 < colHeightBelow G x (t + k : ℕ) → x ∉ r.charged →
        StrictPreviousRecord G r.request x (t + k : ℕ)) := by
  induction rows generalizing past t k credit with
  | nil => simp at hk
  | cons r rs ih =>
    obtain ⟨hw, hs, av, _, htail⟩ := h
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      have hh := height_before past t (r :: rs)
      simpa only [WeakPreviousRecord, StrictPreviousRecord, hh] using
        And.intro (hw _ hx hn) (hs _ hx hn)
    | succ k =>
      have hrec := ih htail k (by simpa using hk) hx hn
      simpa only [history, List.map_cons, historyFromTrace, List.getElem_cons_succ,
        Nat.add_right_comm t 1 k, Nat.add_assoc] using hrec

/-- Total charged points are at most half of total marks plus initial credit. -/
private theorem charge_budget {past : History n} {t credit : ℕ}
    {rows : List (MarkedRow n)} (h : Certified past t credit rows) :
    2 * (rows.map (fun r => r.charged.card)).sum ≤
      (rows.map (fun r => r.marks.card)).sum + 2 * credit := by
  induction rows generalizing past t credit with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨_, _, av, he, htail⟩ := h
    have := ih htail
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A certified trace starting from `∅` produces a weakly visible history. -/
private theorem weaklyVisible_history (rows : List (MarkedRow n))
    (h : Certified ∅ 1 0 rows) :
    WeaklyVisible (rows.map request) (history ∅ 1 rows) := by
  intro p hp
  obtain hp | ⟨k, hk, hx, ht⟩ := (mem_historyFromTrace _ _ _ _).mp hp
  · exact (Finset.notMem_empty _ hp).elim
  simp only [List.length_map, List.getElem_map] at hk hx ⊢
  refine ⟨k, hk, by omega, fun hne => ?_⟩
  rw [ht]
  exact (records h k hk hx hne).1

/-- At most half the marks in a certified trace starting from zero credit are
tied marks. -/
private theorem twice_tiedMarks_le (rows : List (MarkedRow n))
    (h : Certified ∅ 1 0 rows) :
    2 * (tiedMarks (rows.map request) (history ∅ 1 rows)).card ≤
      (history ∅ 1 rows).card := by
  let chargedGrid := historyFromTrace (∅ : History n) 1 (rows.map charged)
  have sub : tiedMarks (rows.map request) (history ∅ 1 rows) ⊆ chargedGrid := by
    intro p hp
    obtain ⟨hg, hnot, hpos, hfail⟩ := mem_tiedMarks.mp hp
    obtain he | ⟨k, hk, hx, ht⟩ := (mem_historyFromTrace _ _ _ _).mp hg
    · exact (Finset.notMem_empty _ he).elim
    simp only [List.length_map, List.getElem_map] at hk hx
    have ht' : p.2 = ((k + 1 : ℕ) : ℤ) := by omega
    have hn : p.1 ≠ rows[k].request := fun he =>
      hnot (mem_initialGrid_iff.mpr ⟨k, by simpa using hk, Prod.ext (by simpa using he) ht'⟩)
    apply (mem_historyFromTrace _ _ _ _).mpr
    refine Or.inr ⟨k, by simpa using hk, ?_, ht⟩
    rw [List.getElem_map]
    by_contra hncharge
    apply hfail
    refine ⟨k, by simpa using hk, ht', ?_⟩
    rw [List.getElem_map, ht]
    exact (records h k hk hx hn).2 (by simpa only [← ht] using hpos) hncharge
  have hc := Finset.card_le_card sub
  dsimp only [chargedGrid] at hc
  rw [card_historyFromTrace (historyBelow_empty n 1)] at hc
  change 2 * _ ≤ (historyFromTrace ∅ 1 (rows.map marks)).card
  rw [card_historyFromTrace (historyBelow_empty n 1)]
  simp only [Finset.card_empty, zero_add, traceCost, List.map_map, Function.comp_def] at hc ⊢
  have hb := charge_budget h
  omega

/-- Uniform linear mark bound for certified row traces whose request sequence of
length `n` avoids a pattern of size `s` (allowing repeated requests). -/
theorem exists_linear_cost (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) {n : ℕ} (rows : List (MarkedRow n)),
      Certified ∅ 1 0 rows → (rows.map request).length = n →
      AvoidsPermutation π (initialGrid (rows.map request)) →
      (rows.map (fun r => r.marks.card)).sum ≤ C * rows.length := by
  obtain ⟨C, hC⟩ := exists_card_le_mul_length_of_half_tied s
  refine ⟨C, fun π {n} rows h hlen ha => ?_⟩
  have bound := hC π n (rows.map request) (history ∅ 1 rows) hlen
    (weaklyVisible_history rows h) ha (twice_tiedMarks_le rows h)
  simpa only [history, card_historyFromTrace (historyBelow_empty n 1),
    Finset.card_empty, zero_add, traceCost, List.length_map, List.map_map,
    Function.comp_def] using bound

end MarkedRow

end Cslib.DataStructure.SplayTree.Geometry
