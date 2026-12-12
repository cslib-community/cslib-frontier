/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import CslibFrontier.Foundations.Data.Nat.Bitwise.Packing
public import CslibFrontier.Init
import CslibFrontier.Algorithms.Lean.EditDistance.HirschbergSplit
import CslibFrontier.Algorithms.Lean.EditDistance.Unit
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differential DP Invariant and `t × t` Block-Tiling Equivalence for Edit Distance

Pure combinatorial core of the Masek–Paterson Four-Russians edit-distance algorithm
([MasekPaterson1980]), independent of Word-RAM machine semantics and real logarithms:

1. **Differential `{-1, 0, +1}` DP step-vector invariant:** On the canonical prefix DP table
   `editDistTable x y i j = editDist Costs.unit (x.take i) (y.take j)`, adjacent horizontal and
   vertical entries differ by at most `1`. Shifting each difference by `+1` yields unsigned values
   `horizDiff`, `vertDiff ∈ {0, 1, 2}` satisfying local single-cell update rules `cellHOut` and
   `cellVOut`.
2. **Exact `t × t` block transition and tiling equivalence:** Every `t × t` subgrid's bottom and
   right shifted-difference vectors depend solely on its top/left shifted-difference vectors and
   the two length-`t` substrings (`blockTransition`, `blockTransition_eq_diffs`). Tiling the grid
   into `⌊m / t⌋ × ⌈n / t⌉` blocks (`tileAllBlockRows_eq_diffs`) plus `< t` remainder rows
   (`sweepRemainderRows_eq_diffs`) propagates exact differential rows across the full DP grid.
3. **Radix encoding and decoding bridges:** Flat index arithmetic (`flatBlockIdx`), base-`σ` /
   base-`3` digit extraction (`decodeRadix`, `decodeSym`, `decodeDiff`), and encoded block outputs
   (`encodedBlockHOut`, `encodedBlockVOut`) connecting pure block transitions to flat lookup tables.

## Main definitions

* `Cslib.Algorithms.WordRAM.EditDistance.FourRussiansTiling.tileAllBlockRows`,
  `Cslib.Algorithms.WordRAM.EditDistance.FourRussiansTiling.sweepRemainderRows`: full block-row
  and remainder-row differential DP sweep evaluators.
* `Cslib.Algorithms.WordRAM.EditDistance.horizDiff`, `vertDiff`,
  `FourRussiansTiling.cellDiag`, `FourRussiansTiling.cellHOut`, `FourRussiansTiling.cellVOut`:
  shifted differential step vectors and single-cell update rules.
* `Cslib.Algorithms.WordRAM.EditDistance.FourRussiansTiling.blockTransition`,
  `FourRussiansTiling.colBlocks`, `FourRussiansTiling.padTarget`,
  `encodedBlockHOut`, `encodedBlockVOut`, `flatBlockIdx`: block transition and radix bridges.

## Main results

* `Cslib.Algorithms.WordRAM.EditDistance.tileAllBlockRows_eq_diffs`,
  `Cslib.Algorithms.WordRAM.EditDistance.sweepRemainderRows_eq_diffs`: exact full-grid block-row
  and remainder-row differential invariants.
* `Cslib.Algorithms.WordRAM.EditDistance.blockTransition_eq_diffs`: exact `t × t` subgrid
  differential invariance.

## References

* [R. A. Wagner and M. J. Fischer, *The string-to-string correction problem*][WagnerFischer1974]
* [W. J. Masek and M. S. Paterson, *A faster algorithm computing string edit
  distances*][MasekPaterson1980]
-/

public section

namespace Cslib.Algorithms.WordRAM.EditDistance

open Cslib.Algorithms.Lean.EditDistance
open Cslib.BitString

/-! ## Section 1: Canonical Prefix DP Table and Differential `{-1, 0, +1}` Invariant -/

/-- Prefix-indexed unit-cost Levenshtein DP table
`D(i, j) = editDist Costs.unit (x.take i) (y.take j)`. -/
@[expose] def editDistTable {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) : ℕ :=
  editDist Costs.unit (x.take i) (y.take j)

private theorem editDistTable_comm {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
    editDistTable x y i j = editDistTable y x j i :=
  editDist_unit_comm (x.take i) (y.take j)

/-- Top border of `editDistTable`: `D(0, j) = j` for `j ≤ |y|`. -/
private theorem editDistTable_zero_left {α : Type*} [DecidableEq α] {x y : List α} {j : ℕ}
    (hj : j ≤ y.length) : editDistTable x y 0 j = j := by
  simp only [editDistTable, List.take_zero, editDist_nil_left]
  have hins : (Costs.unit (α := α)).ins = fun _ => 1 := rfl
  rw [hins, List.map_const', List.sum_replicate_nat, mul_one, List.length_take]
  omega

/-- Left border of `editDistTable`: `D(i, 0) = i` for `i ≤ |x|`. -/
private theorem editDistTable_zero_right {α : Type*} [DecidableEq α] {x y : List α} {i : ℕ}
    (hi : i ≤ x.length) : editDistTable x y i 0 = i := by
  rw [editDistTable_comm]
  exact editDistTable_zero_left hi

/-- Interior Wagner–Fischer recurrence on prefix-indexed `editDistTable`. -/
private theorem editDistTable_succ_succ {α : Type*} [DecidableEq α] {x y : List α} {i j : ℕ}
    (hi : i < x.length) (hj : j < y.length) :
    editDistTable x y (i + 1) (j + 1) =
      min ((if x[i] = y[j] then 0 else 1) + editDistTable x y i j)
        (min (1 + editDistTable x y i (j + 1)) (1 + editDistTable x y (i + 1) j)) := by
  have hx : (x.take (i + 1)).reverse = x[i] :: (x.take i).reverse := by
    rw [List.take_succ_eq_append_getElem hi, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
  have hy : (y.take (j + 1)).reverse = y[j] :: (y.take j).reverse := by
    rw [List.take_succ_eq_append_getElem hj, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
  unfold editDistTable
  rw [← editDist_reverse Costs.unit (x.take (i + 1)) (y.take (j + 1)), hx, hy,
    editDist_cons_cons, ← hy, ← hx,
    editDist_reverse, editDist_reverse, editDist_reverse]
  simp only [Costs.unit_sub, Costs.unit_del, Costs.unit_ins]

/-- Bottom-right entry of `editDistTable` equals canonical `editDist Costs.unit x y`. -/
private theorem editDistTable_full {α : Type*} [DecidableEq α] (x y : List α) :
    editDistTable x y x.length y.length = editDist Costs.unit x y := by
  simp only [editDistTable, List.take_length]

private theorem editDist_unit_cons_left_diff {α : Type*} [DecidableEq α] (a : α) (x y : List α) :
    editDist Costs.unit (a :: x) y ≤ editDist Costs.unit x y + 1 ∧
      editDist Costs.unit x y ≤ editDist Costs.unit (a :: x) y + 1 := by
  constructor
  · have h := editDist_cons_left_le Costs.unit a x y
    simp only [Costs.unit_del] at h
    omega
  · have htri := editDist_unit_triangle x (a :: x) y
    have hstep : editDist Costs.unit x (a :: x) ≤ 1 := by
      have h := editDist_cons_right_le Costs.unit a x x
      simp only [Costs.unit_ins, editDist_unit_self] at h
      omega
    omega

private theorem editDist_unit_append_singleton_right {α : Type*} [DecidableEq α]
    (x y : List α) (b : α) :
    editDist Costs.unit x (y ++ [b]) ≤ editDist Costs.unit x y + 1 ∧
      editDist Costs.unit x y ≤ editDist Costs.unit x (y ++ [b]) + 1 := by
  rw [editDist_unit_comm x (y ++ [b]), editDist_unit_comm x y,
    ← editDist_reverse Costs.unit (y ++ [b]) x, ← editDist_reverse Costs.unit y x,
    List.reverse_append, List.reverse_singleton, List.singleton_append]
  exact editDist_unit_cons_left_diff b y.reverse x.reverse

/-- **Horizontal Lipschitz invariant (`{-1, 0, +1}`):** Adjacent horizontal entries of the canonical
unit-cost edit-distance DP table differ by at most `1`. -/
private theorem editDistTable_horiz_lipschitz {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
    |(editDistTable x y i (j + 1) : ℤ) - (editDistTable x y i j : ℤ)| ≤ 1 := by
  by_cases hj : j < y.length
  · unfold editDistTable
    rw [List.take_succ_eq_append_getElem hj]
    have ⟨h1, h2⟩ := editDist_unit_append_singleton_right (x.take i) (y.take j) y[j]
    rw [abs_le]
    omega
  · have heq : y.take (j + 1) = y.take j := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    simp only [editDistTable, heq, sub_self, abs_zero]
    norm_num

/-- **Vertical Lipschitz invariant (`{-1, 0, +1}`):** Adjacent vertical entries of the canonical
unit-cost edit-distance DP table differ by at most `1`. -/
private theorem editDistTable_vert_lipschitz {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
    |(editDistTable x y (i + 1) j : ℤ) - (editDistTable x y i j : ℤ)| ≤ 1 := by
  rw [editDistTable_comm x y (i + 1) j, editDistTable_comm x y i j]
  exact editDistTable_horiz_lipschitz y x j i

/-- Shifted horizontal DP step difference `D(i, j + 1) - D(i, j) + 1 ∈ {0, 1, 2}`. -/
@[expose] def horizDiff {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) : ℕ :=
  editDistTable x y i (j + 1) + 1 - editDistTable x y i j

/-- Shifted vertical DP step difference `D(i + 1, j) - D(i, j) + 1 ∈ {0, 1, 2}`. -/
@[expose] def vertDiff {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) : ℕ :=
  editDistTable x y (i + 1) j + 1 - editDistTable x y i j

/-- Every shifted horizontal step difference lies in `{0, 1, 2}`. -/
theorem horizDiff_le_two {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
    horizDiff x y i j ≤ 2 := by
  have h := abs_le.mp (editDistTable_horiz_lipschitz x y i j)
  unfold horizDiff
  omega

/-- Every shifted vertical step difference lies in `{0, 1, 2}`. -/
theorem vertDiff_le_two {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
    vertDiff x y i j ≤ 2 := by
  have h := abs_le.mp (editDistTable_vert_lipschitz x y i j)
  unfold vertDiff
  omega

/-- Recovering `D(i, j + 1) + 1` from `D(i, j)` and `horizDiff x y i j`. -/
private theorem editDistTable_add_horizDiff {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
    editDistTable x y i j + horizDiff x y i j = editDistTable x y i (j + 1) + 1 := by
  have h := abs_le.mp (editDistTable_horiz_lipschitz x y i j)
  unfold horizDiff
  omega

/-- Recovering `D(i + 1, j) + 1` from `D(i, j)` and `vertDiff x y i j`. -/
private theorem editDistTable_add_vertDiff {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
    editDistTable x y i j + vertDiff x y i j = editDistTable x y (i + 1) j + 1 := by
  have h := abs_le.mp (editDistTable_vert_lipschitz x y i j)
  unfold vertDiff
  omega

/-- Top-row shifted horizontal differences are identically `2` (representing `+1`). -/
theorem horizDiff_zero_left {α : Type*} [DecidableEq α] {x y : List α} {j : ℕ}
    (hj : j < y.length) : horizDiff x y 0 j = 2 := by
  unfold horizDiff
  rw [editDistTable_zero_left (by omega), editDistTable_zero_left (by omega)]
  omega

/-- Left-column shifted vertical differences are identically `2` (representing `+1`). -/
theorem vertDiff_zero_right {α : Type*} [DecidableEq α] {x y : List α} {i : ℕ}
    (hi : i < x.length) : vertDiff x y i 0 = 2 := by
  unfold vertDiff
  rw [editDistTable_zero_right (by omega), editDistTable_zero_right (by omega)]
  omega

namespace FourRussiansTiling

/-- Single-cell diagonal increment `D(i + 1, j + 1) - D(i, j) ∈ {0, 1}` as a function of letter
equality and shifted incoming differences `hIn, vIn ∈ {0, 1, 2}`. -/
@[expose] def cellDiag (eq : Bool) (hIn vIn : ℕ) : ℕ :=
  if eq || decide (hIn = 0) || decide (vIn = 0) then 0 else 1

/-- Single-cell output bottom shifted horizontal difference `D(i + 1, j + 1) - D(i + 1, j) + 1`. -/
@[expose] def cellHOut (eq : Bool) (hIn vIn : ℕ) : ℕ :=
  cellDiag eq hIn vIn + 2 - vIn

/-- Single-cell output right shifted vertical difference `D(i + 1, j + 1) - D(i, j + 1) + 1`. -/
@[expose] def cellVOut (eq : Bool) (hIn vIn : ℕ) : ℕ :=
  cellDiag eq hIn vIn + 2 - hIn

end FourRussiansTiling

open FourRussiansTiling

private theorem cellDiag_comm (eq : Bool) (hIn vIn : ℕ) :
    cellDiag eq hIn vIn = cellDiag eq vIn hIn := by
  unfold cellDiag
  cases eq <;> simp [Bool.or_comm]

/-- `cellHOut` always lies in `{0, 1, 2}`. -/
private theorem cellHOut_le_two (eq : Bool) (hIn vIn : ℕ) :
    cellHOut eq hIn vIn ≤ 2 := by
  unfold cellHOut cellDiag
  by_cases hcond : (eq || decide (hIn = 0) || decide (vIn = 0)) = true
  · rw [ite_eq_left hcond]
    omega
  · rw [ite_eq_right hcond]
    have hv0 : vIn ≠ 0 := by
      intro hz
      subst hz
      simp at hcond
    omega

/-- `cellVOut` always lies in `{0, 1, 2}`. -/
private theorem cellVOut_le_two (eq : Bool) (hIn vIn : ℕ) :
    cellVOut eq hIn vIn ≤ 2 := by
  have heq : cellVOut eq hIn vIn = cellHOut eq vIn hIn := by
    unfold cellVOut cellHOut
    rw [cellDiag_comm]
  rw [heq]
  exact cellHOut_le_two eq vIn hIn

/-- Exact single-cell diagonal identity on `editDistTable`. -/
private theorem editDistTable_diag_eq {α : Type*} [DecidableEq α] {x y : List α} {i j : ℕ}
    (hi : i < x.length) (hj : j < y.length) :
    editDistTable x y (i + 1) (j + 1) =
      editDistTable x y i j +
        cellDiag (decide (x[i] = y[j])) (horizDiff x y i j) (vertDiff x y i j) := by
  have hh := editDistTable_add_horizDiff x y i j
  have hv := editDistTable_add_vertDiff x y i j
  have hrec := editDistTable_succ_succ hi hj
  unfold cellDiag
  by_cases hab : x[i] = y[j]
  · simp only [hab, ↓reduceIte, decide_true, Bool.true_or] at hrec ⊢
    omega
  · simp only [hab, ↓reduceIte, decide_false, Bool.false_or] at hrec ⊢
    by_cases hh0 : horizDiff x y i j = 0
    · simp only [hh0, decide_true, Bool.true_or, ↓reduceIte]
      omega
    · by_cases hv0 : vertDiff x y i j = 0
      · simp only [hh0, hv0, decide_false, decide_true, Bool.false_or, ↓reduceIte]
        omega
      · simp only [hh0, hv0, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        omega

/-- Exact single-cell bottom horizontal difference update. -/
theorem horizDiff_succ_eq {α : Type*} [DecidableEq α] {x y : List α} {i j : ℕ}
    (hi : i < x.length) (hj : j < y.length) :
    horizDiff x y (i + 1) j =
      cellHOut (decide (x[i] = y[j])) (horizDiff x y i j) (vertDiff x y i j) := by
  have hdiag := editDistTable_diag_eq hi hj
  have hv := editDistTable_add_vertDiff x y i j
  have hv2 := vertDiff_le_two x y i j
  set d := cellDiag (decide (x[i] = y[j])) (horizDiff x y i j) (vertDiff x y i j)
  change editDistTable x y (i + 1) (j + 1) + 1 - editDistTable x y (i + 1) j =
    d + 2 - vertDiff x y i j
  omega

/-- Exact single-cell right vertical difference update. -/
theorem vertDiff_succ_eq {α : Type*} [DecidableEq α] {x y : List α} {i j : ℕ}
    (hi : i < x.length) (hj : j < y.length) :
    vertDiff x y i (j + 1) =
      cellVOut (decide (x[i] = y[j])) (horizDiff x y i j) (vertDiff x y i j) := by
  have hdiag := editDistTable_diag_eq hi hj
  have hh := editDistTable_add_horizDiff x y i j
  have hh2 := horizDiff_le_two x y i j
  set d := cellDiag (decide (x[i] = y[j])) (horizDiff x y i j) (vertDiff x y i j)
  change editDistTable x y (i + 1) (j + 1) + 1 - editDistTable x y i (j + 1) =
    d + 2 - horizDiff x y i j
  omega

/-- Prefix telescoping sum along row `i` of `editDistTable`. -/
private theorem editDistTable_add_eq_sum_horizDiff {α : Type*} [DecidableEq α] (x y : List α)
    (i k : ℕ) :
    editDistTable x y i k + k =
      editDistTable x y i 0 + ∑ j ∈ Finset.range k, horizDiff x y i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep := editDistTable_add_horizDiff x y i k
    omega

/-- Exact recovery of canonical `editDist Costs.unit x y` from the final-row shifted horizontal
differences `horizDiff x y |x| j`. -/
theorem editDist_eq_sum_horizDiff {α : Type*} [DecidableEq α] (x y : List α) :
    editDist Costs.unit x y =
      x.length + (∑ j ∈ Finset.range y.length, horizDiff x y x.length j) - y.length := by
  have hsum := editDistTable_add_eq_sum_horizDiff x y x.length y.length
  rw [editDistTable_full, editDistTable_zero_right le_rfl] at hsum
  omega

/-- Comparing `a` with `b + 1` agrees with comparing `a` with `b` whenever `a ≠ b`. -/
theorem ite_lt_succ_of_ne {α : Type*} {a b : ℕ} (hne : a ≠ b) (x y : α) :
    (if a < b + 1 then x else y) = if a < b then x else y := by
  by_cases hlt : a < b
  · rw [ite_eq_left hlt, ite_eq_left (by omega)]
  · rw [ite_eq_right hlt, ite_eq_right (by omega)]

/-! ## Section 2: Exact `t × t` Block Transition Function and Tiling Equivalence -/

namespace FourRussiansTiling

/-- Output of advancing one differential row of width `t`. -/
structure RowStepResult (t : ℕ) where
  /-- Updated shifted horizontal differences across the `t` columns. -/
  hRow : Fin t → ℕ
  /-- Shifted vertical difference exiting the right edge of the row. -/
  vRight : ℕ

/-- Output of a `t × t` differential DP block transition. -/
structure BlockOutput (t : ℕ) where
  /-- Shifted horizontal differences along the bottom edge of the block. -/
  hOut : Fin t → ℕ
  /-- Shifted vertical differences along the right edge of the block. -/
  vOut : Fin t → ℕ

/-- Sweep the first `k ≤ t` columns of a single differential DP row. -/
@[expose] def rowStepPrefix {α : Type*} [DecidableEq α] {t : ℕ} (a : α) (v : Fin t → α)
    (hIn : Fin t → ℕ) (vLeft : ℕ) : (k : ℕ) → k ≤ t → RowStepResult t
  | 0, _ => ⟨hIn, vLeft⟩
  | k + 1, hk =>
    let prev := rowStepPrefix a v hIn vLeft k (Nat.le_of_succ_le hk)
    let c : Fin t := ⟨k, hk⟩
    let eq := decide (a = v c)
    let hOld := prev.hRow c
    ⟨Function.update prev.hRow c (cellHOut eq hOld prev.vRight),
      cellVOut eq hOld prev.vRight⟩

/-- Sweep the first `r ≤ t` rows of a `t × t` differential DP block. -/
@[expose] def blockTransitionPrefix {α : Type*} [DecidableEq α] {t : ℕ} (u v : Fin t → α)
    (hIn vIn : Fin t → ℕ) : (r : ℕ) → r ≤ t → BlockOutput t
  | 0, _ => ⟨hIn, fun _ => 0⟩
  | r + 1, hr =>
    let prev := blockTransitionPrefix u v hIn vIn r (Nat.le_of_succ_le hr)
    let rowIdx : Fin t := ⟨r, hr⟩
    let step := rowStepPrefix (u rowIdx) v prev.hOut (vIn rowIdx) t le_rfl
    ⟨step.hRow, Function.update prev.vOut rowIdx step.vRight⟩

/-- Exact Masek–Paterson `t × t` block transition mapping top/left shifted difference vectors
`(hIn, vIn)` and length-`t` substrings `(u, v)` to bottom/right shifted difference vectors
`(hOut, vOut)`. -/
@[expose] def blockTransition {α : Type*} [DecidableEq α] {t : ℕ} (u v : Fin t → α)
    (hIn vIn : Fin t → ℕ) : BlockOutput t :=
  blockTransitionPrefix u v hIn vIn t le_rfl

end FourRussiansTiling

private theorem rowStepPrefix_hRow_le_two {α : Type*} [DecidableEq α] {t : ℕ} (a : α)
    (v : Fin t → α) (hIn : Fin t → ℕ) (vLeft : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ t) (c : Fin t), c.val < k →
      (rowStepPrefix a v hIn vLeft k hk).hRow c ≤ 2
  | 0, _, _, hc => absurd hc (Nat.not_lt_zero _)
  | k + 1, hk, c, hc => by
    dsimp only [rowStepPrefix]
    by_cases hck : c = ⟨k, hk⟩
    · subst hck
      rw [Function.update_self]
      exact cellHOut_le_two _ _ _
    · rw [Function.update_of_ne hck]
      have hlt : c.val < k := by
        have hne : c.val ≠ k := fun h => hck (Fin.ext h)
        omega
      exact rowStepPrefix_hRow_le_two a v hIn vLeft k (Nat.le_of_succ_le hk) c hlt

private theorem rowStepPrefix_vRight_le_two {α : Type*} [DecidableEq α] {t : ℕ} (a : α)
    (v : Fin t → α) (hIn : Fin t → ℕ) (vLeft : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ t), 1 ≤ k →
      (rowStepPrefix a v hIn vLeft k hk).vRight ≤ 2
  | 0, _, h1 => absurd h1 (by decide)
  | _ + 1, _, _ => cellVOut_le_two _ _ _

/-- Output right-edge differences of `blockTransitionPrefix` always lie in `{0, 1, 2}`. -/
theorem blockTransitionPrefix_vOut_le_two {α : Type*} [DecidableEq α] {t : ℕ}
    (u v : Fin t → α) (hIn vIn : Fin t → ℕ) :
    ∀ (r : ℕ) (hr : r ≤ t) (i : Fin t),
      (blockTransitionPrefix u v hIn vIn r hr).vOut i ≤ 2
  | 0, _, _ => Nat.zero_le 2
  | r + 1, hr, i => by
    dsimp only [blockTransitionPrefix]
    by_cases hir : i = ⟨r, hr⟩
    · subst hir
      rw [Function.update_self]
      exact rowStepPrefix_vRight_le_two _ _ _ _ t le_rfl (by omega)
    · rw [Function.update_of_ne hir]
      exact blockTransitionPrefix_vOut_le_two u v hIn vIn r (Nat.le_of_succ_le hr) i

/-- Output bottom differences of `blockTransition` always lie in `{0, 1, 2}`. -/
theorem blockTransition_hOut_le_two {α : Type*} [DecidableEq α] {t : ℕ} (u v : Fin t → α)
    (hIn vIn : Fin t → ℕ) (c : Fin t) :
    (blockTransition u v hIn vIn).hOut c ≤ 2 := by
  unfold blockTransition
  cases t with
  | zero => exact c.elim0
  | succ t' =>
    dsimp only [blockTransitionPrefix]
    exact rowStepPrefix_hRow_le_two _ _ _ _ (t' + 1) le_rfl c c.isLt

private theorem rowStepPrefix_eq_diffs {α : Type*} [DecidableEq α] {x y : List α}
    {i j₀ t : ℕ} (hi : i < x.length) (hj : j₀ + t ≤ y.length)
    (v : Fin t → α) (hv : ∀ c : Fin t, v c = y[j₀ + c.val]'(by omega))
    (hIn : Fin t → ℕ) (hh : ∀ c : Fin t, hIn c = horizDiff x y i (j₀ + c.val)) :
    ∀ (k : ℕ) (hk : k ≤ t),
      (∀ c : Fin t, (rowStepPrefix x[i] v hIn (vertDiff x y i j₀) k hk).hRow c =
        if c.val < k then horizDiff x y (i + 1) (j₀ + c.val)
        else horizDiff x y i (j₀ + c.val)) ∧
      (rowStepPrefix x[i] v hIn (vertDiff x y i j₀) k hk).vRight =
        vertDiff x y i (j₀ + k)
  | 0, _ => ⟨fun c => by simp only [rowStepPrefix, Nat.not_lt_zero, ↓reduceIte, hh],
      by simp only [rowStepPrefix, Nat.add_zero]⟩
  | k + 1, hk => by
    obtain ⟨ihH, ihV⟩ := rowStepPrefix_eq_diffs hi hj v hv hIn hh k (Nat.le_of_succ_le hk)
    have hOld : (rowStepPrefix x[i] v hIn (vertDiff x y i j₀) k (Nat.le_of_succ_le hk)).hRow
        ⟨k, hk⟩ = horizDiff x y i (j₀ + k) := by
      simpa only [Nat.lt_irrefl, ↓reduceIte] using ihH ⟨k, hk⟩
    have hvEq : v ⟨k, hk⟩ = y[j₀ + k]'(by omega) := hv ⟨k, hk⟩
    refine ⟨fun c => ?_, ?_⟩
    · dsimp only [rowStepPrefix]
      by_cases hck : c = ⟨k, hk⟩
      · subst hck
        rw [Function.update_self, hOld, ihV, hvEq, ite_eq_left (Nat.lt_succ_self k)]
        exact (horizDiff_succ_eq hi (by omega)).symm
      · rw [Function.update_of_ne hck, ihH c,
          ite_lt_succ_of_ne (fun h => hck (Fin.ext h))]
    · dsimp only [rowStepPrefix]
      rw [hOld, ihV, hvEq, ← Nat.add_assoc]
      exact (vertDiff_succ_eq hi (by omega)).symm

private theorem blockTransitionPrefix_eq_diffs {α : Type*} [DecidableEq α] {x y : List α}
    {i₀ j₀ t : ℕ} (hi : i₀ + t ≤ x.length) (hj : j₀ + t ≤ y.length)
    (u v : Fin t → α) (hu : ∀ r : Fin t, u r = x[i₀ + r.val]'(by omega))
    (hv : ∀ c : Fin t, v c = y[j₀ + c.val]'(by omega))
    (hIn vIn : Fin t → ℕ)
    (hh : ∀ c : Fin t, hIn c = horizDiff x y i₀ (j₀ + c.val))
    (hvi : ∀ r : Fin t, vIn r = vertDiff x y (i₀ + r.val) j₀) :
    ∀ (r : ℕ) (hr : r ≤ t),
      (∀ c : Fin t, (blockTransitionPrefix u v hIn vIn r hr).hOut c =
        horizDiff x y (i₀ + r) (j₀ + c.val)) ∧
      (∀ idx : Fin t, idx.val < r → (blockTransitionPrefix u v hIn vIn r hr).vOut idx =
        vertDiff x y (i₀ + idx.val) (j₀ + t))
  | 0, _ => ⟨fun c => by simpa only [blockTransitionPrefix, Nat.add_zero] using hh c,
      fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  | r + 1, hr => by
    obtain ⟨ihH, ihV⟩ :=
      blockTransitionPrefix_eq_diffs hi hj u v hu hv hIn vIn hh hvi r (Nat.le_of_succ_le hr)
    have hrow := rowStepPrefix_eq_diffs (i := i₀ + r) (j₀ := j₀) (by omega) hj v hv
      (blockTransitionPrefix u v hIn vIn r (Nat.le_of_succ_le hr)).hOut ihH t le_rfl
    have huEq : u ⟨r, hr⟩ = x[i₀ + r]'(by omega) := hu ⟨r, hr⟩
    have hvEq : vIn ⟨r, hr⟩ = vertDiff x y (i₀ + r) j₀ := hvi ⟨r, hr⟩
    refine ⟨fun c => ?_, fun idx hidx => ?_⟩
    · dsimp only [blockTransitionPrefix]
      rw [huEq, hvEq]
      simpa only [c.isLt, ↓reduceIte, Nat.add_assoc] using hrow.1 c
    · dsimp only [blockTransitionPrefix]
      by_cases hir : idx = ⟨r, hr⟩
      · subst hir
        rw [Function.update_self, huEq, hvEq]
        exact hrow.2
      · rw [Function.update_of_ne hir]
        have hlt : idx.val < r := by
          have : idx.val ≠ r := fun h => hir (Fin.ext h)
          omega
        exact ihV idx hlt

/-- **Exact `t × t` block transition theorem:** On any `t × t` subgrid `[i₀, i₀ + t] × [j₀, j₀ + t]`
of the canonical `editDistTable x y`, `blockTransition` recovers the exact bottom horizontal and
right vertical shifted differences from the top/left differences and length-`t` substrings alone. -/
theorem blockTransition_eq_diffs {α : Type*} [DecidableEq α] {x y : List α}
    {i₀ j₀ t : ℕ} (hi : i₀ + t ≤ x.length) (hj : j₀ + t ≤ y.length)
    (u v : Fin t → α) (hu : ∀ r : Fin t, u r = x[i₀ + r.val]'(by omega))
    (hv : ∀ c : Fin t, v c = y[j₀ + c.val]'(by omega))
    (hIn vIn : Fin t → ℕ)
    (hh : ∀ c : Fin t, hIn c = horizDiff x y i₀ (j₀ + c.val))
    (hvi : ∀ r : Fin t, vIn r = vertDiff x y (i₀ + r.val) j₀) :
    (∀ c : Fin t, (blockTransition u v hIn vIn).hOut c =
      horizDiff x y (i₀ + t) (j₀ + c.val)) ∧
    (∀ r : Fin t, (blockTransition u v hIn vIn).vOut r =
      vertDiff x y (i₀ + r.val) (j₀ + t)) := by
  obtain ⟨hH, hV⟩ := blockTransitionPrefix_eq_diffs hi hj u v hu hv hIn vIn hh hvi t le_rfl
  exact ⟨hH, fun r => hV r r.isLt⟩

namespace FourRussiansTiling

/-- Number of `t`-column blocks `⌈n / t⌉ = (n + t - 1) / t` (equals `0` when `n = 0`, `t ≥ 1`). -/
@[expose] def colBlocks (t n : ℕ) : ℕ :=
  (n + t - 1) / t

/-- Padded block columns always cover `n` whenever `t ≥ 1`. -/
theorem le_colBlocks_mul {t n : ℕ} (ht : 1 ≤ t) : n ≤ colBlocks t n * t := by
  unfold colBlocks
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · rw [Nat.mul_comm]
    stride_omega

/-- Target string padded on the right with `0` to exact block multiple `colBlocks t |y| * t`. -/
@[expose] def padTarget (σ : ℕ) (hσ : 1 ≤ σ) (t : ℕ) (y : List (Fin σ)) : List (Fin σ) :=
  y ++ List.replicate (colBlocks t y.length * t - y.length) ⟨0, hσ⟩

end FourRussiansTiling

/-- Padded block column width exceeds `n` by at most `t`. -/
theorem colBlocks_mul_le {t n : ℕ} : colBlocks t n * t ≤ n + t := by
  unfold colBlocks
  stride_omega

/-- Number of column blocks is bounded by `n` whenever `t ≥ 1`. -/
theorem colBlocks_le {t n : ℕ} (ht : 1 ≤ t) : colBlocks t n ≤ n := by
  unfold colBlocks
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.div_eq_of_lt (show t - 1 < t by omega)]
  · rw [Nat.div_le_iff_le_mul_add_pred ht]
    have hmul : n ≤ t * n := Nat.le_mul_of_pos_left n ht
    omega

/-- Exact length of the block-padded target string `padTarget`. -/
theorem length_padTarget {σ t : ℕ} (hσ : 1 ≤ σ) (ht : 1 ≤ t) (y : List (Fin σ)) :
    (padTarget σ hσ t y).length = colBlocks t y.length * t := by
  unfold padTarget
  rw [List.length_append, List.length_replicate]
  have := le_colBlocks_mul (n := y.length) ht
  omega

private theorem padTarget_take {σ t : ℕ} (hσ : 1 ≤ σ) (y : List (Fin σ)) {k : ℕ}
    (hk : k ≤ y.length) : (padTarget σ hσ t y).take k = y.take k := by
  unfold padTarget
  rw [List.take_append_of_le_length hk]

/-- Indexing into `padTarget` returns `y[j]` for `j < y.length` and `0` in the padding suffix. -/
theorem padTarget_getElem {σ t : ℕ} (hσ : 1 ≤ σ) (y : List (Fin σ))
    {j : ℕ} (hj : j < (padTarget σ hσ t y).length) :
    (padTarget σ hσ t y)[j] = if h : j < y.length then y[j]'h else ⟨0, hσ⟩ := by
  unfold padTarget at hj ⊢
  by_cases h : j < y.length
  · rw [dite_eq_left h, List.getElem_append_left h]
  · rw [dite_eq_right h, List.getElem_append_right (by omega), List.getElem_replicate]

private theorem editDistTable_padTarget {σ t : ℕ} (hσ : 1 ≤ σ) (x y : List (Fin σ))
    {i j : ℕ} (hj : j ≤ y.length) :
    editDistTable x (padTarget σ hσ t y) i j = editDistTable x y i j := by
  unfold editDistTable
  rw [padTarget_take hσ y hj]

/-- Padding `y` on the right leaves all horizontal differences at columns `j < |y|` unchanged. -/
theorem horizDiff_padTarget {σ t : ℕ} (hσ : 1 ≤ σ) (x y : List (Fin σ))
    {i j : ℕ} (hj : j < y.length) :
    horizDiff x (padTarget σ hσ t y) i j = horizDiff x y i j := by
  unfold horizDiff
  rw [editDistTable_padTarget hσ x y (by omega), editDistTable_padTarget hσ x y (by omega)]

namespace FourRussiansTiling

/-- State after sweeping a prefix of `t × t` blocks along one block row. -/
structure TileRowResult (Q t : ℕ) where
  /-- Packed shifted horizontal differences for all `Q` column blocks. -/
  hBlocks : Fin Q → Fin t → ℕ
  /-- Shifted vertical difference vector exiting the right edge of the last swept block. -/
  vRight : Fin t → ℕ

/-- Sweep one block row of `k ≤ Q` adjacent `t × t` blocks across `yPad`, updating the packed row
of horizontal block vectors and threading the vertical boundary vector across blocks. -/
@[expose] def tileBlockRow {α : Type*} [DecidableEq α] {t Q : ℕ} (u : Fin t → α)
    (vBlocks : Fin Q → Fin t → α) (hBlocks : Fin Q → Fin t → ℕ) :
    (k : ℕ) → k ≤ Q → TileRowResult Q t
  | 0, _ => ⟨hBlocks, fun _ => 2⟩
  | k + 1, hk =>
    let prev := tileBlockRow u vBlocks hBlocks k (Nat.le_of_succ_le hk)
    let q : Fin Q := ⟨k, hk⟩
    let out := blockTransition u (vBlocks q) (prev.hBlocks q) prev.vRight
    ⟨Function.update prev.hBlocks q out.hOut, out.vOut⟩

/-- Sweep `p ≤ P` block rows of `Q` blocks each. -/
@[expose] def tileAllBlockRows {α : Type*} [DecidableEq α] {t P Q : ℕ}
    (uBlocks : Fin P → Fin t → α) (vBlocks : Fin Q → Fin t → α) :
    (p : ℕ) → p ≤ P → (Fin Q → Fin t → ℕ)
  | 0, _ => fun _ _ => 2
  | p + 1, hp =>
    let prev := tileAllBlockRows uBlocks vBlocks p (Nat.le_of_succ_le hp)
    (tileBlockRow (uBlocks ⟨p, hp⟩) vBlocks prev Q le_rfl).hBlocks

/-- Sweep `r` remaining single rows starting from row `i₀` across `y`. -/
@[expose] def sweepRemainderRows {α : Type*} [DecidableEq α] (x y : List α) (i₀ : ℕ)
    (hInit : Fin y.length → ℕ) : (r : ℕ) → i₀ + r ≤ x.length → (Fin y.length → ℕ)
  | 0, _ => hInit
  | r + 1, hr =>
    let prev := sweepRemainderRows x y i₀ hInit r (by omega)
    let a := x[i₀ + r]'(by omega)
    let v : Fin y.length → α := fun j => y[j.val]
    (rowStepPrefix a v prev 2 y.length le_rfl).hRow

end FourRussiansTiling

private theorem tileBlockRow_eq_diffs {α : Type*} [DecidableEq α] {x yPad : List α}
    {t Q p : ℕ} (hp : (p + 1) * t ≤ x.length) (hQ : yPad.length = Q * t)
    (u : Fin t → α) (hu : ∀ r : Fin t, u r = x[p * t + r.val]'(by nlinarith [r.isLt]))
    (vBlocks : Fin Q → Fin t → α)
    (hv : ∀ (q : Fin Q) (c : Fin t), vBlocks q c = yPad[q.val * t + c.val]'(by
      have hq : q.val + 1 ≤ Q := q.isLt
      nlinarith [c.isLt]))
    (hBlocks : Fin Q → Fin t → ℕ)
    (hh : ∀ (q : Fin Q) (c : Fin t), hBlocks q c = horizDiff x yPad (p * t) (q.val * t + c.val)) :
    ∀ (k : ℕ) (hk : k ≤ Q),
      (∀ (q : Fin Q) (c : Fin t), (tileBlockRow u vBlocks hBlocks k hk).hBlocks q c =
        if q.val < k then horizDiff x yPad ((p + 1) * t) (q.val * t + c.val)
        else horizDiff x yPad (p * t) (q.val * t + c.val)) ∧
      (∀ r : Fin t, (tileBlockRow u vBlocks hBlocks k hk).vRight r =
        vertDiff x yPad (p * t + r.val) (k * t))
  | 0, _ =>
    ⟨fun q c => by simp only [tileBlockRow, Nat.not_lt_zero, ↓reduceIte, hh],
      fun r => by
        simp only [tileBlockRow, zero_mul]
        exact (vertDiff_zero_right (by nlinarith [r.isLt])).symm⟩
  | k + 1, hk => by
    obtain ⟨ihH, ihV⟩ :=
      tileBlockRow_eq_diffs hp hQ u hu vBlocks hv hBlocks hh k (Nat.le_of_succ_le hk)
    let qk : Fin Q := ⟨k, hk⟩
    have hOld : ∀ c : Fin t,
        (tileBlockRow u vBlocks hBlocks k (Nat.le_of_succ_le hk)).hBlocks qk c =
          horizDiff x yPad (p * t) (k * t + c.val) := fun c => by
      simpa only [qk, Nat.lt_irrefl, ↓reduceIte] using ihH qk c
    obtain ⟨hblkH, hblkV⟩ := blockTransition_eq_diffs (x := x) (y := yPad) (i₀ := p * t)
      (j₀ := k * t) (by nlinarith) (by nlinarith) u (vBlocks qk) hu (hv qk) _ _ hOld ihV
    refine ⟨fun q c => ?_, fun r => ?_⟩
    · dsimp only [tileBlockRow]
      by_cases hqq : q = qk
      · subst hqq
        rw [Function.update_self, ite_eq_left (Nat.lt_succ_self k)]
        simpa only [Nat.add_mul, one_mul] using hblkH c
      · rw [Function.update_of_ne hqq, ihH q c,
          ite_lt_succ_of_ne (fun h => hqq (Fin.ext h))]
    · dsimp only [tileBlockRow]
      simpa only [Nat.add_mul, one_mul] using hblkV r

/-- Sweeping `p` block rows of `Q` `t × t` blocks yields the exact shifted horizontal differences on
row `p * t` across `yPad`. -/
theorem tileAllBlockRows_eq_diffs {α : Type*} [DecidableEq α] {x yPad : List α}
    {t P Q : ℕ} (hP : P * t ≤ x.length) (hQ : yPad.length = Q * t)
    (uBlocks : Fin P → Fin t → α)
    (hu : ∀ (p : Fin P) (r : Fin t), uBlocks p r = x[p.val * t + r.val]'(by stride_omega))
    (vBlocks : Fin Q → Fin t → α)
    (hv : ∀ (q : Fin Q) (c : Fin t), vBlocks q c = yPad[q.val * t + c.val]'(by stride_omega)) :
    ∀ (p : ℕ) (hp : p ≤ P) (q : Fin Q) (c : Fin t),
      tileAllBlockRows uBlocks vBlocks p hp q c = horizDiff x yPad (p * t) (q.val * t + c.val)
  | 0, _, q, c => by
    simp only [tileAllBlockRows, zero_mul]
    exact (horizDiff_zero_left (by stride_omega)).symm
  | p + 1, hp, q, c => by
    have ih := tileAllBlockRows_eq_diffs hP hQ uBlocks hu vBlocks hv p (Nat.le_of_succ_le hp)
    obtain ⟨hrowH, _⟩ := tileBlockRow_eq_diffs (p := p) (by nlinarith) hQ (uBlocks ⟨p, hp⟩)
      (hu ⟨p, hp⟩) vBlocks hv _ ih Q le_rfl
    dsimp only [tileAllBlockRows]
    simpa only [q.isLt, ↓reduceIte] using hrowH q c

/-- Sweeping `r` remainder rows from row `i₀` yields the exact shifted horizontal differences on
row `i₀ + r`. -/
theorem sweepRemainderRows_eq_diffs {α : Type*} [DecidableEq α] (x y : List α)
    (i₀ : ℕ) (hInit : Fin y.length → ℕ)
    (hH : ∀ j : Fin y.length, hInit j = horizDiff x y i₀ j.val) :
    ∀ (r : ℕ) (hr : i₀ + r ≤ x.length) (j : Fin y.length),
      sweepRemainderRows x y i₀ hInit r hr j = horizDiff x y (i₀ + r) j.val
  | 0, _, j => by simpa only [sweepRemainderRows, Nat.add_zero] using hH j
  | r + 1, hr, j => by
    have ih := sweepRemainderRows_eq_diffs x y i₀ hInit hH r (by omega)
    obtain ⟨hstepH, _⟩ := rowStepPrefix_eq_diffs (x := x) (y := y) (i := i₀ + r) (j₀ := 0)
      (by omega) (by simp) (fun j' : Fin y.length => y[j'.val]) (fun _ => by simp)
      _ (fun j' => by simpa only [Nat.zero_add] using ih j') y.length le_rfl
    dsimp only [sweepRemainderRows]
    have hv0 : (2 : ℕ) = vertDiff x y (i₀ + r) 0 := (vertDiff_zero_right (by omega)).symm
    rw [hv0]
    simpa only [j.isLt, ↓reduceIte, Nat.zero_add, Nat.add_assoc] using hstepH j

/-! ## Section 3: Radix Encoding and Decoding Bridges for Block Lookup Tables -/

/-- Extract the `i`-th base-`base` digit from `code`. -/
@[expose] def decodeRadix (base i code : ℕ) : ℕ :=
  code / base ^ i % base

/-- Decode the `i`-th symbol in `Fin σ` from a base-`σ` packed substring word. -/
@[expose] def decodeSym (σ : ℕ) (hσ : 1 ≤ σ) {t : ℕ} (code : ℕ) (i : Fin t) : Fin σ :=
  ⟨decodeRadix σ i.val code, Nat.mod_lt _ hσ⟩

/-- Decode the `i`-th shifted difference in `{0, 1, 2}` from a base-`3` packed difference word. -/
@[expose] def decodeDiff {t : ℕ} (code : ℕ) (i : Fin t) : ℕ :=
  decodeRadix 3 i.val code

/-- Packed base-`3` bottom-edge output of `blockTransition` on encoded inputs. -/
@[expose] def encodedBlockHOut (σ : ℕ) (hσ : 1 ≤ σ) (t uCode vCode hInCode vInCode : ℕ) : ℕ :=
  let out := blockTransition (t := t) (decodeSym σ hσ uCode) (decodeSym σ hσ vCode)
    (decodeDiff hInCode) (decodeDiff vInCode)
  packRadix 3 t fun c => if hc : c < t then out.hOut ⟨c, hc⟩ else 0

/-- Packed base-`3` right-edge output of `blockTransition` on encoded inputs. -/
@[expose] def encodedBlockVOut (σ : ℕ) (hσ : 1 ≤ σ) (t uCode vCode hInCode vInCode : ℕ) : ℕ :=
  let out := blockTransition (t := t) (decodeSym σ hσ uCode) (decodeSym σ hσ vCode)
    (decodeDiff hInCode) (decodeDiff vInCode)
  packRadix 3 t fun r => if hr : r < t then out.vOut ⟨r, hr⟩ else 0

/-- Flat lookup-table index for a quadruple `(uCode, vCode, hInCode, vInCode)`. -/
@[expose] def flatBlockIdx (σ t uCode vCode hInCode vInCode : ℕ) : ℕ :=
  ((uCode * σ ^ t + vCode) * 3 ^ t + hInCode) * 3 ^ t + vInCode

/-- Packing all `2`s in base `3` over `t` digits produces `3 ^ t - 1`. -/
theorem packRadix_allTwos (t : ℕ) : packRadix 3 t (fun _ => 2) = 3 ^ t - 1 := by
  induction t with
  | zero => simp [packRadix]
  | succ t ih =>
    rw [packRadix, Finset.sum_range_succ, ← packRadix, ih, pow_succ]
    have hpos : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide)
    omega

/-- `decodeRadix` is a left inverse to `packRadix` on in-range bounded digit functions. -/
theorem decodeRadix_packRadix {base t i : ℕ} (f : ℕ → ℕ)
    (hf : ∀ j < t, f j < base) (hi : i < t) :
    decodeRadix base i (packRadix base t f) = f i :=
  packRadix_field f hf hi

/-- Decoding coordinate `k < t` from a base-`3` packed vector with entries `≤ 2` recovers `f k`. -/
theorem decodeDiff_packRadix_if {t k : ℕ} (f : ℕ → ℕ) (hf : ∀ j < t, f j ≤ 2) (hk : k < t) :
    decodeRadix 3 k (packRadix 3 t fun j => if j < t then f j else 0) = f k := by
  rw [decodeRadix_packRadix _ (fun j hj => by
    rw [ite_eq_left hj]
    have := hf j hj
    omega) hk, ite_eq_left hk]

/-- Flat block indices lie strictly below `(3 ^ t * σ ^ t)²`. -/
theorem flatBlockIdx_lt {σ t uCode vCode hInCode vInCode : ℕ}
    (hu : uCode < σ ^ t) (hv : vCode < σ ^ t) (hh : hInCode < 3 ^ t) (hvi : vInCode < 3 ^ t) :
    flatBlockIdx σ t uCode vCode hInCode vInCode < (3 ^ t * σ ^ t) * (3 ^ t * σ ^ t) := by
  unfold flatBlockIdx
  have h1 : uCode * σ ^ t + vCode < σ ^ t * σ ^ t := by nlinarith
  have h2 : (uCode * σ ^ t + vCode) * 3 ^ t + hInCode < (σ ^ t * σ ^ t) * 3 ^ t := by nlinarith
  have h3 : ((uCode * σ ^ t + vCode) * 3 ^ t + hInCode) * 3 ^ t + vInCode <
      ((σ ^ t * σ ^ t) * 3 ^ t) * 3 ^ t := by nlinarith
  have hcomm : ((σ ^ t * σ ^ t) * 3 ^ t) * 3 ^ t = (3 ^ t * σ ^ t) * (3 ^ t * σ ^ t) := by ring
  omega

/-- Decoding a flat block index below `(3 ^ t * σ ^ t)²` recovers valid bounded components. -/
theorem flatBlockIdx_decode {σ t idx : ℕ}
    (hidx : idx < (3 ^ t * σ ^ t) * (3 ^ t * σ ^ t)) :
    let p3 := 3 ^ t
    let ps := σ ^ t
    let vInCode := idx % p3
    let q1 := idx / p3
    let hInCode := q1 % p3
    let q2 := q1 / p3
    let vCode := q2 % ps
    let uCode := q2 / ps
    uCode < ps ∧ vCode < ps ∧ hInCode < p3 ∧ vInCode < p3 ∧
      flatBlockIdx σ t uCode vCode hInCode vInCode = idx := by
  dsimp only
  have hp3 : 0 < 3 ^ t := Nat.pow_pos (by decide)
  have hps : 0 < σ ^ t := Nat.pos_of_ne_zero fun h => by simp [h] at hidx
  have hvi : idx % 3 ^ t < 3 ^ t := Nat.mod_lt _ hp3
  have hh : idx / 3 ^ t % 3 ^ t < 3 ^ t := Nat.mod_lt _ hp3
  have hv : idx / 3 ^ t / 3 ^ t % σ ^ t < σ ^ t := Nat.mod_lt _ hps
  have hq1 : idx / 3 ^ t < 3 ^ t * (σ ^ t * σ ^ t) := by
    rw [Nat.div_lt_iff_lt_mul hp3]
    have : 3 ^ t * (σ ^ t * σ ^ t) * 3 ^ t = (3 ^ t * σ ^ t) * (3 ^ t * σ ^ t) := by ring
    omega
  have hq2 : idx / 3 ^ t / 3 ^ t < σ ^ t * σ ^ t := by
    rw [Nat.div_lt_iff_lt_mul hp3]
    have : σ ^ t * σ ^ t * 3 ^ t = 3 ^ t * (σ ^ t * σ ^ t) := by ring
    omega
  have hu : idx / 3 ^ t / 3 ^ t / σ ^ t < σ ^ t := (Nat.div_lt_iff_lt_mul hps).mpr hq2
  refine ⟨hu, hv, hh, hvi, ?_⟩
  unfold flatBlockIdx
  rw [Nat.div_add_mod', Nat.div_add_mod', Nat.div_add_mod']

/-- Round-trip decoding of `flatBlockIdx` recovers the four component codes. -/
theorem flatBlockIdx_decode_eq {σ t uC vC hInC vInC : ℕ}
    (hv : vC < σ ^ t) (hh : hInC < 3 ^ t) (hvi : vInC < 3 ^ t) :
    let idx := flatBlockIdx σ t uC vC hInC vInC
    idx % 3 ^ t = vInC ∧ idx / 3 ^ t % 3 ^ t = hInC ∧
      idx / 3 ^ t / 3 ^ t % σ ^ t = vC ∧ idx / 3 ^ t / 3 ^ t / σ ^ t = uC := by
  intro idx
  dsimp only [idx, flatBlockIdx]
  have hdiv1 : (((uC * σ ^ t + vC) * 3 ^ t + hInC) * 3 ^ t + vInC) / 3 ^ t =
      (uC * σ ^ t + vC) * 3 ^ t + hInC := by stride_omega
  have hdiv2 : (((uC * σ ^ t + vC) * 3 ^ t + hInC) * 3 ^ t + vInC) / 3 ^ t / 3 ^ t =
      uC * σ ^ t + vC := by
    rw [hdiv1]
    stride_omega
  refine ⟨by stride_omega, ?_, ?_, ?_⟩
  · rw [hdiv1]
    stride_omega
  · rw [hdiv2]
    stride_omega
  · rw [hdiv2]
    stride_omega

/-- Every Horner prefix of `flatBlockIdx` is bounded by the final flat index. -/
theorem flatBlockIdx_prefix_le (σ t uC vC hInC vInC : ℕ) :
    uC * σ ^ t ≤ flatBlockIdx σ t uC vC hInC vInC ∧
    uC * σ ^ t + vC ≤ flatBlockIdx σ t uC vC hInC vInC ∧
    (uC * σ ^ t + vC) * 3 ^ t ≤ flatBlockIdx σ t uC vC hInC vInC ∧
    (uC * σ ^ t + vC) * 3 ^ t + hInC ≤ flatBlockIdx σ t uC vC hInC vInC ∧
    ((uC * σ ^ t + vC) * 3 ^ t + hInC) * 3 ^ t ≤ flatBlockIdx σ t uC vC hInC vInC := by
  unfold flatBlockIdx
  have hp3 : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide)
  have h1 : uC * σ ^ t ≤ uC * σ ^ t + vC := Nat.le_add_right _ _
  have h2 : uC * σ ^ t + vC ≤ (uC * σ ^ t + vC) * 3 ^ t := Nat.le_mul_of_pos_right _ hp3
  have h3 : (uC * σ ^ t + vC) * 3 ^ t ≤ (uC * σ ^ t + vC) * 3 ^ t + hInC := Nat.le_add_right _ _
  have h4 : (uC * σ ^ t + vC) * 3 ^ t + hInC ≤
      ((uC * σ ^ t + vC) * 3 ^ t + hInC) * 3 ^ t := Nat.le_mul_of_pos_right _ hp3
  have h5 : ((uC * σ ^ t + vC) * 3 ^ t + hInC) * 3 ^ t ≤
      ((uC * σ ^ t + vC) * 3 ^ t + hInC) * 3 ^ t + vInC := Nat.le_add_right _ _
  exact ⟨h1.trans (h2.trans (h3.trans (h4.trans h5))),
    h2.trans (h3.trans (h4.trans h5)), h3.trans (h4.trans h5), h4.trans h5, h5⟩

/-- Division by `base ^ k` followed by `base` equals division by `base ^ (k + 1)`. -/
theorem div_pow_div (code base k : ℕ) :
    code / base ^ k / base = code / base ^ (k + 1) := by
  rw [Nat.div_div_eq_div_mul, ← pow_succ]

/-- One radix-packing accumulation step
`packRadix base k f + f k * base ^ k = packRadix base (k + 1) f`. -/
theorem packRadix_step (base k : ℕ) (f : ℕ → ℕ) :
    packRadix base k f + f k * base ^ k = packRadix base (k + 1) f := by
  rw [packRadix, packRadix, Finset.sum_range_succ]

end Cslib.Algorithms.WordRAM.EditDistance
