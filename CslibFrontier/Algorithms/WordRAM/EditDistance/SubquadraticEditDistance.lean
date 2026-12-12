/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Algorithms.Lean.EditDistance.HirschbergSplit
import CslibFrontier.Algorithms.Lean.EditDistance.Unit
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.Nat.Bitwise.Packing
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Masek–Paterson Four-Russians Sub-Quadratic Edit Distance on the Word RAM

This module formalizes the Four-Russians sub-quadratic edit-distance algorithm of
[Masek and Paterson][MasekPaterson1980] on the canonical standard-basis
Word RAM (`Cslib.WordRAM`, `Basis.standard`), computing the exact canonical unit-cost Levenshtein
distance `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit` over a finite alphabet `Fin σ`.

## Mathematical structure

1. **Differential `{-1, 0, +1}` DP step-vector invariant:** On the canonical prefix DP table
   `editDistTable x y i j = editDist Costs.unit (x.take i) (y.take j)` (connected to the suffix
   Wagner–Fischer table of [Wagner and Fischer][WagnerFischer1974] via `editDist_reverse`),
   adjacent horizontal and vertical entries differ by at most `1`
   (`editDistTable_horiz_lipschitz`, `editDistTable_vert_lipschitz`). Shifting each step difference
   by `+1` yields unsigned values `horizDiff`, `vertDiff ∈ {0, 1, 2}` satisfying the local
   single-cell update rules `cellHOut` and `cellVOut`.
2. **Exact `t × t` block transition and tiling equivalence:** Every `t × t` subgrid's bottom and
   right shifted-difference vectors depend solely on its top and left shifted-difference vectors
   and the two length-`t` substrings (`blockTransition`, `blockTransition_eq_diffs`). Tiling the
   grid into `⌊m / t⌋ × ⌈n / t⌉` blocks (padding the target by `< t` dummy symbols, which leaves
   all prefixes of length `≤ n` unchanged) followed by the `< t` remaining rows recovers the exact
   canonical `editDist Costs.unit x y` (`blockTiledEditDist_eq_editDist`).
3. **Uniform deterministic Word-RAM realization (`fourRussiansEditDistProgram`):** A single fixed
   width-blind, `rand`-free `Program .standard 38` (`¬ReadsWidth`, `IsRandFree`) computes the
   block size `t = max 1 (⌊log₂(m + n + 2)⌋ / (4 (⌊log₂(3σ)⌋ + 1)))`, precomputes all
   `S = (3σ)^{2t}` block transitions into two flat lookup tables in `O(S · t²) = O(m + n + σ²)`
   instructions, packs source and padded target blocks, evaluates the `⌊m / t⌋ × ⌈n / t⌉` block
   grid at `O(1)` table lookups per block, processes the `< t` remainder rows, and places
   `editDist Costs.unit x y` in register `R[0]`.
4. **Sub-quadratic running time:** For any fixed finite alphabet `Fin σ`, all addresses and register
   values fit in logarithmic word width `w = O(log (m + n))`, and the end-to-end instruction bound
   `subquadraticEditDistSteps σ n n` satisfies `O(n² / (log n)²)` (hence `O(n² / log n)` and
   `o(n²)`, strictly below `n²` for all sufficiently large `n`).

## Honest scope

* The algorithm operates on the uniform deterministic standard-basis Word RAM (`Basis.standard`)
  at logarithmic word width `w = Ω(log (m + n + σ))`, rather than the multi-tape Turing machine
  model with rational edit weights of [Masek and Paterson][MasekPaterson1980].
* The `O(n² / (log n)²)` asymptotic speedup holds for any fixed finite alphabet `Fin σ` (with
  constant depending polynomially on `σ` and `(log(3σ))²`).
* Paper-level citation: the full text of [MasekPaterson1980] was not locally inspected, so no
  internal theorem or page locators are claimed.

## Main definitions

* `Cslib.Algorithms.WordRAM.EditDistance.blockTiledEditDist`: exact `t × t` block-tiled
  unit-cost edit-distance evaluator.
* `Cslib.Algorithms.WordRAM.EditDistance.FinAlphabetInstance`,
  `Cslib.Algorithms.WordRAM.EditDistance.FinAlphabetPair`: finite-alphabet unit-cost edit-distance
  instances and their Word-RAM encodings and decidable word-width predicates.
* `Cslib.Algorithms.WordRAM.EditDistance.alphabetBits`,
  `Cslib.Algorithms.WordRAM.EditDistance.blockSize`,
  `Cslib.Algorithms.WordRAM.EditDistance.workspaceBound`,
  `Cslib.Algorithms.WordRAM.EditDistance.subquadraticEditDistSteps`: Four-Russians parameters and
  end-to-end instruction count bound.
* `Cslib.Algorithms.WordRAM.EditDistance.fourRussiansEditDistProgram`: single fixed 38-register
  standard-basis Word-RAM program outputting `editDist Costs.unit` in `R[0]`.

## Main results

* `Cslib.Algorithms.WordRAM.EditDistance.blockTiledEditDist_eq_editDist`: exact recovery of
  canonical `editDist Costs.unit x y` by `t × t` block tiling.
* `Cslib.Algorithms.WordRAM.EditDistance.not_readsWidth_fourRussiansEditDistProgram`,
  `Cslib.Algorithms.WordRAM.EditDistance.isRandFree_fourRussiansEditDistProgram`: the compiled
  program is width-oblivious and deterministic (`rand`-free).
* `Cslib.Algorithms.WordRAM.EditDistance.computesInTime_fourRussiansEditDist`,
  `Cslib.Algorithms.WordRAM.EditDistance.uniformComputableInTime_fourRussiansEditDist`,
  `Cslib.Algorithms.WordRAM.EditDistance.computesInTime_fourRussiansEditDist_fixed`,
  `Cslib.Algorithms.WordRAM.EditDistance.uniformComputableInTime_fourRussiansEditDist_fixed`:
  end-to-end Word-RAM correctness and instruction-bound certificates.
* `Cslib.Algorithms.WordRAM.EditDistance.subquadraticEditDistSteps_rect_le_div_log_sq`,
  `Cslib.Algorithms.WordRAM.EditDistance.tendsto_subquadraticEditDistSteps_div_sq_zero`,
  `Cslib.Algorithms.WordRAM.EditDistance.exists_subquadraticEditDistSteps_lt_sq`: explicit
  `O(N² / (log N)²)`, `o(n²)`, and eventual `< n²` bounds.
* `Cslib.Algorithms.WordRAM.EditDistance.uniformComputableInO_fourRussiansEditDist_div_log_sq`,
  `Cslib.Algorithms.WordRAM.EditDistance.exists_subquadratic_editDistance_wordRAM`: headline
  uniform sub-quadratic Word-RAM edit-distance theorems.

## References

* [R. A. Wagner and M. J. Fischer, *The string-to-string correction problem*][WagnerFischer1974]
* [T. Hagerup, *Sorting and searching on the word RAM*][Hagerup1998]
* [W. J. Masek and M. S. Paterson, *A faster algorithm computing string edit
  distances*][MasekPaterson1980]
-/

public section

namespace Cslib.Algorithms.WordRAM.EditDistance

open Cslib.Algorithms.Lean.EditDistance
open Cslib.BitString
open Cslib.WordRAM

/-! ## Section 1: Canonical Prefix DP Table and Differential `{-1, 0, +1}` Invariant -/

/-- Prefix-indexed unit-cost Levenshtein DP table
`D(i, j) = editDist Costs.unit (x.take i) (y.take j)`. -/
private def editDistTable {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) : ℕ :=
  editDist Costs.unit (x.take i) (y.take j)

/-- Top border of `editDistTable`: `D(0, j) = j` for `j ≤ |y|`. -/
private theorem editDistTable_zero_left {α : Type*} [DecidableEq α] {x y : List α} {j : ℕ}
    (hj : j ≤ y.length) : editDistTable x y 0 j = j := by
  simp only [editDistTable, List.take_zero, editDist_nil_left]
  have hins : (Costs.unit (α := α)).ins = fun _ => 1 := rfl
  rw [hins, List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.length_take]
  omega

/-- Left border of `editDistTable`: `D(i, 0) = i` for `i ≤ |x|`. -/
private theorem editDistTable_zero_right {α : Type*} [DecidableEq α] {x y : List α} {i : ℕ}
    (hi : i ≤ x.length) : editDistTable x y i 0 = i := by
  simp only [editDistTable, List.take_zero, editDist_nil_right]
  have hdel : (Costs.unit (α := α)).del = fun _ => 1 := rfl
  rw [hdel, List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.length_take]
  omega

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

private theorem editDist_unit_append_singleton_left {α : Type*} [DecidableEq α]
    (x y : List α) (a : α) :
    editDist Costs.unit (x ++ [a]) y ≤ editDist Costs.unit x y + 1 ∧
      editDist Costs.unit x y ≤ editDist Costs.unit (x ++ [a]) y + 1 := by
  rw [editDist_unit_comm (x ++ [a]) y, editDist_unit_comm x y]
  exact editDist_unit_append_singleton_right y x a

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
  by_cases hi : i < x.length
  · unfold editDistTable
    rw [List.take_succ_eq_append_getElem hi]
    have ⟨h1, h2⟩ := editDist_unit_append_singleton_left (x.take i) (y.take j) x[i]
    rw [abs_le]
    omega
  · have heq : x.take (i + 1) = x.take i := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    simp only [editDistTable, heq, sub_self, abs_zero]
    norm_num

/-- Shifted horizontal DP step difference `D(i, j + 1) - D(i, j) + 1 ∈ {0, 1, 2}`. -/
private def horizDiff {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) : ℕ :=
  editDistTable x y i (j + 1) + 1 - editDistTable x y i j

/-- Shifted vertical DP step difference `D(i + 1, j) - D(i, j) + 1 ∈ {0, 1, 2}`. -/
private def vertDiff {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) : ℕ :=
  editDistTable x y (i + 1) j + 1 - editDistTable x y i j

/-- Every shifted horizontal step difference lies in `{0, 1, 2}`. -/
private theorem horizDiff_le_two {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
    horizDiff x y i j ≤ 2 := by
  have h := abs_le.mp (editDistTable_horiz_lipschitz x y i j)
  unfold horizDiff
  omega

/-- Every shifted vertical step difference lies in `{0, 1, 2}`. -/
private theorem vertDiff_le_two {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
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
private theorem horizDiff_zero_left {α : Type*} [DecidableEq α] {x y : List α} {j : ℕ}
    (hj : j < y.length) : horizDiff x y 0 j = 2 := by
  unfold horizDiff
  rw [editDistTable_zero_left (by omega), editDistTable_zero_left (by omega)]
  omega

/-- Left-column shifted vertical differences are identically `2` (representing `+1`). -/
private theorem vertDiff_zero_right {α : Type*} [DecidableEq α] {x y : List α} {i : ℕ}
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

/-- `cellHOut` always lies in `{0, 1, 2}`. -/
private theorem cellHOut_le_two (eq : Bool) (hIn vIn : ℕ) :
    cellHOut eq hIn vIn ≤ 2 := by
  unfold cellHOut cellDiag
  by_cases hcond : (eq || decide (hIn = 0) || decide (vIn = 0)) = true
  · rw [ite_eq_left hcond]; omega
  · rw [ite_eq_right hcond]
    have hv0 : vIn ≠ 0 := by
      intro hz; subst hz; simp at hcond
    omega

/-- `cellVOut` always lies in `{0, 1, 2}`. -/
private theorem cellVOut_le_two (eq : Bool) (hIn vIn : ℕ) :
    cellVOut eq hIn vIn ≤ 2 := by
  unfold cellVOut cellDiag
  by_cases hcond : (eq || decide (hIn = 0) || decide (vIn = 0)) = true
  · rw [ite_eq_left hcond]; omega
  · rw [ite_eq_right hcond]
    have hh0 : hIn ≠ 0 := by
      intro hz; subst hz; simp at hcond
    omega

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
private theorem horizDiff_succ_eq {α : Type*} [DecidableEq α] {x y : List α} {i j : ℕ}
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
private theorem vertDiff_succ_eq {α : Type*} [DecidableEq α] {x y : List α} {i j : ℕ}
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
private theorem editDist_eq_sum_horizDiff {α : Type*} [DecidableEq α] (x y : List α) :
    editDist Costs.unit x y =
      x.length + (∑ j ∈ Finset.range y.length, horizDiff x y x.length j) - y.length := by
  have hsum := editDistTable_add_eq_sum_horizDiff x y x.length y.length
  rw [editDistTable_full, editDistTable_zero_right le_rfl] at hsum
  omega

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

private theorem blockTransitionPrefix_vOut_le_two {α : Type*} [DecidableEq α] {t : ℕ}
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
private theorem blockTransition_hOut_le_two {α : Type*} [DecidableEq α] {t : ℕ} (u v : Fin t → α)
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
      · rw [Function.update_of_ne hck, ihH c]
        have hne : c.val ≠ k := fun h => hck (Fin.ext h)
        by_cases hlt : c.val < k
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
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
private theorem blockTransition_eq_diffs {α : Type*} [DecidableEq α] {x y : List α}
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

private theorem colBlocks_mul_le {t n : ℕ} : colBlocks t n * t ≤ n + t := by
  unfold colBlocks
  stride_omega

private theorem length_padTarget {σ t : ℕ} (hσ : 1 ≤ σ) (ht : 1 ≤ t) (y : List (Fin σ)) :
    (padTarget σ hσ t y).length = colBlocks t y.length * t := by
  unfold padTarget
  rw [List.length_append, List.length_replicate]
  have := le_colBlocks_mul (n := y.length) ht
  omega

private theorem padTarget_take {σ t : ℕ} (hσ : 1 ≤ σ) (y : List (Fin σ)) {k : ℕ}
    (hk : k ≤ y.length) : (padTarget σ hσ t y).take k = y.take k := by
  unfold padTarget
  rw [List.take_append_of_le_length hk]

private theorem padTarget_getElem {σ t : ℕ} (hσ : 1 ≤ σ) (y : List (Fin σ))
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

private theorem horizDiff_padTarget {σ t : ℕ} (hσ : 1 ≤ σ) (x y : List (Fin σ))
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

/-- Pure Four-Russians `t × t` block-tiled edit-distance evaluator for any `t ≥ 1` and alphabet
`Fin σ` (`σ ≥ 1`). -/
@[expose] def blockTiledEditDist (σ : ℕ) (hσ : 1 ≤ σ) (t : ℕ) (ht : 1 ≤ t)
    (x y : List (Fin σ)) : ℕ :=
  let P := x.length / t
  let Q := colBlocks t y.length
  let yPad := padTarget σ hσ t y
  let uBlocks : Fin P → Fin t → Fin σ := fun p r =>
    x[p.val * t + r.val]'(by
      have h1 : (p.val + 1) * t ≤ P * t := Nat.mul_le_mul_right t p.isLt
      have h2 : P * t ≤ x.length := Nat.div_mul_le_self x.length t
      have h3 := r.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega)
  let vBlocks : Fin Q → Fin t → Fin σ := fun q c =>
    yPad[q.val * t + c.val]'(by
      have hlen : yPad.length = Q * t := by
        dsimp only [yPad, Q, padTarget]
        rw [List.length_append, List.length_replicate]
        have := le_colBlocks_mul (n := y.length) ht
        omega
      have h1 : (q.val + 1) * t ≤ Q * t := Nat.mul_le_mul_right t q.isLt
      have h2 := c.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega)
  let hAfterBlocks := tileAllBlockRows uBlocks vBlocks P le_rfl
  let hUnpacked : Fin y.length → ℕ := fun j =>
    let q : Fin Q := ⟨j.val / t, (Nat.div_lt_iff_lt_mul ht).mpr
      (lt_of_lt_of_le j.isLt (le_colBlocks_mul ht))⟩
    let c : Fin t := ⟨j.val % t, Nat.mod_lt _ ht⟩
    hAfterBlocks q c
  let hFinal := sweepRemainderRows x y (P * t) hUnpacked (x.length - P * t)
    (by have : P * t ≤ x.length := Nat.div_mul_le_self x.length t; omega)
  x.length + (∑ j : Fin y.length, hFinal j) - y.length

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
      · rw [Function.update_of_ne hqq, ihH q c]
        have hne : q.val ≠ k := fun h => hqq (Fin.ext h)
        by_cases hlt : q.val < k
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
    · dsimp only [tileBlockRow]
      simpa only [Nat.add_mul, one_mul] using hblkV r

private theorem tileAllBlockRows_eq_diffs {α : Type*} [DecidableEq α] {x yPad : List α}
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

private theorem sweepRemainderRows_eq_diffs {α : Type*} [DecidableEq α] (x y : List α)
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

/-- **Full block-tiling equivalence:** For every finite alphabet `Fin σ` (`σ ≥ 1`), every block
size `t ≥ 1`, and all words `x, y : List (Fin σ)`, `blockTiledEditDist` computes the exact
canonical unit-cost Levenshtein distance `editDist Costs.unit x y`. -/
theorem blockTiledEditDist_eq_editDist (σ : ℕ) (hσ : 1 ≤ σ) (t : ℕ) (ht : 1 ≤ t)
    (x y : List (Fin σ)) :
    blockTiledEditDist σ hσ t ht x y = editDist Costs.unit x y := by
  unfold blockTiledEditDist
  dsimp only
  set P := x.length / t
  set Q := colBlocks t y.length
  set yPad := padTarget σ hσ t y
  have hP : P * t ≤ x.length := Nat.div_mul_le_self x.length t
  have hQ : yPad.length = Q * t := length_padTarget hσ ht y
  have hblocks := tileAllBlockRows_eq_diffs (x := x) (yPad := yPad) hP hQ
    (fun (p : Fin P) (r : Fin t) => x[p.val * t + r.val]'(by stride_omega))
    (fun _ _ => rfl)
    (fun (q : Fin Q) (c : Fin t) => yPad[q.val * t + c.val]'(by stride_omega))
    (fun _ _ => rfl)
    P le_rfl
  have hunpack : ∀ j : Fin y.length,
      tileAllBlockRows
        (fun (p : Fin P) (r : Fin t) => x[p.val * t + r.val]'(by stride_omega))
        (fun (q : Fin Q) (c : Fin t) => yPad[q.val * t + c.val]'(by stride_omega))
        P le_rfl
        ⟨j.val / t, (Nat.div_lt_iff_lt_mul ht).mpr
          (lt_of_lt_of_le j.isLt (le_colBlocks_mul ht))⟩
        ⟨j.val % t, Nat.mod_lt _ ht⟩ = horizDiff x y (P * t) j.val := by
    intro j
    rw [hblocks, Nat.div_add_mod']
    exact horizDiff_padTarget hσ x y j.isLt
  have hrem := sweepRemainderRows_eq_diffs x y (P * t) _ hunpack (x.length - P * t) (by omega)
  rw [editDist_eq_sum_horizDiff x y]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range (fun k => horizDiff x y x.length k) y.length]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hrem j, show P * t + (x.length - P * t) = x.length by omega]

/-! ### Radix encoding and decoding bridges for block lookup tables -/

/-- Extract the `i`-th base-`base` digit from `code`. -/
private def decodeRadix (base i code : ℕ) : ℕ :=
  code / base ^ i % base

/-- Decode the `i`-th symbol in `Fin σ` from a base-`σ` packed substring word. -/
private def decodeSym (σ : ℕ) (hσ : 1 ≤ σ) {t : ℕ} (code : ℕ) (i : Fin t) : Fin σ :=
  ⟨decodeRadix σ i.val code, Nat.mod_lt _ hσ⟩

/-- Decode the `i`-th shifted difference in `{0, 1, 2}` from a base-`3` packed difference word. -/
private def decodeDiff {t : ℕ} (code : ℕ) (i : Fin t) : ℕ :=
  decodeRadix 3 i.val code

/-- Packed base-`3` bottom-edge output of `blockTransition` on encoded inputs. -/
private def encodedBlockHOut (σ : ℕ) (hσ : 1 ≤ σ) (t uCode vCode hInCode vInCode : ℕ) : ℕ :=
  let out := blockTransition (t := t) (decodeSym σ hσ uCode) (decodeSym σ hσ vCode)
    (decodeDiff hInCode) (decodeDiff vInCode)
  packRadix 3 t fun c => if hc : c < t then out.hOut ⟨c, hc⟩ else 0

/-- Packed base-`3` right-edge output of `blockTransition` on encoded inputs. -/
private def encodedBlockVOut (σ : ℕ) (hσ : 1 ≤ σ) (t uCode vCode hInCode vInCode : ℕ) : ℕ :=
  let out := blockTransition (t := t) (decodeSym σ hσ uCode) (decodeSym σ hσ vCode)
    (decodeDiff hInCode) (decodeDiff vInCode)
  packRadix 3 t fun r => if hr : r < t then out.vOut ⟨r, hr⟩ else 0

/-- Flat lookup-table index for a quadruple `(uCode, vCode, hInCode, vInCode)`. -/
private def flatBlockIdx (σ t uCode vCode hInCode vInCode : ℕ) : ℕ :=
  ((uCode * σ ^ t + vCode) * 3 ^ t + hInCode) * 3 ^ t + vInCode

private theorem packRadix_allTwos (t : ℕ) : packRadix 3 t (fun _ => 2) = 3 ^ t - 1 := by
  induction t with
  | zero => simp [packRadix]
  | succ t ih =>
    rw [packRadix, Finset.sum_range_succ, ← packRadix, ih, pow_succ]
    have hpos : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide)
    omega

private theorem decodeRadix_packRadix {base t i : ℕ} (f : ℕ → ℕ)
    (hf : ∀ j < t, f j < base) (hi : i < t) :
    decodeRadix base i (packRadix base t f) = f i :=
  packRadix_field f hf hi

private theorem flatBlockIdx_lt {σ t uCode vCode hInCode vInCode : ℕ}
    (hu : uCode < σ ^ t) (hv : vCode < σ ^ t) (hh : hInCode < 3 ^ t) (hvi : vInCode < 3 ^ t) :
    flatBlockIdx σ t uCode vCode hInCode vInCode < (3 ^ t * σ ^ t) * (3 ^ t * σ ^ t) := by
  unfold flatBlockIdx
  have h1 : uCode * σ ^ t + vCode < σ ^ t * σ ^ t := by nlinarith
  have h2 : (uCode * σ ^ t + vCode) * 3 ^ t + hInCode < (σ ^ t * σ ^ t) * 3 ^ t := by nlinarith
  have h3 : ((uCode * σ ^ t + vCode) * 3 ^ t + hInCode) * 3 ^ t + vInCode <
      ((σ ^ t * σ ^ t) * 3 ^ t) * 3 ^ t := by nlinarith
  have hcomm : ((σ ^ t * σ ^ t) * 3 ^ t) * 3 ^ t = (3 ^ t * σ ^ t) * (3 ^ t * σ ^ t) := by ring
  omega

private theorem flatBlockIdx_decode {σ t idx : ℕ} (hσ : 1 ≤ σ)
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
  have hps : 0 < σ ^ t := Nat.pow_pos hσ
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

/-! ## Section 3: Finite-Alphabet Instances, Parameters, and Word-Width Certificates -/

/-- Bit width `⌊log₂(3σ)⌋ + 1` satisfying `3σ < 2 ^ alphabetBits σ`. -/
@[expose] def alphabetBits (σ : ℕ) : ℕ :=
  Nat.log 2 (3 * σ) + 1

/-- Masek–Paterson Four-Russians block size
`t = max 1 (⌊log₂(m + n + 2)⌋ / (4 · alphabetBits σ))`. -/
@[expose] def blockSize (σ m n : ℕ) : ℕ :=
  max 1 (Nat.log 2 (m + n + 2) / (4 * alphabetBits σ))

/-- Number of lookup-table entries `S = (3^t · σ^t)² = (3σ)^{2t}`. -/
private def tableSize (σ m n : ℕ) : ℕ :=
  let t := blockSize σ m n
  (3 ^ t * σ ^ t) * (3 ^ t * σ ^ t)

/-- Memory address ceiling bounding all input cells, lookup tables, block arrays, and register
arithmetic values during execution of `fourRussiansEditDistProgram`. -/
@[expose] def workspaceBound (σ m n : ℕ) : ℕ :=
  8 * (m + n) + 18 * σ ^ 2 + 20

/-- Complete end-to-end Word-RAM instruction count bound (including table precomputation, block
packing, Four-Russians lookup sweep, remainder rows, final sum, and `halt`) for
`fourRussiansEditDistProgram` on alphabet `Fin σ` and string lengths `m, n`. -/
@[expose] def subquadraticEditDistSteps (σ m n : ℕ) : ℕ :=
  let t := blockSize σ m n
  19 * (m / t) * ((n + t - 1) / t) + 21 * t * n + 220 * (m + n) + 920 * σ ^ 2 + 460

/-- A unit-cost Levenshtein edit-distance instance over an arbitrary non-empty finite alphabet
`Fin sigma`. -/
structure FinAlphabetInstance where
  /-- Finite alphabet size `σ ≥ 1`. -/
  sigma : ℕ
  /-- Witness that the alphabet is non-empty. -/
  sigma_pos : 1 ≤ sigma
  /-- Source word `x`. -/
  src : List (Fin sigma)
  /-- Target word `y`. -/
  tgt : List (Fin sigma)

namespace FinAlphabetInstance

/-- Word-RAM input layout `[σ, |src|, |tgt|] ++ src ++ tgt` of length `3 + |src| + |tgt|`. -/
@[expose] def encode (I : FinAlphabetInstance) : List ℕ :=
  [I.sigma, I.src.length, I.tgt.length] ++ I.src.map Fin.val ++ I.tgt.map Fin.val

/-- Length of the encoded Word-RAM input. -/
@[simp] theorem length_encode (I : FinAlphabetInstance) :
    I.encode.length = 3 + I.src.length + I.tgt.length := by
  simp [encode]
  omega

/-- Decidable word-width predicate guaranteeing all addresses, lookup tables, and arithmetic
intermediates fit in `w`-bit words. -/
abbrev FitsWidth (I : FinAlphabetInstance) (w : ℕ) : Prop :=
  Fits w (workspaceBound I.sigma I.src.length I.tgt.length)

/-- `FitsWidth` implies `InputFits` for `I.encode`. -/
theorem FitsWidth.inputFits {I : FinAlphabetInstance} {w : ℕ} (hw : I.FitsWidth w) :
    InputFits w I.encode := by
  refine ⟨hw.of_le (by rw [length_encode]; unfold workspaceBound; omega), fun v hv => ?_⟩
  simp only [encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hv
  refine hw.of_le ?_
  unfold workspaceBound
  have hsig : I.sigma ≤ I.sigma ^ 2 := by nlinarith [I.sigma_pos]
  rcases hv with ((rfl | rfl | rfl) | ⟨a, _, rfl⟩) | ⟨b, _, rfl⟩
  · omega
  · omega
  · omega
  · have := a.isLt; omega
  · have := b.isLt; omega

/-- Logarithmic word width `logWidth 3 (|src| + |tgt| + σ + 4)` suffices for `FitsWidth`. -/
theorem fitsWidth_of_logWidth (I : FinAlphabetInstance) {w : ℕ}
    (hw : logWidth 3 (I.src.length + I.tgt.length + I.sigma + 4) ≤ w) :
    I.FitsWidth w := by
  have hlt : workspaceBound I.sigma I.src.length I.tgt.length <
      (I.src.length + I.tgt.length + I.sigma + 4 + 1) ^ 3 := by
    unfold workspaceBound
    set s := I.src.length + I.tgt.length
    set σ := I.sigma
    have hcube : (s + σ + 4 + 1) ^ 3 =
        s ^ 3 + 3 * s ^ 2 * (σ + 5) + 3 * s * (σ + 5) ^ 2 +
          (σ ^ 3 + 15 * σ ^ 2 + 75 * σ + 125) := by
      ring
    have hsig : 18 * σ ^ 2 + 20 < σ ^ 3 + 15 * σ ^ 2 + 75 * σ + 125 := by
      by_cases h3 : 3 ≤ σ
      · nlinarith
      · rcases (by omega : σ = 0 ∨ σ = 1 ∨ σ = 2) with h | h | h <;> (rw [h]; omega)
    rw [hcube]
    nlinarith
  exact (fits_of_lt_pow hlt).mono hw

/-- Every `FinAlphabetInstance` admits a fitting logarithmic word width. -/
theorem inputAdmissible : InputAdmissible (fun _ => encode) FitsWidth := by
  intro I
  let w := logWidth 3 (I.src.length + I.tgt.length + I.sigma + 4)
  have hw := fitsWidth_of_logWidth I (w := w) le_rfl
  exact ⟨w, hw, hw.inputFits⟩

end FinAlphabetInstance

/-- A unit-cost edit-distance instance over a fixed finite alphabet `Fin σ`. -/
structure FinAlphabetPair (σ : ℕ) where
  /-- Source word `x`. -/
  src : List (Fin σ)
  /-- Target word `y`. -/
  tgt : List (Fin σ)

namespace FinAlphabetPair

/-- Word-RAM input layout `[σ, |src|, |tgt|] ++ src ++ tgt` matching
`FinAlphabetInstance.encode`. -/
@[expose] def encode {σ : ℕ} (I : FinAlphabetPair σ) : List ℕ :=
  [σ, I.src.length, I.tgt.length] ++ I.src.map Fin.val ++ I.tgt.map Fin.val

/-- Convert a fixed-alphabet pair into a `FinAlphabetInstance`. -/
@[expose] def toInstance {σ : ℕ} (hσ : 1 ≤ σ) (I : FinAlphabetPair σ) : FinAlphabetInstance :=
  ⟨σ, hσ, I.src, I.tgt⟩

/-- Logarithmic word width depending only on `|src| + |tgt|` for fixed alphabet size `σ`. -/
@[expose] def fixedLogWidth (σ m n : ℕ) : ℕ :=
  logWidth (σ + 4) (m + n + 2)

/-- For fixed `σ ≥ 1`, `fixedLogWidth σ |src| |tgt| ≤ w` implies `FitsWidth` of the instance. -/
theorem fitsWidth_of_fixedLogWidth {σ : ℕ} (hσ : 1 ≤ σ) (I : FinAlphabetPair σ) {w : ℕ}
    (hw : fixedLogWidth σ I.src.length I.tgt.length ≤ w) :
    (I.toInstance hσ).FitsWidth w := by
  have hpow3 : ∀ k : ℕ, 27 + 18 * k ^ 2 ≤ 3 ^ (k + 3) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hstep : 3 ^ (k + 1 + 3) = 3 * 3 ^ (k + 3) := by
        rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ, mul_comm]
      have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      rw [hstep, hsq]
      nlinarith
  have hlt : workspaceBound σ I.src.length I.tgt.length <
      (I.src.length + I.tgt.length + 2 + 1) ^ (σ + 4) := by
    unfold workspaceBound
    set s := I.src.length + I.tgt.length
    have hbase : 3 ^ (σ + 3) ≤ (s + 3) ^ (σ + 3) := Nat.pow_le_pow_left (by omega) (σ + 3)
    have hmul : (s + 3) * (27 + 18 * σ ^ 2) ≤ (s + 3) ^ (σ + 4) := by
      have hp : (s + 3) ^ (σ + 4) = (s + 3) * (s + 3) ^ (σ + 3) := by
        rw [show σ + 4 = (σ + 3) + 1 by omega, pow_succ, mul_comm]
      rw [hp]
      exact Nat.mul_le_mul_left (s + 3) ((hpow3 σ).trans hbase)
    rw [show s + 2 + 1 = s + 3 by omega]
    nlinarith
  exact (fits_of_lt_pow hlt).mono hw

/-- Every fixed-alphabet pair admits a fitting logarithmic word width. -/
theorem inputAdmissible_fixed {σ : ℕ} :
    InputAdmissible (fun _ (I : FinAlphabetPair σ) => I.encode)
      (fun I w => fixedLogWidth σ I.src.length I.tgt.length ≤ w) := by
  rcases Nat.eq_zero_or_pos σ with rfl | hσ
  · intro ⟨src, tgt⟩
    cases src with
    | cons a _ => exact Fin.elim0 a
    | nil =>
      cases tgt with
      | cons a _ => exact Fin.elim0 a
      | nil =>
        refine ⟨fixedLogWidth 0 0 0, le_rfl, ?_⟩
        have h3 : Fits (fixedLogWidth 0 0 0) 3 :=
          fits_of_lt_pow (by decide : 3 < (0 + 0 + 2 + 1) ^ (0 + 4))
        refine ⟨h3, fun v hv => ?_⟩
        simp only [encode, List.length_nil, List.map_nil, List.append_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> exact h3.of_le (Nat.zero_le 3)
  · intro I
    let w := fixedLogWidth σ I.src.length I.tgt.length
    have hw := fitsWidth_of_fixedLogWidth hσ I (w := w) le_rfl
    exact ⟨w, le_rfl, hw.inputFits⟩

end FinAlphabetPair

/-! ### Key parameter bounds for table size and memory layout -/

private theorem alphabetBits_ge_two {σ : ℕ} (hσ : 1 ≤ σ) : 2 ≤ alphabetBits σ := by
  unfold alphabetBits
  have h1 : 1 ≤ Nat.log 2 (3 * σ) := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  omega

private theorem three_mul_sigma_le_two_pow_bits (σ : ℕ) : 3 * σ ≤ 2 ^ alphabetBits σ := by
  unfold alphabetBits
  exact (Nat.lt_pow_succ_log_self Nat.one_lt_two (3 * σ)).le

private theorem blockSize_pos (σ m n : ℕ) : 1 ≤ blockSize σ m n :=
  le_max_left 1 _

private theorem blockSize_le_log (σ m n : ℕ) :
    blockSize σ m n ≤ Nat.log 2 (m + n + 2) := by
  unfold blockSize
  have h1 : 1 ≤ Nat.log 2 (m + n + 2) := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  exact max_le h1 (Nat.div_le_self _ _)

private theorem blockSize_le_add (σ m n : ℕ) : blockSize σ m n ≤ m + n + 2 :=
  (blockSize_le_log σ m n).trans (Nat.log_le_self 2 _)

/-- Core Four-Russians precomputation budget: `S · t² ≤ m + n + 2 + 9σ²`, where `S = (3σ)^{2t}`
and `t = blockSize σ m n`. -/
private theorem tableSize_mul_sq_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    tableSize σ m n * (blockSize σ m n) ^ 2 ≤ m + n + 2 + 9 * σ ^ 2 := by
  set t := blockSize σ m n
  set b := alphabetBits σ
  set lg := Nat.log 2 (m + n + 2)
  have hb2 : 2 ≤ b := alphabetBits_ge_two hσ
  have h3s : 3 * σ ≤ 2 ^ b := three_mul_sigma_le_two_pow_bits σ
  have hts : tableSize σ m n = (3 * σ) ^ (2 * t) := by
    unfold tableSize
    change (3 ^ t * σ ^ t) * (3 ^ t * σ ^ t) = (3 * σ) ^ (2 * t)
    rw [← mul_pow, ← pow_add, ← two_mul]
  rw [hts]
  by_cases hsmall : lg < 4 * b
  · have ht1 : t = 1 := by
      change max 1 (lg / (4 * b)) = 1
      rw [Nat.div_eq_of_lt hsmall]
      rfl
    rw [ht1]
    have : (3 * σ) ^ (2 * 1) * 1 ^ 2 = 9 * σ ^ 2 := by ring
    omega
  · have hdiv_pos : 1 ≤ lg / (4 * b) := Nat.div_pos (by omega) (by omega)
    have ht_eq : t = lg / (4 * b) := max_eq_right hdiv_pos
    have h4bt : 4 * b * t ≤ lg := by
      rw [ht_eq, Nat.mul_comm]
      exact Nat.div_mul_le_self lg (4 * b)
    have hpow_base : (3 * σ) ^ (2 * t) ≤ 2 ^ (2 * b * t) := by
      calc (3 * σ) ^ (2 * t) ≤ (2 ^ b) ^ (2 * t) := Nat.pow_le_pow_left h3s _
        _ = 2 ^ (b * (2 * t)) := (pow_mul 2 b (2 * t)).symm
        _ = 2 ^ (2 * b * t) := by congr 1; ring
    have ht_sq : t ^ 2 ≤ 2 ^ (b * t) := by
      have ht2 : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
      calc t ^ 2 ≤ (2 ^ t) ^ 2 := Nat.pow_le_pow_left ht2 2
        _ = 2 ^ (2 * t) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (b * t) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right t hb2)
    have hprod : (3 * σ) ^ (2 * t) * t ^ 2 ≤ 2 ^ (3 * b * t) := by
      calc (3 * σ) ^ (2 * t) * t ^ 2
          ≤ 2 ^ (2 * b * t) * 2 ^ (b * t) := Nat.mul_le_mul hpow_base ht_sq
        _ = 2 ^ (2 * b * t + b * t) := (pow_add 2 _ _).symm
        _ = 2 ^ (3 * b * t) := by congr 1; ring
    have hle_lg : 2 ^ (3 * b * t) ≤ 2 ^ lg :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hpow_lg : 2 ^ lg ≤ m + n + 2 := Nat.pow_log_le_self 2 (by omega)
    omega

private theorem tableSize_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    tableSize σ m n ≤ m + n + 2 + 9 * σ ^ 2 := by
  have h1 : 1 ≤ (blockSize σ m n) ^ 2 := by
    have := blockSize_pos σ m n; nlinarith
  have hmul : tableSize σ m n ≤ tableSize σ m n * (blockSize σ m n) ^ 2 :=
    Nat.le_mul_of_pos_right _ h1
  exact hmul.trans (tableSize_mul_sq_le hσ m n)

private theorem colBlocks_le {t n : ℕ} (ht : 1 ≤ t) : colBlocks t n ≤ n := by
  unfold colBlocks
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.div_eq_of_lt (show t - 1 < t by omega)]
  · rw [Nat.div_le_iff_le_mul_add_pred ht]
    have hmul : n ≤ t * n := Nat.le_mul_of_pos_left n ht
    omega

private abbrev baseBufHAddr (m n : ℕ) : ℕ := 4 + m + n
private abbrev baseTHAddr (σ m n : ℕ) : ℕ := baseBufHAddr m n + blockSize σ m n
private abbrev baseTVAddr (σ m n : ℕ) : ℕ := baseTHAddr σ m n + tableSize σ m n
private abbrev baseUAddr (σ m n : ℕ) : ℕ := baseTVAddr σ m n + tableSize σ m n
private abbrev baseVAddr (σ m n : ℕ) : ℕ := baseUAddr σ m n + m / blockSize σ m n
private abbrev baseHAddr (σ m n : ℕ) : ℕ :=
  baseVAddr σ m n + colBlocks (blockSize σ m n) n
private abbrev baseHRowAddr (σ m n : ℕ) : ℕ :=
  baseHAddr σ m n + colBlocks (blockSize σ m n) n
private abbrev memEndAddr (σ m n : ℕ) : ℕ :=
  baseHRowAddr σ m n + colBlocks (blockSize σ m n) n * blockSize σ m n

attribute [local wram_arith] baseBufHAddr baseTHAddr baseTVAddr baseUAddr baseVAddr baseHAddr
  baseHRowAddr memEndAddr workspaceBound

private theorem memEndAddr_add_one_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    memEndAddr σ m n + 1 ≤ workspaceBound σ m n := by
  have ht_pos : 1 ≤ blockSize σ m n := blockSize_pos σ m n
  have ht_le : blockSize σ m n ≤ m + n + 2 := blockSize_le_add σ m n
  have hS_le : tableSize σ m n ≤ m + n + 2 + 9 * σ ^ 2 := tableSize_le hσ m n
  have hP_le : m / blockSize σ m n ≤ m := Nat.div_le_self m _
  have hQ_le : colBlocks (blockSize σ m n) n ≤ n := colBlocks_le ht_pos
  have hQt_le : colBlocks (blockSize σ m n) n * blockSize σ m n ≤ n + blockSize σ m n :=
    colBlocks_mul_le
  wram_omega

private theorem baseBufHAddr_add_t_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    baseBufHAddr m n + blockSize σ m n ≤ workspaceBound σ m n := by
  have := memEndAddr_add_one_le hσ m n
  wram_omega [Nat.zero_le (m / blockSize σ m n)]

private theorem baseTHAddr_add_S_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    baseTHAddr σ m n + tableSize σ m n ≤ workspaceBound σ m n := by
  have := memEndAddr_add_one_le hσ m n
  wram_omega [Nat.zero_le (m / blockSize σ m n)]

private theorem baseTVAddr_add_S_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    baseTVAddr σ m n + tableSize σ m n ≤ workspaceBound σ m n := by
  have := memEndAddr_add_one_le hσ m n
  wram_omega [Nat.zero_le (m / blockSize σ m n)]

private theorem baseUAddr_add_P_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    baseUAddr σ m n + m / blockSize σ m n ≤ workspaceBound σ m n := by
  have := memEndAddr_add_one_le hσ m n
  wram_omega

private theorem baseVAddr_add_Q_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    baseVAddr σ m n + colBlocks (blockSize σ m n) n ≤ workspaceBound σ m n := by
  have := memEndAddr_add_one_le hσ m n
  wram_omega

private theorem baseHAddr_add_Q_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    baseHAddr σ m n + colBlocks (blockSize σ m n) n ≤ workspaceBound σ m n := by
  have := memEndAddr_add_one_le hσ m n
  wram_omega

private theorem baseHRowAddr_add_Qt_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    baseHRowAddr σ m n + colBlocks (blockSize σ m n) n * blockSize σ m n ≤
      workspaceBound σ m n := by
  have := memEndAddr_add_one_le hσ m n
  wram_omega

private theorem flatBlockIdx_prefix_le (σ t uC vC hInC vInC : ℕ) :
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

private theorem pow_three_le_tableSize {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    3 ^ blockSize σ m n ≤ tableSize σ m n := by
  dsimp only [tableSize]
  have h1 : 1 ≤ σ ^ blockSize σ m n := Nat.one_le_pow _ _ hσ
  have h2 : 1 ≤ 3 ^ blockSize σ m n * σ ^ blockSize σ m n :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hσ)
  exact (Nat.le_mul_of_pos_right _ h1).trans (Nat.le_mul_of_pos_right _ h2)

private theorem pow_sigma_le_tableSize {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    σ ^ blockSize σ m n ≤ tableSize σ m n := by
  dsimp only [tableSize]
  have h1 : 1 ≤ 3 ^ blockSize σ m n := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ 3 ^ blockSize σ m n * σ ^ blockSize σ m n :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hσ)
  exact (Nat.le_mul_of_pos_left _ h1).trans (Nat.le_mul_of_pos_right _ h2)

private theorem prod_pow_le_tableSize {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    3 ^ blockSize σ m n * σ ^ blockSize σ m n ≤ tableSize σ m n := by
  dsimp only [tableSize]
  have h1 : 1 ≤ 3 ^ blockSize σ m n * σ ^ blockSize σ m n :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hσ)
  exact Nat.le_mul_of_pos_right _ h1

private theorem div_pow_div (code base k : ℕ) :
    code / base ^ k / base = code / base ^ (k + 1) := by
  rw [Nat.div_div_eq_div_mul, ← pow_succ]

private theorem packRadix_step (base k : ℕ) (f : ℕ → ℕ) :
    packRadix base k f + f k * base ^ k = packRadix base (k + 1) f := by
  rw [packRadix, packRadix, Finset.sum_range_succ]

/-! ## Section 4: Uniform Deterministic 38-Register Standard-Basis Word-RAM Program -/

namespace FourRussiansReg

/-- Output register `R[0]` holding `editDist Costs.unit I.src I.tgt` on termination. -/
abbrev regAns : Fin 38 := 0
/-- Constant register holding `0`. -/
abbrev rZero : Fin 38 := 1
/-- Constant register holding `1`. -/
abbrev rOne : Fin 38 := 2
/-- Constant register holding `2`. -/
abbrev rTwo : Fin 38 := 3
/-- Constant register holding `3`. -/
abbrev rThree : Fin 38 := 4
/-- Alphabet size `σ`. -/
abbrev rSigma : Fin 38 := 5
/-- Source word length `m = |x|`. -/
abbrev rM : Fin 38 := 6
/-- Target word length `n = |y|`. -/
abbrev rN : Fin 38 := 7
/-- Four-Russians block size `t = blockSize σ m n`. -/
abbrev rT : Fin 38 := 8
/-- Cached power `3 ^ t`. -/
abbrev rP3 : Fin 38 := 9
/-- Cached power `σ ^ t`. -/
abbrev rPS : Fin 38 := 10
/-- Lookup-table entry count `S = (3 ^ t * σ ^ t) ^ 2`. -/
abbrev rS : Fin 38 := 11
/-- Number of full block rows `P = m / t`. -/
abbrev rP : Fin 38 := 12
/-- Number of padded block columns `Q = colBlocks t n`. -/
abbrev rQ : Fin 38 := 13
/-- Base address `4` of the source word `x`. -/
abbrev rBaseX : Fin 38 := 14
/-- Base address `4 + m` of the target word `y`. -/
abbrev rBaseY : Fin 38 := 15
/-- Base address of the length-`t` horizontal difference scratch buffer. -/
abbrev rBaseBufH : Fin 38 := 16
/-- Base address of the horizontal-output block lookup table `TH`. -/
abbrev rBaseTH : Fin 38 := 17
/-- Base address of the vertical-output block lookup table `TV`. -/
abbrev rBaseTV : Fin 38 := 18
/-- Base address of the packed source block array `U`. -/
abbrev rBaseU : Fin 38 := 19
/-- Base address of the packed padded target block array `V`. -/
abbrev rBaseV : Fin 38 := 20
/-- Base address of the packed horizontal difference row array `H`. -/
abbrev rBaseH : Fin 38 := 21
/-- Base address of the unpacked horizontal difference row buffer `HRow`. -/
abbrev rBaseHRow : Fin 38 := 22
/-- Outer loop index register. -/
abbrev rIdx : Fin 38 := 23
/-- Row loop index register. -/
abbrev rRow : Fin 38 := 24
/-- Column loop index register. -/
abbrev rCol : Fin 38 := 25
/-- Remaining digits of the packed source block code `uCode`. -/
abbrev rRemU : Fin 38 := 26
/-- Packed target block code `vCode`. -/
abbrev rVCode : Fin 38 := 27
/-- Remaining digits of the packed target/horizontal code during decoding. -/
abbrev rRemV : Fin 38 := 28
/-- Remaining digits of the packed incoming vertical difference code `vInCode`. -/
abbrev rRemVIn : Fin 38 := 29
/-- Accumulator for radix-packed output codes and the final edit-distance sum. -/
abbrev rOutCode : Fin 38 := 30
/-- Running radix power register during packing loops. -/
abbrev rPow : Fin 38 := 31
/-- Current source symbol `a`. -/
abbrev rA : Fin 38 := 32
/-- Current target symbol `b` (and scratch output difference in `cellStepCode`). -/
abbrev rB : Fin 38 := 33
/-- Current shifted vertical difference along the active DP row. -/
abbrev rVCur : Fin 38 := 34
/-- Current shifted horizontal difference entering a DP cell. -/
abbrev rHIn : Fin 38 := 35
/-- Scratch register for the cell diagonal increment and lookup addresses. -/
abbrev rDelta : Fin 38 := 36
/-- Scratch address and arithmetic register. -/
abbrev rAddr : Fin 38 := 37

end FourRussiansReg

open FourRussiansReg

private structure LayoutRegs (σ m n : ℕ) (st : Data 38) : Prop where
  zero : st.regs rZero = 0
  one : st.regs rOne = 1
  two : st.regs rTwo = 2
  three : st.regs rThree = 3
  rsig : st.regs rSigma = σ
  rm : st.regs rM = m
  rn : st.regs rN = n
  rt : st.regs rT = blockSize σ m n
  rp3 : st.regs rP3 = 3 ^ blockSize σ m n
  rps : st.regs rPS = σ ^ blockSize σ m n
  rs : st.regs rS = tableSize σ m n
  rp : st.regs rP = m / blockSize σ m n
  rq : st.regs rQ = colBlocks (blockSize σ m n) n
  baseX : st.regs rBaseX = 4
  baseY : st.regs rBaseY = 4 + m
  baseBufH : st.regs rBaseBufH = baseBufHAddr m n
  baseTH : st.regs rBaseTH = baseTHAddr σ m n
  baseTV : st.regs rBaseTV = baseTVAddr σ m n
  baseU : st.regs rBaseU = baseUAddr σ m n
  baseV : st.regs rBaseV = baseVAddr σ m n
  baseH : st.regs rBaseH = baseHAddr σ m n
  baseHRow : st.regs rBaseHRow = baseHRowAddr σ m n

/-! ### Shared Word-RAM subroutines -/

namespace FourRussiansCode

/-- Loop computing `⌊log₂ rAddr⌋` by repeated halving into `dst`. -/
@[expose] def log2LoopCode (dst : Fin 38) : Code .standard 38 :=
  .loop (.lt rOne rAddr) ram[ rAddr ← rAddr / rTwo; dst ← dst + rOne ]

/-- Loop computing `rP3 = 3 ^ rT` and `rPS = σ ^ rT`. -/
@[expose] def powLoopCode : Code .standard 38 :=
  .loop (.lt rIdx rT) ram[
    rP3 ← rP3 * rThree;
    rPS ← rPS * rSigma;
    rIdx ← rIdx + rOne ]

/-- Phase 1a: initialize constants, load `(σ, m, n)`, and compute `rT = blockSize σ m n`. -/
@[expose] def setupPart1Code : Code .standard 38 := ram[
  rZero ← #0;
  rOne ← #1;
  rTwo ← #2;
  rThree ← #3;
  rSigma ← *rOne;
  rM ← *rTwo;
  rN ← *rThree;
  rAddr ← rM + rN;
  rAddr ← rAddr + rTwo;
  rRow ← #0;
  ⟪log2LoopCode rRow⟫;
  rAddr ← rThree * rSigma;
  rCol ← #0;
  ⟪log2LoopCode rCol⟫;
  rCol ← rCol + rOne;
  rAddr ← rCol + rCol;
  rAddr ← rAddr + rAddr;
  rT ← rRow / rAddr;
  if rT = rZero then [ rT ← #1 ] else [ rT ← rT ] ]

/-- Phase 1b: compute table sizes, block counts `(P, Q)`, and all workspace base addresses. -/
@[expose] def setupPart2Code : Code .standard 38 := ram[
  rP3 ← #1;
  rPS ← #1;
  rIdx ← #0;
  ⟪powLoopCode⟫;
  rAddr ← rP3 * rPS;
  rS ← rAddr * rAddr;
  rP ← rM / rT;
  rAddr ← rN + rT;
  rAddr ← rAddr - rOne;
  rQ ← rAddr / rT;
  rBaseX ← #4;
  rBaseY ← rBaseX + rM;
  rBaseBufH ← rBaseY + rN;
  rBaseTH ← rBaseBufH + rT;
  rBaseTV ← rBaseTH + rS;
  rBaseU ← rBaseTV + rS;
  rBaseV ← rBaseU + rP;
  rBaseH ← rBaseV + rQ;
  rBaseHRow ← rBaseH + rQ ]

/-- Phase 1: full header decode, parameter computation, and memory layout initialization. -/
@[expose] def setupCode : Code .standard 38 := ram[
  ⟪setupPart1Code⟫;
  ⟪setupPart2Code⟫ ]

/-- Single differential DP cell update: given `rA`, `rB`, `rHIn`, `rVCur`, `rAddr`, computes
`hOut = cellHOut (rA == rB) rHIn rVCur`, stores it at `*rAddr`, and updates `rVCur` to
`cellVOut (rA == rB) rHIn rVCur`. Modifies only `rDelta`, `rB`, `rVCur`, and memory at `rAddr`. -/
@[expose] def cellStepCode : Code .standard 38 := ram[
  rDelta ← #1;
  if rA = rB then [ rDelta ← #0 ] else [ rDelta ← rDelta ];
  if rHIn = rZero then [ rDelta ← #0 ] else [ rDelta ← rDelta ];
  if rVCur = rZero then [ rDelta ← #0 ] else [ rDelta ← rDelta ];
  rDelta ← rDelta + rTwo;
  rB ← rDelta - rVCur;
  *rAddr ← rB;
  rVCur ← rDelta - rHIn ]

/-- Loop body unpacking one base-3 digit of `hInCode` into the scratch buffer `BufH`. -/
@[expose] def unpackBufHBody : Code .standard 38 := ram[
  rHIn ← rRemV % rThree;
  rRemV ← rRemV / rThree;
  rAddr ← rBaseBufH + rCol;
  *rAddr ← rHIn;
  rCol ← rCol + rOne ]

/-- Unpack all `t` base-3 horizontal differences into `BufH`. -/
@[expose] def unpackBufHCode : Code .standard 38 := ram[
  rCol ← #0;
  while rCol < rT do [ ⟪unpackBufHBody⟫ ] ]

/-- Inner DP loop body advancing one column during `t × t` block precomputation. -/
@[expose] def precompInnerBody : Code .standard 38 := ram[
  rB ← rRemV % rSigma;
  rRemV ← rRemV / rSigma;
  rAddr ← rBaseBufH + rCol;
  rHIn ← *rAddr;
  ⟪cellStepCode⟫;
  rCol ← rCol + rOne ]

/-- Inner loop sweeping `t` columns of a single precomputation block row. -/
@[expose] def precompInnerLoopCode : Code .standard 38 :=
  .loop (.lt rCol rT) precompInnerBody

/-- Outer DP loop body advancing one row of a `t × t` block and packing its right vertical edge. -/
@[expose] def precompOuterBody : Code .standard 38 := ram[
  rA ← rRemU % rSigma;
  rRemU ← rRemU / rSigma;
  rVCur ← rRemVIn % rThree;
  rRemVIn ← rRemVIn / rThree;
  rRemV ← rVCode;
  rCol ← #0;
  ⟪precompInnerLoopCode⟫;
  rAddr ← rVCur * rPow;
  rOutCode ← rOutCode + rAddr;
  rPow ← rPow * rThree;
  rRow ← rRow + rOne ]

/-- Outer loop sweeping all `t` rows of a `t × t` block during lookup-table precomputation. -/
@[expose] def precompOuterLoopCode : Code .standard 38 := ram[
  rOutCode ← #0;
  rPow ← #1;
  rRow ← #0;
  while rRow < rT do [ ⟪precompOuterBody⟫ ] ]

/-- Loop body packing one base-3 digit from `BufH` into `rOutCode`. -/
@[expose] def packBufHBody : Code .standard 38 := ram[
  rAddr ← rBaseBufH + rCol;
  rHIn ← *rAddr;
  rAddr ← rHIn * rPow;
  rOutCode ← rOutCode + rAddr;
  rPow ← rPow * rThree;
  rCol ← rCol + rOne ]

/-- Pack all `t` updated horizontal differences from `BufH` into a single base-3 word. -/
@[expose] def packBufHCode : Code .standard 38 := ram[
  rOutCode ← #0;
  rPow ← #1;
  rCol ← #0;
  while rCol < rT do [ ⟪packBufHBody⟫ ] ]

/-- Loop body computing and storing entry `rIdx` of both lookup tables `TH` and `TV`. -/
@[expose] def buildTablesBody : Code .standard 38 := ram[
  rRemVIn ← rIdx % rP3;
  rAddr ← rIdx / rP3;
  rRemV ← rAddr % rP3;
  rAddr ← rAddr / rP3;
  rVCode ← rAddr % rPS;
  rRemU ← rAddr / rPS;
  ⟪unpackBufHCode⟫;
  ⟪precompOuterLoopCode⟫;
  rAddr ← rBaseTV + rIdx;
  *rAddr ← rOutCode;
  ⟪packBufHCode⟫;
  rAddr ← rBaseTH + rIdx;
  *rAddr ← rOutCode;
  rIdx ← rIdx + rOne ]

/-- Phase 2: precompute all `S = (3σ)^{2t}` entries of the block lookup tables `TH` and `TV`. -/
@[expose] def buildTablesCode : Code .standard 38 := ram[
  rIdx ← #0;
  while rIdx < rS do [ ⟪buildTablesBody⟫ ] ]

/-- Inner loop body packing one source symbol into base-`σ` word `rOutCode`. -/
@[expose] def packUInnerBody : Code .standard 38 := ram[
  rAddr ← rRow + rCol;
  rAddr ← rBaseX + rAddr;
  rA ← *rAddr;
  rAddr ← rA * rPow;
  rOutCode ← rOutCode + rAddr;
  rPow ← rPow * rSigma;
  rCol ← rCol + rOne ]

/-- Outer loop body packing source block `rIdx` into `U[rIdx]`. -/
@[expose] def packUBody : Code .standard 38 := ram[
  rOutCode ← #0;
  rPow ← #1;
  rCol ← #0;
  rRow ← rIdx * rT;
  while rCol < rT do [ ⟪packUInnerBody⟫ ];
  rAddr ← rBaseU + rIdx;
  *rAddr ← rOutCode;
  rIdx ← rIdx + rOne ]

/-- Phase 3: pack all `P = m / t` source blocks into array `U`. -/
@[expose] def packUCode : Code .standard 38 := ram[
  rIdx ← #0;
  while rIdx < rP do [ ⟪packUBody⟫ ] ]

/-- Inner loop body packing one target symbol (zero-padded past `n`) into base-`σ` word
`rOutCode`. -/
@[expose] def packVInnerBody : Code .standard 38 := ram[
  rAddr ← rRow + rCol;
  if rAddr < rN then [
    rAddr ← rBaseY + rAddr;
    rB ← *rAddr
  ] else [
    rB ← #0
  ];
  rAddr ← rB * rPow;
  rOutCode ← rOutCode + rAddr;
  rPow ← rPow * rSigma;
  rCol ← rCol + rOne ]

/-- Outer loop body packing padded target block `rIdx` into `V[rIdx]`. -/
@[expose] def packVBody : Code .standard 38 := ram[
  rOutCode ← #0;
  rPow ← #1;
  rCol ← #0;
  rRow ← rIdx * rT;
  while rCol < rT do [ ⟪packVInnerBody⟫ ];
  rAddr ← rBaseV + rIdx;
  *rAddr ← rOutCode;
  rIdx ← rIdx + rOne ]

/-- Phase 4: pack all `Q = colBlocks t n` padded target blocks into array `V`. -/
@[expose] def packVCode : Code .standard 38 := ram[
  rIdx ← #0;
  while rIdx < rQ do [ ⟪packVBody⟫ ] ]

/-- Loop body initializing `H[rIdx]` to the packed all-twos horizontal difference word `3^t - 1`. -/
@[expose] def initHBody : Code .standard 38 := ram[
  rAddr ← rBaseH + rIdx;
  *rAddr ← rOutCode;
  rIdx ← rIdx + rOne ]

/-- Phase 5: initialize the `Q` packed horizontal difference words of the top DP border. -/
@[expose] def initHCode : Code .standard 38 := ram[
  rOutCode ← rP3 - rOne;
  rIdx ← #0;
  while rIdx < rQ do [ ⟪initHBody⟫ ] ]

/-- Inner loop body advancing one `t × t` block via `O(1)` lookup in `TH` and `TV`. -/
@[expose] def tileInnerBody : Code .standard 38 := ram[
  rAddr ← rBaseV + rRow;
  rVCode ← *rAddr;
  rAddr ← rBaseH + rRow;
  rRemV ← *rAddr;
  rAddr ← rRemU * rPS;
  rAddr ← rAddr + rVCode;
  rAddr ← rAddr * rP3;
  rAddr ← rAddr + rRemV;
  rAddr ← rAddr * rP3;
  rAddr ← rAddr + rRemVIn;
  rDelta ← rBaseTH + rAddr;
  rHIn ← *rDelta;
  rDelta ← rBaseTV + rAddr;
  rRemVIn ← *rDelta;
  rDelta ← rBaseH + rRow;
  *rDelta ← rHIn;
  rRow ← rRow + rOne ]

/-- Outer loop body sweeping one full block row of `Q` column blocks. -/
@[expose] def tileOuterBody : Code .standard 38 := ram[
  rAddr ← rBaseU + rIdx;
  rRemU ← *rAddr;
  rRemVIn ← rP3 - rOne;
  rRow ← #0;
  while rRow < rQ do [ ⟪tileInnerBody⟫ ];
  rIdx ← rIdx + rOne ]

/-- Phase 6: sweep all `P × Q` blocks using the precomputed lookup tables `TH` and `TV`. -/
@[expose] def tileBlocksCode : Code .standard 38 := ram[
  rIdx ← #0;
  while rIdx < rP do [ ⟪tileOuterBody⟫ ] ]

/-- Inner loop body unpacking one base-3 horizontal difference digit into `HRow`. -/
@[expose] def unpackHInnerBody : Code .standard 38 := ram[
  rHIn ← rRemV % rThree;
  rRemV ← rRemV / rThree;
  rAddr ← rRow + rCol;
  rAddr ← rBaseHRow + rAddr;
  *rAddr ← rHIn;
  rCol ← rCol + rOne ]

/-- Outer loop body unpacking packed horizontal difference word `H[rIdx]` into `HRow`. -/
@[expose] def unpackHBody : Code .standard 38 := ram[
  rAddr ← rBaseH + rIdx;
  rRemV ← *rAddr;
  rRow ← rIdx * rT;
  rCol ← #0;
  while rCol < rT do [ ⟪unpackHInnerBody⟫ ];
  rIdx ← rIdx + rOne ]

/-- Phase 7: unpack all `Q` packed horizontal difference blocks into `HRow`. -/
@[expose] def unpackHCode : Code .standard 38 := ram[
  rIdx ← #0;
  while rIdx < rQ do [ ⟪unpackHBody⟫ ] ]

/-- Inner loop body processing one cell of a remainder row directly in `HRow`. -/
@[expose] def remInnerBody : Code .standard 38 := ram[
  rAddr ← rBaseY + rRow;
  rB ← *rAddr;
  rAddr ← rBaseHRow + rRow;
  rHIn ← *rAddr;
  ⟪cellStepCode⟫;
  rRow ← rRow + rOne ]

/-- Outer loop body sweeping one of the `< t` remainder rows across `y`. -/
@[expose] def remOuterBody : Code .standard 38 := ram[
  rAddr ← rBaseX + rIdx;
  rA ← *rAddr;
  rVCur ← #2;
  rRow ← #0;
  while rRow < rN do [ ⟪remInnerBody⟫ ];
  rIdx ← rIdx + rOne ]

/-- Loop body accumulating the final shifted horizontal differences from `HRow`. -/
@[expose] def finalSumBody : Code .standard 38 := ram[
  rAddr ← rBaseHRow + rRow;
  rHIn ← *rAddr;
  rOutCode ← rOutCode + rHIn;
  rRow ← rRow + rOne ]

/-- Phase 8: sweep the `< t` remainder rows and recover `m + ∑ HRow[j] - n` into `regAns`. -/
@[expose] def remainderAndSumCode : Code .standard 38 := ram[
  rIdx ← rP * rT;
  while rIdx < rM do [ ⟪remOuterBody⟫ ];
  rOutCode ← rM;
  rRow ← #0;
  while rRow < rN do [ ⟪finalSumBody⟫ ];
  regAns ← rOutCode - rN ]

end FourRussiansCode

open FourRussiansCode

/-- Complete structured 38-register Masek–Paterson Four-Russians Word-RAM edit-distance program,
leaving `editDist Costs.unit I.src I.tgt` in register `regAns` (`R[0]`). -/
@[expose] def fourRussiansEditDistCode : Code .standard 38 := ram[
  ⟪setupCode⟫;
  ⟪buildTablesCode⟫;
  ⟪packUCode⟫;
  ⟪packVCode⟫;
  ⟪initHCode⟫;
  ⟪tileBlocksCode⟫;
  ⟪unpackHCode⟫;
  ⟪remainderAndSumCode⟫ ]

/-- Compiled flat `Basis.standard` 38-register Word-RAM program halting with
`editDist Costs.unit I.src I.tgt` in register `regAns` (`R[0]`). -/
@[expose] def fourRussiansEditDistProgram : Program .standard 38 :=
  fourRussiansEditDistCode.program regAns

/-- `fourRussiansEditDistCode` never reads the physical word size `width%`. -/
private theorem not_readsWidth_fourRussiansEditDistCode :
    ¬fourRussiansEditDistCode.ReadsWidth := by decide

/-- The compiled flat program `fourRussiansEditDistProgram` never reads `width%`. -/
theorem not_readsWidth_fourRussiansEditDistProgram :
    ¬fourRussiansEditDistProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_fourRussiansEditDistCode regAns

/-- `fourRussiansEditDistCode` is completely deterministic (`rand`-free). -/
private theorem isRandFree_fourRussiansEditDistCode :
    fourRussiansEditDistCode.IsRandFree := by decide

/-- The compiled flat program `fourRussiansEditDistProgram` is deterministic (`rand`-free). -/
theorem isRandFree_fourRussiansEditDistProgram :
    fourRussiansEditDistProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_fourRussiansEditDistCode

/-! ### Phase specifications -/

private theorem fits_tableSize {σ m n w : ℕ} (hσ : 1 ≤ σ) (hw : Fits w (workspaceBound σ m n)) :
    Fits w (tableSize σ m n) :=
  hw.of_le (by have := tableSize_le hσ m n; unfold workspaceBound; omega)

private theorem fits_pow_three {σ m n w : ℕ} (hσ : 1 ≤ σ) (hw : Fits w (workspaceBound σ m n)) :
    Fits w (3 ^ blockSize σ m n) :=
  (fits_tableSize hσ hw).of_le (pow_three_le_tableSize hσ m n)

private theorem fits_pow_sigma {σ m n w : ℕ} (hσ : 1 ≤ σ) (hw : Fits w (workspaceBound σ m n)) :
    Fits w (σ ^ blockSize σ m n) :=
  (fits_tableSize hσ hw).of_le (pow_sigma_le_tableSize hσ m n)

private theorem fits_blockSize {σ m n w : ℕ} (hw : Fits w (workspaceBound σ m n)) :
    Fits w (blockSize σ m n) :=
  hw.of_le ((blockSize_le_add σ m n).trans (by unfold workspaceBound; omega))

private theorem fits_colBlocks_mul {σ m n w : ℕ} (hw : Fits w (workspaceBound σ m n)) :
    Fits w (colBlocks (blockSize σ m n) n * blockSize σ m n) :=
  hw.of_le (colBlocks_mul_le.trans
    (by have := blockSize_le_add σ m n; unfold workspaceBound; omega))

private theorem fits_packRadix_step {w b t k : ℕ} (hb : 1 ≤ b) (hfit : Fits w (b ^ t))
    (f : ℕ → ℕ) (hf : ∀ i < t, f i < b) (hk : k < t) :
    Fits w (f k * b ^ k) ∧ Fits w (packRadix b k f + f k * b ^ k) ∧ Fits w (b ^ k * b) := by
  have hpow : b ^ (k + 1) ≤ b ^ t := Nat.pow_le_pow_right hb (by omega)
  have hlt : packRadix b (k + 1) f < b ^ (k + 1) := packRadix_lt f fun i hi => hf i (by omega)
  refine ⟨hfit.of_le (((Nat.mul_le_mul_right (b ^ k) (hf k hk).le).trans
      (by rw [mul_comm, ← pow_succ])).trans hpow),
    by rw [packRadix_step]; exact hfit.of_le (hlt.le.trans hpow),
    hfit.of_le (by rwa [← pow_succ])⟩

private theorem colBlocks_loop_steps_le {σ m n a b : ℕ} :
    1 + (colBlocks (blockSize σ m n) n * (a * blockSize σ m n + b) + 2) ≤
      a * m + (2 * a + b) * n + (2 * a + 3) := by
  have hQt : a * (colBlocks (blockSize σ m n) n * blockSize σ m n) ≤
      a * (n + blockSize σ m n) := Nat.mul_le_mul_left a colBlocks_mul_le
  have hQ : b * colBlocks (blockSize σ m n) n ≤ b * n :=
    Nat.mul_le_mul_left b (colBlocks_le (blockSize_pos σ m n))
  have ht_le : a * blockSize σ m n ≤ a * (m + n + 2) :=
    Nat.mul_le_mul_left a (blockSize_le_add σ m n)
  have hexp : colBlocks (blockSize σ m n) n * (a * blockSize σ m n + b) =
      a * (colBlocks (blockSize σ m n) n * blockSize σ m n) +
        b * colBlocks (blockSize σ m n) n := by ring
  have hrhs : a * (n + blockSize σ m n) = a * n + a * blockSize σ m n := by ring
  have hrhs2 : a * (m + n + 2) = a * m + a * n + 2 * a := by ring
  have hrhs3 : (2 * a + b) * n = a * n + a * n + b * n := by ring
  omega

private theorem exec_log2LoopCode {w n : ℕ} (dst : Fin 38)
    (hd1 : dst ≠ rOne) (hd2 : dst ≠ rTwo) (hda : dst ≠ rAddr)
    {x : Data 38} (hn : 1 ≤ n)
    (h1 : x.regs rOne = 1) (h2 : x.regs rTwo = 2)
    (ha : x.regs rAddr = n) (hd : x.regs dst = 0)
    (hn_fit : Fits w n) (hlg_fit : Fits w (Nat.log 2 n)) :
    ∃ y, ExecWithin w (log2LoopCode dst) x y (4 * Nat.log 2 n + 2) ∧
      y.mem = x.mem ∧ y.regs dst = Nat.log 2 n := by
  let I (y : Data 38) : Prop :=
    y.mem = x.mem ∧ 1 ≤ y.regs rAddr ∧ y.regs rAddr ≤ n ∧
    y.regs dst + Nat.log 2 (y.regs rAddr) = Nat.log 2 n
  let body : Code .standard 38 := ram[ rAddr ← rAddr / rTwo; dst ← dst + rOne ]
  have h1p : body.Preserves rOne := by
    simp only [body, Code.Preserves, Op.dest, Op.bin]
    exact ⟨by decide, by simpa⟩
  have h2p : body.Preserves rTwo := by
    simp only [body, Code.Preserves, Op.dest, Op.bin]
    exact ⟨by decide, by simpa⟩
  have hrap : ¬body.Preserves rAddr := by simp [body, Code.Preserves]
  have hdp : ¬body.Preserves dst := by simp [body, Code.Preserves]
  refine WP.exists_execWithin ?_
  unfold log2LoopCode
  refine WP.loop_invariant (T := 2) I (fun y => Nat.log 2 (y.regs rAddr))
    ⟨rfl, ha.symm ▸ hn, ha.le, by rw [hd, ha, Nat.zero_add]⟩ ?_ ?_
  · intro v m ⟨hym, _, hya_le, hy_sum⟩ hc
    wram_simp [Cond.holds_lt, h1p, h2p, hrap, hdp, h1, h2] at hym hya_le hy_sum hc
    have hlog : Nat.log 2 (v rAddr) = Nat.log 2 (v rAddr / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by decide) (by omega)
    wram_exec * [h1p, h2p, hrap, hdp, h1, h2]
    refine ⟨⟨by wram_simp [hym], ?_, ?_, ?_⟩, ?_⟩
    · wram_simp [hda.symm]
      omega
    · wram_simp [hda.symm]
      omega
    · wram_simp [hda.symm, hdp]
      omega
    · wram_simp [hda.symm]
      omega
  · intro v m ⟨hym, hya_ge, _, hy_sum⟩ hnc
    wram_simp [Cond.holds_lt, h1p, hrap, hdp, h1] at hym hya_ge hy_sum hnc
    have hya_eq1 : v rAddr = 1 := by omega
    rw [hya_eq1, Nat.log_one_right, Nat.add_zero] at hy_sum
    refine ⟨?_, by wram_simp [hym], by wram_simp [hdp, hy_sum]⟩
    rw [ha]
    omega

private theorem exec_powLoopCode {σ m n w : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) {x : Data 38}
    (h1 : x.regs rOne = 1) (h3 : x.regs rThree = 3) (hsig : x.regs rSigma = σ)
    (ht : x.regs rT = blockSize σ m n) (hp3 : x.regs rP3 = 1) (hps : x.regs rPS = 1)
    (hidx : x.regs rIdx = 0) :
    ∃ y, ExecWithin w powLoopCode x y (5 * blockSize σ m n + 2) ∧
      y.mem = x.mem ∧ y.regs rP3 = 3 ^ blockSize σ m n ∧ y.regs rPS = σ ^ blockSize σ m n := by
  set t := blockSize σ m n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hσ hw
  have hfitPS : Fits w (σ ^ t) := fits_pow_sigma hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  let Pinv (k : ℕ) (st : Data 38) : Prop :=
    st.mem = x.mem ∧ st.regs rP3 = 3 ^ k ∧ st.regs rPS = σ ^ k
  refine WP.exists_execWithin ?_
  unfold powLoopCode
  refine WP.loop_count (N := t) (T := 3) Pinv (by decide) ht
    (by simp only [hidx, Nat.zero_le])
    ⟨rfl, by simp only [hidx, hp3, pow_zero], by simp only [hidx, hps, pow_zero]⟩ ?_ ?_
  · intro k hk _ _ hk_eq ⟨hm, hsp3, hsps⟩
    wram_simp at hk_eq hm hsp3 hsps
    have : 3 ^ k * 3 ≤ 3 ^ t := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have : σ ^ k * σ ≤ σ ^ t := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hσ (by omega)
    wram_exec * [h1, h3, hsig, hsp3, hsps, hk_eq]
    exact ⟨by wram_simp, by wram_simp [hm], by wram_simp [pow_succ], by wram_simp [pow_succ]⟩
  · intro _ _ _ ⟨hm, hyp3, hyps⟩
    refine ⟨?_, hm, hyp3, hyps⟩
    rw [hidx]
    omega

private theorem exec_setupPart1Code {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w) :
    ∃ s5, ExecWithin w setupPart1Code (.init I.encode) s5
        (4 * Nat.log 2 (I.src.length + I.tgt.length + 2) + 4 * Nat.log 2 (3 * I.sigma) + 24) ∧
      s5.mem = (Data.init I.encode : Data 38).mem ∧
      s5.regs rZero = 0 ∧ s5.regs rOne = 1 ∧ s5.regs rTwo = 2 ∧ s5.regs rThree = 3 ∧
      s5.regs rSigma = I.sigma ∧ s5.regs rM = I.src.length ∧ s5.regs rN = I.tgt.length ∧
      s5.regs rT = blockSize I.sigma I.src.length I.tgt.length := by
  dsimp only [FinAlphabetInstance.FitsWidth, workspaceBound] at hw
  set m := I.src.length
  set n := I.tgt.length
  let t := blockSize I.sigma m n
  have hσ : 1 ≤ I.sigma := I.sigma_pos
  have hm1 : (Data.init I.encode : Data 38).mem 1 = I.sigma := by
    simp [FinAlphabetInstance.encode]
  have hm2 : (Data.init I.encode : Data 38).mem 2 = m := by simp [FinAlphabetInstance.encode, m]
  have hm3 : (Data.init I.encode : Data 38).mem 3 = n := by simp [FinAlphabetInstance.encode, n]
  have hlg_le : Nat.log 2 (m + n + 2) ≤ m + n + 2 := Nat.log_le_self 2 _
  have h3s_le : 3 * I.sigma ≤ 9 * I.sigma ^ 2 := by nlinarith
  have hlg3s_le : Nat.log 2 (3 * I.sigma) ≤ 3 * I.sigma := Nat.log_le_self 2 (3 * I.sigma)
  have hb_le : alphabetBits I.sigma ≤ 3 * I.sigma + 1 := by dsimp only [alphabetBits]; omega
  have h4b_le : 4 * alphabetBits I.sigma ≤ 12 * I.sigma ^ 2 + 4 := by nlinarith
  have hfb_eq : Nat.log 2 (3 * I.sigma) + 1 = alphabetBits I.sigma := rfl
  have h4b_eq : alphabetBits I.sigma + alphabetBits I.sigma +
      (alphabetBits I.sigma + alphabetBits I.sigma) = 4 * alphabetBits I.sigma := by ring
  have hdiv_le : Nat.log 2 (m + n + 2) / (4 * alphabetBits I.sigma) ≤ Nat.log 2 (m + n + 2) :=
    Nat.div_le_self _ _
  refine WP.exists_execWithin ?_
  wram_exec * [setupPart1Code, hm1, hm2, hm3]
  wram_call (exec_log2LoopCode rRow (by decide) (by decide) (by decide) (n := m + n + 2)
      (by omega) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
      (by fits) (by fits)) framed with v₂ m₂ ⟨hm₂, hrow₂⟩
  wram_exec *
  wram_call (exec_log2LoopCode rCol (by decide) (by decide) (by decide) (n := 3 * I.sigma)
      (by omega) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
      (by fits) (by fits)) framed with v₄ m₄ ⟨hm₄, hcol₄⟩
  wram_exec * [hcol₄, hrow₂, hfb_eq, h4b_eq]
  · refine ⟨by wram_simp [hm₄, hm₂], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [m], by wram_simp [n], ?_⟩
    wram_simp [t, blockSize]
    dsimp only [m, n] at hc
    rw [hc]
    rfl
  · refine ⟨by wram_simp [hm₄, hm₂], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [m], by wram_simp [n], ?_⟩
    wram_simp [t, blockSize]
    exact (max_eq_right (Nat.pos_of_ne_zero hc)).symm

private theorem exec_setupPart2Code {σ m n w : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) {s5 : Data 38}
    (h0 : s5.regs rZero = 0) (h1 : s5.regs rOne = 1) (h2 : s5.regs rTwo = 2)
    (h3 : s5.regs rThree = 3) (hsig : s5.regs rSigma = σ) (hm : s5.regs rM = m)
    (hn : s5.regs rN = n) (ht : s5.regs rT = blockSize σ m n) :
    ∃ x₁, ExecWithin w setupPart2Code s5 x₁ (5 * blockSize σ m n + 21) ∧
      x₁.mem = s5.mem ∧ LayoutRegs σ m n x₁ := by
  let t := blockSize σ m n
  have hS_le : tableSize σ m n ≤ m + n + 2 + 9 * σ ^ 2 := tableSize_le hσ m n
  have := prod_pow_le_tableSize hσ m n
  have := Nat.div_le_self m t
  have := blockSize_le_add σ m n
  have := colBlocks_le (n := n) (blockSize_pos σ m n)
  have := baseBufHAddr_add_t_le hσ m n
  have := baseTHAddr_add_S_le hσ m n
  have := baseTVAddr_add_S_le hσ m n
  have := baseUAddr_add_P_le hσ m n
  have := baseVAddr_add_Q_le hσ m n
  have := baseHAddr_add_Q_le hσ m n
  have hS_eq : (3 ^ t * σ ^ t) * (3 ^ t * σ ^ t) = tableSize σ m n := rfl
  have hQ_eq : (n + t - 1) / t = colBlocks t n := rfl
  have hws := hw
  dsimp only [workspaceBound] at hws
  refine WP.exists_execWithin ?_
  wram_exec * [setupPart2Code]
  wram_call (exec_powLoopCode hσ hw (by wram_simp [h1]) (by wram_simp [h3]) (by wram_simp [hsig])
      (by wram_simp [ht]) (by wram_simp) (by wram_simp) (by wram_simp)) framed
    with v₆ m₆ ⟨hm₆, hp3₆, hps₆⟩
  dsimp only [baseHAddr, baseVAddr, baseUAddr, baseTVAddr, baseTHAddr, baseBufHAddr] at *
  wram_exec * [h0, h1, h2, h3, hsig, hm, hn, ht, hp3₆, hps₆, hS_eq, hQ_eq]
  refine ⟨by wram_simp [hm₆], ?_⟩
  refine ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
    by wram_simp [hsig], by wram_simp [hm], by wram_simp [hn], by wram_simp [ht, t],
    by wram_simp [hp3₆], by wram_simp [hps₆], by wram_simp [hS_eq, t], by wram_simp [t],
    by wram_simp [hQ_eq, t], by wram_simp, by wram_simp, by wram_simp [baseBufHAddr],
    by wram_simp [baseTHAddr, baseBufHAddr, t],
    by wram_simp [baseTVAddr, baseTHAddr, baseBufHAddr, hS_eq, t],
    by wram_simp [baseUAddr, baseTVAddr, baseTHAddr, baseBufHAddr, hS_eq, t],
    by wram_simp [baseVAddr, baseUAddr, baseTVAddr, baseTHAddr, baseBufHAddr, hS_eq, t],
    by wram_simp [baseHAddr, baseVAddr, baseUAddr, baseTVAddr, baseTHAddr, baseBufHAddr,
      hS_eq, hQ_eq, t],
    by wram_simp [baseHRowAddr, baseHAddr, baseVAddr, baseUAddr, baseTVAddr, baseTHAddr,
      baseBufHAddr, hS_eq, hQ_eq, t]⟩

private theorem exec_setupCode {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w) :
    ∃ x₁, ExecWithin w setupCode (.init I.encode) x₁
        (4 * Nat.log 2 (I.src.length + I.tgt.length + 2) + 4 * Nat.log 2 (3 * I.sigma) +
          5 * blockSize I.sigma I.src.length I.tgt.length + 45) ∧
      x₁.mem = (Data.init I.encode : Data 38).mem ∧
      LayoutRegs I.sigma I.src.length I.tgt.length x₁ := by
  obtain ⟨s5, he1, hm1, h0, h1, h2, h3, hsig, hm, hn, ht⟩ := exec_setupPart1Code I hw
  obtain ⟨x₁, he2, hm2, hlay⟩ := exec_setupPart2Code I.sigma_pos hw h0 h1 h2 h3 hsig hm hn ht
  exact ⟨x₁, (he1.seq he2).mono (by omega), hm2.trans hm1, hlay⟩

private theorem exec_cellStepCode {w : ℕ} {x : Data 38}
    (h0 : x.regs rZero = 0) (h2 : x.regs rTwo = 2) (hfit3 : Fits w 3) :
    ∃ y, ExecWithin w cellStepCode x y 14 ∧
      y.mem = Function.update x.mem (x.regs rAddr)
        (cellHOut (decide (x.regs rA = x.regs rB)) (x.regs rHIn) (x.regs rVCur)) ∧
      y.regs rVCur = cellVOut (decide (x.regs rA = x.regs rB)) (x.regs rHIn) (x.regs rVCur) := by
  by_cases hc1 : x.regs rA = x.regs rB <;>
    by_cases hc2 : x.regs rHIn = 0 <;>
    by_cases hc3 : x.regs rVCur = 0 <;>
    (wram_exec * [cellStepCode, h0, h2, hc1, hc2, hc3]
     exact ⟨by wram_simp; simp [cellHOut, cellDiag, hc1, hc2, hc3],
       by wram_simp; simp [cellVOut, cellDiag, hc1, hc2, hc3]⟩)

/-! ### Phase 2: Precomputation of `tableH` and `tableV` -/

private theorem exec_unpackBufHCode {σ m n w hInCode : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) {x : Data 38}
    (hlay : LayoutRegs σ m n x) (hrem : x.regs rRemV = hInCode)
    (hh : hInCode < 3 ^ blockSize σ m n) :
    ∃ y, ExecWithin w unpackBufHCode x y (7 * blockSize σ m n + 3) ∧
      (∀ c : Fin (blockSize σ m n), y.mem (baseBufHAddr m n + c.val) = decodeDiff hInCode c) ∧
      (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + blockSize σ m n) →
        y.mem a = x.mem a) := by
  let t := blockSize σ m n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  have := baseBufHAddr_add_t_le hσ m n
  have hws := hw
  dsimp only [workspaceBound] at hws
  let Pinv (k : ℕ) (st : Data 38) : Prop :=
    st.regs rRemV = hInCode / 3 ^ k ∧
    (∀ c < k, st.mem (baseBufHAddr m n + c) = decodeRadix 3 c hInCode) ∧
    (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + t) → st.mem a = x.mem a)
  refine WP.exists_execWithin ?_
  wram_exec * [unpackBufHCode]
  refine WP.loop_count (N := t) (T := 5) Pinv (by decide) (by wram_simp [hlay.rt]; rfl)
    (by wram_simp; exact Nat.zero_le _)
    ⟨by wram_simp [hrem, pow_zero, Nat.div_one], fun _ hc => absurd hc (Nat.not_lt_zero _),
      fun _ _ => rfl⟩ ?_ ?_
  · intro k hk _ _ hk_eq ⟨hsrem, hsmem, hsout⟩
    wram_simp at hk_eq hsrem hsmem hsout
    have : hInCode / 3 ^ k / 3 ≤ hInCode := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    wram_exec * [unpackBufHBody, hlay.one, hlay.three, hlay.baseBufH, hsrem, hk_eq]
    refine ⟨by wram_simp, by wram_simp [div_pow_div], fun c hc => ?_,
      fun a ha => by update_simp using hsout a ha⟩
    by_cases hck : c = k
    · subst hck
      update_simp
    · update_simp using hsmem c (by omega)
  · intro _ _ _ ⟨_, hymem, hyout⟩
    exact ⟨by wram_simp; omega, fun c => hymem c.val c.isLt, hyout⟩

private theorem exec_precompInnerLoopCode {σ m n w vCode : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) (uSym : Fin σ)
    (hPrev : Fin (blockSize σ m n) → ℕ) (vLeft : ℕ)
    {x : Data 38} (hlay : LayoutRegs σ m n x)
    (ha : x.regs rA = uSym.val) (hv : x.regs rVCur = vLeft)
    (hremV : x.regs rRemV = vCode) (hcol : x.regs rCol = 0)
    (hv_lt : vCode < σ ^ blockSize σ m n)
    (hbuf : ∀ c : Fin (blockSize σ m n), x.mem (baseBufHAddr m n + c.val) = hPrev c) :
    ∃ y, ExecWithin w precompInnerLoopCode x y (21 * blockSize σ m n + 2) ∧
      y.regs rVCur = (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft
        (blockSize σ m n) le_rfl).vRight ∧
      (∀ c : Fin (blockSize σ m n), y.mem (baseBufHAddr m n + c.val) =
        (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft
          (blockSize σ m n) le_rfl).hRow c) ∧
      (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + blockSize σ m n) →
        y.mem a = x.mem a) := by
  let t := blockSize σ m n
  have hfitPS : Fits w (σ ^ t) := fits_pow_sigma hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  have := baseBufHAddr_add_t_le hσ m n
  have hws := hw
  dsimp only [workspaceBound] at hws
  have hsig_sq : σ ≤ σ ^ 2 := by nlinarith
  let Pinv (k : ℕ) (st : Data 38) : Prop :=
    ∃ hk : k ≤ t,
    st.regs rRemV = vCode / σ ^ k ∧
    st.regs rVCur = (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft k hk).vRight ∧
    (∀ c : Fin t, st.mem (baseBufHAddr m n + c.val) =
      (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft k hk).hRow c) ∧
    (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + t) → st.mem a = x.mem a)
  refine WP.exists_execWithin ?_
  unfold precompInnerLoopCode
  refine WP.loop_count (N := t) (T := 19) Pinv (by decide) hlay.rt
    (by rw [hcol]; exact Nat.zero_le _)
    (by rw [hcol]; exact ⟨Nat.zero_le t, by simp [hremV], hv, hbuf, fun _ _ => rfl⟩) ?_ ?_
  · intro k hk _ mem hk_eq ⟨hk_le, hsrem, hsv, hsbuf, hsout⟩
    wram_simp at hk_eq hsrem hsv hsbuf hsout
    have : vCode / σ ^ k % σ < σ := Nat.mod_lt _ hσ
    have : vCode / σ ^ k / σ ≤ vCode := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    have hread : mem (baseBufHAddr m n + k) =
        (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft k hk_le).hRow ⟨k, hk⟩ :=
      hsbuf ⟨k, hk⟩
    wram_exec * [precompInnerBody, hlay.rsig, hlay.baseBufH, hsrem, hk_eq, hread]
    have hdec : decide (uSym.val = vCode / σ ^ k % σ) =
        decide (uSym = decodeSym σ hσ vCode ⟨k, hk⟩) := by
      simp [decodeSym, decodeRadix, Fin.ext_iff]
    wram_call (exec_cellStepCode (w := w) (by wram_simp [hlay.zero]) (by wram_simp [hlay.two])
        (by fits)) framed with v₁ m₁ ⟨hm₁, hv₁⟩
    wram_simp [ha, hsv, hread] at hm₁ hv₁
    wram_exec * [hlay.one, hk_eq]
    refine ⟨by wram_simp, hk, by wram_simp [div_pow_div], by wram_simp [hv₁, hdec]; rfl,
      fun c => ?_, fun a ha' => by update_simp [hm₁] using hsout a ha'⟩
    wram_simp [hm₁, hdec]
    dsimp only [rowStepPrefix]
    by_cases hck : c.val = k
    · obtain rfl : c = ⟨k, hk⟩ := Fin.ext hck
      update_simp
    · update_simp using hsbuf c
  · intro _ _ _ ⟨_, _, hyv, hybuf, hyout⟩
    exact ⟨by rw [hcol]; omega, hyv, hybuf, hyout⟩

private theorem packRadix_vOut_step {σ t w r : ℕ} {uF vF : Fin t → Fin σ} {hF vInF : Fin t → ℕ}
    (hfitP3 : Fits w (3 ^ t)) (hr : r < t) :
    let vRight := (rowStepPrefix (uF ⟨r, hr⟩) vF
      (blockTransitionPrefix uF vF hF vInF r hr.le).hOut (vInF ⟨r, hr⟩) t le_rfl).vRight
    let prevPack := packRadix 3 r fun i =>
      if hi : i < t then (blockTransitionPrefix uF vF hF vInF r hr.le).vOut ⟨i, hi⟩ else 0
    let nextPack := packRadix 3 (r + 1) fun i =>
      if hi : i < t then (blockTransitionPrefix uF vF hF vInF (r + 1) hr).vOut ⟨i, hi⟩ else 0
    Fits w (vRight * 3 ^ r) ∧ Fits w (prevPack + vRight * 3 ^ r) ∧ Fits w (3 ^ r * 3) ∧
      prevPack + vRight * 3 ^ r = nextPack := by
  intro vRight prevPack nextPack
  let gNext : ℕ → ℕ := fun i =>
    if hi : i < t then (blockTransitionPrefix uF vF hF vInF (r + 1) hr).vOut ⟨i, hi⟩ else 0
  have hgNext_r : gNext r = vRight := by
    dsimp only [gNext, vRight]
    rw [dite_eq_left hr]
    dsimp only [blockTransitionPrefix]
    update_simp
  have hpack_eq : prevPack = packRadix 3 r gNext := by
    dsimp only [prevPack, packRadix]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i < r := Finset.mem_range.mp hi
    have hit : i < t := by omega
    dsimp only [gNext]
    rw [dite_eq_left hit, dite_eq_left hit]
    dsimp only [blockTransitionPrefix]
    update_simp
  obtain ⟨hfMul', hfAdd', hf3r1⟩ := fits_packRadix_step (by decide) hfitP3 gNext
    (fun i hi => by
      dsimp only [gNext]
      rw [dite_eq_left hi]
      have := blockTransitionPrefix_vOut_le_two uF vF hF vInF (r + 1) hr ⟨i, hi⟩
      omega) hr
  refine ⟨hgNext_r ▸ hfMul', ?_, hf3r1, ?_⟩
  · rw [hpack_eq, ← hgNext_r]
    exact hfAdd'
  · rw [hpack_eq, ← hgNext_r, packRadix_step]

private theorem exec_precompOuterLoopCode {σ m n w uCode vCode hInCode vInCode : ℕ}
    (hσ : 1 ≤ σ) (hw : Fits w (workspaceBound σ m n)) {x : Data 38}
    (hlay : LayoutRegs σ m n x)
    (hu : x.regs rRemU = uCode) (hv : x.regs rVCode = vCode)
    (hvi : x.regs rRemVIn = vInCode)
    (hu_lt : uCode < σ ^ blockSize σ m n) (hv_lt : vCode < σ ^ blockSize σ m n)
    (hvi_lt : vInCode < 3 ^ blockSize σ m n)
    (hbuf : ∀ c : Fin (blockSize σ m n), x.mem (baseBufHAddr m n + c.val) = decodeDiff hInCode c) :
    ∃ y, ExecWithin w precompOuterLoopCode x y
        (21 * (blockSize σ m n) ^ 2 + 14 * blockSize σ m n + 5) ∧
      y.regs rOutCode = encodedBlockVOut σ hσ (blockSize σ m n) uCode vCode hInCode vInCode ∧
      (∀ c : Fin (blockSize σ m n), y.mem (baseBufHAddr m n + c.val) =
        (blockTransition (t := blockSize σ m n) (decodeSym σ hσ uCode) (decodeSym σ hσ vCode)
          (decodeDiff hInCode) (decodeDiff vInCode)).hOut c) ∧
      (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + blockSize σ m n) →
        y.mem a = x.mem a) := by
  let t := blockSize σ m n
  let uF := decodeSym σ hσ uCode (t := t)
  let vF := decodeSym σ hσ vCode (t := t)
  let hF := decodeDiff hInCode (t := t)
  let vInF := decodeDiff vInCode (t := t)
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hσ hw
  have hfitPS : Fits w (σ ^ t) := fits_pow_sigma hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  have hws := hw
  dsimp only [workspaceBound] at hws
  have hsig_sq : σ ≤ σ ^ 2 := by nlinarith
  let Pinv (r : ℕ) (st : Data 38) : Prop :=
    ∃ hr : r ≤ t,
    st.regs rRemU = uCode / σ ^ r ∧ st.regs rRemVIn = vInCode / 3 ^ r ∧
    st.regs rPow = 3 ^ r ∧
    st.regs rOutCode = packRadix 3 r (fun i =>
      if hi : i < t then (blockTransitionPrefix uF vF hF vInF r hr).vOut ⟨i, hi⟩ else 0) ∧
    (∀ c : Fin t, st.mem (baseBufHAddr m n + c.val) =
      (blockTransitionPrefix uF vF hF vInF r hr).hOut c) ∧
    (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + t) → st.mem a = x.mem a)
  refine WP.exists_execWithin ?_
  wram_exec * [precompOuterLoopCode]
  refine WP.loop_count (N := t) (T := 21 * t + 12) Pinv (by decide) (by wram_simp [hlay.rt, t])
    (by wram_simp [Nat.zero_le])
    ⟨Nat.zero_le t, by wram_simp [hu, pow_zero, Nat.div_one],
      by wram_simp [hvi, pow_zero, Nat.div_one], by wram_simp [pow_zero],
      by wram_simp [packRadix, Finset.range_zero, Finset.sum_empty], hbuf, fun _ _ => rfl⟩ ?_ ?_
  · intro r hr _ _ hr_eq ⟨hr_le, hsremU, hsremVIn, hspow, hsoutC, hsbuf, hsoutM⟩
    wram_simp at hr_eq hsremU hsremVIn hspow hsoutC hsbuf hsoutM
    have : uCode / σ ^ r % σ < σ := Nat.mod_lt _ hσ
    have : uCode / σ ^ r / σ ≤ uCode := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    have : vInCode / 3 ^ r / 3 ≤ vInCode := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    wram_exec * [precompOuterBody, hlay.rsig, hlay.three, hsremU, hsremVIn, hv]
    wram_call (exec_precompInnerLoopCode hσ hw (uF ⟨r, hr⟩)
        (blockTransitionPrefix uF vF hF vInF r hr_le).hOut (vInF ⟨r, hr⟩)
        (by struct_frame hlay) (by wram_simp [uF, decodeSym, decodeRadix])
        (by wram_simp [vInF, decodeDiff, decodeRadix]) (by wram_simp) (by wram_simp) hv_lt
        (fun c => by wram_simp [hsbuf c])) framed with v₂ m₂ ⟨hv₂, hbuf₂, hout₂⟩
    obtain ⟨hfMul, hfAdd, hf3r1, hpack_step⟩ :=
      packRadix_vOut_step (uF := uF) (vF := vF) (hF := hF) (vInF := vInF) hfitP3 hr
    wram_exec * [hlay.one, hlay.three, hspow, hv₂, hsoutC, hr_eq]
    refine ⟨by wram_simp, hr, by wram_simp [div_pow_div], by wram_simp [div_pow_div],
      by wram_simp [pow_succ], ?_, fun c => ?_, fun a ha' => ?_⟩
    · wram_simp
      exact hpack_step
    · wram_simp
      exact hbuf₂ c
    · wram_simp
      exact (hout₂ a ha').trans (hsoutM a ha')
  · intro _ _ _ ⟨_, _, _, _, hyoutC, hybuf, hyoutM⟩
    refine ⟨?_, hyoutC, hybuf, hyoutM⟩
    wram_simp
    dsimp only [t]
    nlinarith

private theorem exec_packBufHCode {σ m n w : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) (f : Fin (blockSize σ m n) → ℕ)
    (hf : ∀ c, f c ≤ 2) {x : Data 38} (hlay : LayoutRegs σ m n x)
    (hbuf : ∀ c : Fin (blockSize σ m n), x.mem (baseBufHAddr m n + c.val) = f c) :
    ∃ y, ExecWithin w packBufHCode x y (8 * blockSize σ m n + 5) ∧
      y.mem = x.mem ∧
      y.regs rOutCode = packRadix 3 (blockSize σ m n)
        (fun c => if hc : c < blockSize σ m n then f ⟨c, hc⟩ else 0) := by
  let t := blockSize σ m n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  have := baseBufHAddr_add_t_le hσ m n
  have hws := hw
  dsimp only [workspaceBound] at hws
  let g : ℕ → ℕ := fun c => if hc : c < t then f ⟨c, hc⟩ else 0
  let Pinv (k : ℕ) (st : Data 38) : Prop :=
    st.mem = x.mem ∧ st.regs rPow = 3 ^ k ∧ st.regs rOutCode = packRadix 3 k g
  refine WP.exists_execWithin ?_
  wram_exec * [packBufHCode]
  refine WP.loop_count (N := t) (T := 6) Pinv (by decide) (by wram_simp [hlay.rt, t])
    (by wram_simp [Nat.zero_le])
    ⟨rfl, by wram_simp [pow_zero], by wram_simp [packRadix, Finset.range_zero, Finset.sum_empty]⟩
    ?_ ?_
  · intro k hk _ mem hk_eq ⟨hsmem, hspow, hsoutC⟩
    wram_simp at hk_eq hsmem hspow hsoutC
    have hread : mem (baseBufHAddr m n + k) = g k := by
      rw [hsmem, hbuf ⟨k, hk⟩]
      dsimp only [g]
      rw [dite_eq_left hk]
    obtain ⟨hfMul, hfAdd, hf3k1⟩ := fits_packRadix_step (by decide) hfitP3 g (fun i hi => by
      dsimp only [g]
      rw [dite_eq_left hi]
      have := hf ⟨i, hi⟩
      omega) hk
    wram_exec * [packBufHBody, hlay.one, hlay.three, hlay.baseBufH, hspow, hsoutC, hk_eq, hread]
    exact ⟨by wram_simp, by wram_simp [hsmem], by wram_simp [pow_succ],
      by wram_simp [packRadix_step]⟩
  · intro _ _ _ ⟨hymem, _, hyoutC⟩
    refine ⟨?_, hymem, hyoutC⟩
    wram_simp
    omega

private theorem flatBlockIdx_decode_eq {σ t uC vC hInC vInC : ℕ}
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

private theorem exec_buildTablesBody {σ m n w idx : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) {x st : Data 38}
    (hslay : LayoutRegs σ m n st) (hidx_eq : st.regs rIdx = idx) (hidx : idx < tableSize σ m n)
    (hsin : ∀ a < baseBufHAddr m n, st.mem a = x.mem a)
    (hstab : ∀ j < idx,
      let t := blockSize σ m n
      let vInC := j % 3 ^ t
      let hInC := j / 3 ^ t % 3 ^ t
      let vC := j / 3 ^ t / 3 ^ t % σ ^ t
      let uC := j / 3 ^ t / 3 ^ t / σ ^ t
      st.mem (baseTHAddr σ m n + j) = encodedBlockHOut σ hσ t uC vC hInC vInC ∧
      st.mem (baseTVAddr σ m n + j) = encodedBlockVOut σ hσ t uC vC hInC vInC) :
    let t := blockSize σ m n
    ∃ y, ExecWithin w buildTablesBody st y (21 * t ^ 2 + 29 * t + 24) ∧
      y.regs rIdx = idx + 1 ∧
      (∀ a < baseBufHAddr m n, y.mem a = x.mem a) ∧
      (∀ j < idx + 1,
        let vInC := j % 3 ^ t
        let hInC := j / 3 ^ t % 3 ^ t
        let vC := j / 3 ^ t / 3 ^ t % σ ^ t
        let uC := j / 3 ^ t / 3 ^ t / σ ^ t
        y.mem (baseTHAddr σ m n + j) = encodedBlockHOut σ hσ t uC vC hInC vInC ∧
        y.mem (baseTVAddr σ m n + j) = encodedBlockVOut σ hσ t uC vC hInC vInC) := by
  let t := blockSize σ m n
  let S := tableSize σ m n
  have hfitS : Fits w S := fits_tableSize hσ hw
  have := baseTHAddr_add_S_le hσ m n
  have := baseTVAddr_add_S_le hσ m n
  obtain ⟨hu_lt, hv_lt, hh_lt, hvi_lt, _⟩ := flatBlockIdx_decode (t := t) hσ hidx
  let vInC := idx % 3 ^ t
  let q1 := idx / 3 ^ t
  let hInC := q1 % 3 ^ t
  let q2 := q1 / 3 ^ t
  let vC := q2 % σ ^ t
  let uC := q2 / σ ^ t
  have : vInC ≤ idx := Nat.mod_le _ _
  have : q1 ≤ idx := Nat.div_le_self _ _
  have : hInC ≤ q1 := Nat.mod_le _ _
  have : q2 ≤ q1 := Nat.div_le_self _ _
  have : vC ≤ q2 := Nat.mod_le _ _
  have : uC ≤ q2 := Nat.div_le_self _ _
  refine WP.exists_execWithin ?_
  wram_exec * [buildTablesBody, hslay.rp3, hslay.rps, hidx_eq]
  wram_call (exec_unpackBufHCode hσ hw (by struct_frame hslay) (by wram_simp [hInC, q1, t]) hh_lt)
    framed with v₂ m₂ ⟨hbuf₂, hout₂⟩
  refine WP.seq ?_
  wram_call (exec_precompOuterLoopCode hσ hw (by struct_frame hslay)
      (by wram_simp [uC, q2, q1, t]) (by wram_simp [vC, q2, q1, t]) (by wram_simp [vInC, t])
      hu_lt hv_lt hvi_lt
      (by
        wram_simp
        exact hbuf₂)) framed with v₃ m₃ ⟨hvOut₃, hbuf₃, hout₃⟩
  wram_exec * [hslay.baseTV, hidx_eq, hvOut₃]
  have hs4_buf : ∀ c : Fin t, Function.update m₃ (baseTVAddr σ m n + idx)
      (encodedBlockVOut σ hσ t uC vC hInC vInC) (baseBufHAddr m n + c.val) =
      (blockTransition (t := t) (decodeSym σ hσ uC) (decodeSym σ hσ vC)
        (decodeDiff hInC) (decodeDiff vInC)).hOut c := fun c => by
    have := c.isLt
    update_simp using hbuf₃ c
  wram_call (exec_packBufHCode hσ hw _ (blockTransition_hOut_le_two _ _ _ _) (by struct_frame hslay)
      (by update_simp using hs4_buf)) framed with v₅ m₅ ⟨hm₅, hhOut₅⟩
  wram_exec * [hslay.baseTH, hslay.one, hidx_eq, hhOut₅]
  refine ⟨by wram_simp, fun a ha => by
      update_simp [hm₅] using (hout₃ a (by omega)).trans ((hout₂ a (by omega)).trans (hsin a ha)),
    fun j hj => ?_⟩
  · wram_simp [Data.write_mem, hm₅]
    by_cases hji : j = idx
    · subst hji
      exact ⟨by update_simp, by update_simp⟩
    · obtain ⟨hTHj, hTVj⟩ := hstab j (by omega)
      refine ⟨?_, ?_⟩
      · update_simp
        rw [hout₃ _ (by wram_omega), hout₂ _ (by wram_omega)]
        exact hTHj
      · update_simp
        rw [hout₃ _ (by wram_omega), hout₂ _ (by wram_omega)]
        exact hTVj

private theorem exec_buildTablesCode {σ m n w : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) {x : Data 38}
    (hlay : LayoutRegs σ m n x) :
    ∃ y, ExecWithin w buildTablesCode x y
        (76 * (tableSize σ m n * (blockSize σ m n) ^ 2) + 3) ∧
      LayoutRegs σ m n y ∧
      (∀ a < baseBufHAddr m n, y.mem a = x.mem a) ∧
      (∀ uCode vCode hInCode vInCode,
        uCode < σ ^ blockSize σ m n → vCode < σ ^ blockSize σ m n →
        hInCode < 3 ^ blockSize σ m n → vInCode < 3 ^ blockSize σ m n →
        y.mem (baseTHAddr σ m n + flatBlockIdx σ (blockSize σ m n) uCode vCode hInCode vInCode) =
          encodedBlockHOut σ hσ (blockSize σ m n) uCode vCode hInCode vInCode ∧
        y.mem (baseTVAddr σ m n + flatBlockIdx σ (blockSize σ m n) uCode vCode hInCode vInCode) =
          encodedBlockVOut σ hσ (blockSize σ m n) uCode vCode hInCode vInCode) := by
  let t := blockSize σ m n
  let S := tableSize σ m n
  have ht_pos : 1 ≤ t := blockSize_pos σ m n
  let Pinv (idx : ℕ) (st : Data 38) : Prop :=
    (∀ a < baseBufHAddr m n, st.mem a = x.mem a) ∧
    (∀ j < idx,
      let vInC := j % 3 ^ t
      let hInC := j / 3 ^ t % 3 ^ t
      let vC := j / 3 ^ t / 3 ^ t % σ ^ t
      let uC := j / 3 ^ t / 3 ^ t / σ ^ t
      st.mem (baseTHAddr σ m n + j) = encodedBlockHOut σ hσ t uC vC hInC vInC ∧
      st.mem (baseTVAddr σ m n + j) = encodedBlockVOut σ hσ t uC vC hInC vInC)
  refine WP.exists_execWithin ?_
  wram_exec * [buildTablesCode]
  refine WP.loop_count (N := S) (T := 21 * t ^ 2 + 29 * t + 24) Pinv (by decide)
    (by wram_simp [hlay.rs, S]) (by wram_simp [Nat.zero_le])
    ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩ ?_ ?_
  · intro idx hidx _ _ hidx_eq ⟨hsin, hstab⟩
    wram_simp at hidx_eq hsin hstab
    wram_call (exec_buildTablesBody hσ hw (by struct_frame hlay) (by wram_simp [hidx_eq]) hidx
        (by update_simp using hsin) (by update_simp using hstab))
      framed with v₁ m₁ ⟨hzidx, hzin, hztab⟩
    exact ⟨le_rfl, by wram_simp [hzidx], by update_simp using hzin, by update_simp using hztab⟩
  · intro _ _ _ ⟨hyin, hytab⟩
    have hstep_bd : 1 + (S * (21 * t ^ 2 + 29 * t + 24 + 2) + 2) ≤ 76 * (S * t ^ 2) + 3 := by
      have hpoly : 21 * t ^ 2 + 29 * t + 26 ≤ 76 * t ^ 2 := by nlinarith
      have hmul : S * (21 * t ^ 2 + 29 * t + 26) ≤ S * (76 * t ^ 2) := Nat.mul_le_mul_left S hpoly
      nlinarith
    refine ⟨?_, by struct_frame hlay, hyin, ?_⟩
    · wram_simp
      linarith [hstep_bd]
    · intro uC vC hInC vInC hu hv hh hvi
      have htab := hytab _ (flatBlockIdx_lt hu hv hh hvi)
      obtain ⟨hmod1, hmod2, hmod3, hdiv3⟩ := flatBlockIdx_decode_eq (uC := uC) hv hh hvi
      simpa only [t, hmod1, hmod2, hmod3, hdiv3] using htab

/-! ### Phases 3–5: Packing source/target blocks and initializing `H` -/

private abbrev srcBlockCode (I : FinAlphabetInstance) (p : ℕ) : ℕ :=
  let t := blockSize I.sigma I.src.length I.tgt.length
  packRadix I.sigma t fun r =>
    if h : p * t + r < I.src.length then (I.src[p * t + r]'h).val else 0

private abbrev tgtBlockCode (I : FinAlphabetInstance) (q : ℕ) : ℕ :=
  let t := blockSize I.sigma I.src.length I.tgt.length
  packRadix I.sigma t fun c =>
    if h : q * t + c < I.tgt.length then (I.tgt[q * t + c]'h).val else 0

private theorem srcBlockCode_lt (I : FinAlphabetInstance) (p : ℕ) :
    srcBlockCode I p < I.sigma ^ blockSize I.sigma I.src.length I.tgt.length := by
  refine packRadix_lt _ fun r _ => ?_
  split_ifs with h
  · exact (I.src[p * blockSize I.sigma I.src.length I.tgt.length + r]'h).isLt
  · exact I.sigma_pos

private theorem tgtBlockCode_lt (I : FinAlphabetInstance) (q : ℕ) :
    tgtBlockCode I q < I.sigma ^ blockSize I.sigma I.src.length I.tgt.length := by
  refine packRadix_lt _ fun c _ => ?_
  split_ifs with h
  · exact (I.tgt[q * blockSize I.sigma I.src.length I.tgt.length + c]'h).isLt
  · exact I.sigma_pos

private theorem exec_packBlocksCode {σ m n w B N baseAddr : ℕ}
    {limReg baseReg : Fin 38} {innerBody : Code .standard 38}
    (hw : Fits w (workspaceBound σ m n))
    (blockFn : ℕ → ℕ → ℕ)
    {x : Data 38} (hlay : LayoutRegs σ m n x)
    (hlim : x.regs limReg = N) (hlim_ne : limReg ≠ rIdx)
    (hbase : ∀ st, LayoutRegs σ m n st → st.regs baseReg = baseAddr)
    (hpres_out : (ram[rOutCode ← #0; rPow ← #1; rCol ← #0; rRow ← rIdx * rT;
      while rCol < rT do [⟪innerBody⟫];
      rAddr ← baseReg + rIdx; *rAddr ← rOutCode; rIdx ← rIdx + rOne]).Preserves limReg)
    (hpres_in : innerBody.Preserves rT)
    (hfitBase : Fits w (baseAddr + N))
    (hfitNt : Fits w (N * blockSize σ m n))
    (hinner : ∀ (st : Data 38) (idx : ℕ),
      LayoutRegs σ m n st → (∀ a < baseAddr, st.mem a = x.mem a) → idx < N →
      ∀ (st' : Data 38) (k : ℕ),
        LayoutRegs σ m n st' → st'.mem = st.mem → st'.regs rIdx = idx →
        st'.regs rRow = idx * blockSize σ m n → st'.regs rPow = σ ^ k →
        st'.regs rOutCode = packRadix σ k (blockFn idx) →
        st'.regs rCol = k → k < blockSize σ m n →
        ∃ z, ExecWithin w innerBody st' z B ∧
          LayoutRegs σ m n z ∧ z.mem = st.mem ∧ z.regs rIdx = idx ∧
          z.regs rRow = idx * blockSize σ m n ∧ z.regs rPow = σ ^ (k + 1) ∧
          z.regs rOutCode = packRadix σ (k + 1) (blockFn idx) ∧ z.regs rCol = k + 1) :
    ∃ y, ExecWithin w
        (ram[ rIdx ← #0;
              while rIdx < limReg do [
                rOutCode ← #0;
                rPow ← #1;
                rCol ← #0;
                rRow ← rIdx * rT;
                while rCol < rT do [ ⟪innerBody⟫ ];
                rAddr ← baseReg + rIdx;
                *rAddr ← rOutCode;
                rIdx ← rIdx + rOne ] ]) x y
        (1 + (N * (blockSize σ m n * (B + 2) + 9 + 2) + 2)) ∧
      LayoutRegs σ m n y ∧
      (∀ a < baseAddr, y.mem a = x.mem a) ∧
      (∀ idx < N, y.mem (baseAddr + idx) = packRadix σ (blockSize σ m n) (blockFn idx)) := by
  let t := blockSize σ m n
  have hws := hw
  dsimp only [workspaceBound] at hws
  let Pinv (idx : ℕ) (st : Data 38) : Prop :=
    LayoutRegs σ m n st ∧
    (∀ a < baseAddr, st.mem a = x.mem a) ∧
    (∀ idx' < idx, st.mem (baseAddr + idx') = packRadix σ t (blockFn idx'))
  refine WP.exists_execWithin ?_
  wram_exec *
  refine WP.loop_count (N := N) (T := t * (B + 2) + 9) Pinv hpres_out
    (by wram_simp [hlim, hlim_ne]) (by wram_simp; exact Nat.zero_le _)
    ⟨by struct_frame hlay, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · intro idx hidx _ mem hidx_eq ⟨hslay, hslow, hsblk⟩
    wram_simp at hidx_eq hslow hsblk
    have : idx * t ≤ N * t := Nat.mul_le_mul_right t hidx.le
    let Pin (k : ℕ) (q : Data 38) : Prop :=
      LayoutRegs σ m n q ∧ q.mem = mem ∧ q.regs rIdx = idx ∧ q.regs rRow = idx * t ∧
      q.regs rPow = σ ^ k ∧ q.regs rOutCode = packRadix σ k (blockFn idx)
    wram_exec * [hslay.rt, hidx_eq]
    refine WP.loop_count (N := t) (T := B) Pin hpres_in (by wram_simp [hslay.rt]; rfl)
      (by wram_simp; exact Nat.zero_le _)
      ⟨by struct_frame hslay, by wram_simp, by wram_simp [hidx_eq], by wram_simp; rfl,
        by wram_simp [pow_zero], by wram_simp [packRadix, Finset.range_zero, Finset.sum_empty]⟩
      ?_ ?_
    · intro k hk _ _ hk_eq ⟨hqlay, hqmem, hqidx, hqrow, hqpow, hqout⟩
      wram_simp at hk_eq hqmem hqidx hqrow hqpow hqout
      obtain ⟨z, hez, h1, h2, h3, h4, h5, h6, h7⟩ :=
        hinner _ idx hslay (by wram_simp; exact hslow) hidx _ k hqlay
          (by wram_simp [hqmem]) hqidx hqrow hqpow hqout hk_eq hk
      exact WP.of_execWithin hez ⟨le_rfl, h7, h1, by wram_simp [h2], h3, h4, h5, h6⟩
    · intro _ _ _ ⟨hl2, hs2_mem, hs2_idx, _, _, hs2_out⟩
      wram_exec * [hbase _ hl2, hl2.one, hs2_idx, hs2_out]
      refine ⟨by wram_simp, by struct_frame hl2,
        fun a ha => by update_simp using (congrFun hs2_mem a).trans (hslow a ha),
        fun idx' hidx' => ?_⟩
      by_cases heq : idx' = idx
      · subst heq
        update_simp
      · update_simp using (congrFun hs2_mem _).trans (hsblk idx' (by omega))
  · intro _ _ _ ⟨hylay, hylow, hyblk⟩
    exact ⟨by wram_simp; dsimp only [t]; omega, hylay, hylow, hyblk⟩

private theorem exec_packUCode {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    {x : Data 38} (hlay : LayoutRegs I.sigma I.src.length I.tgt.length x)
    (hxmem : ∀ i (hi : i < I.src.length), x.mem (4 + i) = (I.src[i]'hi).val) :
    ∃ y, ExecWithin w packUCode x y (20 * I.src.length + 3) ∧
      LayoutRegs I.sigma I.src.length I.tgt.length y ∧
      (∀ a < baseUAddr I.sigma I.src.length I.tgt.length, y.mem a = x.mem a) ∧
      (∀ p < I.src.length / blockSize I.sigma I.src.length I.tgt.length,
        y.mem (baseUAddr I.sigma I.src.length I.tgt.length + p) = srcBlockCode I p) := by
  have hws : Fits w (workspaceBound I.sigma I.src.length I.tgt.length) := hw
  have hws' : Fits w (8 * (I.src.length + I.tgt.length) + 18 * I.sigma ^ 2 + 20) := hw
  set m := I.src.length
  set n := I.tgt.length
  let t := blockSize I.sigma m n
  let P := m / t
  have hσ : 1 ≤ I.sigma := I.sigma_pos
  have hfitPS : Fits w (I.sigma ^ t) := fits_pow_sigma hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  have : baseUAddr I.sigma m n + P ≤ workspaceBound I.sigma m n := baseUAddr_add_P_le hσ m n
  have : P * blockSize I.sigma m n ≤ m := Nat.div_mul_le_self m t
  obtain ⟨y, he, hylay, hylow, hyu⟩ :=
    exec_packBlocksCode (σ := I.sigma) (m := m) (n := n) (limReg := rP) (baseReg := rBaseU)
      (innerBody := packUInnerBody) (B := 7) (N := P) (baseAddr := baseUAddr I.sigma m n) hw
      (fun p r => if h : p * t + r < m then (I.src[p * t + r]'h).val else 0) hlay
      hlay.rp (by decide) (fun _ h => h.baseU) (by decide) (by decide) (by fits) (by fits)
      fun st p _ hslow hp q k hqlay hqmem hqidx hqrow hqpow hqout hk_eq hk => by
        change k < t at hk
        change q.regs rRow = p * t at hqrow
        have hpt_le : p * t + t ≤ m := by stride_omega
        have hlt_m : p * t + k < m := by omega
        have hread : q.mem (4 + (p * t + k)) =
            if h : p * t + k < m then (I.src[p * t + k]'h).val else 0 := by
          rw [hqmem, hslow _ (by wram_omega), hxmem (p * t + k) hlt_m, dite_eq_left hlt_m]
        obtain ⟨hfMul, hfAdd, hfPow⟩ := fits_packRadix_step hσ hfitPS
          (fun r => if h : p * t + r < m then (I.src[p * t + r]'h).val else 0)
          (fun r hr => by
            rw [dite_eq_left (by omega)]
            exact (I.src[p * t + r]'(by omega)).isLt) hk
        wram_exec * [packUInnerBody, hqlay.one, hqlay.rsig, hqlay.baseX, hqrow, hqpow, hqout, hk_eq,
          hread]
        exact ⟨by struct_frame hqlay,
          by wram_simp [hqmem], by wram_simp [hqidx], by wram_simp [hqrow, t],
          by wram_simp [pow_succ], by wram_simp [packRadix_step], by wram_simp⟩
  have hstep : 1 + (P * (t * (7 + 2) + 9 + 2) + 2) ≤ 20 * m + 3 := by
    have hPt : P * t ≤ m := Nat.div_mul_le_self m t
    have hP : P ≤ m := Nat.div_le_self m t
    nlinarith
  exact ⟨y, he.mono hstep, hylay, hylow, hyu⟩

private theorem exec_packVCode {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    {x : Data 38} (hlay : LayoutRegs I.sigma I.src.length I.tgt.length x)
    (hymem : ∀ j (hj : j < I.tgt.length), x.mem (4 + I.src.length + j) = (I.tgt[j]'hj).val) :
    ∃ y, ExecWithin w packVCode x y (10 * I.src.length + 31 * I.tgt.length + 23) ∧
      LayoutRegs I.sigma I.src.length I.tgt.length y ∧
      (∀ a < baseVAddr I.sigma I.src.length I.tgt.length, y.mem a = x.mem a) ∧
      (∀ q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
        y.mem (baseVAddr I.sigma I.src.length I.tgt.length + q) = tgtBlockCode I q) := by
  have hws : Fits w (workspaceBound I.sigma I.src.length I.tgt.length) := hw
  have hws' : Fits w (8 * (I.src.length + I.tgt.length) + 18 * I.sigma ^ 2 + 20) := hw
  set m := I.src.length
  set n := I.tgt.length
  let t := blockSize I.sigma m n
  let Q := colBlocks t n
  have hσ : 1 ≤ I.sigma := I.sigma_pos
  have hfitPS : Fits w (I.sigma ^ t) := fits_pow_sigma hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  have hfitQt : Fits w (Q * t) := fits_colBlocks_mul hw
  have : baseVAddr I.sigma m n + Q ≤ workspaceBound I.sigma m n := baseVAddr_add_Q_le hσ m n
  let blockFn (q c : ℕ) : ℕ := if h : q * t + c < n then (I.tgt[q * t + c]'h).val else 0
  obtain ⟨y, he, hylay, hylow, hyv⟩ :=
    exec_packBlocksCode (σ := I.sigma) (m := m) (n := n) (limReg := rQ) (baseReg := rBaseV)
      (innerBody := packVInnerBody) (B := 8) (N := Q) (baseAddr := baseVAddr I.sigma m n) hw blockFn
      hlay hlay.rq (by decide) (fun _ h => h.baseV) (by decide) (by decide) (by fits) hfitQt
      fun st q _ hslow hq st' k hqlay hqmem hqidx hqrow hqpow hqout hk_eq hk => by
        change k < t at hk
        change st'.regs rRow = q * t at hqrow
        have hqt_le : q * t + t ≤ Q * t := by stride_omega
        obtain ⟨hfMul, hfAdd, hfPow⟩ := fits_packRadix_step hσ hfitPS (blockFn q) (fun c _ => by
          dsimp only [blockFn]
          split_ifs with h
          · exact (I.tgt[q * t + c]'h).isLt
          · exact hσ) hk
        by_cases hlt_n : q * t + k < n
        · have hread : st'.mem (4 + m + (q * t + k)) = blockFn q k := by
            rw [hqmem, hslow _ (by wram_omega [Nat.zero_le (m / t)]), hymem (q * t + k) hlt_n]
            dsimp only [blockFn]
            rw [dite_eq_left hlt_n]
          wram_exec * [packVInnerBody, hqlay.one, hqlay.rn, hqlay.rsig, hqlay.baseY, hqrow, hqpow,
            hqout, hk_eq, hlt_n, hread]
          exact ⟨by struct_frame hqlay,
            by wram_simp [hqmem], by wram_simp [hqidx], by wram_simp [hqrow, t],
            by wram_simp [pow_succ], by wram_simp [packRadix_step], by wram_simp⟩
        · have hfk0 : blockFn q k = 0 := dite_eq_right hlt_n
          rw [hfk0] at hfAdd
          wram_exec * [packVInnerBody, hqlay.one, hqlay.rn, hqlay.rsig, hqrow, hqpow, hqout, hk_eq,
            hlt_n]
          refine ⟨by struct_frame hqlay,
            by wram_simp [hqmem], by wram_simp [hqidx], by wram_simp [hqrow, t],
            by wram_simp [pow_succ], ?_, by wram_simp⟩
          wram_simp
          rw [← packRadix_step, hfk0, zero_mul, add_zero]
  have hstep : 1 + (Q * (t * (8 + 2) + 9 + 2) + 2) ≤ 10 * m + 31 * n + 23 := by
    have h := colBlocks_loop_steps_le (σ := I.sigma) (m := m) (n := n) (a := 10) (b := 11)
    have heq : t * (8 + 2) + 9 + 2 = 10 * t + 11 := by ring
    dsimp only [Q, t] at heq ⊢
    rw [heq]
    exact h
  exact ⟨y, he.mono hstep, hylay, hylow, hyv⟩

private theorem exec_initHCode {σ m n w : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) {x : Data 38} (hlay : LayoutRegs σ m n x) :
    ∃ y, ExecWithin w initHCode x y (5 * n + 4) ∧
      LayoutRegs σ m n y ∧
      (∀ a < baseHAddr σ m n, y.mem a = x.mem a) ∧
      (∀ q < colBlocks (blockSize σ m n) n,
        y.mem (baseHAddr σ m n + q) = 3 ^ blockSize σ m n - 1) := by
  let t := blockSize σ m n
  let Q := colBlocks t n
  have ht_pos : 1 ≤ t := blockSize_pos σ m n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hσ hw
  have := baseHAddr_add_Q_le hσ m n
  let Pinv (q : ℕ) (st : Data 38) : Prop :=
    (∀ a < baseHAddr σ m n, st.mem a = x.mem a) ∧
    (∀ q' < q, st.mem (baseHAddr σ m n + q') = 3 ^ t - 1)
  refine WP.exists_execWithin ?_
  wram_exec * [initHCode, hlay.rp3, hlay.one]
  refine WP.loop_count (N := Q) (T := 3) Pinv (by decide) (by wram_simp [hlay.rq]; rfl)
    (by wram_simp; exact Nat.zero_le _)
    ⟨fun _ _ => rfl, fun _ hq => absurd hq (Nat.not_lt_zero _)⟩ ?_ ?_
  · intro q hq _ _ hq_eq ⟨hslow, hsh⟩
    wram_simp at hq_eq hslow hsh
    have : q + 1 ≤ colBlocks (blockSize σ m n) n := hq
    wram_exec * [initHBody, hlay.baseH, hlay.one, hq_eq]
    refine ⟨by wram_simp, fun a ha => by update_simp using hslow a ha, fun q' hq' => ?_⟩
    by_cases hqq : q' = q
    · subst hqq
      update_simp
    · update_simp using hsh q' (by omega)
  · intro _ _ _ ⟨hylow, hyh⟩
    have hQ : colBlocks (blockSize σ m n) n ≤ n := colBlocks_le ht_pos
    refine ⟨?_, by struct_frame hlay, hylow, hyh⟩
    wram_simp [Q, t]
    omega

/-! ### Phase 6: Four-Russians `P × Q` block lookup sweep -/

private theorem encodedBlock_eq_rowDiffs (I : FinAlphabetInstance) {p q : ℕ}
    (hp : p < I.src.length / blockSize I.sigma I.src.length I.tgt.length)
    (hq : q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length) :
    let σ := I.sigma
    let hσ := I.sigma_pos
    let t := blockSize σ I.src.length I.tgt.length
    let yPad := padTarget σ hσ t I.tgt
    let hInC := packRadix 3 t fun c =>
      if c < t then horizDiff I.src yPad (p * t) (q * t + c) else 0
    let vInC := packRadix 3 t fun r =>
      if r < t then vertDiff I.src yPad (p * t + r) (q * t) else 0
    encodedBlockHOut σ hσ t (srcBlockCode I p) (tgtBlockCode I q) hInC vInC =
      packRadix 3 t (fun c =>
        if c < t then horizDiff I.src yPad ((p + 1) * t) (q * t + c) else 0) ∧
    encodedBlockVOut σ hσ t (srcBlockCode I p) (tgtBlockCode I q) hInC vInC =
      packRadix 3 t (fun r =>
        if r < t then vertDiff I.src yPad (p * t + r) ((q + 1) * t) else 0) := by
  dsimp only
  set t := blockSize I.sigma I.src.length I.tgt.length
  set yPad := padTarget I.sigma I.sigma_pos t I.tgt
  have ht_pos : 1 ≤ t := blockSize_pos I.sigma I.src.length I.tgt.length
  have hpi : p * t + t ≤ I.src.length := by stride_omega
  have hqj : q * t + t ≤ yPad.length := by
    rw [length_padTarget I.sigma_pos ht_pos I.tgt]
    stride_omega
  have hu : ∀ r : Fin t,
      decodeSym I.sigma I.sigma_pos (srcBlockCode I p) r = I.src[p * t + r.val]'(by omega) := by
    intro r
    apply Fin.ext
    dsimp only [decodeSym, srcBlockCode]
    rw [decodeRadix_packRadix _ (fun i _ => by
      split_ifs with h
      · exact (I.src[p * t + i]'h).isLt
      · exact I.sigma_pos) r.isLt, dite_eq_left (by dsimp only [t] at hpi ⊢; omega)]
  have hv : ∀ c : Fin t,
      decodeSym I.sigma I.sigma_pos (tgtBlockCode I q) c = yPad[q * t + c.val]'(by omega) := by
    intro c
    apply Fin.ext
    dsimp only [decodeSym, tgtBlockCode]
    rw [decodeRadix_packRadix _ (fun i _ => by
      split_ifs with h
      · exact (I.tgt[q * t + i]'h).isLt
      · exact I.sigma_pos) c.isLt,
      padTarget_getElem I.sigma_pos I.tgt (by dsimp only [t, yPad] at hqj ⊢; omega)]
    by_cases hlt : q * t + c.val < I.tgt.length
    · rw [dite_eq_left hlt, dite_eq_left hlt]
    · rw [dite_eq_right hlt, dite_eq_right hlt]
  have hh : ∀ c : Fin t, decodeDiff (packRadix 3 t fun k =>
      if k < t then horizDiff I.src yPad (p * t) (q * t + k) else 0) c =
      horizDiff I.src yPad (p * t) (q * t + c.val) := by
    intro c
    dsimp only [decodeDiff]
    rw [decodeRadix_packRadix _ (fun k hk => by
      rw [ite_eq_left hk]; have := horizDiff_le_two I.src yPad (p * t) (q * t + k); omega) c.isLt,
      ite_eq_left c.isLt]
  have hvi : ∀ r : Fin t, decodeDiff (packRadix 3 t fun k =>
      if k < t then vertDiff I.src yPad (p * t + k) (q * t) else 0) r =
      vertDiff I.src yPad (p * t + r.val) (q * t) := by
    intro r
    dsimp only [decodeDiff]
    rw [decodeRadix_packRadix _ (fun k hk => by
      rw [ite_eq_left hk]; have := vertDiff_le_two I.src yPad (p * t + k) (q * t); omega) r.isLt,
      ite_eq_left r.isLt]
  obtain ⟨hH, hV⟩ := blockTransition_eq_diffs (x := I.src) (y := yPad) hpi hqj _ _ hu hv _ _ hh hvi
  refine ⟨?_, ?_⟩
  · dsimp only [encodedBlockHOut]
    change (∑ c ∈ Finset.range t, _) = (∑ c ∈ Finset.range t, _)
    refine Finset.sum_congr rfl fun c hc => ?_
    have hct : c < t := Finset.mem_range.mp hc
    dsimp only
    rw [dite_eq_left hct, ite_eq_left hct, hH ⟨c, hct⟩, show p * t + t = (p + 1) * t by ring]
  · dsimp only [encodedBlockVOut]
    change (∑ r ∈ Finset.range t, _) = (∑ r ∈ Finset.range t, _)
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrt : r < t := Finset.mem_range.mp hr
    dsimp only
    rw [dite_eq_left hrt, ite_eq_left hrt, hV ⟨r, hrt⟩, show q * t + t = (q + 1) * t by ring]

private def tileHCode (I : FinAlphabetInstance) (p q : ℕ) : ℕ :=
  let t := blockSize I.sigma I.src.length I.tgt.length
  let yPad := padTarget I.sigma I.sigma_pos t I.tgt
  packRadix 3 t fun c => if c < t then horizDiff I.src yPad (p * t) (q * t + c) else 0

private def tileVCode (I : FinAlphabetInstance) (p q : ℕ) : ℕ :=
  let t := blockSize I.sigma I.src.length I.tgt.length
  let yPad := padTarget I.sigma I.sigma_pos t I.tgt
  packRadix 3 t fun r => if r < t then vertDiff I.src yPad (p * t + r) (q * t) else 0

private theorem exec_tileInnerBody {w p q : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    (hp : p < I.src.length / blockSize I.sigma I.src.length I.tgt.length)
    (hq : q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length)
    {x st' : Data 38} (hqlay : LayoutRegs I.sigma I.src.length I.tgt.length st')
    (hqU : st'.regs rRemU = srcBlockCode I p)
    (hqVIn : st'.regs rRemVIn = tileVCode I p q)
    (hq_eq : st'.regs rRow = q)
    (htab : ∀ uC vC hInC vInC,
      uC < I.sigma ^ blockSize I.sigma I.src.length I.tgt.length →
      vC < I.sigma ^ blockSize I.sigma I.src.length I.tgt.length →
      hInC < 3 ^ blockSize I.sigma I.src.length I.tgt.length →
      vInC < 3 ^ blockSize I.sigma I.src.length I.tgt.length →
      x.mem (baseTHAddr I.sigma I.src.length I.tgt.length +
          flatBlockIdx I.sigma (blockSize I.sigma I.src.length I.tgt.length) uC vC hInC vInC) =
        encodedBlockHOut I.sigma I.sigma_pos (blockSize I.sigma I.src.length I.tgt.length)
          uC vC hInC vInC ∧
      x.mem (baseTVAddr I.sigma I.src.length I.tgt.length +
          flatBlockIdx I.sigma (blockSize I.sigma I.src.length I.tgt.length) uC vC hInC vInC) =
        encodedBlockVOut I.sigma I.sigma_pos (blockSize I.sigma I.src.length I.tgt.length)
          uC vC hInC vInC)
    (hv : ∀ q' < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
      x.mem (baseVAddr I.sigma I.src.length I.tgt.length + q') = tgtBlockCode I q')
    (hqlow : ∀ a < baseHAddr I.sigma I.src.length I.tgt.length, st'.mem a = x.mem a)
    (hqH : ∀ q' < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
      st'.mem (baseHAddr I.sigma I.src.length I.tgt.length + q') =
        if q' < q then tileHCode I (p + 1) q' else tileHCode I p q') :
    let σ := I.sigma
    let m := I.src.length
    let n := I.tgt.length
    let t := blockSize σ m n
    let Q := colBlocks t n
    ∃ z, ExecWithin w tileInnerBody st' z 17 ∧
      z.regs rRemVIn = tileVCode I p (q + 1) ∧
      (∀ a < baseHAddr σ m n, z.mem a = x.mem a) ∧
      (∀ q' < Q, z.mem (baseHAddr σ m n + q') =
        if q' < q + 1 then tileHCode I (p + 1) q' else tileHCode I p q') ∧
      z.regs rRow = q + 1 := by
  set m := I.src.length
  set n := I.tgt.length
  set t := blockSize I.sigma m n
  set Q := colBlocks t n
  set S := tableSize I.sigma m n
  have hfitS : Fits w S := fits_tableSize I.sigma_pos hw
  have hws := hw
  dsimp only [FinAlphabetInstance.FitsWidth] at hws
  have := baseTHAddr_add_S_le I.sigma_pos m n
  have := baseTVAddr_add_S_le I.sigma_pos m n
  have := baseVAddr_add_Q_le I.sigma_pos m n
  have := baseHAddr_add_Q_le I.sigma_pos m n
  have hhCode_lt : tileHCode I p q < 3 ^ t :=
    packRadix_lt _ fun c hc => by
      rw [ite_eq_left hc]
      have := horizDiff_le_two I.src (padTarget I.sigma I.sigma_pos t I.tgt) (p * t) (q * t + c)
      dsimp only [t, m, n] at this ⊢
      omega
  have hvCode_lt : tileVCode I p q < 3 ^ t :=
    packRadix_lt _ fun r hr => by
      rw [ite_eq_left hr]
      have := vertDiff_le_two I.src (padTarget I.sigma I.sigma_pos t I.tgt) (p * t + r) (q * t)
      dsimp only [t, m, n] at this ⊢
      omega
  have hreadV : st'.mem (baseVAddr I.sigma m n + q) = tgtBlockCode I q := by
    rw [hqlow _ (by wram_omega)]
    exact hv q hq
  have hreadH : st'.mem (baseHAddr I.sigma m n + q) = tileHCode I p q := by
    simpa only [Nat.lt_irrefl, ↓reduceIte] using hqH q hq
  let fidx := flatBlockIdx I.sigma t (srcBlockCode I p) (tgtBlockCode I q)
    (tileHCode I p q) (tileVCode I p q)
  have hfidx_lt : fidx < S :=
    flatBlockIdx_lt (srcBlockCode_lt I p) (tgtBlockCode_lt I q) hhCode_lt hvCode_lt
  have hreadTab := htab (srcBlockCode I p) (tgtBlockCode I q) (tileHCode I p q) (tileVCode I p q)
    (srcBlockCode_lt I p) (tgtBlockCode_lt I q) hhCode_lt hvCode_lt
  have hreadTH : st'.mem (baseTHAddr I.sigma m n + fidx) = tileHCode I (p + 1) q := by
    rw [hqlow _ (by wram_omega), hreadTab.1]
    exact (encodedBlock_eq_rowDiffs I hp hq).1
  have hreadTV : st'.mem (baseTVAddr I.sigma m n + fidx) = tileVCode I p (q + 1) := by
    rw [hqlow _ (by wram_omega), hreadTab.2]
    exact (encodedBlock_eq_rowDiffs I hp hq).2
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := flatBlockIdx_prefix_le I.sigma t (srcBlockCode I p)
    (tgtBlockCode I q) (tileHCode I p q) (tileVCode I p q)
  have hfidx_eq :
      ((srcBlockCode I p * I.sigma ^ blockSize I.sigma m n + tgtBlockCode I q) *
        3 ^ blockSize I.sigma m n + tileHCode I p q) *
        3 ^ blockSize I.sigma m n + tileVCode I p q = fidx := rfl
  wram_exec * [tileInnerBody, hqlay.one, hqlay.rp3, hqlay.rps, hqlay.baseV, hqlay.baseH,
    hqlay.baseTH, hqlay.baseTV, hqU, hqVIn, hq_eq, hreadV, hreadH, hfidx_eq, hreadTH, hreadTV]
  refine ⟨by wram_simp, fun a ha => ?_, fun q' hq' => ?_, by wram_simp⟩
  · wram_simp [Data.write_mem]
    update_simp
    exact hqlow a ha
  · wram_simp [Data.write_mem]
    by_cases hqq : q' = q
    · subst hqq; update_simp
    · update_simp
      rw [hqH q' hq']
      by_cases hlt : q' < q
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]

private theorem exec_tileInnerLoop {w p : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    (hp : p < I.src.length / blockSize I.sigma I.src.length I.tgt.length)
    {x st : Data 38} (hslay : LayoutRegs I.sigma I.src.length I.tgt.length st)
    (hp_eq : st.regs rIdx = p)
    (htab : ∀ uC vC hInC vInC,
      uC < I.sigma ^ blockSize I.sigma I.src.length I.tgt.length →
      vC < I.sigma ^ blockSize I.sigma I.src.length I.tgt.length →
      hInC < 3 ^ blockSize I.sigma I.src.length I.tgt.length →
      vInC < 3 ^ blockSize I.sigma I.src.length I.tgt.length →
      x.mem (baseTHAddr I.sigma I.src.length I.tgt.length +
          flatBlockIdx I.sigma (blockSize I.sigma I.src.length I.tgt.length) uC vC hInC vInC) =
        encodedBlockHOut I.sigma I.sigma_pos (blockSize I.sigma I.src.length I.tgt.length)
          uC vC hInC vInC ∧
      x.mem (baseTVAddr I.sigma I.src.length I.tgt.length +
          flatBlockIdx I.sigma (blockSize I.sigma I.src.length I.tgt.length) uC vC hInC vInC) =
        encodedBlockVOut I.sigma I.sigma_pos (blockSize I.sigma I.src.length I.tgt.length)
          uC vC hInC vInC)
    (hu : ∀ p' < I.src.length / blockSize I.sigma I.src.length I.tgt.length,
      x.mem (baseUAddr I.sigma I.src.length I.tgt.length + p') = srcBlockCode I p')
    (hv : ∀ q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
      x.mem (baseVAddr I.sigma I.src.length I.tgt.length + q) = tgtBlockCode I q)
    (hslow : ∀ a < baseHAddr I.sigma I.src.length I.tgt.length, st.mem a = x.mem a)
    (hsh : ∀ q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
      st.mem (baseHAddr I.sigma I.src.length I.tgt.length + q) = tileHCode I p q) :
    let σ := I.sigma
    let m := I.src.length
    let n := I.tgt.length
    let t := blockSize σ m n
    let Q := colBlocks t n
    ∃ y, ExecWithin w tileOuterBody st y (19 * Q + 7) ∧
      y.regs rIdx = p + 1 ∧
      (∀ a < baseHAddr σ m n, y.mem a = x.mem a) ∧
      (∀ q < Q, y.mem (baseHAddr σ m n + q) = tileHCode I (p + 1) q) := by
  set m := I.src.length
  set n := I.tgt.length
  set t := blockSize I.sigma m n
  set P := m / t
  set Q := colBlocks t n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three I.sigma_pos hw
  have hws := hw
  dsimp only [FinAlphabetInstance.FitsWidth] at hws
  have := baseUAddr_add_P_le I.sigma_pos m n
  have hreadU : st.mem (baseUAddr I.sigma m n + p) = srcBlockCode I p := by
    rw [hslow _ (by wram_omega)]
    exact hu p hp
  have hv0_eq : 3 ^ t - 1 = tileVCode I p 0 := by
    dsimp only [tileVCode]
    rw [← packRadix_allTwos t]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrt : r < t := Finset.mem_range.mp hr
    dsimp only
    rw [ite_eq_left hrt, zero_mul]
    have hlt_m : p * t + r < m := by stride_omega
    rw [vertDiff_zero_right hlt_m]
  let Pin (q : ℕ) (st' : Data 38) : Prop :=
    st'.regs rRemVIn = tileVCode I p q ∧
    (∀ a < baseHAddr I.sigma m n, st'.mem a = x.mem a) ∧
    (∀ q' < Q, st'.mem (baseHAddr I.sigma m n + q') =
      if q' < q then tileHCode I (p + 1) q' else tileHCode I p q')
  refine WP.exists_execWithin ?_
  wram_exec * [tileOuterBody, hslay.baseU, hslay.rp3, hslay.one, hp_eq, hreadU]
  refine WP.loop_count (N := Q) (T := 17) Pin (by decide) (by wram_simp [hslay.rq, Q, t])
    (by wram_simp [Nat.zero_le])
    ⟨by
      wram_simp
      exact hv0_eq, hslow,
      fun q' hq' => by wram_simp [Nat.not_lt_zero, hsh q' hq']⟩ ?_ ?_
  · intro q hq _ _ hq_eq ⟨hqVIn, hqlow, hqH⟩
    wram_simp at hq_eq hqVIn hqlow hqH
    wram_call (exec_tileInnerBody I hw hp hq (by struct_frame hslay) (by wram_simp)
        (by wram_simp [hqVIn]) (by wram_simp [hq_eq]) htab hv
        (by update_simp using hqlow) (by update_simp using hqH))
      framed with v₁ m₁ ⟨hv₁, hlow₁, hH₁, hq₁⟩
    exact ⟨by wram_simp [hq₁], by wram_simp [hv₁], by update_simp using hlow₁,
      by update_simp using hH₁⟩
  · intro _ _ _ ⟨_, hs2_low, hs2_H⟩
    wram_simp at hs2_low hs2_H
    wram_exec * [hslay.one, hp_eq]
    refine ⟨?_, by wram_simp, fun a ha => by wram_simp [hs2_low a ha], fun q' hq' => ?_⟩
    · wram_simp
      linarith
    · wram_simp
      dsimp only [Q, t] at hs2_H
      simpa only [hq', ↓reduceIte] using hs2_H q' hq'

private theorem exec_tileBlocksCode {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    {x : Data 38} (hlay : LayoutRegs I.sigma I.src.length I.tgt.length x)
    (htab : ∀ uC vC hInC vInC,
      uC < I.sigma ^ blockSize I.sigma I.src.length I.tgt.length →
      vC < I.sigma ^ blockSize I.sigma I.src.length I.tgt.length →
      hInC < 3 ^ blockSize I.sigma I.src.length I.tgt.length →
      vInC < 3 ^ blockSize I.sigma I.src.length I.tgt.length →
      x.mem (baseTHAddr I.sigma I.src.length I.tgt.length +
          flatBlockIdx I.sigma (blockSize I.sigma I.src.length I.tgt.length) uC vC hInC vInC) =
        encodedBlockHOut I.sigma I.sigma_pos (blockSize I.sigma I.src.length I.tgt.length)
          uC vC hInC vInC ∧
      x.mem (baseTVAddr I.sigma I.src.length I.tgt.length +
          flatBlockIdx I.sigma (blockSize I.sigma I.src.length I.tgt.length) uC vC hInC vInC) =
        encodedBlockVOut I.sigma I.sigma_pos (blockSize I.sigma I.src.length I.tgt.length)
          uC vC hInC vInC)
    (hu : ∀ p < I.src.length / blockSize I.sigma I.src.length I.tgt.length,
      x.mem (baseUAddr I.sigma I.src.length I.tgt.length + p) = srcBlockCode I p)
    (hv : ∀ q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
      x.mem (baseVAddr I.sigma I.src.length I.tgt.length + q) = tgtBlockCode I q)
    (hh0 : ∀ q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
      x.mem (baseHAddr I.sigma I.src.length I.tgt.length + q) =
        3 ^ blockSize I.sigma I.src.length I.tgt.length - 1) :
    ∃ y, ExecWithin w tileBlocksCode x y
        (19 * (I.src.length / blockSize I.sigma I.src.length I.tgt.length) *
          colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length +
          9 * I.src.length + 3) ∧
      LayoutRegs I.sigma I.src.length I.tgt.length y ∧
      (∀ a < baseHAddr I.sigma I.src.length I.tgt.length, y.mem a = x.mem a) ∧
      (∀ q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
        y.mem (baseHAddr I.sigma I.src.length I.tgt.length + q) =
          packRadix 3 (blockSize I.sigma I.src.length I.tgt.length) fun c =>
            if c < blockSize I.sigma I.src.length I.tgt.length then
              horizDiff I.src (padTarget I.sigma I.sigma_pos
                (blockSize I.sigma I.src.length I.tgt.length) I.tgt)
                (I.src.length / blockSize I.sigma I.src.length I.tgt.length *
                  blockSize I.sigma I.src.length I.tgt.length)
                (q * blockSize I.sigma I.src.length I.tgt.length + c)
            else 0) := by
  let σ := I.sigma
  let m := I.src.length
  let n := I.tgt.length
  let t := blockSize σ m n
  let P := m / t
  let Q := colBlocks t n
  let yPad := padTarget σ I.sigma_pos t I.tgt
  have ht_pos : 1 ≤ t := blockSize_pos σ m n
  let Pinv (p : ℕ) (st : Data 38) : Prop :=
    (∀ a < baseHAddr σ m n, st.mem a = x.mem a) ∧
    (∀ q < Q, st.mem (baseHAddr σ m n + q) = tileHCode I p q)
  refine WP.exists_execWithin ?_
  wram_exec * [tileBlocksCode]
  refine WP.loop_count (N := P) (T := 19 * Q + 7) Pinv (by decide)
    (by wram_simp [hlay.rp, P, t, σ, m, n])
    (by wram_simp [Nat.zero_le])
    ⟨fun _ _ => rfl, fun q hq => by
      wram_simp [tileHCode]
      rw [hh0 q hq, ← packRadix_allTwos t]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hct : c < t := Finset.mem_range.mp hc
      dsimp only
      rw [ite_eq_left hct, zero_mul]
      have hlt_y : q * t + c < yPad.length := by
        rw [length_padTarget I.sigma_pos ht_pos I.tgt]
        stride_omega
      rw [horizDiff_zero_left hlt_y]⟩ ?_ ?_
  · intro p hp _ _ hp_eq ⟨hslow, hsh⟩
    wram_simp at hp_eq hslow hsh
    wram_call (exec_tileInnerLoop I hw hp (by struct_frame hlay) (by wram_simp [hp_eq]) htab hu hv
        (by update_simp using hslow) (by update_simp using hsh))
      framed with v₁ m₁ ⟨hp₁, hlow₁, hH₁⟩
    exact ⟨le_rfl, by wram_simp [hp₁], by update_simp using hlow₁, by update_simp using hH₁⟩
  · intro _ _ _ ⟨hylow, hyH⟩
    have hstep : 1 + (P * (19 * Q + 7 + 2) + 2) ≤ 19 * P * Q + 9 * m + 3 := by
      have hP : P ≤ m := Nat.div_le_self m t
      nlinarith
    refine ⟨?_, by struct_frame hlay, hylow, hyH⟩
    wram_simp
    change P * (19 * Q + 7 + 2) ≤ 19 * P * Q + 9 * m
    linarith [hstep]

/-! ### Phases 7–8: Unpacking `H`, remainder rows, and final sum into `R[0]` -/

private theorem exec_unpackHCode {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    {x : Data 38} (hlay : LayoutRegs I.sigma I.src.length I.tgt.length x)
    (hh : ∀ q < colBlocks (blockSize I.sigma I.src.length I.tgt.length) I.tgt.length,
      x.mem (baseHAddr I.sigma I.src.length I.tgt.length + q) =
        packRadix 3 (blockSize I.sigma I.src.length I.tgt.length) fun c =>
          if c < blockSize I.sigma I.src.length I.tgt.length then
            horizDiff I.src (padTarget I.sigma I.sigma_pos
              (blockSize I.sigma I.src.length I.tgt.length) I.tgt)
              (I.src.length / blockSize I.sigma I.src.length I.tgt.length *
                blockSize I.sigma I.src.length I.tgt.length)
              (q * blockSize I.sigma I.src.length I.tgt.length + c)
          else 0) :
    ∃ y, ExecWithin w unpackHCode x y (8 * I.src.length + 25 * I.tgt.length + 19) ∧
      LayoutRegs I.sigma I.src.length I.tgt.length y ∧
      (∀ a < baseHRowAddr I.sigma I.src.length I.tgt.length, y.mem a = x.mem a) ∧
      (∀ j < I.tgt.length, y.mem (baseHRowAddr I.sigma I.src.length I.tgt.length + j) =
        horizDiff I.src I.tgt
          (I.src.length / blockSize I.sigma I.src.length I.tgt.length *
            blockSize I.sigma I.src.length I.tgt.length) j) := by
  have hws : Fits w (workspaceBound I.sigma I.src.length I.tgt.length) := hw
  have hws' : Fits w (8 * (I.src.length + I.tgt.length) + 18 * I.sigma ^ 2 + 20) := hw
  have hσ := I.sigma_pos
  set m := I.src.length
  set n := I.tgt.length
  let t := blockSize I.sigma m n
  let P := m / t
  let Q := colBlocks t n
  let yPad := padTarget I.sigma hσ t I.tgt
  have ht_pos : 1 ≤ t := blockSize_pos I.sigma m n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  have hfitQt : Fits w (Q * t) := fits_colBlocks_mul hw
  have := baseHAddr_add_Q_le hσ m n
  have := baseHRowAddr_add_Qt_le hσ m n
  let hCode (q : ℕ) : ℕ :=
    packRadix 3 t fun c => if c < t then horizDiff I.src yPad (P * t) (q * t + c) else 0
  have hhCode_lt (q : ℕ) : hCode q < 3 ^ t :=
    packRadix_lt _ fun c hc => by
      rw [ite_eq_left hc]
      have := horizDiff_le_two I.src yPad (P * t) (q * t + c)
      omega
  let Pinv (q : ℕ) (st : Data 38) : Prop :=
    (∀ a < baseHRowAddr I.sigma m n, st.mem a = x.mem a) ∧
    (∀ j < q * t, st.mem (baseHRowAddr I.sigma m n + j) = horizDiff I.src yPad (P * t) j)
  refine WP.exists_execWithin ?_
  wram_exec * [unpackHCode]
  refine WP.loop_count (N := Q) (T := 8 * t + 7) Pinv (by decide) (by wram_simp [hlay.rq, Q, t])
    (by wram_simp [Nat.zero_le])
    ⟨fun _ _ => rfl, fun _ hj => by simp at hj⟩ ?_ ?_
  · intro q hq _ mem hq_eq ⟨hslow, hsrow⟩
    wram_simp at hq_eq hslow hsrow
    have hqt_le : q * t + t ≤ Q * t := by stride_omega
    have hreadH : mem (baseHAddr I.sigma m n + q) = hCode q := by
      rw [hslow _ (by wram_omega)]
      exact hh q hq
    let Pin (k : ℕ) (st' : Data 38) : Prop :=
      st'.regs rRemV = hCode q / 3 ^ k ∧
      (∀ a < baseHRowAddr I.sigma m n, st'.mem a = x.mem a) ∧
      (∀ j < q * t + k, st'.mem (baseHRowAddr I.sigma m n + j) = horizDiff I.src yPad (P * t) j)
    wram_exec * [unpackHBody, hlay.baseH, hlay.rt, hq_eq, hreadH]
    refine WP.loop_count (N := t) (T := 6) Pin (by decide) (by wram_simp [hlay.rt, t])
      (by wram_simp [Nat.zero_le])
      ⟨by wram_simp [pow_zero, Nat.div_one], fun a ha => by wram_simp [hslow a ha],
        fun j hj => by
          wram_simp [Nat.add_zero] at hj ⊢
          exact hsrow j hj⟩ ?_ ?_
    · intro k hk _ _ hk_eq ⟨hqrem, hqlow, hqmem⟩
      wram_simp at hk_eq hqrem hqlow hqmem
      have hdigit : hCode q / 3 ^ k % 3 = horizDiff I.src yPad (P * t) (q * t + k) := by
        change decodeRadix 3 k (hCode q) = _
        dsimp only [hCode]
        rw [decodeRadix_packRadix _ (fun c hc => by
          rw [ite_eq_left hc]
          have := horizDiff_le_two I.src yPad (P * t) (q * t + c)
          omega) hk, ite_eq_left hk]
      have : hCode q / 3 ^ k / 3 ≤ hCode q := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
      have := hhCode_lt q
      wram_exec * [unpackHInnerBody, hlay.one, hlay.three, hlay.baseHRow, hqrem, hk_eq]
      refine ⟨by wram_simp, by wram_simp [div_pow_div], fun a ha => ?_, fun j hj => ?_⟩
      · wram_simp [Data.write_mem]
        update_simp
        exact hqlow a ha
      · wram_simp [Data.write_mem]
        by_cases hje : j = q * t + k
        · subst hje
          update_simp
          exact hdigit
        · update_simp
          exact hqmem j (by omega)
    · intro _ _ _ ⟨_, hs2_low, hs2_mem⟩
      wram_simp at hs2_low hs2_mem
      have : q + 1 ≤ colBlocks (blockSize I.sigma m n) n := hq
      wram_exec * [hlay.one, hq_eq]
      exact ⟨by wram_simp, fun a ha => by wram_simp [hs2_low a ha],
        fun j hj => by wram_simp [hs2_mem j (by nlinarith)]⟩
  · intro _ _ _ ⟨hylow, hyrow⟩
    have hstep : 1 + (Q * (8 * t + 7 + 2) + 2) ≤ 8 * m + 25 * n + 19 :=
      colBlocks_loop_steps_le (σ := I.sigma) (m := m) (n := n) (a := 8) (b := 9)
    refine ⟨?_, by struct_frame hlay, hylow, fun j hj => ?_⟩
    · wram_simp
      linarith [hstep]
    · rw [hyrow j (lt_of_lt_of_le hj (le_colBlocks_mul ht_pos))]
      exact horizDiff_padTarget hσ I.src I.tgt hj

private theorem exec_remOuterBody {w i : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    (hi : i < I.src.length) {x st : Data 38}
    (hslay : LayoutRegs I.sigma I.src.length I.tgt.length st) (hi_eq : st.regs rIdx = i)
    (hxmem : ∀ i' (hi' : i' < I.src.length), x.mem (4 + i') = (I.src[i']'hi').val)
    (hymem : ∀ j (hj : j < I.tgt.length), x.mem (4 + I.src.length + j) = (I.tgt[j]'hj).val)
    (hslow : ∀ a < baseHRowAddr I.sigma I.src.length I.tgt.length, st.mem a = x.mem a)
    (hsrow : ∀ j < I.tgt.length, st.mem (baseHRowAddr I.sigma I.src.length I.tgt.length + j) =
      horizDiff I.src I.tgt i j) :
    ∃ y, ExecWithin w remOuterBody st y (21 * I.tgt.length + 7) ∧
      y.regs rIdx = i + 1 ∧
      (∀ a < baseHRowAddr I.sigma I.src.length I.tgt.length, y.mem a = x.mem a) ∧
      (∀ j < I.tgt.length, y.mem (baseHRowAddr I.sigma I.src.length I.tgt.length + j) =
        horizDiff I.src I.tgt (i + 1) j) := by
  have hws : Fits w (workspaceBound I.sigma I.src.length I.tgt.length) := hw
  have hws' : Fits w (8 * (I.src.length + I.tgt.length) + 18 * I.sigma ^ 2 + 20) := hw
  set m := I.src.length
  set n := I.tgt.length
  let t := blockSize I.sigma m n
  let Q := colBlocks t n
  have hn_le_Qt : n ≤ Q * t := le_colBlocks_mul (blockSize_pos I.sigma m n)
  have := baseHRowAddr_add_Qt_le I.sigma_pos m n
  have hreadX : st.mem (4 + i) = (I.src[i]'hi).val := by
    rw [hslow _ (by wram_omega [Nat.zero_le (m / t)])]
    exact hxmem i hi
  let Pin (j : ℕ) (st' : Data 38) : Prop :=
    st'.regs rVCur = vertDiff I.src I.tgt i j ∧
    (∀ a < baseHRowAddr I.sigma m n, st'.mem a = x.mem a) ∧
    (∀ j' < n, st'.mem (baseHRowAddr I.sigma m n + j') =
      if j' < j then horizDiff I.src I.tgt (i + 1) j' else horizDiff I.src I.tgt i j')
  refine WP.exists_execWithin ?_
  wram_exec * [remOuterBody, hslay.baseX, hi_eq, hreadX]
  refine WP.loop_count (N := n) (T := 19) Pin (by decide) (by wram_simp [hslay.rn])
    (by wram_simp [Nat.zero_le])
    ⟨by wram_simp [vertDiff_zero_right hi], hslow,
      fun j' hj' => by wram_simp [Nat.not_lt_zero, hsrow j' hj']⟩ ?_ ?_
  · intro j hj _ mem hj_eq ⟨hqV, hqlow, hqrow⟩
    wram_simp at hj_eq hqV hqlow hqrow
    have hreadY : mem (4 + m + j) = (I.tgt[j]'hj).val := by
      rw [hqlow _ (by wram_omega [Nat.zero_le (m / t)])]
      exact hymem j hj
    have hreadH : mem (baseHRowAddr I.sigma m n + j) = horizDiff I.src I.tgt i j := by
      simpa only [Nat.lt_irrefl, ↓reduceIte] using hqrow j hj
    wram_exec * [remInnerBody, hslay.baseY, hslay.baseHRow, hj_eq, hreadY, hreadH]
    wram_call (exec_cellStepCode (w := w) (by wram_simp [hslay.zero]) (by wram_simp [hslay.two])
        (by fits)) framed with v₁ m₁ ⟨hm₁, hv₁⟩
    wram_simp [hqV, hreadH] at hm₁ hv₁
    wram_exec * [hslay.one, hj_eq]
    have hdec : decide ((I.src[i]'hi).val = (I.tgt[j]'hj).val) =
        decide (I.src[i]'hi = I.tgt[j]'hj) :=
      decide_eq_decide.mpr Fin.ext_iff.symm
    refine ⟨by wram_simp, ?_, fun a ha => ?_, fun j' hj' => ?_⟩
    · wram_simp [hv₁, hdec]
      exact (vertDiff_succ_eq hi hj).symm
    · wram_simp [hm₁]
      update_simp
      exact hqlow a ha
    · wram_simp [hm₁, hdec]
      by_cases hjj : j' = j
      · subst hjj
        update_simp
        exact (horizDiff_succ_eq hi hj).symm
      · update_simp
        rw [hqrow j' hj']
        by_cases hlt : j' < j
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  · intro _ _ _ ⟨_, hs2_low, hs2_row⟩
    wram_simp at hs2_low hs2_row
    wram_exec * [hslay.one, hi_eq]
    exact ⟨by wram_simp, fun a ha => by wram_simp [hs2_low a ha], fun j' hj' => by
      wram_simp
      simpa only [n, hj', ↓reduceIte] using hs2_row j' hj'⟩

private theorem exec_remainderAndSumCode {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    {x : Data 38} (hlay : LayoutRegs I.sigma I.src.length I.tgt.length x)
    (hxmem : ∀ i (hi : i < I.src.length), x.mem (4 + i) = (I.src[i]'hi).val)
    (hymem : ∀ j (hj : j < I.tgt.length), x.mem (4 + I.src.length + j) = (I.tgt[j]'hj).val)
    (hrow0 : ∀ j < I.tgt.length, x.mem (baseHRowAddr I.sigma I.src.length I.tgt.length + j) =
      horizDiff I.src I.tgt
        (I.src.length / blockSize I.sigma I.src.length I.tgt.length *
          blockSize I.sigma I.src.length I.tgt.length) j) :
    ∃ y, ExecWithin w remainderAndSumCode x y
        (21 * blockSize I.sigma I.src.length I.tgt.length * I.tgt.length +
          9 * I.src.length + 15 * I.tgt.length + 28) ∧
      y.regs regAns = editDist Costs.unit I.src I.tgt := by
  have hws : Fits w (workspaceBound I.sigma I.src.length I.tgt.length) := hw
  have hws' : Fits w (8 * (I.src.length + I.tgt.length) + 18 * I.sigma ^ 2 + 20) := hw
  set m := I.src.length
  set n := I.tgt.length
  let t := blockSize I.sigma m n
  let P := m / t
  let Q := colBlocks t n
  have ht_pos : 1 ≤ t := blockSize_pos I.sigma m n
  have hPt_le : P * t ≤ m := Nat.div_mul_le_self m t
  have hrem_lt : m - P * t < t := by stride_omega
  have hn_le_Qt : n ≤ Q * t := le_colBlocks_mul ht_pos
  have := baseHRowAddr_add_Qt_le I.sigma_pos m n
  let Pout (i : ℕ) (st : Data 38) : Prop :=
    (∀ a < baseHRowAddr I.sigma m n, st.mem a = x.mem a) ∧
    (∀ j < n, st.mem (baseHRowAddr I.sigma m n + j) = horizDiff I.src I.tgt i j)
  refine WP.exists_execWithin ?_
  wram_exec * [remainderAndSumCode, hlay.rp, hlay.rt]
  refine WP.loop_count (N := m) (T := 21 * n + 7) Pout (by decide) (by wram_simp [hlay.rm])
    (by
      wram_simp
      exact hPt_le)
    ⟨fun _ _ => rfl, fun j hj => by wram_simp [hrow0 j hj]⟩ ?_ ?_
  · intro i hi _ _ hi_eq ⟨hslow, hsrow⟩
    wram_simp at hi_eq hslow hsrow
    wram_call (exec_remOuterBody I hw hi (by struct_frame hlay) (by wram_simp [hi_eq])
        hxmem hymem (by update_simp using hslow) (by update_simp using hsrow))
      framed with v₁ m₁ ⟨hi₁, hlow₁, hrow₁⟩
    exact ⟨le_rfl, by wram_simp [hi₁], by update_simp using hlow₁, by update_simp using hrow₁⟩
  · intro _ m₁ _ ⟨_, hx1_row⟩
    wram_simp at hx1_row
    wram_exec * [hlay.rm]
    let Psum (k : ℕ) (st : Data 38) : Prop :=
      st.mem = m₁ ∧ st.regs rOutCode = m + ∑ j ∈ Finset.range k, horizDiff I.src I.tgt m j
    refine WP.loop_count (N := n) (T := 4) Psum (by decide) (by wram_simp [hlay.rn])
      (by wram_simp [Nat.zero_le])
      ⟨by wram_simp, by wram_simp [Finset.range_zero, Finset.sum_empty, Nat.add_zero]⟩ ?_ ?_
    · intro k hk _ _ hk_eq ⟨hsmem, hsout⟩
      wram_simp at hk_eq hsmem hsout
      have hread : m₁ (baseHRowAddr I.sigma m n + k) = horizDiff I.src I.tgt m k := hx1_row k hk
      have hsum_le : ∑ j ∈ Finset.range (k + 1), horizDiff I.src I.tgt m j ≤ 2 * n := by
        calc ∑ j ∈ Finset.range (k + 1), horizDiff I.src I.tgt m j
            ≤ ∑ _j ∈ Finset.range (k + 1), 2 :=
              Finset.sum_le_sum fun j _ => horizDiff_le_two I.src I.tgt m j
          _ = (k + 1) * 2 := by simp
          _ ≤ 2 * n := by omega
      have hfAdd : Fits w (m + ∑ j ∈ Finset.range k, horizDiff I.src I.tgt m j +
          horizDiff I.src I.tgt m k) := by
        rw [Nat.add_assoc, ← Finset.sum_range_succ]
        fits
      wram_exec * [finalSumBody, hlay.baseHRow, hlay.one, hsout, hk_eq, hsmem, hread]
      exact ⟨by wram_simp, by wram_simp [hsmem],
        by wram_simp [Finset.sum_range_succ, Nat.add_assoc]⟩
    · intro _ _ _ ⟨_, hx3_out⟩
      wram_simp at hx3_out
      have hfSub : Fits w (m + ∑ j ∈ Finset.range n, horizDiff I.src I.tgt m j - n) := by
        rw [← editDist_eq_sum_horizDiff I.src I.tgt]
        have := editDist_unit_le_add I.src I.tgt
        fits
      wram_exec * [hlay.rn, hx3_out]
      have hstep : 1 + ((m - P * t) * (21 * n + 7 + 2) + 2) + 2 + (n * (4 + 2) + 2) + 1 ≤
          21 * t * n + 9 * m + 15 * n + 28 := by
        have hmul : (m - P * t) * (21 * n + 9) ≤ t * (21 * n + 9) :=
          Nat.mul_le_mul_right _ hrem_lt.le
        have ht_le : t ≤ m + n + 2 := blockSize_le_add I.sigma m n
        nlinarith
      refine ⟨?_, ?_⟩
      · wram_simp
        linarith [hstep]
      · wram_simp
        exact (editDist_eq_sum_horizDiff I.src I.tgt).symm

/-! ### End-to-end Word-RAM execution and computability certificates -/

private theorem init_mem_src (I : FinAlphabetInstance) {i : ℕ} (hi : i < I.src.length) :
    (Data.init I.encode : Data 38).mem (4 + i) = (I.src[i]'hi).val := by
  have h := Data.init_realizes_append (r := 38)
    [I.sigma, I.src.length, I.tgt.length] (I.src.map Fin.val) (I.tgt.map Fin.val)
    ⟨i, by simpa only [List.length_map] using hi⟩
  simpa only [Block.read, List.length_cons, List.length_nil, FinAlphabetInstance.encode,
    List.append_assoc, List.get_eq_getElem, List.getElem_map] using h

private theorem init_mem_tgt (I : FinAlphabetInstance) {j : ℕ} (hj : j < I.tgt.length) :
    (Data.init I.encode : Data 38).mem (4 + I.src.length + j) = (I.tgt[j]'hj).val := by
  have h := Data.init_realizes_append (r := 38)
    ([I.sigma, I.src.length, I.tgt.length] ++ I.src.map Fin.val) (I.tgt.map Fin.val) []
    ⟨j, by simpa only [List.length_map] using hj⟩
  have haddr : ([I.sigma, I.src.length, I.tgt.length] ++ I.src.map Fin.val).length + 1 + j =
      4 + I.src.length + j := by simp; omega
  have henc : ([I.sigma, I.src.length, I.tgt.length] ++ I.src.map Fin.val) ++
      (I.tgt.map Fin.val ++ []) = I.encode := by
    simp [FinAlphabetInstance.encode]
  rw [Block.read, haddr, henc, List.get_eq_getElem, List.getElem_map] at h
  exact h

/-- End-to-end structured execution of `fourRussiansEditDistCode` from `Data.init I.encode`,
recovering `editDist Costs.unit I.src I.tgt` in `regAns` (`R[0]`) within
`subquadraticEditDistSteps I.sigma |x| |y| - 1` instructions. -/
private theorem exec_fourRussiansEditDistCode {w : ℕ} (I : FinAlphabetInstance)
    (hw : I.FitsWidth w) :
    ∃ xf, ExecWithin w fourRussiansEditDistCode (.init I.encode) xf
        (subquadraticEditDistSteps I.sigma I.src.length I.tgt.length - 1) ∧
      xf.regs regAns = editDist Costs.unit I.src I.tgt := by
  let σ := I.sigma
  let hσ := I.sigma_pos
  let m := I.src.length
  let n := I.tgt.length
  let t := blockSize σ m n
  obtain ⟨x₁, he₁, hm₁, hl₁⟩ := exec_setupCode I hw
  obtain ⟨x₂, he₂, hl₂, hm₂_in, hm₂_tab⟩ := exec_buildTablesCode hσ hw hl₁
  have hx₂_src : ∀ i (hi : i < m), x₂.mem (4 + i) = (I.src[i]'hi).val := fun i hi => by
    rw [hm₂_in _ (by wram_omega), hm₁]
    exact init_mem_src I hi
  have hx₂_tgt : ∀ j (hj : j < n), x₂.mem (4 + m + j) = (I.tgt[j]'hj).val := fun j hj => by
    rw [hm₂_in _ (by wram_omega), hm₁]
    exact init_mem_tgt I hj
  obtain ⟨x₃, he₃, hl₃, hm₃_low, hm₃_u⟩ := exec_packUCode I hw hl₂ hx₂_src
  have hx₃_tgt : ∀ j (hj : j < n), x₃.mem (4 + m + j) = (I.tgt[j]'hj).val := fun j hj => by
    rw [hm₃_low _ (by wram_omega)]
    exact hx₂_tgt j hj
  obtain ⟨x₄, he₄, hl₄, hm₄_low, hm₄_v⟩ := exec_packVCode I hw hl₃ hx₃_tgt
  obtain ⟨x₅, he₅, hl₅, hm₅_low, hm₅_h0⟩ := exec_initHCode hσ hw hl₄
  have _ : 0 ≤ m / t := Nat.zero_le _
  have hx₅_tab : ∀ uC vC hInC vInC,
      uC < σ ^ t → vC < σ ^ t → hInC < 3 ^ t → vInC < 3 ^ t →
      x₅.mem (baseTHAddr σ m n + flatBlockIdx σ t uC vC hInC vInC) =
        encodedBlockHOut σ hσ t uC vC hInC vInC ∧
      x₅.mem (baseTVAddr σ m n + flatBlockIdx σ t uC vC hInC vInC) =
        encodedBlockVOut σ hσ t uC vC hInC vInC := by
    intro uC vC hInC vInC hu hv hh hvi
    have hlt : flatBlockIdx σ t uC vC hInC vInC < tableSize σ m n := flatBlockIdx_lt hu hv hh hvi
    have hlo (a : ℕ) (ha : a < baseUAddr σ m n) : x₅.mem a = x₂.mem a := by
      rw [hm₅_low a (by wram_omega), hm₄_low a (by wram_omega), hm₃_low a ha]
    rw [hlo _ (by wram_omega), hlo _ (by wram_omega)]
    exact hm₂_tab uC vC hInC vInC hu hv hh hvi
  have hx₅_u : ∀ p < m / t, x₅.mem (baseUAddr σ m n + p) = srcBlockCode I p := fun p hp => by
    rw [hm₅_low _ (by wram_omega), hm₄_low _ (by wram_omega)]
    exact hm₃_u p hp
  have hx₅_v : ∀ q < colBlocks t n, x₅.mem (baseVAddr σ m n + q) = tgtBlockCode I q :=
    fun q hq => by
      rw [hm₅_low _ (by wram_omega)]
      exact hm₄_v q hq
  obtain ⟨x₆, he₆, hl₆, hm₆_low, hm₆_H⟩ := exec_tileBlocksCode I hw hl₅ hx₅_tab hx₅_u hx₅_v hm₅_h0
  obtain ⟨x₇, he₇, hl₇, hm₇_low, hm₇_row⟩ := exec_unpackHCode I hw hl₆ hm₆_H
  have hlo₇ (a : ℕ) (ha : a < baseBufHAddr m n) : x₇.mem a = x₂.mem a := by
    rw [hm₇_low a (by wram_omega), hm₆_low a (by wram_omega), hm₅_low a (by wram_omega),
      hm₄_low a (by wram_omega), hm₃_low a (by wram_omega)]
  have hx₇_src : ∀ i (hi : i < m), x₇.mem (4 + i) = (I.src[i]'hi).val := fun i hi => by
    rw [hlo₇ _ (by wram_omega)]
    exact hx₂_src i hi
  have hx₇_tgt : ∀ j (hj : j < n), x₇.mem (4 + m + j) = (I.tgt[j]'hj).val := fun j hj => by
    rw [hlo₇ _ (by wram_omega)]
    exact hx₂_tgt j hj
  obtain ⟨xf, he₈, hres⟩ := exec_remainderAndSumCode I hw hl₇ hx₇_src hx₇_tgt hm₇_row
  have hbound :
      (4 * Nat.log 2 (m + n + 2) + 4 * Nat.log 2 (3 * σ) + 5 * t + 45) +
      ((76 * (tableSize σ m n * t ^ 2) + 3) +
      ((20 * m + 3) +
      ((10 * m + 31 * n + 23) +
      ((5 * n + 4) +
      ((19 * (m / t) * colBlocks t n + 9 * m + 3) +
      ((8 * m + 25 * n + 19) +
      (21 * t * n + 9 * m + 15 * n + 28))))))) ≤
      subquadraticEditDistSteps σ m n - 1 := by
    have hlg1 : Nat.log 2 (m + n + 2) ≤ m + n + 2 := Nat.log_le_self 2 _
    have hlg2 : Nat.log 2 (3 * σ) ≤ 3 * σ := Nat.log_le_self 2 _
    have ht_le : t ≤ m + n + 2 := blockSize_le_add σ m n
    have hSt2 : tableSize σ m n * t ^ 2 ≤ m + n + 2 + 9 * σ ^ 2 := tableSize_mul_sq_le hσ m n
    have hsig : σ ≤ σ ^ 2 := by nlinarith
    unfold subquadraticEditDistSteps colBlocks
    dsimp only [t, σ, m, n] at hlg1 hlg2 ht_le hSt2 hsig ⊢
    omega
  exact ⟨xf, (he₁.seq (he₂.seq (he₃.seq (he₄.seq (he₅.seq (he₆.seq (he₇.seq he₈))))))).mono hbound,
    hres⟩

/-- **End-to-end Word-RAM correctness and step bound (`FinAlphabetInstance`):** The single fixed
width-oblivious deterministic program `fourRussiansEditDistProgram` computes canonical
`editDist Costs.unit I.src I.tgt` in at most `subquadraticEditDistSteps I.sigma |x| |y|`
instructions (including `halt`) at every fitting word width. -/
theorem computesInTime_fourRussiansEditDist :
    fourRussiansEditDistProgram.ComputesInTime (fun _ => FinAlphabetInstance.encode)
      (fun I _ => subquadraticEditDistSteps I.sigma I.src.length I.tgt.length)
      FinAlphabetInstance.FitsWidth (fun I => editDist Costs.unit I.src I.tgt) := by
  refine (fourRussiansEditDistCode.computesInTime_program regAns
    (time := fun I _ => subquadraticEditDistSteps I.sigma I.src.length I.tgt.length - 1) ?_).mono
    ?_ (fun _ _ h => h)
  · intro I w hw _
    exact exec_fourRussiansEditDistCode I hw
  · intro I _
    unfold subquadraticEditDistSteps
    dsimp only
    omega

/-- Uniform Word-RAM computability of finite-alphabet unit-cost edit distance in
`subquadraticEditDistSteps` instructions, bundling logarithmic width admissibility. -/
theorem uniformComputableInTime_fourRussiansEditDist :
    UniformComputableInTime .standard
      (fun I : FinAlphabetInstance => editDist Costs.unit I.src I.tgt)
      (fun _ => FinAlphabetInstance.encode)
      (fun I _ => subquadraticEditDistSteps I.sigma I.src.length I.tgt.length)
      FinAlphabetInstance.FitsWidth :=
  ⟨38, fourRussiansEditDistProgram, computesInTime_fourRussiansEditDist,
    FinAlphabetInstance.inputAdmissible⟩

/-- **Fixed-alphabet Word-RAM correctness and step bound:** For any fixed alphabet size `σ : ℕ`,
`fourRussiansEditDistProgram` computes `editDist Costs.unit I.src I.tgt` on `FinAlphabetPair σ`
at logarithmic word width `fixedLogWidth σ |x| |y| = O(log(|x| + |y|))` within
`subquadraticEditDistSteps σ |x| |y|` instructions. -/
theorem computesInTime_fourRussiansEditDist_fixed (σ : ℕ) :
    fourRussiansEditDistProgram.ComputesInTime
      (fun _ (I : FinAlphabetPair σ) => I.encode)
      (fun I _ => subquadraticEditDistSteps σ I.src.length I.tgt.length)
      (fun I w => FinAlphabetPair.fixedLogWidth σ I.src.length I.tgt.length ≤ w)
      (fun I => editDist Costs.unit I.src I.tgt) := by
  rcases Nat.eq_zero_or_pos σ with rfl | hσ
  · refine (fourRussiansEditDistCode.computesInTime_program regAns
      (time := fun I _ => subquadraticEditDistSteps 0 I.src.length I.tgt.length - 1) ?_).mono
      (fun _ _ => le_rfl) (fun _ _ h => h)
    rintro ⟨src, tgt⟩ w hw _
    cases src with
    | cons a _ => exact Fin.elim0 a
    | nil =>
      cases tgt with
      | cons b _ => exact Fin.elim0 b
      | nil =>
        have hfit5 : Fits w 5 :=
          (fits_of_lt_pow (by decide : 5 < (0 + 0 + 2 + 1) ^ (0 + 4))).mono hw
        have hm1 : (Data.init (FinAlphabetPair.encode (⟨[], []⟩ : FinAlphabetPair 0)) :
            Data 38).mem 1 = 0 := by simp [FinAlphabetPair.encode]
        have hm2 : (Data.init (FinAlphabetPair.encode (⟨[], []⟩ : FinAlphabetPair 0)) :
            Data 38).mem 2 = 0 := by simp [FinAlphabetPair.encode]
        have hm3 : (Data.init (FinAlphabetPair.encode (⟨[], []⟩ : FinAlphabetPair 0)) :
            Data 38).mem 3 = 0 := by simp [FinAlphabetPair.encode]
        refine WP.exists_execWithin ?_
        wram_exec * [fourRussiansEditDistCode, setupCode, setupPart1Code, log2LoopCode,
          hm1, hm2, hm3]
        refine WP.loop_iter (by wram_simp [Cond.holds_lt]) ?_
        wram_exec *
        refine WP.loop_exit (by wram_simp [Cond.holds_lt]) ?_
        wram_exec * [log2LoopCode]
        refine WP.loop_exit (by wram_simp [Cond.holds_lt]) ?_
        wram_exec * [setupPart2Code, powLoopCode]
        refine WP.loop_iter (by wram_simp [Cond.holds_lt]) ?_
        wram_exec *
        refine WP.loop_exit (by wram_simp [Cond.holds_lt]) ?_
        wram_exec * [buildTablesCode]
        repeat
          refine WP.loop_exit (by wram_simp [Cond.holds_lt]) ?_
          wram_exec * [packUCode, packVCode, initHCode, tileBlocksCode, unpackHCode,
            remainderAndSumCode]
        wram_simp
        rfl
  · exact computesInTime_fourRussiansEditDist.recode (FinAlphabetPair.toInstance hσ)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => le_rfl)
      (fun I _ hw => FinAlphabetPair.fitsWidth_of_fixedLogWidth hσ I hw)

/-- Uniform Word-RAM computability for any fixed finite alphabet `Fin σ` at logarithmic word
width `O(log(|x| + |y|))`. -/
theorem uniformComputableInTime_fourRussiansEditDist_fixed (σ : ℕ) :
    UniformComputableInTime .standard
      (fun I : FinAlphabetPair σ => editDist Costs.unit I.src I.tgt)
      (fun _ => FinAlphabetPair.encode)
      (fun I _ => subquadraticEditDistSteps σ I.src.length I.tgt.length)
      (fun I w => FinAlphabetPair.fixedLogWidth σ I.src.length I.tgt.length ≤ w) :=
  ⟨38, fourRussiansEditDistProgram, computesInTime_fourRussiansEditDist_fixed σ,
    FinAlphabetPair.inputAdmissible_fixed⟩

/-! ## Section 5: Sub-Quadratic `O(n² / (log n)²)` Asymptotics and Headline Theorems -/

private theorem log_pow_le_nat (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ k ≤ (k : ℝ) ^ k * x := by
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : Real.log x / (k : ℝ) ≤ Real.exp (Real.log x / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (Real.log x / (k : ℝ))]
  have hpow : (Real.log x / (k : ℝ)) ^ k ≤ (Real.exp (Real.log x / (k : ℝ))) ^ k :=
    pow_le_pow_left₀ (div_nonneg hlog_nn hk_pos.le) h1 k
  have hexp : (Real.exp (Real.log x / (k : ℝ))) ^ k = x := by
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hk_pos.ne', Real.exp_log (by linarith)]
  rw [hexp, div_pow, div_le_iff₀ (pow_pos hk_pos k)] at hpow
  linarith

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa only [Real.log_exp] using Real.log_le_log (by positivity) hexp

private theorem blockSize_log_bounds {σ m n : ℕ} (hN4 : 4 ≤ max m n) :
    let N := max m n
    let b := alphabetBits σ
    let t := blockSize σ m n
    Real.log (N : ℝ) ≤ 8 * (b : ℝ) * (t : ℝ) ∧ (t : ℝ) ≤ 6 * Real.log (N : ℝ) := by
  intro N b t
  have hb_pos : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hmN : m ≤ N := le_max_left m n
  have hnN : n ≤ N := le_max_right m n
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN4_r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  set lg := Nat.log 2 (m + n + 2)
  have hlg_le : lg + 1 ≤ 8 * b * t := by
    have hdiv_mod := Nat.div_add_mod lg (4 * b)
    have hmod_lt := Nat.mod_lt lg (show 0 < 4 * b by omega)
    have hmul : 4 * b * (lg / (4 * b)) ≤ 4 * b * t := Nat.mul_le_mul_left _ (le_max_right 1 _)
    have ht_pos : 1 ≤ t := blockSize_pos σ m n
    nlinarith
  have hpow_gt : m + n + 2 < 2 ^ (lg + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (m + n + 2)
  have hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ (lg + 1) := by
    have hle : N ≤ 2 ^ (lg + 1) := by omega
    exact_mod_cast hle
  refine ⟨?_, ?_⟩
  · have hle1 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (lg + 1)) :=
      Real.log_le_log hN_pos hN_le_pow
    rw [Real.log_pow] at hle1
    have hlog2 := log_two_le_one
    cast_nlinarith [hlg_le]
  · have hpow_le : 2 ^ t ≤ m + n + 2 :=
      (Nat.pow_le_pow_right (by decide) (blockSize_le_log σ m n)).trans
        (Nat.pow_log_le_self 2 (by omega))
    have hpow_le_4N : (2 : ℝ) ^ t ≤ 4 * (N : ℝ) := by
      have : 2 ^ t ≤ 4 * N := by omega
      exact_mod_cast this
    have h1 : (t : ℝ) * Real.log 2 ≤ Real.log (4 * (N : ℝ)) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow_le_4N
    have h4N : Real.log (4 * (N : ℝ)) = Real.log 4 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) hN_pos.ne'
    have hlog4 : Real.log 4 ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hN4_r
    have hhalf := half_le_log_two
    nlinarith

/-- **Rectangular `O(N² / (log N)²)` step bound (`N = max m n`):** For every alphabet size
`σ : ℕ`, there is an explicit constant `C > 0` such that `subquadraticEditDistSteps σ m n ≤
C · N² / (log N)²` for all `m, n` with `N = max m n ≥ 4`. -/
theorem subquadraticEditDistSteps_rect_le_div_log_sq {σ : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 4 ≤ max m n →
      (subquadraticEditDistSteps σ m n : ℝ) ≤
        C * ((max m n : ℕ) : ℝ) ^ 2 / (Real.log ((max m n : ℕ) : ℝ)) ^ 2 := by
  let b := alphabetBits σ
  let C : ℝ := 1216 * (b : ℝ) ^ 2 + 3680 * (σ : ℝ) ^ 2 + 5700
  refine ⟨C, by positivity, fun m n hN4 => ?_⟩
  set N := max m n with hNdef
  have hmN : m ≤ N := le_max_left m n
  have hnN : n ≤ N := le_max_right m n
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlog2_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
  have hlog_sq_le : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (N : ℝ) := by
    have h := log_pow_le_nat 2 (by decide) hN1.le
    norm_num at h
    exact h
  have hlog_cube_le : (Real.log (N : ℝ)) ^ 3 ≤ 27 * (N : ℝ) := by
    have h := log_pow_le_nat 3 (by decide) hN1.le
    norm_num at h
    exact h
  set t := blockSize σ m n
  have ht_pos : 1 ≤ t := blockSize_pos σ m n
  have ht_pos_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  obtain ⟨hlog_le_8bt, ht_upper⟩ := blockSize_log_bounds hN4
  have hm_div : ((m / t : ℕ) : ℝ) ≤ (N : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ ht_pos_r]
    exact_mod_cast (Nat.div_mul_le_self m t).trans hmN
  have hQ_le : (colBlocks t n : ℝ) ≤ (N : ℝ) / (t : ℝ) + 1 := by
    have hnat : colBlocks t n ≤ n / t + 1 := by
      unfold colBlocks
      have h2 := Nat.div_le_div_right (c := t) (show n + t - 1 ≤ n + t by omega)
      rwa [Nat.add_div_right n ht_pos] at h2
    have hndiv : ((n / t : ℕ) : ℝ) ≤ (N : ℝ) / (t : ℝ) := by
      rw [le_div_iff₀ ht_pos_r]
      exact_mod_cast (Nat.div_mul_le_self n t).trans hnN
    cast_linarith [hnat]
  have hN_div : (N : ℝ) ≤ 4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
    rw [le_div_iff₀ hlog2_pos]
    nlinarith
  have hterm1 : (19 : ℝ) * ((m / t : ℕ) : ℝ) * (colBlocks t n : ℝ) ≤
      (1216 * (b : ℝ) ^ 2 + 76) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
    have hstep1 : (19 : ℝ) * ((m / t : ℕ) : ℝ) * (colBlocks t n : ℝ) ≤
        19 * ((N : ℝ) / (t : ℝ)) * ((N : ℝ) / (t : ℝ) + 1) := by gcongr
    have hinv : 1 / (t : ℝ) ≤ 8 * (b : ℝ) / Real.log (N : ℝ) := by
      rw [div_le_div_iff₀ ht_pos_r hlog_pos]; linarith
    have hNsq_div : (N : ℝ) ^ 2 / (t : ℝ) ^ 2 ≤
        64 * (b : ℝ) ^ 2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hinv 2) (sq_nonneg (N : ℝ))
      linarith [show (N : ℝ) ^ 2 * (1 / (t : ℝ)) ^ 2 = (N : ℝ) ^ 2 / (t : ℝ) ^ 2 by ring,
        show (N : ℝ) ^ 2 * (8 * (b : ℝ) / Real.log (N : ℝ)) ^ 2 =
          64 * (b : ℝ) ^ 2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 by ring]
    have hNt : (N : ℝ) / (t : ℝ) ≤ (N : ℝ) := div_le_self hN_pos.le (by exact_mod_cast ht_pos)
    linarith [show (19 : ℝ) * ((N : ℝ) / (t : ℝ)) * ((N : ℝ) / (t : ℝ) + 1) =
        19 * ((N : ℝ) ^ 2 / (t : ℝ) ^ 2) + 19 * ((N : ℝ) / (t : ℝ)) by ring,
      show (1216 * (b : ℝ) ^ 2 + 76) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 =
        19 * (64 * (b : ℝ) ^ 2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
          19 * (4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) by ring]
  have hterm2 : (21 : ℝ) * (t : ℝ) * (n : ℝ) ≤
      3402 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
    have ht_u : (t : ℝ) ≤ 6 * Real.log (N : ℝ) := ht_upper
    have h1 : (21 : ℝ) * (t : ℝ) * (n : ℝ) ≤ 126 * (N : ℝ) * Real.log (N : ℝ) := by
      cast_nlinarith [hnN, ht_u, hlog_pos]
    have h2 : (126 : ℝ) * (N : ℝ) * Real.log (N : ℝ) ≤
        3402 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have hcube : (Real.log (N : ℝ)) ^ 3 = Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
      nlinarith
    linarith
  have hterm3 : (220 : ℝ) * ((m : ℝ) + (n : ℝ)) + 920 * (σ : ℝ) ^ 2 + 460 ≤
      (3680 * (σ : ℝ) ^ 2 + 2222) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
    have hlin : (220 : ℝ) * ((m : ℝ) + (n : ℝ)) + 920 * (σ : ℝ) ^ 2 + 460 ≤
        (920 * (σ : ℝ) ^ 2 + 555) * (N : ℝ) := by cast_nlinarith [hmN, hnN, hN4]
    have hmul := mul_le_mul_of_nonneg_left hN_div
      (by positivity : (0 : ℝ) ≤ 920 * (σ : ℝ) ^ 2 + 555)
    have hnn : 0 ≤ (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by positivity
    linarith [show (3680 * (σ : ℝ) ^ 2 + 2222) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 -
        (920 * (σ : ℝ) ^ 2 + 555) * (4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) =
        2 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) by ring]
  have hcast : (subquadraticEditDistSteps σ m n : ℝ) =
      19 * ((m / t : ℕ) : ℝ) * (colBlocks t n : ℝ) + 21 * (t : ℝ) * (n : ℝ) +
        (220 * ((m : ℝ) + (n : ℝ)) + 920 * (σ : ℝ) ^ 2 + 460) := by
    simp only [subquadraticEditDistSteps, colBlocks, t, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    ring
  rw [hcast]
  linarith [show (1216 * (b : ℝ) ^ 2 + 76) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 +
      3402 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 +
      (3680 * (σ : ℝ) ^ 2 + 2222) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 =
      C * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 by dsimp only [C]; ring]

/-- **Explicit `O(n² / log n)` step bound:** Immediate corollary of the `O(n² / (log n)²)` bound
for every alphabet size `σ : ℕ`. -/
private theorem subquadraticEditDistSteps_le_div_log {σ : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 4,
      (subquadraticEditDistSteps σ n n : ℝ) ≤ C * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
  obtain ⟨C, hC, hrect⟩ := subquadraticEditDistSteps_rect_le_div_log_sq (σ := σ)
  refine ⟨C, hC, fun n hn => ?_⟩
  have hbound : (subquadraticEditDistSteps σ n n : ℝ) ≤
      C * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
    simpa only [max_self] using hrect n n (by simpa only [max_self] using hn)
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge_one : 1 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 1 ≤ (n : ℝ) := by
      have h2 : (Real.exp 1 : ℝ) ≤ 4 := by
        have h := Real.add_one_le_exp (-1 / 2 : ℝ)
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_natCast_mul]; norm_num
        have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        have hinv : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hinv] at h
        have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
          have h2' := mul_le_mul_of_nonneg_right h1 hpos.le
          rw [inv_mul_cancel₀ hpos.ne'] at h2'
          linarith
        nlinarith
      linarith
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  calc (subquadraticEditDistSteps σ n n : ℝ)
      ≤ C * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := hbound
    _ ≤ C * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
        gcongr
        nlinarith

/-- **Strict sub-quadratic asymptotics (`o(n²)`):** For every alphabet size `σ : ℕ`,
`subquadraticEditDistSteps σ n n / n² → 0` as `n → ∞`. -/
theorem tendsto_subquadraticEditDistSteps_div_sq_zero {σ : ℕ} :
    Filter.Tendsto (fun n : ℕ => (subquadraticEditDistSteps σ n n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hbound⟩ := subquadraticEditDistSteps_le_div_log (σ := σ)
  have hlog_top : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : Filter.Tendsto (fun n : ℕ => C / Real.log (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have hn_sq_pos : 0 < (n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hn_sq_pos]
  calc (subquadraticEditDistSteps σ n n : ℝ) ≤ C * (n : ℝ) ^ 2 / Real.log (n : ℝ) := hbound n hn
    _ = C / Real.log (n : ℝ) * (n : ℝ) ^ 2 := by ring

/-- **Eventually strictly beats `n²`:** For every alphabet size `σ : ℕ`, there exists `N₀`
such that `subquadraticEditDistSteps σ n n < n²` for all `n ≥ N₀`. -/
theorem exists_subquadraticEditDistSteps_lt_sq {σ : ℕ} :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, subquadraticEditDistSteps σ n n < n ^ 2 := by
  have htend := tendsto_subquadraticEditDistSteps_div_sq_zero (σ := σ)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (subquadraticEditDistSteps σ n n : ℝ) / (n : ℝ) ^ 2 < 1 :=
    (Filter.Tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1) htend)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have h1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hlt := hN₀ n ((le_max_left N₀ 1).trans hn)
  have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [div_lt_one hnsq_pos] at hlt
  exact_mod_cast hlt

/-- **Uniform `O(N² / (log N)²)` Word-RAM computability (`UniformComputableInO`):** For every
fixed finite alphabet `Fin σ`, unit-cost Levenshtein edit distance is uniformly
computable on the standard Word RAM in `O(⌈(max |x| |y|)² / max 1 (log (max |x| |y|))²⌉₊)`
instructions at logarithmic word width `O(log(|x| + |y|))`. -/
theorem uniformComputableInO_fourRussiansEditDist_div_log_sq (σ : ℕ) :
    UniformComputableInO .standard
      (fun I : FinAlphabetPair σ => editDist Costs.unit I.src I.tgt)
      (fun _ => FinAlphabetPair.encode)
      (fun I => max I.src.length I.tgt.length)
      (fun n _ => ⌈(n : ℝ) ^ 2 / max 1 ((Real.log (n : ℝ)) ^ 2)⌉₊)
      (fun I w => FinAlphabetPair.fixedLogWidth σ I.src.length I.tgt.length ≤ w) := by
  obtain ⟨C, hC, hbound⟩ := subquadraticEditDistSteps_rect_le_div_log_sq (σ := σ)
  refine ⟨fun I _ => subquadraticEditDistSteps σ I.src.length I.tgt.length,
    uniformComputableInTime_fourRussiansEditDist_fixed σ,
    ⌈C⌉₊, max 4 ⌈Real.exp 1⌉₊, Nat.ceil_pos.mpr hC, ?_⟩
  intro I w hN _
  set N := max I.src.length I.tgt.length
  have hN4 : 4 ≤ N := (le_max_left 4 _).trans hN
  have hNe : ⌈Real.exp 1⌉₊ ≤ N := (le_max_right 4 _).trans hN
  have hexp_le : Real.exp 1 ≤ (N : ℝ) :=
    (Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast hNe)
  have hlog_ge_one : 1 ≤ Real.log (N : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le
  have hmax : max 1 ((Real.log (N : ℝ)) ^ 2) = (Real.log (N : ℝ)) ^ 2 :=
    max_eq_right (by nlinarith)
  have hNcast : (N : ℝ) = max (I.src.length : ℝ) (I.tgt.length : ℝ) := by simp [N]
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  rw [← hNcast, hmax]
  calc (subquadraticEditDistSteps σ I.src.length I.tgt.length : ℝ)
      ≤ C * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := hbound I.src.length I.tgt.length hN4
    _ = C * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by ring
    _ ≤ (⌈C⌉₊ : ℝ) * (⌈(N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) := by
        gcongr <;> exact Nat.le_ceil _

/-- **Headline Masek–Paterson Four-Russians Sub-Quadratic Edit Distance on Canonical Word RAM:**
For every fixed finite alphabet `Fin σ`, there exists a single fixed, width-oblivious,
deterministic (`rand`-free) standard-basis Word-RAM program computing canonical unit-cost
Levenshtein distance `editDist Costs.unit I.src I.tgt` at logarithmic word width
`O(log(|x| + |y|))` in `O((max |x| |y|)² / (log (max |x| |y|))²)` instructions (strictly `o(n²)`
and strictly below `n²` for all sufficiently large equal-length strings). -/
theorem exists_subquadratic_editDistance_wordRAM (σ : ℕ) :
    ∃ (k : ℕ) (prog : Program .standard k),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesInTime (fun _ (I : FinAlphabetPair σ) => I.encode)
        (fun I _ => subquadraticEditDistSteps σ I.src.length I.tgt.length)
        (fun I w => FinAlphabetPair.fixedLogWidth σ I.src.length I.tgt.length ≤ w)
        (fun I => editDist Costs.unit I.src I.tgt) ∧
      InputAdmissible (fun _ (I : FinAlphabetPair σ) => I.encode)
        (fun I w => FinAlphabetPair.fixedLogWidth σ I.src.length I.tgt.length ≤ w) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 4 ≤ max m n →
        (subquadraticEditDistSteps σ m n : ℝ) ≤
          C * ((max m n : ℕ) : ℝ) ^ 2 / (Real.log ((max m n : ℕ) : ℝ)) ^ 2) ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀, subquadraticEditDistSteps σ n n < n ^ 2) :=
  ⟨38, fourRussiansEditDistProgram,
    not_readsWidth_fourRussiansEditDistProgram,
    isRandFree_fourRussiansEditDistProgram,
    computesInTime_fourRussiansEditDist_fixed σ,
    FinAlphabetPair.inputAdmissible_fixed,
    subquadraticEditDistSteps_rect_le_div_log_sq,
    exists_subquadraticEditDistSteps_lt_sq⟩

end Cslib.Algorithms.WordRAM.EditDistance
