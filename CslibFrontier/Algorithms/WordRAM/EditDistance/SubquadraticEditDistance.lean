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
import CslibFrontier.Algorithms.Lean.EditDistance.Unit
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Nat.Bitwise.Packing
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Masek–Paterson Four-Russians Sub-Quadratic Edit Distance on the Word RAM

This module formalizes the Four-Russians sub-quadratic edit-distance algorithm of
[Masek and Paterson][MasekPaterson1980] on the canonical standard-basis
Word RAM (`Cslib.WordRAM`, `Basis.standard`), computing the exact canonical unit-cost Levenshtein
distance `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit` over a finite alphabet `Fin σ`
(`σ ≥ 1`).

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
4. **Sub-quadratic running time:** For any fixed finite alphabet `σ ≥ 1`, all addresses and register
   values fit in logarithmic word width `w = O(log (m + n))`, and the end-to-end instruction bound
   `subquadraticEditDistSteps σ n n` satisfies `O(n² / (log n)²)` (hence `O(n² / log n)` and
   `o(n²)`, strictly below `n²` for all sufficiently large `n`).

## Honest scope

* The algorithm operates on the uniform deterministic standard-basis Word RAM (`Basis.standard`)
  at logarithmic word width `w = Ω(log (m + n + σ))`, not on a multi-tape Turing machine.
* The `O(n² / (log n)²)` asymptotic speedup holds for any fixed finite alphabet `σ ≥ 1` (with
  constant depending polynomially on `σ` and `(log(3σ))²`).

## Main definitions

* `Cslib.Algorithms.WordRAM.EditDistance.editDistTable`,
  `Cslib.Algorithms.WordRAM.EditDistance.horizDiff`,
  `Cslib.Algorithms.WordRAM.EditDistance.vertDiff`: canonical prefix DP table and shifted
  `{0, 1, 2}` adjacent step differences.
* `Cslib.Algorithms.WordRAM.EditDistance.cellDiag`,
  `Cslib.Algorithms.WordRAM.EditDistance.cellHOut`,
  `Cslib.Algorithms.WordRAM.EditDistance.cellVOut`: single-cell differential update rules.
* `Cslib.Algorithms.WordRAM.EditDistance.RowStepResult`,
  `Cslib.Algorithms.WordRAM.EditDistance.BlockOutput`,
  `Cslib.Algorithms.WordRAM.EditDistance.blockTransition`,
  `Cslib.Algorithms.WordRAM.EditDistance.blockTiledEditDist`: exact `t × t` block transition and
  full grid tiling evaluator.
* `Cslib.Algorithms.WordRAM.EditDistance.FinAlphabetInstance`,
  `Cslib.Algorithms.WordRAM.EditDistance.FinAlphabetPair`: finite-alphabet unit-cost edit-distance
  instances and their Word-RAM encodings and decidable word-width predicates.
* `Cslib.Algorithms.WordRAM.EditDistance.alphabetBits`,
  `Cslib.Algorithms.WordRAM.EditDistance.blockSize`,
  `Cslib.Algorithms.WordRAM.EditDistance.tableSize`,
  `Cslib.Algorithms.WordRAM.EditDistance.colBlocks`,
  `Cslib.Algorithms.WordRAM.EditDistance.subquadraticEditDistSteps`: Four-Russians parameters and
  end-to-end instruction count bound.
* `Cslib.Algorithms.WordRAM.EditDistance.fourRussiansEditDistCode`,
  `Cslib.Algorithms.WordRAM.EditDistance.fourRussiansEditDistProgram`: single fixed 38-register
  standard-basis Word-RAM program outputting `editDist Costs.unit` in `R[0]`.

## Main results

* `Cslib.Algorithms.WordRAM.EditDistance.editDist_reverse`: Wagner–Fischer edit distance is
  invariant under word reversal.
* `Cslib.Algorithms.WordRAM.EditDistance.editDistTable_horiz_lipschitz`,
  `Cslib.Algorithms.WordRAM.EditDistance.editDistTable_vert_lipschitz`: adjacent DP table entries
  differ by at most `1`.
* `Cslib.Algorithms.WordRAM.EditDistance.blockTransition_eq_diffs`: exact `t × t` block
  transition equivalence on canonical `editDistTable`.
* `Cslib.Algorithms.WordRAM.EditDistance.blockTiledEditDist_eq_editDist`: exact recovery of
  canonical `editDist Costs.unit x y` by `t × t` block tiling.
* `Cslib.Algorithms.WordRAM.EditDistance.not_readsWidth_fourRussiansEditDistProgram`,
  `Cslib.Algorithms.WordRAM.EditDistance.isRandFree_fourRussiansEditDistProgram`: the compiled
  program is width-oblivious and deterministic (`rand`-free).
* `Cslib.Algorithms.WordRAM.EditDistance.computesInTime_fourRussiansEditDist`,
  `Cslib.Algorithms.WordRAM.EditDistance.uniformComputableInTime_fourRussiansEditDist`,
  `Cslib.Algorithms.WordRAM.EditDistance.computesInTime_fourRussiansEditDist_fixed`: end-to-end
  Word-RAM correctness and instruction-bound certificates.
* `Cslib.Algorithms.WordRAM.EditDistance.subquadraticEditDistSteps_rect_le_div_log_sq`,
  `Cslib.Algorithms.WordRAM.EditDistance.subquadraticEditDistSteps_le_div_log_sq`,
  `Cslib.Algorithms.WordRAM.EditDistance.tendsto_subquadraticEditDistSteps_div_sq_zero`,
  `Cslib.Algorithms.WordRAM.EditDistance.exists_subquadraticEditDistSteps_lt_sq`: explicit
  `O(N² / (log N)²)`, `O(n² / (log n)²)`, `o(n²)`, and eventual `< n²` bounds.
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

private theorem editOp_src_reverse {α : Type*} (o : EditOp α) : o.src.reverse = o.src := by
  cases o <;> rfl

private theorem editOp_tgt_reverse {α : Type*} (o : EditOp α) : o.tgt.reverse = o.tgt := by
  cases o <;> rfl

private theorem editScript_src_reverse {α : Type*} (s : EditScript α) :
    EditScript.src s.reverse = (EditScript.src s).reverse := by
  induction s with
  | nil => simp [EditScript.src_nil]
  | cons o s ih =>
    rw [List.reverse_cons, EditScript.src_append, EditScript.src_cons, EditScript.src_cons,
      EditScript.src_nil, List.append_nil, List.reverse_append, ih, editOp_src_reverse]

private theorem editScript_tgt_reverse {α : Type*} (s : EditScript α) :
    EditScript.tgt s.reverse = (EditScript.tgt s).reverse := by
  induction s with
  | nil => simp [EditScript.tgt_nil]
  | cons o s ih =>
    rw [List.reverse_cons, EditScript.tgt_append, EditScript.tgt_cons, EditScript.tgt_cons,
      EditScript.tgt_nil, List.append_nil, List.reverse_append, ih, editOp_tgt_reverse]

private theorem editScript_cost_reverse {α : Type*} (C : Costs α) (s : EditScript α) :
    EditScript.cost C s.reverse = EditScript.cost C s := by
  induction s with
  | nil => rfl
  | cons o s ih =>
    rw [List.reverse_cons, EditScript.cost_append, EditScript.cost_cons, ih,
      EditScript.cost_cons, EditScript.cost_nil, Nat.add_zero, Nat.add_comm]

/-- Wagner–Fischer edit distance is invariant under reversing both words. -/
theorem editDist_reverse {α : Type*} (C : Costs α) (x y : List α) :
    editDist C x.reverse y.reverse = editDist C x y := by
  have hle (u v : List α) : editDist C u.reverse v.reverse ≤ editDist C u v := by
    let s : EditScript α := (optScript C u v).reverse
    have hs : editDist C (EditScript.src s) (EditScript.tgt s) ≤ EditScript.cost C s :=
      editDist_le_cost C s
    rw [editScript_src_reverse, editScript_tgt_reverse, editScript_cost_reverse,
      src_optScript, tgt_optScript, cost_optScript] at hs
    exact hs
  exact le_antisymm (hle x y) (by simpa only [List.reverse_reverse] using hle x.reverse y.reverse)

/-- Prefix-indexed unit-cost Levenshtein DP table
`D(i, j) = editDist Costs.unit (x.take i) (y.take j)`. -/
@[expose] def editDistTable {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) : ℕ :=
  editDist Costs.unit (x.take i) (y.take j)

/-- Top border of `editDistTable`: `D(0, j) = j` for `j ≤ |y|`. -/
theorem editDistTable_zero_left {α : Type*} [DecidableEq α] {x y : List α} {j : ℕ}
    (hj : j ≤ y.length) : editDistTable x y 0 j = j := by
  simp only [editDistTable, List.take_zero, editDist_nil_left]
  have hins : (Costs.unit (α := α)).ins = fun _ => 1 := rfl
  rw [hins, List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.length_take]
  omega

/-- Left border of `editDistTable`: `D(i, 0) = i` for `i ≤ |x|`. -/
theorem editDistTable_zero_right {α : Type*} [DecidableEq α] {x y : List α} {i : ℕ}
    (hi : i ≤ x.length) : editDistTable x y i 0 = i := by
  simp only [editDistTable, List.take_zero, editDist_nil_right]
  have hdel : (Costs.unit (α := α)).del = fun _ => 1 := rfl
  rw [hdel, List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.length_take]
  omega

/-- Interior Wagner–Fischer recurrence on prefix-indexed `editDistTable`. -/
theorem editDistTable_succ_succ {α : Type*} [DecidableEq α] {x y : List α} {i j : ℕ}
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
theorem editDistTable_full {α : Type*} [DecidableEq α] (x y : List α) :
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
theorem editDistTable_horiz_lipschitz {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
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
theorem editDistTable_vert_lipschitz {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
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
theorem editDistTable_add_horizDiff {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
    editDistTable x y i j + horizDiff x y i j = editDistTable x y i (j + 1) + 1 := by
  have h := abs_le.mp (editDistTable_horiz_lipschitz x y i j)
  unfold horizDiff
  omega

/-- Recovering `D(i + 1, j) + 1` from `D(i, j)` and `vertDiff x y i j`. -/
theorem editDistTable_add_vertDiff {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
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

/-- `cellHOut` always lies in `{0, 1, 2}`. -/
theorem cellHOut_le_two (eq : Bool) (hIn vIn : ℕ) :
    cellHOut eq hIn vIn ≤ 2 := by
  unfold cellHOut cellDiag
  by_cases hcond : (eq || decide (hIn = 0) || decide (vIn = 0)) = true
  · rw [ite_eq_left hcond]; omega
  · rw [ite_eq_right hcond]
    have hv0 : vIn ≠ 0 := by
      intro hz; subst hz; simp at hcond
    omega

/-- `cellVOut` always lies in `{0, 1, 2}`. -/
theorem cellVOut_le_two (eq : Bool) (hIn vIn : ℕ) :
    cellVOut eq hIn vIn ≤ 2 := by
  unfold cellVOut cellDiag
  by_cases hcond : (eq || decide (hIn = 0) || decide (vIn = 0)) = true
  · rw [ite_eq_left hcond]; omega
  · rw [ite_eq_right hcond]
    have hh0 : hIn ≠ 0 := by
      intro hz; subst hz; simp at hcond
    omega

/-- Exact single-cell diagonal identity on `editDistTable`. -/
theorem editDistTable_diag_eq {α : Type*} [DecidableEq α] {x y : List α} {i j : ℕ}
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
theorem editDistTable_add_eq_sum_horizDiff {α : Type*} [DecidableEq α] (x y : List α) (i k : ℕ) :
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

/-! ## Section 2: Exact `t × t` Block Transition Function and Tiling Equivalence -/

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
theorem blockTransition_hOut_le_two {α : Type*} [DecidableEq α] {t : ℕ} (u v : Fin t → α)
    (hIn vIn : Fin t → ℕ) (c : Fin t) :
    (blockTransition u v hIn vIn).hOut c ≤ 2 := by
  unfold blockTransition
  cases t with
  | zero => exact c.elim0
  | succ t' =>
    dsimp only [blockTransitionPrefix]
    exact rowStepPrefix_hRow_le_two _ _ _ _ (t' + 1) le_rfl c c.isLt

/-- Output right differences of `blockTransition` always lie in `{0, 1, 2}`. -/
theorem blockTransition_vOut_le_two {α : Type*} [DecidableEq α] {t : ℕ} (u v : Fin t → α)
    (hIn vIn : Fin t → ℕ) (r : Fin t) :
    (blockTransition u v hIn vIn).vOut r ≤ 2 :=
  blockTransitionPrefix_vOut_le_two u v hIn vIn t le_rfl r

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

/-- Number of `t`-column blocks `⌈n / t⌉ = (n + t - 1) / t` (equals `0` when `n = 0`, `t ≥ 1`). -/
@[expose] def colBlocks (t n : ℕ) : ℕ :=
  (n + t - 1) / t

/-- Padded block columns always cover `n` whenever `t ≥ 1`. -/
theorem le_colBlocks_mul {t n : ℕ} (ht : 1 ≤ t) : n ≤ colBlocks t n * t := by
  unfold colBlocks
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · have hdiv := Nat.div_add_mod (n + t - 1) t
    have hmod := Nat.mod_lt (n + t - 1) ht
    rw [Nat.mul_comm] at hdiv
    omega

private theorem colBlocks_mul_le {t n : ℕ} : colBlocks t n * t ≤ n + t := by
  unfold colBlocks
  have hle := Nat.div_mul_le_self (n + t - 1) t
  omega

/-- Target string padded on the right with `0` to exact block multiple `colBlocks t |y| * t`. -/
@[expose] def padTarget (σ : ℕ) (hσ : 1 ≤ σ) (t : ℕ) (y : List (Fin σ)) : List (Fin σ) :=
  y ++ List.replicate (colBlocks t y.length * t - y.length) ⟨0, hσ⟩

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

/-- Pure Four-Russians `t × t` block-tiled edit-distance evaluator for any `t ≥ 1` and alphabet
`Fin σ` (`σ ≥ 1`). -/
@[expose] def blockTiledEditDist (σ : ℕ) (hσ : 1 ≤ σ) (t : ℕ) (ht : 1 ≤ t)
    (x y : List (Fin σ)) : ℕ :=
  let P := x.length / t
  let Q := colBlocks t y.length
  let yPad := padTarget σ hσ t y
  let uBlocks : Fin P → Fin t → Fin σ := fun p r =>
    x[p.val * t + r.val]'(by
      have hp : p.val * t + t ≤ P * t := by
        have : p.val + 1 ≤ P := p.isLt
        nlinarith
      have hP : P * t ≤ x.length := Nat.div_mul_le_self x.length t
      omega)
  let vBlocks : Fin Q → Fin t → Fin σ := fun q c =>
    yPad[q.val * t + c.val]'(by
      have hlen : yPad.length = Q * t := by
        dsimp only [yPad, Q, padTarget]
        rw [List.length_append, List.length_replicate]
        have := le_colBlocks_mul (n := y.length) ht
        omega
      rw [hlen]
      have hq : q.val + 1 ≤ Q := q.isLt
      nlinarith [c.isLt])
  let hAfterBlocks := tileAllBlockRows uBlocks vBlocks P le_rfl
  let hUnpacked : Fin y.length → ℕ := fun j =>
    let q : Fin Q := ⟨j.val / t, (Nat.div_lt_iff_lt_mul ht).mpr
      (lt_of_lt_of_le j.isLt (le_colBlocks_mul ht))⟩
    let c : Fin t := ⟨j.val % t, Nat.mod_lt _ ht⟩
    hAfterBlocks q c
  let hFinal := sweepRemainderRows x y (P * t) hUnpacked (x.length - P * t)
    (by have hP : P * t ≤ x.length := Nat.div_mul_le_self x.length t; omega)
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
    (hu : ∀ (p : Fin P) (r : Fin t), uBlocks p r = x[p.val * t + r.val]'(by
      have hp : p.val + 1 ≤ P := p.isLt
      nlinarith [r.isLt]))
    (vBlocks : Fin Q → Fin t → α)
    (hv : ∀ (q : Fin Q) (c : Fin t), vBlocks q c = yPad[q.val * t + c.val]'(by
      have hq : q.val + 1 ≤ Q := q.isLt
      nlinarith [c.isLt])) :
    ∀ (p : ℕ) (hp : p ≤ P) (q : Fin Q) (c : Fin t),
      tileAllBlockRows uBlocks vBlocks p hp q c = horizDiff x yPad (p * t) (q.val * t + c.val)
  | 0, _, q, c => by
    simp only [tileAllBlockRows, zero_mul]
    have hlt : q.val * t + c.val < yPad.length := by
      rw [hQ]
      have hq : q.val + 1 ≤ Q := q.isLt
      nlinarith [c.isLt]
    exact (horizDiff_zero_left hlt).symm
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
    (fun (p : Fin P) (r : Fin t) => x[p.val * t + r.val]'(by
      have hp : p.val + 1 ≤ P := p.isLt; nlinarith [r.isLt]))
    (fun _ _ => rfl)
    (fun (q : Fin Q) (c : Fin t) => yPad[q.val * t + c.val]'(by
      rw [hQ]; have hq : q.val + 1 ≤ Q := q.isLt; nlinarith [c.isLt]))
    (fun _ _ => rfl)
    P le_rfl
  have hunpack : ∀ j : Fin y.length,
      tileAllBlockRows
        (fun (p : Fin P) (r : Fin t) => x[p.val * t + r.val]'(by
          have hp : p.val + 1 ≤ P := p.isLt; nlinarith [r.isLt]))
        (fun (q : Fin Q) (c : Fin t) => yPad[q.val * t + c.val]'(by
          rw [hQ]; have hq : q.val + 1 ≤ Q := q.isLt; nlinarith [c.isLt]))
        P le_rfl
        ⟨j.val / t, (Nat.div_lt_iff_lt_mul ht).mpr
          (lt_of_lt_of_le j.isLt (le_colBlocks_mul ht))⟩
        ⟨j.val % t, Nat.mod_lt _ ht⟩ = horizDiff x y (P * t) j.val := by
    intro j
    rw [hblocks]
    have hdm : j.val / t * t + j.val % t = j.val := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod j.val t
    rw [hdm]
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

private theorem decodeRadix_packRadix {base t i : ℕ} (hb : 0 < base) (f : ℕ → ℕ)
    (hf : ∀ j < t, f j < base) (hi : i < t) :
    decodeRadix base i (packRadix base t f) = f i :=
  packRadix_field hb f hf hi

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
  have e1 : idx / 3 ^ t / 3 ^ t / σ ^ t * σ ^ t + idx / 3 ^ t / 3 ^ t % σ ^ t =
      idx / 3 ^ t / 3 ^ t := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod (idx / 3 ^ t / 3 ^ t) (σ ^ t)
  have e2 : idx / 3 ^ t / 3 ^ t * 3 ^ t + idx / 3 ^ t % 3 ^ t = idx / 3 ^ t := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod (idx / 3 ^ t) (3 ^ t)
  have e3 : idx / 3 ^ t * 3 ^ t + idx % 3 ^ t = idx := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod idx (3 ^ t)
  rw [e1, e2, e3]

/-! ## Section 3: Finite-Alphabet Instances, Parameters, and Word-Width Certificates -/

/-- Bit width `⌊log₂(3σ)⌋ + 1` satisfying `3σ < 2 ^ alphabetBits σ`. -/
@[expose] def alphabetBits (σ : ℕ) : ℕ :=
  Nat.log 2 (3 * σ) + 1

/-- Masek–Paterson Four-Russians block size
`t = max 1 (⌊log₂(m + n + 2)⌋ / (4 · alphabetBits σ))`. -/
@[expose] def blockSize (σ m n : ℕ) : ℕ :=
  max 1 (Nat.log 2 (m + n + 2) / (4 * alphabetBits σ))

/-- Number of lookup-table entries `S = (3^t · σ^t)² = (3σ)^{2t}`. -/
@[expose] def tableSize (σ m n : ℕ) : ℕ :=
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
  19 * (m / t) * colBlocks t n + 21 * t * n + 220 * (m + n) + 920 * σ ^ 2 + 460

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

/-- Logarithmic word width depending only on `|src| + |tgt|` (for fixed `σ ≥ 1`). -/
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
theorem inputAdmissible_fixed {σ : ℕ} (hσ : 1 ≤ σ) :
    InputAdmissible (fun _ (I : FinAlphabetPair σ) => I.encode)
      (fun I w => fixedLogWidth σ I.src.length I.tgt.length ≤ w) := by
  intro I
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
private abbrev baseHAddr (σ m n : ℕ) : ℕ := baseVAddr σ m n + colBlocks (blockSize σ m n) n
private abbrev baseHRowAddr (σ m n : ℕ) : ℕ := baseHAddr σ m n + colBlocks (blockSize σ m n) n
private abbrev memEndAddr (σ m n : ℕ) : ℕ :=
  baseHRowAddr σ m n + colBlocks (blockSize σ m n) n * blockSize σ m n

private theorem memEndAddr_add_one_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    memEndAddr σ m n + 1 ≤ workspaceBound σ m n := by
  have ht_pos : 1 ≤ blockSize σ m n := blockSize_pos σ m n
  have ht_le : blockSize σ m n ≤ m + n + 2 := blockSize_le_add σ m n
  have hS_le : tableSize σ m n ≤ m + n + 2 + 9 * σ ^ 2 := tableSize_le hσ m n
  have hP_le : m / blockSize σ m n ≤ m := Nat.div_le_self m _
  have hQ_le : colBlocks (blockSize σ m n) n ≤ n := colBlocks_le ht_pos
  have hQt_le : colBlocks (blockSize σ m n) n * blockSize σ m n ≤ n + blockSize σ m n :=
    colBlocks_mul_le
  unfold memEndAddr baseHRowAddr baseHAddr baseVAddr baseUAddr baseTVAddr baseTHAddr baseBufHAddr
    workspaceBound
  omega

private theorem baseBufHAddr_add_t_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    baseBufHAddr m n + blockSize σ m n ≤ workspaceBound σ m n := by
  have h := memEndAddr_add_one_le hσ m n
  have hp : 0 ≤ m / blockSize σ m n := Nat.zero_le _
  unfold memEndAddr baseHRowAddr baseHAddr baseVAddr baseUAddr baseTVAddr baseTHAddr at h
  omega

private theorem baseTHAddr_add_S_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    baseTHAddr σ m n + tableSize σ m n ≤ workspaceBound σ m n := by
  have h := memEndAddr_add_one_le hσ m n
  have hp : 0 ≤ m / blockSize σ m n := Nat.zero_le _
  unfold memEndAddr baseHRowAddr baseHAddr baseVAddr baseUAddr baseTVAddr at h
  omega

private theorem baseTVAddr_add_S_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    baseTVAddr σ m n + tableSize σ m n ≤ workspaceBound σ m n := by
  have h := memEndAddr_add_one_le hσ m n
  have hp : 0 ≤ m / blockSize σ m n := Nat.zero_le _
  unfold memEndAddr baseHRowAddr baseHAddr baseVAddr baseUAddr at h
  omega

private theorem baseUAddr_add_P_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    baseUAddr σ m n + m / blockSize σ m n ≤ workspaceBound σ m n := by
  have h := memEndAddr_add_one_le hσ m n
  unfold memEndAddr baseHRowAddr baseHAddr baseVAddr at h
  omega

private theorem baseVAddr_add_Q_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    baseVAddr σ m n + colBlocks (blockSize σ m n) n ≤ workspaceBound σ m n := by
  have h := memEndAddr_add_one_le hσ m n
  unfold memEndAddr baseHRowAddr baseHAddr at h
  omega

private theorem baseHAddr_add_Q_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    baseHAddr σ m n + colBlocks (blockSize σ m n) n ≤ workspaceBound σ m n := by
  have h := memEndAddr_add_one_le hσ m n
  unfold memEndAddr baseHRowAddr at h
  omega

private theorem baseHRowAddr_add_Qt_le {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    baseHRowAddr σ m n + colBlocks (blockSize σ m n) n * blockSize σ m n ≤
      workspaceBound σ m n := by
  have h := memEndAddr_add_one_le hσ m n
  unfold memEndAddr at h
  omega

private theorem baseBufHAddr_le_baseTHAddr (σ m n : ℕ) : baseBufHAddr m n ≤ baseTHAddr σ m n :=
  Nat.le_add_right _ _

private theorem baseTHAddr_le_baseTVAddr (σ m n : ℕ) : baseTHAddr σ m n ≤ baseTVAddr σ m n :=
  Nat.le_add_right _ _

private theorem baseTVAddr_le_baseUAddr (σ m n : ℕ) : baseTVAddr σ m n ≤ baseUAddr σ m n :=
  Nat.le_add_right _ _

private theorem baseUAddr_le_baseVAddr (σ m n : ℕ) : baseUAddr σ m n ≤ baseVAddr σ m n :=
  Nat.le_add_right _ _

private theorem baseVAddr_le_baseHAddr (σ m n : ℕ) : baseVAddr σ m n ≤ baseHAddr σ m n :=
  Nat.le_add_right _ _

private theorem baseHAddr_le_baseHRowAddr (σ m n : ℕ) : baseHAddr σ m n ≤ baseHRowAddr σ m n :=
  Nat.le_add_right _ _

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

/-- Output register `R[0]` holding `editDist Costs.unit I.src I.tgt` on termination. -/
abbrev regAns : Fin 38 := 0
private abbrev rZero : Fin 38 := 1
private abbrev rOne : Fin 38 := 2
private abbrev rTwo : Fin 38 := 3
private abbrev rThree : Fin 38 := 4
private abbrev rSigma : Fin 38 := 5
private abbrev rM : Fin 38 := 6
private abbrev rN : Fin 38 := 7
private abbrev rT : Fin 38 := 8
private abbrev rP3 : Fin 38 := 9
private abbrev rPS : Fin 38 := 10
private abbrev rS : Fin 38 := 11
private abbrev rP : Fin 38 := 12
private abbrev rQ : Fin 38 := 13
private abbrev rBaseX : Fin 38 := 14
private abbrev rBaseY : Fin 38 := 15
private abbrev rBaseBufH : Fin 38 := 16
private abbrev rBaseTH : Fin 38 := 17
private abbrev rBaseTV : Fin 38 := 18
private abbrev rBaseU : Fin 38 := 19
private abbrev rBaseV : Fin 38 := 20
private abbrev rBaseH : Fin 38 := 21
private abbrev rBaseHRow : Fin 38 := 22
private abbrev rIdx : Fin 38 := 23
private abbrev rRow : Fin 38 := 24
private abbrev rCol : Fin 38 := 25
private abbrev rRemU : Fin 38 := 26
private abbrev rVCode : Fin 38 := 27
private abbrev rRemV : Fin 38 := 28
private abbrev rRemVIn : Fin 38 := 29
private abbrev rOutCode : Fin 38 := 30
private abbrev rPow : Fin 38 := 31
private abbrev rA : Fin 38 := 32
private abbrev rB : Fin 38 := 33
private abbrev rVCur : Fin 38 := 34
private abbrev rHIn : Fin 38 := 35
private abbrev rDelta : Fin 38 := 36
private abbrev rAddr : Fin 38 := 37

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

private theorem layoutRegs_of_eq {σ m n : ℕ} {x y : Data 38} (hlay : LayoutRegs σ m n x)
    (heq : ∀ r : Fin 38, 1 ≤ r.val → r.val ≤ 22 → y.regs r = x.regs r) :
    LayoutRegs σ m n y := by
  have hp (r : Fin 38) (h1 : 1 ≤ r.val := by decide) (h2 : r.val ≤ 22 := by decide) :
      y.regs r = x.regs r := heq r h1 h2
  exact ⟨(hp _).trans hlay.zero, (hp _).trans hlay.one, (hp _).trans hlay.two,
    (hp _).trans hlay.three, (hp _).trans hlay.rsig, (hp _).trans hlay.rm, (hp _).trans hlay.rn,
    (hp _).trans hlay.rt, (hp _).trans hlay.rp3, (hp _).trans hlay.rps, (hp _).trans hlay.rs,
    (hp _).trans hlay.rp, (hp _).trans hlay.rq, (hp _).trans hlay.baseX, (hp _).trans hlay.baseY,
    (hp _).trans hlay.baseBufH, (hp _).trans hlay.baseTH, (hp _).trans hlay.baseTV,
    (hp _).trans hlay.baseU, (hp _).trans hlay.baseV, (hp _).trans hlay.baseH,
    (hp _).trans hlay.baseHRow⟩

private theorem layoutRegs_of_execWithin {σ m n w T : ℕ} {c : Code .standard 38}
    {x y : Data 38} (he : ExecWithin w c x y T) (hlay : LayoutRegs σ m n x)
    (hpres : ∀ i : Fin 38, 1 ≤ i.val → i.val ≤ 22 → c.Preserves i := by decide) :
    LayoutRegs σ m n y :=
  layoutRegs_of_eq hlay fun r h1 h2 => he.regs_eq (hpres r h1 h2)

private theorem set_regs_of_le22 {x : Data 38} {r i : Fin 38} (hr : 23 ≤ r.val)
    (hi : i.val ≤ 22) (v : ℕ) : (x.set r v).regs i = x.regs i :=
  Data.set_regs_of_ne (fun h => by subst h; omega) v

private theorem layoutRegs_set {σ m n : ℕ} {x : Data 38} (h : LayoutRegs σ m n x)
    {r : Fin 38} (v : ℕ) (hr : 23 ≤ r.val := by decide) :
    LayoutRegs σ m n (x.set r v) :=
  layoutRegs_of_eq h fun _ _ h2 => set_regs_of_le22 hr h2 v

private theorem layoutRegs_write {σ m n : ℕ} {x : Data 38} (h : LayoutRegs σ m n x)
    (a v : ℕ) : LayoutRegs σ m n (x.write a v) :=
  layoutRegs_of_eq h fun _ _ _ => rfl

/-! ### Shared Word-RAM subroutines -/

private def log2LoopCode (dst : Fin 38) : Code .standard 38 :=
  .loop (.lt rOne rAddr) ram[ rAddr ← rAddr / rTwo; dst ← dst + rOne ]

private def powLoopCode : Code .standard 38 :=
  .loop (.lt rIdx rT) ram[
    rP3 ← rP3 * rThree;
    rPS ← rPS * rSigma;
    rIdx ← rIdx + rOne ]

private def setupPart1Code : Code .standard 38 := ram[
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

private def setupPart2Code : Code .standard 38 := ram[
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

private def setupCode : Code .standard 38 := ram[
  ⟪setupPart1Code⟫;
  ⟪setupPart2Code⟫ ]

/-- Single differential DP cell update: given `rA`, `rB`, `rHIn`, `rVCur`, `rAddr`, computes
`hOut = cellHOut (rA == rB) rHIn rVCur`, stores it at `*rAddr`, and updates `rVCur` to
`cellVOut (rA == rB) rHIn rVCur`. Modifies only `rDelta`, `rB`, `rVCur`, and memory at `rAddr`. -/
private def cellStepCode : Code .standard 38 := ram[
  rDelta ← #1;
  if rA = rB then [ rDelta ← #0 ] else [ rDelta ← rDelta ];
  if rHIn = rZero then [ rDelta ← #0 ] else [ rDelta ← rDelta ];
  if rVCur = rZero then [ rDelta ← #0 ] else [ rDelta ← rDelta ];
  rDelta ← rDelta + rTwo;
  rB ← rDelta - rVCur;
  *rAddr ← rB;
  rVCur ← rDelta - rHIn ]

private def unpackBufHBody : Code .standard 38 := ram[
  rHIn ← rRemV % rThree;
  rRemV ← rRemV / rThree;
  rAddr ← rBaseBufH + rCol;
  *rAddr ← rHIn;
  rCol ← rCol + rOne ]

private def unpackBufHCode : Code .standard 38 := ram[
  rCol ← #0;
  while rCol < rT do [ ⟪unpackBufHBody⟫ ] ]

private def precompInnerBody : Code .standard 38 := ram[
  rB ← rRemV % rSigma;
  rRemV ← rRemV / rSigma;
  rAddr ← rBaseBufH + rCol;
  rHIn ← *rAddr;
  ⟪cellStepCode⟫;
  rCol ← rCol + rOne ]

private def precompInnerLoopCode : Code .standard 38 :=
  .loop (.lt rCol rT) precompInnerBody

private def precompOuterBody : Code .standard 38 := ram[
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

private def precompOuterLoopCode : Code .standard 38 := ram[
  rOutCode ← #0;
  rPow ← #1;
  rRow ← #0;
  while rRow < rT do [ ⟪precompOuterBody⟫ ] ]

private def packBufHBody : Code .standard 38 := ram[
  rAddr ← rBaseBufH + rCol;
  rHIn ← *rAddr;
  rAddr ← rHIn * rPow;
  rOutCode ← rOutCode + rAddr;
  rPow ← rPow * rThree;
  rCol ← rCol + rOne ]

private def packBufHCode : Code .standard 38 := ram[
  rOutCode ← #0;
  rPow ← #1;
  rCol ← #0;
  while rCol < rT do [ ⟪packBufHBody⟫ ] ]

private def buildTablesBody : Code .standard 38 := ram[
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

private def buildTablesCode : Code .standard 38 := ram[
  rIdx ← #0;
  while rIdx < rS do [ ⟪buildTablesBody⟫ ] ]

private def packUInnerBody : Code .standard 38 := ram[
  rAddr ← rRow + rCol;
  rAddr ← rBaseX + rAddr;
  rA ← *rAddr;
  rAddr ← rA * rPow;
  rOutCode ← rOutCode + rAddr;
  rPow ← rPow * rSigma;
  rCol ← rCol + rOne ]

private def packUBody : Code .standard 38 := ram[
  rOutCode ← #0;
  rPow ← #1;
  rCol ← #0;
  rRow ← rIdx * rT;
  while rCol < rT do [ ⟪packUInnerBody⟫ ];
  rAddr ← rBaseU + rIdx;
  *rAddr ← rOutCode;
  rIdx ← rIdx + rOne ]

private def packUCode : Code .standard 38 := ram[
  rIdx ← #0;
  while rIdx < rP do [ ⟪packUBody⟫ ] ]

private def packVInnerBody : Code .standard 38 := ram[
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

private def packVBody : Code .standard 38 := ram[
  rOutCode ← #0;
  rPow ← #1;
  rCol ← #0;
  rRow ← rIdx * rT;
  while rCol < rT do [ ⟪packVInnerBody⟫ ];
  rAddr ← rBaseV + rIdx;
  *rAddr ← rOutCode;
  rIdx ← rIdx + rOne ]

private def packVCode : Code .standard 38 := ram[
  rIdx ← #0;
  while rIdx < rQ do [ ⟪packVBody⟫ ] ]

private def initHBody : Code .standard 38 := ram[
  rAddr ← rBaseH + rIdx;
  *rAddr ← rOutCode;
  rIdx ← rIdx + rOne ]

private def initHCode : Code .standard 38 := ram[
  rOutCode ← rP3 - rOne;
  rIdx ← #0;
  while rIdx < rQ do [ ⟪initHBody⟫ ] ]

private def tileInnerBody : Code .standard 38 := ram[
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

private def tileOuterBody : Code .standard 38 := ram[
  rAddr ← rBaseU + rIdx;
  rRemU ← *rAddr;
  rRemVIn ← rP3 - rOne;
  rRow ← #0;
  while rRow < rQ do [ ⟪tileInnerBody⟫ ];
  rIdx ← rIdx + rOne ]

private def tileBlocksCode : Code .standard 38 := ram[
  rIdx ← #0;
  while rIdx < rP do [ ⟪tileOuterBody⟫ ] ]

private def unpackHInnerBody : Code .standard 38 := ram[
  rHIn ← rRemV % rThree;
  rRemV ← rRemV / rThree;
  rAddr ← rRow + rCol;
  rAddr ← rBaseHRow + rAddr;
  *rAddr ← rHIn;
  rCol ← rCol + rOne ]

private def unpackHBody : Code .standard 38 := ram[
  rAddr ← rBaseH + rIdx;
  rRemV ← *rAddr;
  rRow ← rIdx * rT;
  rCol ← #0;
  while rCol < rT do [ ⟪unpackHInnerBody⟫ ];
  rIdx ← rIdx + rOne ]

private def unpackHCode : Code .standard 38 := ram[
  rIdx ← #0;
  while rIdx < rQ do [ ⟪unpackHBody⟫ ] ]

private def remInnerBody : Code .standard 38 := ram[
  rAddr ← rBaseY + rRow;
  rB ← *rAddr;
  rAddr ← rBaseHRow + rRow;
  rHIn ← *rAddr;
  ⟪cellStepCode⟫;
  rRow ← rRow + rOne ]

private def remOuterBody : Code .standard 38 := ram[
  rAddr ← rBaseX + rIdx;
  rA ← *rAddr;
  rVCur ← #2;
  rRow ← #0;
  while rRow < rN do [ ⟪remInnerBody⟫ ];
  rIdx ← rIdx + rOne ]

private def finalSumBody : Code .standard 38 := ram[
  rAddr ← rBaseHRow + rRow;
  rHIn ← *rAddr;
  rOutCode ← rOutCode + rHIn;
  rRow ← rRow + rOne ]

private def remainderAndSumCode : Code .standard 38 := ram[
  rIdx ← rP * rT;
  while rIdx < rM do [ ⟪remOuterBody⟫ ];
  rOutCode ← rM;
  rRow ← #0;
  while rRow < rN do [ ⟪finalSumBody⟫ ];
  regAns ← rOutCode - rN ]

/-- Complete structured 38-register Masek–Paterson Four-Russians Word-RAM edit-distance program,
leaving `editDist Costs.unit I.src I.tgt` in register `regAns` (`R[0]`). -/
def fourRussiansEditDistCode : Code .standard 38 := ram[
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
theorem not_readsWidth_fourRussiansEditDistCode :
    ¬fourRussiansEditDistCode.ReadsWidth := by decide

/-- The compiled flat program `fourRussiansEditDistProgram` never reads `width%`. -/
theorem not_readsWidth_fourRussiansEditDistProgram :
    ¬fourRussiansEditDistProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_fourRussiansEditDistCode regAns

/-- `fourRussiansEditDistCode` is completely deterministic (`rand`-free). -/
theorem isRandFree_fourRussiansEditDistCode :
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

private theorem fits_inc_colBlocks {σ m n w q : ℕ} (hw : Fits w (workspaceBound σ m n))
    (hq : q < colBlocks (blockSize σ m n) n) : Fits w (q + 1) :=
  hw.of_le ((Nat.succ_le_of_lt hq).trans
    ((colBlocks_le (blockSize_pos σ m n)).trans (by unfold workspaceBound; omega)))

private theorem fits_inc_rowBlocks {σ m n w p : ℕ} (hw : Fits w (workspaceBound σ m n))
    (hp : p < m / blockSize σ m n) : Fits w (p + 1) :=
  hw.of_le ((Nat.succ_le_of_lt hp).trans
    ((Nat.div_le_self m _).trans (by unfold workspaceBound; omega)))

private theorem fits_div_mod_three {σ m n w v k : ℕ} (hw : Fits w (workspaceBound σ m n)) :
    Fits w (v / 3 ^ k % 3) :=
  hw.of_le (by have : v / 3 ^ k % 3 < 3 := Nat.mod_lt _ (by decide); unfold workspaceBound; omega)

private theorem fits_div_mod_sigma {σ m n w v k : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) : Fits w (v / σ ^ k % σ) :=
  hw.of_le (by
    have : v / σ ^ k % σ < σ := Nat.mod_lt _ hσ
    have : σ ≤ σ ^ 2 := by nlinarith
    unfold workspaceBound; omega)

private theorem fits_div_pow_div {w b v k N : ℕ} (hN : Fits w N) (hv : v < N) :
    Fits w (v / b ^ k / b) :=
  hN.of_le ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hv.le))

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

private theorem exec_loop_count_from (w B : ℕ) {N start : ℕ} {reg lim : Fin 38}
    (body : Code .standard 38) {x : Data 38} (P : ℕ → Data 38 → Prop)
    (hlim : ∀ st k, P k st → st.regs lim = N)
    (hstart : x.regs reg = start) (hle : start ≤ N) (hinit : P start x)
    (hbody : ∀ st k, P k st → st.regs reg = k → k < N →
      ∃ z, ExecWithin w body st z B ∧ P (k + 1) z ∧ z.regs reg = k + 1) :
    ∃ y, ExecWithin w (.loop (.lt reg lim) body) x y ((N - start) * (B + 2) + 2) ∧ P N y := by
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun st h => hlim st _ h)
    (fun st hst hk => by
      generalize hk_eq : st.regs reg = k at hst hk ⊢
      exact hbody st k hst hk_eq hk)
    (hstart.symm ▸ hle) (hstart.symm ▸ hinit)
  exact ⟨y, hstart ▸ he, hy⟩

private theorem wp_loop_count_zero (w B : ℕ) {N : ℕ} {reg lim : Fin 38}
    (body : Code .standard 38) {x : Data 38} (P : ℕ → Data 38 → Prop)
    {Q : Data 38 → ℕ → Prop}
    (hlim : ∀ st k, P k st → st.regs lim = N)
    (hstart : x.regs reg = 0) (hinit : P 0 x)
    (hbody : ∀ st k, P k st → st.regs reg = k → k < N →
      ∃ z, ExecWithin w body st z B ∧ P (k + 1) z ∧ z.regs reg = k + 1)
    (hcont : ∀ y, P N y → Q y (N * (B + 2) + 2)) :
    WP w (.loop (.lt reg lim) body) x Q := by
  obtain ⟨y, he, hy⟩ := exec_loop_count_from w B body P hlim hstart (Nat.zero_le N) hinit hbody
  rw [Nat.sub_zero] at he
  exact WP.of_execWithin he (hcont y hy)

private theorem exec_zero_loop_count (w B : ℕ) {N : ℕ} (reg lim : Fin 38)
    (body : Code .standard 38) {x : Data 38} (P : ℕ → Data 38 → Prop)
    (hlim : ∀ st k, P k st → st.regs lim = N) (hinit : P 0 (x.set reg 0))
    (hbody : ∀ st k, P k st → st.regs reg = k → k < N →
      ∃ z, ExecWithin w body st z B ∧ P (k + 1) z ∧ z.regs reg = k + 1) :
    ∃ y, ExecWithin w (ram[ reg ← #0; while reg < lim do [ ⟪body⟫ ] ]) x y
        (1 + (N * (B + 2) + 2)) ∧ P N y := by
  refine WP.exists_execWithin ?_
  wram_exec
  exact wp_loop_count_zero w B body P hlim (by wram_simp) hinit hbody fun _ hy => ⟨by omega, hy⟩

private theorem exec_log2LoopCode {w n : ℕ} (dst : Fin 38)
    (hd1 : dst ≠ rOne) (hd2 : dst ≠ rTwo) (hda : dst ≠ rAddr)
    {x : Data 38} (hn : 1 ≤ n)
    (h1 : x.regs rOne = 1) (h2 : x.regs rTwo = 2)
    (ha : x.regs rAddr = n) (hd : x.regs dst = 0)
    (hn_fit : Fits w n) (hlg_fit : Fits w (Nat.log 2 n)) :
    ∃ y, ExecWithin w (log2LoopCode dst) x y (4 * Nat.log 2 n + 2) ∧
      y.mem = x.mem ∧ y.regs dst = Nat.log 2 n ∧
      ∀ i, i ≠ rAddr → i ≠ dst → y.regs i = x.regs i := by
  let I (y : Data 38) : Prop :=
    y.mem = x.mem ∧ (∀ i, i ≠ rAddr → i ≠ dst → y.regs i = x.regs i) ∧
    1 ≤ y.regs rAddr ∧ y.regs rAddr ≤ n ∧
    y.regs dst + Nat.log 2 (y.regs rAddr) = Nat.log 2 n
  have hbody (y : Data 38) (hy : I y) (hc : (Cond.lt rOne rAddr).Holds y) :
      ∃ z, ExecWithin w ram[ rAddr ← rAddr / rTwo; dst ← dst + rOne ] y z 2 ∧
        I z ∧ Nat.log 2 (z.regs rAddr) < Nat.log 2 (y.regs rAddr) := by
    obtain ⟨hym, hyf, _, hya_le, hy_sum⟩ := hy
    have hy1 : y.regs rOne = 1 := (hyf rOne (by decide) hd1.symm).trans h1
    have hy2 : y.regs rTwo = 2 := (hyf rTwo (by decide) hd2.symm).trans h2
    have hgt1 : 1 < y.regs rAddr := by simpa only [Cond.holds_lt, hy1] using hc
    have hlog : Nat.log 2 (y.regs rAddr) = Nat.log 2 (y.regs rAddr / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by decide) (by omega)
    have hfit_div : Fits w (y.regs rAddr / 2) := hn_fit.of_le ((Nat.div_le_self _ _).trans hya_le)
    have hfit_inc : Fits w (y.regs dst + 1) := hlg_fit.of_le (by omega)
    wram_exec [hy1, hy2, hfit_div, hfit_inc]
    refine ⟨⟨by wram_simp [hym], fun i hia hid => by wram_simp [hia, hid, hyf i hia hid],
      by wram_simp [hy2]; omega, by wram_simp [hy2]; exact (Nat.div_le_self _ _).trans hya_le,
      by wram_simp [hy1, hy2]; omega⟩, by wram_simp [hy2]; omega⟩
  obtain ⟨y, he, ⟨hym, hyf, hya_ge, _, hy_sum⟩, hnc⟩ := ExecWithin.loop_invariant I
    (fun y => Nat.log 2 (y.regs rAddr)) hbody
    ⟨rfl, fun _ _ _ => rfl, ha.symm ▸ hn, ha.le, by rw [hd, ha, Nat.zero_add]⟩
  have hy1 : y.regs rOne = 1 := (hyf rOne (by decide) hd1.symm).trans h1
  have hya_eq1 : y.regs rAddr = 1 := by simp only [Cond.holds_lt, hy1, not_lt] at hnc; omega
  rw [hya_eq1, Nat.log_one_right, Nat.add_zero] at hy_sum
  exact ⟨y, he.mono (by rw [ha]; omega), hym, hy_sum, hyf⟩

private theorem exec_powLoopCode {σ m n w : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) {x : Data 38}
    (h1 : x.regs rOne = 1) (h3 : x.regs rThree = 3) (hsig : x.regs rSigma = σ)
    (ht : x.regs rT = blockSize σ m n) (hp3 : x.regs rP3 = 1) (hps : x.regs rPS = 1)
    (hidx : x.regs rIdx = 0) :
    ∃ y, ExecWithin w powLoopCode x y (5 * blockSize σ m n + 2) ∧
      y.mem = x.mem ∧ y.regs rP3 = 3 ^ blockSize σ m n ∧ y.regs rPS = σ ^ blockSize σ m n ∧
      ∀ i, i ≠ rP3 → i ≠ rPS → i ≠ rIdx → y.regs i = x.regs i := by
  set t := blockSize σ m n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hσ hw
  have hfitPS : Fits w (σ ^ t) := fits_pow_sigma hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  let Pinv (k : ℕ) (st : Data 38) : Prop :=
    st.mem = x.mem ∧ st.regs rP3 = 3 ^ k ∧ st.regs rPS = σ ^ k ∧
    ∀ i, i ≠ rP3 → i ≠ rPS → i ≠ rIdx → st.regs i = x.regs i
  obtain ⟨y, he, hm, hyp3, hyps, hfr⟩ := exec_loop_count_from w 3
    ram[ rP3 ← rP3 * rThree; rPS ← rPS * rSigma; rIdx ← rIdx + rOne ] Pinv
    (fun st _ h => (h.2.2.2 rT (by decide) (by decide) (by decide)).trans ht)
    hidx (Nat.zero_le t) ⟨rfl, hp3, hps, fun _ _ _ _ => rfl⟩ fun st k hst hk_eq hk => by
      obtain ⟨hm, hsp3, hsps, hfr⟩ := hst
      have hs1 : st.regs rOne = 1 := (hfr _ (by decide) (by decide) (by decide)).trans h1
      have hs3 : st.regs rThree = 3 := (hfr _ (by decide) (by decide) (by decide)).trans h3
      have hss : st.regs rSigma = σ := (hfr _ (by decide) (by decide) (by decide)).trans hsig
      have hf3 : Fits w (3 ^ k * 3) := hfitP3.of_le
        (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega))
      have hfs : Fits w (σ ^ k * σ) := hfitPS.of_le
        (by rw [← pow_succ]; exact Nat.pow_le_pow_right hσ (by omega))
      have hfk : Fits w (k + 1) := hfitT.of_le (by omega)
      wram_exec [hs1, hs3, hss, hsp3, hsps, hk_eq, hf3, hfs, hfk]
      refine ⟨⟨by wram_simp [hm], by wram_simp [pow_succ], by wram_simp [pow_succ],
        fun i hi1 hi2 hi3 => by wram_simp [hi1, hi2, hi3, hfr i hi1 hi2 hi3]⟩, by wram_simp⟩
  exact ⟨y, he.mono (by omega), hm, hyp3, hyps, hfr⟩

private theorem exec_setupPart1Code {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w) :
    ∃ s5, ExecWithin w setupPart1Code (.init I.encode) s5
        (4 * Nat.log 2 (I.src.length + I.tgt.length + 2) + 4 * Nat.log 2 (3 * I.sigma) + 24) ∧
      s5.mem = (Data.init I.encode : Data 38).mem ∧
      s5.regs rZero = 0 ∧ s5.regs rOne = 1 ∧ s5.regs rTwo = 2 ∧ s5.regs rThree = 3 ∧
      s5.regs rSigma = I.sigma ∧ s5.regs rM = I.src.length ∧ s5.regs rN = I.tgt.length ∧
      s5.regs rT = blockSize I.sigma I.src.length I.tgt.length := by
  let σ := I.sigma
  let m := I.src.length
  let n := I.tgt.length
  let t := blockSize σ m n
  have hσ : 1 ≤ σ := I.sigma_pos
  have hfit (v : ℕ) (hv : v ≤ workspaceBound σ m n) : Fits w v := hw.of_le hv
  have hm1 : (Data.init I.encode : Data 38).mem 1 = σ := by simp [FinAlphabetInstance.encode, σ]
  have hm2 : (Data.init I.encode : Data 38).mem 2 = m := by simp [FinAlphabetInstance.encode, m]
  have hm3 : (Data.init I.encode : Data 38).mem 3 = n := by simp [FinAlphabetInstance.encode, n]
  have hlg_le : Nat.log 2 (m + n + 2) ≤ m + n + 2 := Nat.log_le_self 2 _
  have h3s_le : 3 * σ ≤ workspaceBound σ m n := by dsimp only [workspaceBound]; nlinarith
  have hlg3s_le : Nat.log 2 (3 * σ) ≤ 3 * σ := Nat.log_le_self 2 (3 * σ)
  have hb_le : alphabetBits σ ≤ 3 * σ + 1 := by dsimp only [alphabetBits]; omega
  have h4b_le : 4 * alphabetBits σ ≤ workspaceBound σ m n := by dsimp only [workspaceBound]; nlinarith
  refine WP.exists_execWithin ?_
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := hfit 1 (by dsimp only [workspaceBound]; omega)
  have hf2 : Fits w 2 := hfit 2 (by dsimp only [workspaceBound]; omega)
  have hf3 : Fits w 3 := hfit 3 (by dsimp only [workspaceBound]; omega)
  have hfmn : Fits w (m + n) := hfit (m + n) (by dsimp only [workspaceBound]; omega)
  have hfmn2 : Fits w (m + n + 2) := hfit (m + n + 2) (by dsimp only [workspaceBound]; omega)
  wram_exec [setupPart1Code, hm1, hm2, hm3, hf0, hf1, hf2, hf3, hfmn, hfmn2]
  refine WP.name fun s1 hs1 => ?_
  have hs1_mem : s1.mem = (Data.init I.encode : Data 38).mem := hs1 ▸ rfl
  obtain ⟨s2, he_lg1, hs2_mem, hs2_row, hs2_fr⟩ := exec_log2LoopCode rRow (by decide) (by decide)
    (by decide) (x := s1) (n := m + n + 2) (by omega)
    (hs1 ▸ by wram_simp) (hs1 ▸ by wram_simp)
    (hs1 ▸ by wram_simp) (hs1 ▸ by wram_simp)
    hfmn2 (hfit _ (by dsimp only [workspaceBound]; omega))
  refine WP.of_execWithin he_lg1 ?_
  have hs2_1 : s2.regs rOne = 1 :=
    (hs2_fr _ (by decide) (by decide)).trans (hs1 ▸ by wram_simp)
  have hs2_2 : s2.regs rTwo = 2 :=
    (hs2_fr _ (by decide) (by decide)).trans (hs1 ▸ by wram_simp)
  have hs2_3 : s2.regs rThree = 3 :=
    (hs2_fr _ (by decide) (by decide)).trans (hs1 ▸ by wram_simp)
  have hs2_s : s2.regs rSigma = σ :=
    (hs2_fr _ (by decide) (by decide)).trans (hs1 ▸ by wram_simp)
  have hf3s : Fits w (3 * σ) := hfit (3 * σ) h3s_le
  wram_exec [hs2_3, hs2_s, hf3s]
  refine WP.name fun s3 hs3 => ?_
  obtain ⟨s4, he_lg2, hs4_mem, hs4_col, hs4_fr⟩ := exec_log2LoopCode rCol (by decide) (by decide)
    (by decide) (x := s3) (n := 3 * σ) (by omega)
    (hs3 ▸ by wram_simp [hs2_1]) (hs3 ▸ by wram_simp [hs2_2])
    (hs3 ▸ by wram_simp) (hs3 ▸ by wram_simp)
    hf3s (hfit _ (by omega))
  refine WP.of_execWithin he_lg2 ?_
  have hs4_fr' (r : Fin 38) (hr1 : r ≠ rAddr := by decide) (hr2 : r ≠ rCol := by decide)
      (hr3 : r ≠ rRow := by decide) : s4.regs r = s1.regs r := by
    have hA := hs4_fr r hr1 hr2
    have hB : s3.regs r = s2.regs r := hs3 ▸ by wram_simp [hr1, hr2]
    have hC := hs2_fr r hr1 hr3
    exact hA.trans (hB.trans hC)
  have hs4_zero : s4.regs rZero = 0 := (hs4_fr' rZero).trans (hs1 ▸ by wram_simp)
  have hs4_one : s4.regs rOne = 1 := (hs4_fr' rOne).trans (hs1 ▸ by wram_simp)
  have hs4_two : s4.regs rTwo = 2 := (hs4_fr' rTwo).trans (hs1 ▸ by wram_simp)
  have hs4_three : s4.regs rThree = 3 := (hs4_fr' rThree).trans (hs1 ▸ by wram_simp)
  have hs4_sig : s4.regs rSigma = σ := (hs4_fr' rSigma).trans (hs1 ▸ by wram_simp)
  have hs4_m : s4.regs rM = m := (hs4_fr' rM).trans (hs1 ▸ by wram_simp)
  have hs4_n : s4.regs rN = n := (hs4_fr' rN).trans (hs1 ▸ by wram_simp)
  have hs4_row : s4.regs rRow = Nat.log 2 (m + n + 2) := by
    have hA := hs4_fr rRow (by decide) (by decide)
    have hB : s3.regs rRow = s2.regs rRow := hs3 ▸ by wram_simp
    exact hA.trans (hB.trans hs2_row)
  have hs4_mem' : s4.mem = (Data.init I.encode : Data 38).mem := by
    rw [hs4_mem, hs3]
    wram_simp [hs2_mem, hs1_mem]
  have hfb_eq : Nat.log 2 (3 * σ) + 1 = alphabetBits σ := rfl
  have hfb : Fits w (alphabetBits σ) := hfit _ (by omega)
  have hf2b : Fits w (alphabetBits σ + alphabetBits σ) := hfit _ (by omega)
  have hf4b : Fits w (alphabetBits σ + alphabetBits σ + (alphabetBits σ + alphabetBits σ)) :=
    hfit _ (by omega)
  have h4b_eq : alphabetBits σ + alphabetBits σ + (alphabetBits σ + alphabetBits σ) =
      4 * alphabetBits σ := by ring
  have hfdiv : Fits w (Nat.log 2 (m + n + 2) / (4 * alphabetBits σ)) :=
    hfit _ ((Nat.div_le_self _ _).trans (by dsimp only [workspaceBound]; omega))
  wram_exec [hs4_zero, hs4_one, hs4_col, hs4_row, hfb_eq, hfb, hf2b, hf4b, h4b_eq, hfdiv, hf1]
  · refine ⟨by dsimp only [σ, m, n]; omega, by wram_simp [hs4_mem'], by wram_simp [hs4_zero],
      by wram_simp [hs4_one], by wram_simp [hs4_two], by wram_simp [hs4_three],
      by wram_simp [hs4_sig, σ], by wram_simp [hs4_m, m], by wram_simp [hs4_n, n], ?_⟩
    wram_simp [t, blockSize]
    dsimp only [σ, m, n] at hc
    rw [hc]
    rfl
  · refine ⟨by dsimp only [σ, m, n]; omega, by wram_simp [hs4_mem'], by wram_simp [hs4_zero],
      by wram_simp [hs4_one], by wram_simp [hs4_two], by wram_simp [hs4_three],
      by wram_simp [hs4_sig, σ], by wram_simp [hs4_m, m], by wram_simp [hs4_n, n], ?_⟩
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
  have hfit (v : ℕ) (hv : v ≤ workspaceBound σ m n) : Fits w v := hw.of_le hv
  have hS_le : tableSize σ m n ≤ m + n + 2 + 9 * σ ^ 2 := tableSize_le hσ m n
  have hf1 : Fits w 1 := hfit 1 (by dsimp only [workspaceBound]; omega)
  refine WP.exists_execWithin ?_
  wram_exec [setupPart2Code, hf1]
  refine WP.name fun s5' hs5' => ?_
  obtain ⟨s6, he_pow, hs6_mem, hs6_p3, hs6_ps, hs6_fr⟩ := exec_powLoopCode hσ hw (x := s5')
    (hs5' ▸ by wram_simp [h1]) (hs5' ▸ by wram_simp [h3])
    (hs5' ▸ by wram_simp [hsig]) (hs5' ▸ by wram_simp [ht])
    (hs5' ▸ by wram_simp) (hs5' ▸ by wram_simp) (hs5' ▸ by wram_simp)
  refine WP.of_execWithin he_pow ?_
  have hs6_reg (r : Fin 38) (hr1 : r ≠ rP3 := by decide) (hr2 : r ≠ rPS := by decide)
      (hr3 : r ≠ rIdx := by decide) : s6.regs r = s5.regs r :=
    (hs6_fr r hr1 hr2 hr3).trans (hs5' ▸ by wram_simp [hr1, hr2, hr3])
  have hs6_zero : s6.regs rZero = 0 := (hs6_reg rZero).trans h0
  have hs6_one : s6.regs rOne = 1 := (hs6_reg rOne).trans h1
  have hs6_two : s6.regs rTwo = 2 := (hs6_reg rTwo).trans h2
  have hs6_three : s6.regs rThree = 3 := (hs6_reg rThree).trans h3
  have hs6_sig : s6.regs rSigma = σ := (hs6_reg rSigma).trans hsig
  have hs6_m : s6.regs rM = m := (hs6_reg rM).trans hm
  have hs6_n : s6.regs rN = n := (hs6_reg rN).trans hn
  have hs6_t : s6.regs rT = t := (hs6_reg rT).trans ht
  have hfProd : Fits w (3 ^ t * σ ^ t) :=
    hfit _ ((prod_pow_le_tableSize hσ m n).trans (by dsimp only [workspaceBound]; omega))
  have hfS : Fits w ((3 ^ t * σ ^ t) * (3 ^ t * σ ^ t)) :=
    hfit _ (by dsimp only [tableSize, workspaceBound, t] at *; omega)
  have hfP : Fits w (m / t) :=
    hfit _ ((Nat.div_le_self m t).trans (by dsimp only [workspaceBound]; omega))
  have htl : t ≤ m + n + 2 := blockSize_le_add σ m n
  have hfnt : Fits w (n + t) := hfit _ (by dsimp only [workspaceBound]; omega)
  have hfnt1 : Fits w (n + t - 1) := hfit _ (by dsimp only [workspaceBound]; omega)
  have hfQ : Fits w ((n + t - 1) / t) :=
    hfit _ ((colBlocks_le (blockSize_pos σ m n)).trans (by dsimp only [workspaceBound]; omega))
  have hf4 : Fits w 4 := hfit 4 (by dsimp only [workspaceBound]; omega)
  have hfY : Fits w (4 + m) := hfit _ (by dsimp only [workspaceBound]; omega)
  have hfBuf : Fits w (4 + m + n) := hfit _ (by dsimp only [workspaceBound]; omega)
  have hfTH : Fits w (4 + m + n + t) := hfit _ (baseBufHAddr_add_t_le hσ m n)
  have hfTV : Fits w (4 + m + n + t + tableSize σ m n) := hfit _ (baseTHAddr_add_S_le hσ m n)
  have hfU : Fits w (4 + m + n + t + tableSize σ m n + tableSize σ m n) :=
    hfit _ (baseTVAddr_add_S_le hσ m n)
  have hfV : Fits w (4 + m + n + t + tableSize σ m n + tableSize σ m n + m / t) :=
    hfit _ (baseUAddr_add_P_le hσ m n)
  have hfH : Fits w
      (4 + m + n + t + tableSize σ m n + tableSize σ m n + m / t + colBlocks t n) :=
    hfit _ (baseVAddr_add_Q_le hσ m n)
  have hfHRow : Fits w
      (4 + m + n + t + tableSize σ m n + tableSize σ m n + m / t + colBlocks t n +
        colBlocks t n) := hfit _ (baseHAddr_add_Q_le hσ m n)
  have hS_eq : (3 ^ t * σ ^ t) * (3 ^ t * σ ^ t) = tableSize σ m n := rfl
  have hQ_eq : (n + t - 1) / t = colBlocks t n := rfl
  wram_exec [hs6_zero, hs6_one, hs6_two, hs6_three, hs6_sig, hs6_m, hs6_n, hs6_t, hs6_p3,
    hs6_ps, hfProd, hfS, hS_eq, hfP, hfnt, hfnt1, hfQ, hQ_eq, hf4, hfY, hfBuf, hfTH, hfTV,
    hfU, hfV, hfH, hfHRow]
  refine ⟨by wram_simp [hs6_mem, hs5'], ?_⟩
  refine ⟨by wram_simp [hs6_zero], by wram_simp [hs6_one], by wram_simp [hs6_two],
    by wram_simp [hs6_three], by wram_simp [hs6_sig], by wram_simp [hs6_m],
    by wram_simp [hs6_n], by wram_simp [hs6_t, t], by wram_simp [hs6_p3],
    by wram_simp [hs6_ps], by wram_simp [t], by wram_simp [t],
    by wram_simp [t], by wram_simp, by wram_simp, by wram_simp [baseBufHAddr],
    by wram_simp [baseTHAddr, baseBufHAddr, t],
    by wram_simp [baseTVAddr, baseTHAddr, baseBufHAddr, t],
    by wram_simp [baseUAddr, baseTVAddr, baseTHAddr, baseBufHAddr, t],
    by wram_simp [baseVAddr, baseUAddr, baseTVAddr, baseTHAddr, baseBufHAddr, t],
    by wram_simp [baseHAddr, baseVAddr, baseUAddr, baseTVAddr, baseTHAddr, baseBufHAddr, t],
    by wram_simp [baseHRowAddr, baseHAddr, baseVAddr, baseUAddr, baseTVAddr, baseTHAddr,
      baseBufHAddr, t]⟩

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
      y.regs rVCur = cellVOut (decide (x.regs rA = x.regs rB)) (x.regs rHIn) (x.regs rVCur) ∧
      ∀ i, i ≠ rDelta → i ≠ rB → i ≠ rVCur → y.regs i = x.regs i := by
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := hfit3.of_le (by decide)
  have hf2 : Fits w 2 := hfit3.of_le (by decide)
  have hsub (d v : ℕ) (hd : d ≤ 3) : Fits w (d - v) := hfit3.of_le (by omega)
  by_cases hc1 : x.regs rA = x.regs rB <;>
    by_cases hc2 : x.regs rHIn = 0 <;>
    by_cases hc3 : x.regs rVCur = 0 <;>
    (wram_exec [cellStepCode, h0, h2, hc1, hc2, hc3, hf0, hf1, hf2, hfit3, hsub]
     refine ⟨?_, ?_, fun i hi1 hi2 hi3 => by wram_simp [hi1, hi2, hi3]⟩
     · wram_simp
       simp [cellHOut, cellDiag, hc1, hc2, hc3]
     · wram_simp
       simp [cellVOut, cellDiag, hc1, hc2, hc3])

private theorem wp_cellStep_inc {σ m n w k : ℕ} (uSym vSym : Fin σ) {reg : Fin 38}
    (hr1 : reg ≠ rDelta) (hr2 : reg ≠ rB) (hr3 : reg ≠ rVCur) (hr4 : 23 ≤ reg.val)
    {s1 : Data 38} (hl1 : LayoutRegs σ m n s1)
    (ha : s1.regs rA = uSym.val) (hb : s1.regs rB = vSym.val) (hr : s1.regs reg = k)
    (hfit3 : Fits w 3) (hfInc : Fits w (k + 1)) {Q : Data 38 → ℕ → ℕ → Prop}
    (hQ : ∀ z, LayoutRegs σ m n z →
      z.mem = Function.update s1.mem (s1.regs rAddr)
        (cellHOut (decide (uSym = vSym)) (s1.regs rHIn) (s1.regs rVCur)) →
      z.regs rVCur = cellVOut (decide (uSym = vSym)) (s1.regs rHIn) (s1.regs rVCur) →
      z.regs reg = k + 1 →
      (∀ i, i ≠ reg → i ≠ rDelta → i ≠ rB → i ≠ rVCur → z.regs i = s1.regs i) → Q z 14 1) :
    WP w cellStepCode s1 fun s2 T₁ =>
      WP w ram[ reg ← reg + rOne ] s2 fun z T₂ => Q z T₁ T₂ := by
  have hdec : decide (s1.regs rA = s1.regs rB) = decide (uSym = vSym) := by
    rw [ha, hb]; exact decide_eq_decide.mpr Fin.ext_iff.symm
  obtain ⟨s2, he_cell, hs2_mem, hs2_v, hs2_fr⟩ := exec_cellStepCode hl1.zero hl1.two hfit3
  refine WP.of_execWithin he_cell ?_
  have hs2_reg : s2.regs reg = k := (hs2_fr reg hr1 hr2 hr3).trans hr
  have hs2_one : s2.regs rOne = 1 :=
    (hs2_fr _ (by decide) (by decide) (by decide)).trans hl1.one
  wram_exec [hs2_reg, hs2_one, hfInc]
  exact hQ _ (layoutRegs_set (layoutRegs_of_execWithin he_cell hl1) _ hr4)
    (by wram_simp [hs2_mem, hdec]) (by wram_simp [hr3.symm, hs2_v, hdec]) (by wram_simp)
    (fun i hi0 hi1 hi2 hi3 => by wram_simp [hi0, hs2_fr i hi1 hi2 hi3])

/-! ### Phase 2: Precomputation of `tableH` and `tableV` -/

private theorem exec_unpackBufHCode {σ m n w hInCode : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) {x : Data 38}
    (hlay : LayoutRegs σ m n x) (hrem : x.regs rRemV = hInCode)
    (hh : hInCode < 3 ^ blockSize σ m n) :
    ∃ y, ExecWithin w unpackBufHCode x y (7 * blockSize σ m n + 3) ∧
      LayoutRegs σ m n y ∧
      (∀ c : Fin (blockSize σ m n), y.mem (baseBufHAddr m n + c.val) = decodeDiff hInCode c) ∧
      (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + blockSize σ m n) → y.mem a = x.mem a) ∧
      ∀ i, i ≠ rCol → i ≠ rHIn → i ≠ rRemV → i ≠ rAddr → y.regs i = x.regs i := by
  let t := blockSize σ m n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  have hfitBuf : Fits w (baseBufHAddr m n + t) := hw.of_le (baseBufHAddr_add_t_le hσ m n)
  let Pinv (k : ℕ) (st : Data 38) : Prop :=
    LayoutRegs σ m n st ∧ st.regs rRemV = hInCode / 3 ^ k ∧
    (∀ c < k, st.mem (baseBufHAddr m n + c) = decodeRadix 3 c hInCode) ∧
    (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + t) → st.mem a = x.mem a) ∧
    ∀ i, i ≠ rCol → i ≠ rHIn → i ≠ rRemV → i ≠ rAddr → st.regs i = x.regs i
  obtain ⟨y, he, hylay, _, hymem, hyout, hyfr⟩ := exec_zero_loop_count w 5 rCol rT unpackBufHBody
    Pinv (fun _ _ h => h.1.rt)
    ⟨layoutRegs_set hlay _, by wram_simp [hrem]; simp, fun _ hc => absurd hc (Nat.not_lt_zero _),
      fun _ _ => rfl, fun i hi1 _ _ _ => by wram_simp [hi1]⟩
    fun st k hst hk_eq hk => by
      obtain ⟨hslay, hsrem, hsmem, hsout, hsfr⟩ := hst
      have hfMod : Fits w (hInCode / 3 ^ k % 3) := fits_div_mod_three hw
      have hfDiv : Fits w (hInCode / 3 ^ k / 3) := fits_div_pow_div hfitP3 hh
      have hfAddr : Fits w (baseBufHAddr m n + k) := hfitBuf.of_le (by omega)
      have hfInc : Fits w (k + 1) := hfitT.of_le (by omega)
      wram_exec [unpackBufHBody, hslay.one, hslay.three, hslay.baseBufH, hsrem, hk_eq,
        hfMod, hfDiv, hfAddr, hfInc]
      refine ⟨⟨by repeat first
            | exact hslay | apply layoutRegs_set (hr := by decide) | apply layoutRegs_write,
        by wram_simp [div_pow_div], ?_, ?_,
        fun i hi1 hi2 hi3 hi4 => by wram_simp [hi1, hi2, hi3, hi4, hsfr i hi1 hi2 hi3 hi4]⟩,
        by wram_simp⟩
      · intro c hc
        wram_simp [Data.write_mem]
        by_cases hck : c = k
        · subst hck; rw [Function.update_self]; rfl
        · rw [Function.update_of_ne (by omega)]; exact hsmem c (by omega)
      · intro a ha
        wram_simp [Data.write_mem]
        rw [Function.update_of_ne (by omega)]
        exact hsout a ha
  exact ⟨y, he.mono (by omega), hylay, fun c => hymem c.val c.isLt, hyout, hyfr⟩

private theorem exec_precompInnerLoopCode {σ m n w vCode : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) (uSym : Fin σ)
    (hPrev : Fin (blockSize σ m n) → ℕ) (vLeft : ℕ)
    {x : Data 38} (hlay : LayoutRegs σ m n x)
    (ha : x.regs rA = uSym.val) (hv : x.regs rVCur = vLeft)
    (hremV : x.regs rRemV = vCode) (hcol : x.regs rCol = 0)
    (hv_lt : vCode < σ ^ blockSize σ m n)
    (hbuf : ∀ c : Fin (blockSize σ m n), x.mem (baseBufHAddr m n + c.val) = hPrev c) :
    ∃ y, ExecWithin w precompInnerLoopCode x y (21 * blockSize σ m n + 2) ∧
      LayoutRegs σ m n y ∧
      y.regs rVCur = (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft
        (blockSize σ m n) le_rfl).vRight ∧
      (∀ c : Fin (blockSize σ m n), y.mem (baseBufHAddr m n + c.val) =
        (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft
          (blockSize σ m n) le_rfl).hRow c) ∧
      (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + blockSize σ m n) → y.mem a = x.mem a) ∧
      ∀ i, i ≠ rCol → i ≠ rB → i ≠ rRemV → i ≠ rAddr → i ≠ rHIn → i ≠ rDelta → i ≠ rVCur →
        y.regs i = x.regs i := by
  let t := blockSize σ m n
  have hfitPS : Fits w (σ ^ t) := fits_pow_sigma hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  have hfitBuf : Fits w (baseBufHAddr m n + t) := hw.of_le (baseBufHAddr_add_t_le hσ m n)
  have hfit3 : Fits w 3 := hw.of_le (by dsimp only [workspaceBound]; omega)
  let Pinv (k : ℕ) (st : Data 38) : Prop :=
    ∃ hk : k ≤ t,
    LayoutRegs σ m n st ∧ st.regs rRemV = vCode / σ ^ k ∧
    st.regs rVCur = (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft k hk).vRight ∧
    (∀ c : Fin t, st.mem (baseBufHAddr m n + c.val) =
      (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft k hk).hRow c) ∧
    (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + t) → st.mem a = x.mem a) ∧
    ∀ i, i ≠ rCol → i ≠ rB → i ≠ rRemV → i ≠ rAddr → i ≠ rHIn → i ≠ rDelta → i ≠ rVCur →
      st.regs i = x.regs i
  obtain ⟨y, he, _, hylay, _, hyv, hybuf, hyout, hyfr⟩ :=
    exec_loop_count_from w 19 precompInnerBody Pinv
      (fun _ _ ⟨_, hl, _⟩ => hl.rt) hcol (Nat.zero_le t)
    ⟨Nat.zero_le t, hlay, by simp [hremV], hv, hbuf, fun _ _ => rfl,
      fun _ _ _ _ _ _ _ _ => rfl⟩
    fun st k hst hk_eq hk => by
      obtain ⟨hk_le, hslay, hsrem, hsv, hsbuf, hsout, hsfr⟩ := hst
      have hsa : st.regs rA = uSym.val :=
        (hsfr rA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans ha
      have hfB : Fits w (vCode / σ ^ k % σ) := fits_div_mod_sigma hσ hw
      have hfDiv : Fits w (vCode / σ ^ k / σ) := fits_div_pow_div hfitPS hv_lt
      have hfAddr : Fits w (baseBufHAddr m n + k) := hfitBuf.of_le (by omega)
      have hfInc : Fits w (k + 1) := hfitT.of_le (by omega)
      have hread : st.mem (baseBufHAddr m n + k) =
          (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft k hk_le).hRow ⟨k, hk⟩ :=
        hsbuf ⟨k, hk⟩
      refine WP.exists_execWithin ?_
      wram_exec [precompInnerBody, hslay.rsig, hslay.baseBufH, hsrem, hk_eq,
        hfB, hfDiv, hfAddr, hread]
      refine WP.name fun s1 hs1 => ?_
      have hl1 : LayoutRegs σ m n s1 :=
        hs1 ▸ by repeat first | exact hslay | apply layoutRegs_set (hr := by decide)
      have hs1_hin : s1.regs rHIn =
          (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft k hk_le).hRow ⟨k, hk⟩ :=
        hs1 ▸ by wram_simp [hread]
      have hs1_vcur : s1.regs rVCur =
          (rowStepPrefix uSym (decodeSym σ hσ vCode) hPrev vLeft k hk_le).vRight :=
        hs1 ▸ by wram_simp [hsv]
      have hs1_addr : s1.regs rAddr = baseBufHAddr m n + k := hs1 ▸ by wram_simp
      have hs1_mem : s1.mem = st.mem := hs1 ▸ rfl
      refine wp_cellStep_inc uSym (decodeSym σ hσ vCode ⟨k, hk⟩) (reg := rCol)
        (by decide) (by decide) (by decide) (by decide) hl1
        (hs1 ▸ by wram_simp [hsa])
        (hs1 ▸ by wram_simp [decodeSym, decodeRadix])
        (hs1 ▸ by wram_simp [hk_eq]) hfit3 hfInc
        fun z hzlay hzmem hzv hzcol hzfr => ?_
      refine ⟨le_rfl, ⟨hk, hzlay, ?_, by rw [hzv, hs1_hin, hs1_vcur]; rfl, ?_, ?_, ?_⟩, hzcol⟩
      · rw [hzfr _ (by decide) (by decide) (by decide) (by decide), hs1]
        wram_simp [div_pow_div]
      · intro c
        rw [hzmem, hs1_addr, hs1_mem, hs1_hin, hs1_vcur]
        dsimp only [rowStepPrefix]
        by_cases hck : c = ⟨k, hk⟩
        · subst hck
          simp only [Function.update_self]
        · have hne : baseBufHAddr m n + c.val ≠ baseBufHAddr m n + k :=
            fun h => hck (Fin.ext (Nat.add_left_cancel h))
          rw [Function.update_of_ne hne, Function.update_of_ne hck, hsbuf c]
      · intro a ha'
        rw [hzmem, hs1_addr, hs1_mem, Function.update_of_ne (by omega)]
        exact hsout a ha'
      · intro i hi1 hi2 hi3 hi4 hi5 hi6 hi7
        rw [hzfr i hi1 hi6 hi2 hi7]
        have hs1_i : s1.regs i = st.regs i := hs1 ▸ by wram_simp [hi2, hi3, hi4, hi5]
        exact hs1_i.trans (hsfr i hi1 hi2 hi3 hi4 hi5 hi6 hi7)
  exact ⟨y, he.mono (by omega), hylay, hyv, hybuf, hyout, hyfr⟩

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
    rw [Function.update_self]
  have hpack_eq : prevPack = packRadix 3 r gNext := by
    dsimp only [prevPack, packRadix]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i < r := Finset.mem_range.mp hi
    have hit : i < t := by omega
    dsimp only [gNext]
    rw [dite_eq_left hit, dite_eq_left hit]
    dsimp only [blockTransitionPrefix]
    rw [Function.update_of_ne (fun h => by cases h; omega)]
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
      LayoutRegs σ m n y ∧
      y.regs rOutCode = encodedBlockVOut σ hσ (blockSize σ m n) uCode vCode hInCode vInCode ∧
      (∀ c : Fin (blockSize σ m n), y.mem (baseBufHAddr m n + c.val) =
        (blockTransition (t := blockSize σ m n) (decodeSym σ hσ uCode) (decodeSym σ hσ vCode)
          (decodeDiff hInCode) (decodeDiff vInCode)).hOut c) ∧
      (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + blockSize σ m n) → y.mem a = x.mem a) ∧
      y.regs rIdx = x.regs rIdx := by
  let t := blockSize σ m n
  let uF := decodeSym σ hσ uCode (t := t)
  let vF := decodeSym σ hσ vCode (t := t)
  let hF := decodeDiff hInCode (t := t)
  let vInF := decodeDiff vInCode (t := t)
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hσ hw
  have hfitPS : Fits w (σ ^ t) := fits_pow_sigma hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  have hf1 : Fits w 1 := hw.of_le (by dsimp only [workspaceBound]; omega)
  let Pinv (r : ℕ) (st : Data 38) : Prop :=
    ∃ hr : r ≤ t,
    LayoutRegs σ m n st ∧ st.regs rVCode = vCode ∧ st.regs rIdx = x.regs rIdx ∧
    st.regs rRemU = uCode / σ ^ r ∧ st.regs rRemVIn = vInCode / 3 ^ r ∧
    st.regs rPow = 3 ^ r ∧
    st.regs rOutCode = packRadix 3 r (fun i =>
      if hi : i < t then (blockTransitionPrefix uF vF hF vInF r hr).vOut ⟨i, hi⟩ else 0) ∧
    (∀ c : Fin t, st.mem (baseBufHAddr m n + c.val) =
      (blockTransitionPrefix uF vF hF vInF r hr).hOut c) ∧
    (∀ a, ¬(baseBufHAddr m n ≤ a ∧ a < baseBufHAddr m n + t) → st.mem a = x.mem a)
  refine WP.exists_execWithin ?_
  wram_exec [precompOuterLoopCode, hf1]
  refine wp_loop_count_zero w (21 * t + 12) (N := t) precompOuterBody Pinv
    (fun _ _ ⟨_, hl, _⟩ => hl.rt) (by wram_simp)
    ⟨Nat.zero_le t, by repeat first | exact hlay | apply layoutRegs_set (hr := by decide),
      by wram_simp [hv], by wram_simp, by wram_simp [hu, pow_zero], by wram_simp [hvi, pow_zero],
      by wram_simp [pow_zero], by wram_simp [packRadix], hbuf, fun _ _ => rfl⟩
    (fun st r hst hr_eq hr => by
      obtain ⟨hr_le, hslay, hsvcode, hsidx, hsremU, hsremVIn, hspow, hsoutC, hsbuf, hsoutM⟩ := hst
      have hfA : Fits w (uCode / σ ^ r % σ) := fits_div_mod_sigma hσ hw
      have hfDivU : Fits w (uCode / σ ^ r / σ) := fits_div_pow_div hfitPS hu_lt
      have hfV : Fits w (vInCode / 3 ^ r % 3) := fits_div_mod_three hw
      have hfDivV : Fits w (vInCode / 3 ^ r / 3) := fits_div_pow_div hfitP3 hvi_lt
      refine WP.exists_execWithin ?_
      wram_exec [precompOuterBody, hslay.rsig, hslay.three, hsremU, hsremVIn, hsvcode,
        hfA, hfDivU, hfV, hfDivV]
      refine WP.name fun s1 hs1 => ?_
      have hl1 : LayoutRegs σ m n s1 :=
        hs1 ▸ by repeat first | exact hslay | apply layoutRegs_set (hr := by decide)
      obtain ⟨s2, he_in, hl2, hs2_v, hs2_buf, hs2_outM, hs2_fr⟩ :=
        exec_precompInnerLoopCode hσ hw (uF ⟨r, hr⟩)
          (blockTransitionPrefix uF vF hF vInF r hr_le).hOut (vInF ⟨r, hr⟩) hl1
          (hs1 ▸ by wram_simp [uF, decodeSym, decodeRadix])
          (hs1 ▸ by wram_simp [vInF, decodeDiff, decodeRadix])
          (hs1 ▸ by wram_simp) (hs1 ▸ by wram_simp) hv_lt (hs1 ▸ hsbuf)
      refine WP.of_execWithin he_in ?_
      have hs2_reg (reg : Fin 38) (h1 : reg ≠ rCol := by decide) (h2 : reg ≠ rB := by decide)
          (h3 : reg ≠ rRemV := by decide) (h4 : reg ≠ rAddr := by decide)
          (h5 : reg ≠ rHIn := by decide) (h6 : reg ≠ rDelta := by decide)
          (h7 : reg ≠ rVCur := by decide) : s2.regs reg = s1.regs reg :=
        hs2_fr reg h1 h2 h3 h4 h5 h6 h7
      have hs2_pow : s2.regs rPow = 3 ^ r := (hs2_reg rPow).trans (hs1 ▸ by wram_simp [hspow])
      have hs2_outC : s2.regs rOutCode = packRadix 3 r (fun i =>
          if hi : i < t then (blockTransitionPrefix uF vF hF vInF r hr_le).vOut ⟨i, hi⟩
          else 0) :=
        (hs2_reg rOutCode).trans (hs1 ▸ by wram_simp [hsoutC])
      have hs2_row : s2.regs rRow = r := (hs2_reg rRow).trans (hs1 ▸ by wram_simp [hr_eq])
      obtain ⟨hfMul, hfAdd, hf3r1, hpack_step⟩ :=
        packRadix_vOut_step (uF := uF) (vF := vF) (hF := hF) (vInF := vInF) hfitP3 hr
      have hfInc : Fits w (r + 1) := hfitT.of_le (by omega)
      wram_exec [hl2.one, hl2.three, hs2_pow, hs2_v, hs2_outC, hs2_row, hfMul, hfAdd, hf3r1,
        hfInc]
      refine ⟨⟨hr, by repeat first | exact hl2 | apply layoutRegs_set (hr := by decide),
        (by wram_simp : _ = s2.regs rVCode).trans
          ((hs2_reg rVCode).trans (hs1 ▸ by wram_simp [hsvcode])),
        (by wram_simp : _ = s2.regs rIdx).trans
          ((hs2_reg rIdx).trans (hs1 ▸ by wram_simp [hsidx])),
        (by wram_simp : _ = s2.regs rRemU).trans
          ((hs2_reg rRemU).trans (hs1 ▸ by wram_simp [div_pow_div])),
        (by wram_simp : _ = s2.regs rRemVIn).trans
          ((hs2_reg rRemVIn).trans (hs1 ▸ by wram_simp [div_pow_div])),
        by wram_simp [pow_succ],
        by wram_simp [hpack_step],
        fun c => hs2_buf c,
        fun a ha' => (hs2_outM a ha').trans (hs1 ▸ hsoutM a ha')⟩, by wram_simp⟩)
    fun _ ⟨_, hylay, _, hyidx, _, _, _, hyoutC, hybuf, hyoutM⟩ =>
      ⟨by dsimp only [t]; nlinarith, hylay, hyoutC, hybuf, hyoutM, hyidx⟩

private theorem exec_packBufHCode {σ m n w : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) (f : Fin (blockSize σ m n) → ℕ)
    (hf : ∀ c, f c ≤ 2) {x : Data 38} (hlay : LayoutRegs σ m n x)
    (hbuf : ∀ c : Fin (blockSize σ m n), x.mem (baseBufHAddr m n + c.val) = f c) :
    ∃ y, ExecWithin w packBufHCode x y (8 * blockSize σ m n + 5) ∧
      LayoutRegs σ m n y ∧ y.mem = x.mem ∧
      y.regs rOutCode = packRadix 3 (blockSize σ m n)
        (fun c => if hc : c < blockSize σ m n then f ⟨c, hc⟩ else 0) ∧
      y.regs rIdx = x.regs rIdx := by
  let t := blockSize σ m n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  have hfitBuf : Fits w (baseBufHAddr m n + t) := hw.of_le (baseBufHAddr_add_t_le hσ m n)
  have hf1 : Fits w 1 := hw.of_le (by dsimp only [workspaceBound]; omega)
  let g : ℕ → ℕ := fun c => if hc : c < t then f ⟨c, hc⟩ else 0
  let Pinv (k : ℕ) (st : Data 38) : Prop :=
    LayoutRegs σ m n st ∧ st.mem = x.mem ∧ st.regs rIdx = x.regs rIdx ∧
    st.regs rPow = 3 ^ k ∧ st.regs rOutCode = packRadix 3 k g
  refine WP.exists_execWithin ?_
  wram_exec [packBufHCode, hf1]
  exact wp_loop_count_zero w 6 (N := t) packBufHBody Pinv (fun _ _ h => h.1.rt) (by wram_simp)
    ⟨by repeat first | exact hlay | apply layoutRegs_set (hr := by decide),
      rfl, by wram_simp, by wram_simp [pow_zero], by wram_simp [packRadix]⟩
    (fun st k hst hk_eq hk => by
      obtain ⟨hslay, hsmem, hsidx, hspow, hsoutC⟩ := hst
      have hread : st.mem (baseBufHAddr m n + k) = g k := by
        rw [hsmem, hbuf ⟨k, hk⟩]
        dsimp only [g]
        rw [dite_eq_left hk]
      have hfAddr : Fits w (baseBufHAddr m n + k) := hfitBuf.of_le (by omega)
      obtain ⟨hfMul, hfAdd, hf3k1⟩ := fits_packRadix_step (by decide) hfitP3 g (fun i hi => by
        dsimp only [g]
        rw [dite_eq_left hi]
        have := hf ⟨i, hi⟩
        omega) hk
      have hfInc : Fits w (k + 1) := hfitT.of_le (by omega)
      wram_exec [packBufHBody, hslay.one, hslay.three, hslay.baseBufH, hspow, hsoutC, hk_eq,
        hread, hfAddr, hfMul, hfAdd, hf3k1, hfInc]
      exact ⟨⟨by repeat first | exact hslay | apply layoutRegs_set (hr := by decide),
        by wram_simp [hsmem], by wram_simp [hsidx],
        by wram_simp [pow_succ], by wram_simp [packRadix_step]⟩, by wram_simp⟩)
    fun _ ⟨hylay, hymem, hyidx, _, hyoutC⟩ => ⟨by omega, hylay, hymem, hyoutC, hyidx⟩

private theorem flatBlockIdx_decode_eq {σ t uC vC hInC vInC : ℕ} (hσ : 1 ≤ σ)
    (hv : vC < σ ^ t) (hh : hInC < 3 ^ t) (hvi : vInC < 3 ^ t) :
    let idx := flatBlockIdx σ t uC vC hInC vInC
    idx % 3 ^ t = vInC ∧ idx / 3 ^ t % 3 ^ t = hInC ∧
      idx / 3 ^ t / 3 ^ t % σ ^ t = vC ∧ idx / 3 ^ t / 3 ^ t / σ ^ t = uC := by
  intro idx
  have hp3 : 0 < 3 ^ t := Nat.pow_pos (by decide)
  have hps : 0 < σ ^ t := Nat.pow_pos hσ
  have hmod1 : idx % 3 ^ t = vInC := by
    dsimp only [idx, flatBlockIdx]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hvi]
  have hdiv1 : idx / 3 ^ t = (uC * σ ^ t + vC) * 3 ^ t + hInC := by
    dsimp only [idx, flatBlockIdx]
    rw [Nat.mul_comm _ (3 ^ t), Nat.mul_add_div hp3, Nat.div_eq_of_lt hvi, Nat.add_zero]
  have hmod2 : idx / 3 ^ t % 3 ^ t = hInC := by
    rw [hdiv1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hh]
  have hdiv2 : idx / 3 ^ t / 3 ^ t = uC * σ ^ t + vC := by
    rw [hdiv1, Nat.mul_comm _ (3 ^ t), Nat.mul_add_div hp3, Nat.div_eq_of_lt hh, Nat.add_zero]
  have hmod3 : idx / 3 ^ t / 3 ^ t % σ ^ t = vC := by
    rw [hdiv2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
  have hdiv3 : idx / 3 ^ t / 3 ^ t / σ ^ t = uC := by
    rw [hdiv2, Nat.mul_comm _ (σ ^ t), Nat.mul_add_div hps, Nat.div_eq_of_lt hv, Nat.add_zero]
  exact ⟨hmod1, hmod2, hmod3, hdiv3⟩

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
      LayoutRegs σ m n y ∧ y.regs rIdx = idx + 1 ∧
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
  have hfitTH : Fits w (baseTHAddr σ m n + S) := hw.of_le (baseTHAddr_add_S_le hσ m n)
  have hfitTV : Fits w (baseTVAddr σ m n + S) := hw.of_le (baseTVAddr_add_S_le hσ m n)
  obtain ⟨hu_lt, hv_lt, hh_lt, hvi_lt, _⟩ := flatBlockIdx_decode (t := t) hσ hidx
  let vInC := idx % 3 ^ t
  let q1 := idx / 3 ^ t
  let hInC := q1 % 3 ^ t
  let q2 := q1 / 3 ^ t
  let vC := q2 % σ ^ t
  let uC := q2 / σ ^ t
  have hfvi : Fits w vInC := hfitS.of_le ((Nat.mod_le _ _).trans hidx.le)
  have hfq1 : Fits w q1 := hfitS.of_le ((Nat.div_le_self _ _).trans hidx.le)
  have hfh : Fits w hInC :=
    hfitS.of_le ((Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans hidx.le))
  have hfq2 : Fits w q2 :=
    hfitS.of_le ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hidx.le))
  have hfv : Fits w vC := hfitS.of_le
    ((Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hidx.le)))
  have hfu : Fits w uC := hfitS.of_le
    ((Nat.div_le_self _ _).trans
      ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hidx.le)))
  refine WP.exists_execWithin ?_
  wram_exec [buildTablesBody, hslay.rp3, hslay.rps, hidx_eq, hfvi, hfq1, hfh, hfq2, hfv, hfu]
  refine WP.name fun s1 hs1 => ?_
  have hl1 : LayoutRegs σ m n s1 :=
    hs1 ▸ by repeat first | exact hslay | apply layoutRegs_set (hr := by decide)
  have hs1_mem : s1.mem = st.mem := hs1 ▸ rfl
  obtain ⟨s2, he_unp, hl2, hs2_buf, hs2_out, hs2_fr⟩ :=
    exec_unpackBufHCode hσ hw hl1 (hs1 ▸ by wram_simp [hInC, q1, t]) hh_lt
  refine WP.of_execWithin he_unp ?_
  have hs2_reg (reg : Fin 38) (h1 : reg ≠ rCol := by decide) (h2 : reg ≠ rHIn := by decide)
      (h3 : reg ≠ rRemV := by decide) (h4 : reg ≠ rAddr := by decide) :
      s2.regs reg = s1.regs reg := hs2_fr reg h1 h2 h3 h4
  have hs2_idx : s2.regs rIdx = idx := (hs2_reg rIdx).trans (hs1 ▸ by wram_simp [hidx_eq])
  obtain ⟨s3, he_out, hl3, hs3_vOut, hs3_buf, hs3_out, hs3_idx⟩ :=
    exec_precompOuterLoopCode hσ hw hl2
      ((hs2_reg rRemU).trans (hs1 ▸ by wram_simp [uC, q2, q1, t]))
      ((hs2_reg rVCode).trans (hs1 ▸ by wram_simp [vC, q2, q1, t]))
      ((hs2_reg rRemVIn).trans (hs1 ▸ by wram_simp [vInC, t]))
      hu_lt hv_lt hvi_lt hs2_buf
  refine WP.seq (WP.of_execWithin he_out ?_)
  have hs3_idx' : s3.regs rIdx = idx := hs3_idx.trans hs2_idx
  have hfAddrTV : Fits w (baseTVAddr σ m n + idx) := hfitTV.of_le (by omega)
  wram_exec [hl3.baseTV, hs3_idx', hs3_vOut, hfAddrTV]
  refine WP.name fun s4 hs4 => ?_
  have hl4 : LayoutRegs σ m n s4 := hs4 ▸ layoutRegs_write (layoutRegs_set hl3 _) _ _
  have hs4_mem : s4.mem = Function.update s3.mem (baseTVAddr σ m n + idx)
      (encodedBlockVOut σ hσ t uC vC hInC vInC) :=
    hs4 ▸ by wram_simp [Data.write_mem, t]
  have hs4_buf : ∀ c : Fin t, s4.mem (baseBufHAddr m n + c.val) =
      (blockTransition (t := t) (decodeSym σ hσ uC) (decodeSym σ hσ vC)
        (decodeDiff hInC) (decodeDiff vInC)).hOut c := fun c => by
    rw [hs4_mem, Function.update_of_ne (by dsimp only [baseTVAddr, baseTHAddr]; have := c.isLt; omega)]
    exact hs3_buf c
  obtain ⟨s5, he_pk, hl5, hs5_mem, hs5_hOut, hs5_idx⟩ :=
    exec_packBufHCode hσ hw _ (blockTransition_hOut_le_two _ _ _ _) hl4 hs4_buf
  refine WP.of_execWithin he_pk ?_
  have hs5_idx' : s5.regs rIdx = idx := hs5_idx.trans (hs4 ▸ by wram_simp [hs3_idx'])
  have hfAddrTH : Fits w (baseTHAddr σ m n + idx) := hfitTH.of_le (by omega)
  have hfInc : Fits w (idx + 1) := hfitS.of_le (by omega)
  wram_exec [hl5.baseTH, hl5.one, hs5_idx', hs5_hOut, hfAddrTH, hfInc]
  refine ⟨by dsimp only [t]; omega,
    by repeat first | exact hl5 | apply layoutRegs_set (hr := by decide) | apply layoutRegs_write,
    by wram_simp, ?_, ?_⟩
  · intro a ha
    wram_simp [Data.write_mem, hs5_mem, hs4_mem]
    rw [Function.update_of_ne (by dsimp only [baseTHAddr]; omega),
      Function.update_of_ne (by dsimp only [baseTVAddr, baseTHAddr]; omega),
      hs3_out a (by omega), hs2_out a (by omega), hs1_mem]
    exact hsin a ha
  · intro j hj
    dsimp only
    wram_simp [Data.write_mem, hs5_mem, hs4_mem]
    by_cases hji : j = idx
    · subst hji
      refine ⟨by rw [Function.update_self]; rfl, ?_⟩
      rw [Function.update_of_ne (by dsimp only [baseTVAddr, baseTHAddr]; omega), Function.update_self]
    · obtain ⟨hTHj, hTVj⟩ := hstab j (by omega)
      refine ⟨?_, ?_⟩
      · rw [Function.update_of_ne (by omega),
          Function.update_of_ne (by dsimp only [baseTVAddr, baseTHAddr]; omega),
          hs3_out _ (by dsimp only [baseTHAddr]; omega),
          hs2_out _ (by dsimp only [baseTHAddr]; omega), hs1_mem]
        exact hTHj
      · rw [Function.update_of_ne (by dsimp only [baseTVAddr, baseTHAddr]; omega),
          Function.update_of_ne (by omega),
          hs3_out _ (by dsimp only [baseTVAddr, baseTHAddr]; omega),
          hs2_out _ (by dsimp only [baseTVAddr, baseTHAddr]; omega), hs1_mem]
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
    LayoutRegs σ m n st ∧
    (∀ a < baseBufHAddr m n, st.mem a = x.mem a) ∧
    (∀ j < idx,
      let vInC := j % 3 ^ t
      let hInC := j / 3 ^ t % 3 ^ t
      let vC := j / 3 ^ t / 3 ^ t % σ ^ t
      let uC := j / 3 ^ t / 3 ^ t / σ ^ t
      st.mem (baseTHAddr σ m n + j) = encodedBlockHOut σ hσ t uC vC hInC vInC ∧
      st.mem (baseTVAddr σ m n + j) = encodedBlockVOut σ hσ t uC vC hInC vInC)
  obtain ⟨y, he, hylay, hyin, hytab⟩ :=
    exec_zero_loop_count w (21 * t ^ 2 + 29 * t + 24) rIdx rS buildTablesBody Pinv
      (fun _ _ h => h.1.rs)
    ⟨layoutRegs_set hlay _, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    fun st idx ⟨hslay, hsin, hstab⟩ hidx_eq hidx => by
      obtain ⟨z, hez, hzlay, hzidx, hzin, hztab⟩ :=
        exec_buildTablesBody hσ hw hslay hidx_eq hidx hsin hstab
      exact ⟨z, hez, ⟨hzlay, hzin, hztab⟩, hzidx⟩
  have hstep_bd : 1 + (S * (21 * t ^ 2 + 29 * t + 24 + 2) + 2) ≤ 76 * (S * t ^ 2) + 3 := by
    have hpoly : 21 * t ^ 2 + 29 * t + 26 ≤ 76 * t ^ 2 := by nlinarith
    have hmul : S * (21 * t ^ 2 + 29 * t + 26) ≤ S * (76 * t ^ 2) := Nat.mul_le_mul_left S hpoly
    nlinarith
  refine ⟨y, he.mono (by dsimp only [S, t] at hstep_bd ⊢; omega), hylay, hyin, ?_⟩
  intro uC vC hInC vInC hu hv hh hvi
  have htab := hytab _ (flatBlockIdx_lt hu hv hh hvi)
  obtain ⟨hmod1, hmod2, hmod3, hdiv3⟩ := flatBlockIdx_decode_eq hσ hv hh hvi
  simpa only [hmod1, hmod2, hmod3, hdiv3] using htab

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
    (hlim : ∀ st, LayoutRegs σ m n st → st.regs limReg = N)
    (hbase : ∀ st, LayoutRegs σ m n st → st.regs baseReg = baseAddr)
    (hfitBase : Fits w (baseAddr + N))
    (hfitNt : Fits w (N * blockSize σ m n))
    (hfitIncN : ∀ idx < N, Fits w (idx + 1))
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
  have hf1 : Fits w 1 := hw.of_le (by unfold workspaceBound; omega)
  let Pinv (idx : ℕ) (st : Data 38) : Prop :=
    LayoutRegs σ m n st ∧
    (∀ a < baseAddr, st.mem a = x.mem a) ∧
    (∀ idx' < idx, st.mem (baseAddr + idx') = packRadix σ t (blockFn idx'))
  obtain ⟨y, he, hylay, hylow, hyblk⟩ :=
    exec_zero_loop_count w (t * (B + 2) + 9) rIdx limReg
      ram[ rOutCode ← #0;
           rPow ← #1;
           rCol ← #0;
           rRow ← rIdx * rT;
           while rCol < rT do [ ⟪innerBody⟫ ];
           rAddr ← baseReg + rIdx;
           *rAddr ← rOutCode;
           rIdx ← rIdx + rOne ] Pinv
      (fun st _ h => hlim st h.1)
      ⟨layoutRegs_set hlay _, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      fun st idx hst hidx_eq hidx => by
        obtain ⟨hslay, hslow, hsblk⟩ := hst
        have hfidxt : Fits w (idx * t) := hfitNt.of_le (Nat.mul_le_mul_right t hidx.le)
        let Pin (k : ℕ) (q : Data 38) : Prop :=
          LayoutRegs σ m n q ∧ q.mem = st.mem ∧ q.regs rIdx = idx ∧ q.regs rRow = idx * t ∧
          q.regs rPow = σ ^ k ∧ q.regs rOutCode = packRadix σ k (blockFn idx)
        refine WP.exists_execWithin ?_
        wram_exec [hslay.rt, hidx_eq, hf1, hfidxt]
        refine wp_loop_count_zero w B (N := t) innerBody Pin (fun _ _ h => h.1.rt) (by wram_simp)
          ⟨by repeat first | exact hslay | apply layoutRegs_set (hr := by decide),
            rfl, by wram_simp [hidx_eq], by wram_simp; rfl, by wram_simp; simp,
            by wram_simp [packRadix]; simp⟩
          (fun st' k hst' hk_eq hk => by
            obtain ⟨hqlay, hqmem, hqidx, hqrow, hqpow, hqout⟩ := hst'
            obtain ⟨z, hez, h1, h2, h3, h4, h5, h6, h7⟩ :=
              hinner st idx hslay hslow hidx st' k hqlay hqmem hqidx hqrow hqpow hqout hk_eq hk
            exact ⟨z, hez, ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩)
          fun s2 ⟨hl2, hs2_mem, hs2_idx, _, _, hs2_out⟩ => ?_
        have hfAddr : Fits w (baseAddr + idx) := hfitBase.of_le (by omega)
        have hfInc : Fits w (idx + 1) := hfitIncN idx hidx
        wram_exec [hbase s2 hl2, hl2.one, hs2_idx, hs2_out, hfAddr, hfInc]
        refine ⟨⟨by repeat first
              | exact hl2 | apply layoutRegs_set (hr := by decide) | apply layoutRegs_write,
            ?_, ?_⟩, by wram_simp⟩
        · intro a ha
          wram_simp [Data.write_mem, hs2_mem]
          rw [Function.update_of_ne (by omega)]
          exact hslow a ha
        · intro idx' hidx'
          wram_simp [Data.write_mem, hs2_mem]
          by_cases heq : idx' = idx
          · subst heq; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hsblk idx' (by omega)
  exact ⟨y, he, hylay, hylow, hyblk⟩

private theorem exec_packUCode {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w)
    {x : Data 38} (hlay : LayoutRegs I.sigma I.src.length I.tgt.length x)
    (hxmem : ∀ i (hi : i < I.src.length), x.mem (4 + i) = (I.src[i]'hi).val) :
    ∃ y, ExecWithin w packUCode x y (20 * I.src.length + 3) ∧
      LayoutRegs I.sigma I.src.length I.tgt.length y ∧
      (∀ a < baseUAddr I.sigma I.src.length I.tgt.length, y.mem a = x.mem a) ∧
      (∀ p < I.src.length / blockSize I.sigma I.src.length I.tgt.length,
        y.mem (baseUAddr I.sigma I.src.length I.tgt.length + p) = srcBlockCode I p) := by
  let σ := I.sigma
  let m := I.src.length
  let n := I.tgt.length
  let t := blockSize σ m n
  let P := m / t
  have hσ : 1 ≤ σ := I.sigma_pos
  have hfitPS : Fits w (σ ^ t) := fits_pow_sigma hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  have hfitM : Fits w (4 + m) := hw.of_le (by dsimp only [workspaceBound]; omega)
  obtain ⟨y, he, hylay, hylow, hyu⟩ :=
    exec_packBlocksCode (σ := σ) (m := m) (n := n) (limReg := rP) (baseReg := rBaseU)
      (innerBody := packUInnerBody) (B := 7) (N := P) (baseAddr := baseUAddr σ m n) hw
      (fun p r => if h : p * t + r < m then (I.src[p * t + r]'h).val else 0) hlay
      (fun _ h => h.rp) (fun _ h => h.baseU)
      (hw.of_le (baseUAddr_add_P_le hσ m n))
      (hfitM.of_le ((Nat.div_mul_le_self m t).trans (by omega)))
      (fun p hp => fits_inc_rowBlocks hw hp)
      fun st p _ hslow hp q k hqlay hqmem hqidx hqrow hqpow hqout hk_eq hk => by
        change k < t at hk
        change q.regs rRow = p * t at hqrow
        have hpt_le : p * t + t ≤ m := by
          have h1 : (p + 1) * t ≤ P * t := Nat.mul_le_mul_right t hp
          have h2 : P * t ≤ m := Nat.div_mul_le_self m t
          nlinarith
        have hlt_m : p * t + k < m := by omega
        have hread : q.mem (4 + (p * t + k)) =
            if h : p * t + k < m then (I.src[p * t + k]'h).val else 0 := by
          rw [hqmem, hslow _ (by dsimp only [baseUAddr, baseTVAddr, baseTHAddr, baseBufHAddr]; omega),
            hxmem (p * t + k) hlt_m, dite_eq_left hlt_m]
        have hfOff : Fits w (p * t + k) := hfitM.of_le (by omega)
        have hfAddr : Fits w (4 + (p * t + k)) := hfitM.of_le (by omega)
        obtain ⟨hfMul, hfAdd, hfPow⟩ := fits_packRadix_step hσ hfitPS
          (fun r => if h : p * t + r < m then (I.src[p * t + r]'h).val else 0)
          (fun r hr => by
            rw [dite_eq_left (by omega)]
            exact (I.src[p * t + r]'(by omega)).isLt) hk
        have hfInc : Fits w (k + 1) := hfitT.of_le (by omega)
        wram_exec [packUInnerBody, hqlay.one, hqlay.rsig, hqlay.baseX, hqrow, hqpow, hqout, hk_eq,
          hread, hfOff, hfAddr, hfMul, hfAdd, hfPow, hfInc]
        exact ⟨by repeat first | exact hqlay | apply layoutRegs_set (hr := by decide),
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
  let σ := I.sigma
  let m := I.src.length
  let n := I.tgt.length
  let t := blockSize σ m n
  let Q := colBlocks t n
  have hσ : 1 ≤ σ := I.sigma_pos
  have hfitPS : Fits w (σ ^ t) := fits_pow_sigma hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  have hfitMN : Fits w (4 + m + n) := hw.of_le (by dsimp only [workspaceBound]; omega)
  have hfitQt : Fits w (Q * t) := fits_colBlocks_mul hw
  have hbuf_le_V : baseBufHAddr m n ≤ baseVAddr σ m n :=
    (baseBufHAddr_le_baseTHAddr σ m n).trans ((baseTHAddr_le_baseTVAddr σ m n).trans
      ((baseTVAddr_le_baseUAddr σ m n).trans (baseUAddr_le_baseVAddr σ m n)))
  let blockFn (q c : ℕ) : ℕ := if h : q * t + c < n then (I.tgt[q * t + c]'h).val else 0
  obtain ⟨y, he, hylay, hylow, hyv⟩ :=
    exec_packBlocksCode (σ := σ) (m := m) (n := n) (limReg := rQ) (baseReg := rBaseV)
      (innerBody := packVInnerBody) (B := 8) (N := Q) (baseAddr := baseVAddr σ m n) hw blockFn hlay
      (fun _ h => h.rq) (fun _ h => h.baseV)
      (hw.of_le (baseVAddr_add_Q_le hσ m n)) hfitQt
      (fun q hq => fits_inc_colBlocks hw hq)
      fun st q _ hslow hq st' k hqlay hqmem hqidx hqrow hqpow hqout hk_eq hk => by
        change k < t at hk
        change st'.regs rRow = q * t at hqrow
        have hqt_le : q * t + t ≤ Q * t := by
          have h1 : (q + 1) * t ≤ Q * t := Nat.mul_le_mul_right t hq
          nlinarith
        have hfOff : Fits w (q * t + k) := hfitQt.of_le (by omega)
        obtain ⟨hfMul, hfAdd, hfPow⟩ := fits_packRadix_step hσ hfitPS (blockFn q) (fun c _ => by
          dsimp only [blockFn]
          split_ifs with h
          · exact (I.tgt[q * t + c]'h).isLt
          · exact hσ) hk
        have hfInc : Fits w (k + 1) := hfitT.of_le (by omega)
        by_cases hlt_n : q * t + k < n
        · have hread : st'.mem (4 + m + (q * t + k)) = blockFn q k := by
            rw [hqmem, hslow _ (by dsimp only [baseBufHAddr] at hbuf_le_V; omega),
              hymem (q * t + k) hlt_n]
            dsimp only [blockFn]
            rw [dite_eq_left hlt_n]
          have hfAddr : Fits w (4 + m + (q * t + k)) := hfitMN.of_le (by omega)
          wram_exec [packVInnerBody, hqlay.one, hqlay.rn, hqlay.rsig, hqlay.baseY, hqrow, hqpow,
            hqout, hk_eq, hlt_n, hread, hfOff, hfAddr, hfMul, hfAdd, hfPow, hfInc]
          exact ⟨by repeat first | exact hqlay | apply layoutRegs_set (hr := by decide),
            by wram_simp [hqmem], by wram_simp [hqidx], by wram_simp [hqrow, t],
            by wram_simp [pow_succ], by wram_simp [packRadix_step], by wram_simp⟩
        · have hfk0 : blockFn q k = 0 := dite_eq_right hlt_n
          have hfAdd0 : Fits w (packRadix σ k (blockFn q) + 0 * σ ^ k) := by rwa [← hfk0]
          wram_exec [packVInnerBody, hqlay.one, hqlay.rn, hqlay.rsig, hqrow, hqpow, hqout, hk_eq,
            hlt_n, hfOff, hfAdd0, hfPow, hfInc]
          refine ⟨by repeat first | exact hqlay | apply layoutRegs_set (hr := by decide),
            by wram_simp [hqmem], by wram_simp [hqidx], by wram_simp [hqrow, t],
            by wram_simp [pow_succ], ?_, by wram_simp⟩
          wram_simp
          rw [← packRadix_step, hfk0, zero_mul, add_zero]
  have hstep : 1 + (Q * (t * (8 + 2) + 9 + 2) + 2) ≤ 10 * m + 31 * n + 23 := by
    have h := colBlocks_loop_steps_le (σ := σ) (m := m) (n := n) (a := 10) (b := 11)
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
  have hfitH : Fits w (baseHAddr σ m n + Q) := hw.of_le (baseHAddr_add_Q_le hσ m n)
  let Pinv (q : ℕ) (st : Data 38) : Prop :=
    LayoutRegs σ m n st ∧ st.regs rOutCode = 3 ^ t - 1 ∧
    (∀ a < baseHAddr σ m n, st.mem a = x.mem a) ∧
    (∀ q' < q, st.mem (baseHAddr σ m n + q') = 3 ^ t - 1)
  refine WP.exists_execWithin ?_
  have hfSub : Fits w (3 ^ t - 1) := hfitP3.of_le (Nat.sub_le _ 1)
  wram_exec [initHCode, hlay.rp3, hlay.one, hfSub]
  exact wp_loop_count_zero w 3 (N := Q) initHBody Pinv (fun _ _ h => h.1.rq) (by wram_simp)
    ⟨layoutRegs_set (layoutRegs_set hlay _) _, by wram_simp; rfl,
      fun _ _ => rfl, fun _ hq => absurd hq (Nat.not_lt_zero _)⟩
    (fun st q hst hq_eq hq => by
      obtain ⟨hslay, hsout, hslow, hsh⟩ := hst
      have hfAddr : Fits w (baseHAddr σ m n + q) := hfitH.of_le (by omega)
      have hfInc : Fits w (q + 1) := fits_inc_colBlocks hw hq
      wram_exec [initHBody, hslay.baseH, hslay.one, hsout, hq_eq, hfAddr, hfInc]
      refine ⟨⟨by repeat first
            | exact hslay | apply layoutRegs_set (hr := by decide) | apply layoutRegs_write,
        by wram_simp [hsout], ?_, ?_⟩, by wram_simp⟩
      · intro a ha; wram_simp [Data.write_mem]
        rw [Function.update_of_ne (by omega)]; exact hslow a ha
      · intro q' hq'; wram_simp [Data.write_mem]
        by_cases hqq : q' = q
        · subst hqq; rw [Function.update_self]
        · rw [Function.update_of_ne (by omega)]; exact hsh q' (by omega))
    fun _ ⟨hylay, _, hylow, hyh⟩ =>
      ⟨by have hQ : Q ≤ n := colBlocks_le ht_pos; dsimp only [Q, t] at hQ ⊢; omega,
        hylay, hylow, hyh⟩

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
  have hpi : p * t + t ≤ I.src.length := by
    have h1 : (p + 1) * t ≤ (I.src.length / t) * t := Nat.mul_le_mul_right t hp
    have h2 : (I.src.length / t) * t ≤ I.src.length := Nat.div_mul_le_self I.src.length t
    nlinarith
  have hqj : q * t + t ≤ yPad.length := by
    rw [length_padTarget I.sigma_pos ht_pos I.tgt]
    have h1 : (q + 1) * t ≤ colBlocks t I.tgt.length * t := Nat.mul_le_mul_right t hq
    nlinarith
  have hu : ∀ r : Fin t,
      decodeSym I.sigma I.sigma_pos (srcBlockCode I p) r = I.src[p * t + r.val]'(by omega) := by
    intro r
    apply Fin.ext
    dsimp only [decodeSym, srcBlockCode]
    rw [decodeRadix_packRadix I.sigma_pos _ (fun i _ => by
      split_ifs with h
      · exact (I.src[p * t + i]'h).isLt
      · exact I.sigma_pos) r.isLt, dite_eq_left (by dsimp only [t] at hpi ⊢; omega)]
  have hv : ∀ c : Fin t,
      decodeSym I.sigma I.sigma_pos (tgtBlockCode I q) c = yPad[q * t + c.val]'(by omega) := by
    intro c
    apply Fin.ext
    dsimp only [decodeSym, tgtBlockCode]
    rw [decodeRadix_packRadix I.sigma_pos _ (fun i _ => by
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
    rw [decodeRadix_packRadix (by decide) _ (fun k hk => by
      rw [ite_eq_left hk]; have := horizDiff_le_two I.src yPad (p * t) (q * t + k); omega) c.isLt,
      ite_eq_left c.isLt]
  have hvi : ∀ r : Fin t, decodeDiff (packRadix 3 t fun k =>
      if k < t then vertDiff I.src yPad (p * t + k) (q * t) else 0) r =
      vertDiff I.src yPad (p * t + r.val) (q * t) := by
    intro r
    dsimp only [decodeDiff]
    rw [decodeRadix_packRadix (by decide) _ (fun k hk => by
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
    (hqidx : st'.regs rIdx = p) (hqU : st'.regs rRemU = srcBlockCode I p)
    (hqVIn : st'.regs rRemVIn = tileVCode I p q)
    (hq_eq : st'.regs rJ = q)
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
      LayoutRegs σ m n z ∧ z.regs rIdx = p ∧ z.regs rRemU = srcBlockCode I p ∧
      z.regs rRemVIn = tileVCode I p (q + 1) ∧
      (∀ a < baseHAddr σ m n, z.mem a = x.mem a) ∧
      (∀ q' < Q, z.mem (baseHAddr σ m n + q') =
        if q' < q + 1 then tileHCode I (p + 1) q' else tileHCode I p q') ∧
      z.regs rJ = q + 1 := by
  let σ := I.sigma
  let hσ := I.sigma_pos
  let m := I.src.length
  let n := I.tgt.length
  let t := blockSize σ m n
  let Q := colBlocks t n
  let S := tableSize σ m n
  let yPad := padTarget σ hσ t I.tgt
  have hfitS : Fits w S := fits_tableSize hσ hw
  have hfitTH : Fits w (baseTHAddr σ m n + S) := hw.of_le (baseTHAddr_add_S_le hσ m n)
  have hfitTV : Fits w (baseTVAddr σ m n + S) := hw.of_le (baseTVAddr_add_S_le hσ m n)
  have hfitV : Fits w (baseVAddr σ m n + Q) := hw.of_le (baseVAddr_add_Q_le hσ m n)
  have hfitH : Fits w (baseHAddr σ m n + Q) := hw.of_le (baseHAddr_add_Q_le hσ m n)
  have hTV_le_H : baseTVAddr σ m n + S ≤ baseHAddr σ m n :=
    (baseUAddr_le_baseVAddr σ m n).trans (baseVAddr_le_baseHAddr σ m n)
  have hTH_le_H : baseTHAddr σ m n + S ≤ baseHAddr σ m n :=
    (baseTVAddr_le_baseUAddr σ m n).trans hTV_le_H
  have hhCode_lt : tileHCode I p q < 3 ^ t :=
    packRadix_lt _ fun c hc => by
      rw [ite_eq_left hc]
      have := horizDiff_le_two I.src yPad (p * t) (q * t + c)
      omega
  have hvCode_lt : tileVCode I p q < 3 ^ t :=
    packRadix_lt _ fun r hr => by
      rw [ite_eq_left hr]
      have := vertDiff_le_two I.src yPad (p * t + r) (q * t)
      omega
  have hreadV : st'.mem (baseVAddr σ m n + q) = tgtBlockCode I q := by
    rw [hqlow _ (by dsimp only [baseHAddr, Q, t] at hq ⊢; omega)]
    exact hv q hq
  have hreadH : st'.mem (baseHAddr σ m n + q) = tileHCode I p q := by
    simpa only [Nat.lt_irrefl, ↓reduceIte] using hqH q hq
  let fidx := flatBlockIdx σ t (srcBlockCode I p) (tgtBlockCode I q) (tileHCode I p q) (tileVCode I p q)
  have hfidx_lt : fidx < S :=
    flatBlockIdx_lt (srcBlockCode_lt I p) (tgtBlockCode_lt I q) hhCode_lt hvCode_lt
  have hreadTab := htab (srcBlockCode I p) (tgtBlockCode I q) (tileHCode I p q) (tileVCode I p q)
    (srcBlockCode_lt I p) (tgtBlockCode_lt I q) hhCode_lt hvCode_lt
  have hreadTH : st'.mem (baseTHAddr σ m n + fidx) = tileHCode I (p + 1) q := by
    rw [hqlow _ (by omega), hreadTab.1]
    exact (encodedBlock_eq_rowDiffs I hp hq).1
  have hreadTV : st'.mem (baseTVAddr σ m n + fidx) = tileVCode I p (q + 1) := by
    rw [hqlow _ (by omega), hreadTab.2]
    exact (encodedBlock_eq_rowDiffs I hp hq).2
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := flatBlockIdx_prefix_le σ t (srcBlockCode I p)
    (tgtBlockCode I q) (tileHCode I p q) (tileVCode I p q)
  have hfAddrV : Fits w (baseVAddr σ m n + q) := hfitV.of_le (by omega)
  have hfAddrH : Fits w (baseHAddr σ m n + q) := hfitH.of_le (by omega)
  have hf1 := hfitS.of_le (hp1.trans hfidx_lt.le)
  have hf2 := hfitS.of_le (hp2.trans hfidx_lt.le)
  have hf3 := hfitS.of_le (hp3.trans hfidx_lt.le)
  have hf4 := hfitS.of_le (hp4.trans hfidx_lt.le)
  have hf5 := hfitS.of_le (hp5.trans hfidx_lt.le)
  have hf6 : Fits w fidx := hfitS.of_le hfidx_lt.le
  have hfTH : Fits w (baseTHAddr σ m n + fidx) := hfitTH.of_le (by omega)
  have hfTV : Fits w (baseTVAddr σ m n + fidx) := hfitTV.of_le (by omega)
  have hfIncQ : Fits w (q + 1) := fits_inc_colBlocks hw hq
  have hfidx_eq :
      ((srcBlockCode I p * σ ^ blockSize σ m n + tgtBlockCode I q) *
        3 ^ blockSize σ m n + tileHCode I p q) * 3 ^ blockSize σ m n + tileVCode I p q = fidx := rfl
  refine WP.exists_execWithin ?_
  wram_exec [tileInnerBody, hqlay.one, hqlay.rp3, hqlay.rps, hqlay.baseV, hqlay.baseH,
    hqlay.baseTH, hqlay.baseTV, hqU, hqVIn, hq_eq, hreadV, hreadH, hfAddrV, hfAddrH,
    hf1, hf2, hf3, hf4, hf5, hfidx_eq, hf6, hfTH, hfTV, hreadTH, hreadTV, hfIncQ]
  refine ⟨le_rfl, by repeat first
      | exact hqlay | apply layoutRegs_set (hr := by decide) | apply layoutRegs_write,
    by wram_simp [hqidx], by wram_simp [hqU], by wram_simp, ?_, ?_, by wram_simp⟩
  · intro a ha
    wram_simp [Data.write_mem]
    rw [Function.update_of_ne (by omega)]
    exact hqlow a ha
  · intro q' hq'
    wram_simp [Data.write_mem]
    by_cases hqq : q' = q
    · rw [hqq, Function.update_self, ite_eq_left (Nat.lt_succ_self q)]
    · rw [Function.update_of_ne (by omega), hqH q' hq']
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
      LayoutRegs σ m n y ∧ y.regs rIdx = p + 1 ∧
      (∀ a < baseHAddr σ m n, y.mem a = x.mem a) ∧
      (∀ q < Q, y.mem (baseHAddr σ m n + q) = tileHCode I (p + 1) q) := by
  let σ := I.sigma
  let hσ := I.sigma_pos
  let m := I.src.length
  let n := I.tgt.length
  let t := blockSize σ m n
  let P := m / t
  let Q := colBlocks t n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hσ hw
  have hfitU : Fits w (baseUAddr σ m n + P) := hw.of_le (baseUAddr_add_P_le hσ m n)
  have hU_le_H : baseUAddr σ m n + P ≤ baseHAddr σ m n := baseVAddr_le_baseHAddr σ m n
  have hreadU : st.mem (baseUAddr σ m n + p) = srcBlockCode I p := by
    rw [hslow _ (by omega)]
    exact hu p hp
  have hv0_eq : 3 ^ t - 1 = tileVCode I p 0 := by
    dsimp only [tileVCode]
    rw [← packRadix_allTwos t]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrt : r < t := Finset.mem_range.mp hr
    dsimp only
    rw [ite_eq_left hrt, zero_mul]
    have hlt_m : p * t + r < m := by
      have h1 : (p + 1) * t ≤ P * t := Nat.mul_le_mul_right t hp
      have h2 : P * t ≤ m := Nat.div_mul_le_self m t
      nlinarith
    rw [vertDiff_zero_right hlt_m]
  let Pin (q : ℕ) (st' : Data 38) : Prop :=
    LayoutRegs σ m n st' ∧ st'.regs rIdx = p ∧ st'.regs rRemU = srcBlockCode I p ∧
    st'.regs rRemVIn = tileVCode I p q ∧
    (∀ a < baseHAddr σ m n, st'.mem a = x.mem a) ∧
    (∀ q' < Q, st'.mem (baseHAddr σ m n + q') =
      if q' < q then tileHCode I (p + 1) q' else tileHCode I p q')
  refine WP.exists_execWithin ?_
  have hfAddrU : Fits w (baseUAddr σ m n + p) := hfitU.of_le (by omega)
  have hfSub : Fits w (3 ^ t - 1) := hfitP3.of_le (Nat.sub_le _ 1)
  wram_exec [tileOuterBody, hslay.baseU, hslay.rp3, hslay.one, hp_eq, hreadU, hfAddrU, hfSub]
  refine wp_loop_count_zero w 17 (N := Q) tileInnerBody Pin (fun _ _ h => h.1.rq) (by wram_simp)
    ⟨by repeat first | exact hslay | apply layoutRegs_set (hr := by decide),
      by wram_simp [hp_eq], by wram_simp, by wram_simp [hv0_eq], hslow,
      fun q' hq' => by simp only [Nat.not_lt_zero, ↓reduceIte]; exact hsh q' hq'⟩
    (fun st' q ⟨hqlay, hqidx, hqU, hqVIn, hqlow, hqH⟩ hq_eq hq => by
      obtain ⟨z, hez, h1, h2, h3, h4, h5, h6, h7⟩ :=
        exec_tileInnerBody I hw hp hq hqlay hqidx hqU hqVIn hq_eq htab hv hqlow hqH
      exact ⟨z, hez, ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩)
    fun _ ⟨hl2, hs2_idx, _, _, hs2_low, hs2_H⟩ => ?_
  have hfIncP : Fits w (p + 1) := fits_inc_rowBlocks hw hp
  wram_exec [hl2.one, hs2_idx, hfIncP]
  exact ⟨le_rfl, layoutRegs_set hl2 _, by wram_simp, hs2_low, fun q' hq' => by
    simpa only [Data.set_mem, hq', ↓reduceIte] using hs2_H q' hq'⟩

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
  let hCodeAt (p q : ℕ) : ℕ :=
    packRadix 3 t fun c => if c < t then horizDiff I.src yPad (p * t) (q * t + c) else 0
  let Pinv (p : ℕ) (st : Data 38) : Prop :=
    LayoutRegs σ m n st ∧
    (∀ a < baseHAddr σ m n, st.mem a = x.mem a) ∧
    (∀ q < Q, st.mem (baseHAddr σ m n + q) = hCodeAt p q)
  obtain ⟨y, he, hylay, hylow, hyH⟩ := exec_zero_loop_count w (19 * Q + 7) (N := P) rIdx rP
    tileOuterBody Pinv (fun _ _ h => h.1.rp)
    ⟨layoutRegs_set hlay _, fun _ _ => rfl, fun q hq => by
      wram_simp
      rw [hh0 q hq, ← packRadix_allTwos t]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hct : c < t := Finset.mem_range.mp hc
      dsimp only
      rw [ite_eq_left hct, zero_mul]
      have hlt_y : q * t + c < yPad.length := by
        rw [length_padTarget I.sigma_pos ht_pos I.tgt]
        have h1 : (q + 1) * t ≤ Q * t := Nat.mul_le_mul_right t hq
        nlinarith
      rw [horizDiff_zero_left hlt_y]⟩
    fun st p ⟨hslay, hslow, hsh⟩ hp_eq hp => by
      obtain ⟨z, hez, hzlay, hzidx, hzlow, hzH⟩ :=
        exec_tileInnerLoop I hw hp hslay hp_eq htab hu hv hslow hsh
      exact ⟨z, hez, ⟨hzlay, hzlow, hzH⟩, hzidx⟩
  have hstep : 1 + (P * (19 * Q + 7 + 2) + 2) ≤ 19 * P * Q + 9 * m + 3 := by
    have hP : P ≤ m := Nat.div_le_self m t
    nlinarith
  exact ⟨y, he.mono (by dsimp only [P, Q, t, σ, m, n] at hstep ⊢; omega), hylay, hylow, hyH⟩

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
  let σ := I.sigma
  let hσ := I.sigma_pos
  let m := I.src.length
  let n := I.tgt.length
  let t := blockSize σ m n
  let P := m / t
  let Q := colBlocks t n
  let yPad := padTarget σ hσ t I.tgt
  have ht_pos : 1 ≤ t := blockSize_pos σ m n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hσ hw
  have hfitT : Fits w t := fits_blockSize hw
  have hfitH : Fits w (baseHAddr σ m n + Q) := hw.of_le (baseHAddr_add_Q_le hσ m n)
  have hfitHRow : Fits w (baseHRowAddr σ m n + Q * t) := hw.of_le (baseHRowAddr_add_Qt_le hσ m n)
  have hfitQt : Fits w (Q * t) := fits_colBlocks_mul hw
  let hCode (q : ℕ) : ℕ :=
    packRadix 3 t fun c => if c < t then horizDiff I.src yPad (P * t) (q * t + c) else 0
  have hhCode_lt (q : ℕ) : hCode q < 3 ^ t :=
    packRadix_lt _ fun c hc => by
      rw [ite_eq_left hc]
      have := horizDiff_le_two I.src yPad (P * t) (q * t + c)
      omega
  let Pinv (q : ℕ) (st : Data 38) : Prop :=
    LayoutRegs σ m n st ∧
    (∀ a < baseHRowAddr σ m n, st.mem a = x.mem a) ∧
    (∀ j < q * t, st.mem (baseHRowAddr σ m n + j) = horizDiff I.src yPad (P * t) j)
  obtain ⟨y, he, hylay, hylow, hyrow⟩ := exec_zero_loop_count w (8 * t + 7) (N := Q) rIdx rQ
    unpackHBody Pinv (fun _ _ h => h.1.rq)
    ⟨layoutRegs_set hlay _, fun _ _ => rfl, fun _ hj => by simp at hj⟩
    fun st q ⟨hslay, hslow, hsrow⟩ hq_eq hq => by
      have hqt_le : q * t + t ≤ Q * t := by
        have h1 : (q + 1) * t ≤ Q * t := Nat.mul_le_mul_right t hq
        nlinarith
      have hreadH : st.mem (baseHAddr σ m n + q) = hCode q := by
        rw [hslow _ (by dsimp only [baseHRowAddr, Q, t] at hq ⊢; omega)]
        exact hh q hq
      let Pin (k : ℕ) (st' : Data 38) : Prop :=
        LayoutRegs σ m n st' ∧ st'.regs rIdx = q ∧ st'.regs rRow = q * t ∧
        st'.regs rRemV = hCode q / 3 ^ k ∧
        (∀ a < baseHRowAddr σ m n, st'.mem a = x.mem a) ∧
        (∀ j < q * t + k, st'.mem (baseHRowAddr σ m n + j) = horizDiff I.src yPad (P * t) j)
      refine WP.exists_execWithin ?_
      have hfAddrH : Fits w (baseHAddr σ m n + q) := hfitH.of_le (by omega)
      have hfqt : Fits w (q * t) := hfitQt.of_le (by omega)
      wram_exec [unpackHBody, hslay.baseH, hslay.rt, hq_eq, hreadH, hfAddrH, hfqt]
      refine wp_loop_count_zero w 6 (N := t) unpackHInnerBody Pin (fun _ _ h => h.1.rt)
        (by wram_simp)
        ⟨by repeat first | exact hslay | apply layoutRegs_set (hr := by decide),
          by wram_simp [hq_eq], by wram_simp [t], by wram_simp [pow_zero], hslow,
          by simpa only [Data.set_mem, Nat.add_zero] using hsrow⟩
        (fun st' k ⟨hqlay, hqidx, hqrow, hqrem, hqlow, hqmem⟩ hk_eq hk => by
          have hdigit : hCode q / 3 ^ k % 3 = horizDiff I.src yPad (P * t) (q * t + k) := by
            change decodeRadix 3 k (hCode q) = _
            dsimp only [hCode]
            rw [decodeRadix_packRadix (by decide) _ (fun c hc => by
              rw [ite_eq_left hc]
              have := horizDiff_le_two I.src yPad (P * t) (q * t + c)
              omega) hk, ite_eq_left hk]
          have hfMod : Fits w (hCode q / 3 ^ k % 3) := fits_div_mod_three hw
          have hfDiv : Fits w (hCode q / 3 ^ k / 3) := fits_div_pow_div hfitP3 (hhCode_lt q)
          have hfOff : Fits w (q * t + k) := hfitQt.of_le (by omega)
          have hfAddr : Fits w (baseHRowAddr σ m n + (q * t + k)) := hfitHRow.of_le (by omega)
          have hfInc : Fits w (k + 1) := hfitT.of_le (by omega)
          wram_exec [unpackHInnerBody, hqlay.one, hqlay.three, hqlay.baseHRow, hqrow, hqrem,
            hk_eq, hfMod, hfDiv, hfOff, hfAddr, hfInc]
          refine ⟨⟨by repeat first
                | exact hqlay | apply layoutRegs_set (hr := by decide) | apply layoutRegs_write,
            by wram_simp [hqidx], by wram_simp [hqrow], by wram_simp [div_pow_div], ?_, ?_⟩,
            by wram_simp⟩
          · intro a ha
            wram_simp [Data.write_mem]
            rw [Function.update_of_ne (by omega)]
            exact hqlow a ha
          · intro j hj
            wram_simp [Data.write_mem]
            by_cases hje : j = q * t + k
            · subst hje
              rw [Function.update_self, hdigit]
            · rw [Function.update_of_ne (by omega)]
              exact hqmem j (by omega))
        fun _ ⟨hl2, hs2_idx, _, _, hs2_low, hs2_mem⟩ => ?_
      have hfIncQ : Fits w (q + 1) := fits_inc_colBlocks hw hq
      wram_exec [hl2.one, hs2_idx, hfIncQ]
      exact ⟨⟨layoutRegs_set hl2 _, hs2_low, fun j hj => hs2_mem j (by nlinarith)⟩, by wram_simp⟩
  have hstep : 1 + (Q * (8 * t + 7 + 2) + 2) ≤ 8 * m + 25 * n + 19 :=
    colBlocks_loop_steps_le (σ := σ) (m := m) (n := n) (a := 8) (b := 9)
  refine ⟨y, he.mono hstep, hylay, hylow, fun j hj => ?_⟩
  rw [hyrow j (lt_of_lt_of_le hj (le_colBlocks_mul ht_pos))]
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
      LayoutRegs I.sigma I.src.length I.tgt.length y ∧ y.regs rIdx = i + 1 ∧
      (∀ a < baseHRowAddr I.sigma I.src.length I.tgt.length, y.mem a = x.mem a) ∧
      (∀ j < I.tgt.length, y.mem (baseHRowAddr I.sigma I.src.length I.tgt.length + j) =
        horizDiff I.src I.tgt (i + 1) j) := by
  let σ := I.sigma
  let m := I.src.length
  let n := I.tgt.length
  let t := blockSize σ m n
  let Q := colBlocks t n
  have hn_le_Qt : n ≤ Q * t := le_colBlocks_mul (blockSize_pos σ m n)
  have hfitM : Fits w m := hw.of_le (by dsimp only [workspaceBound]; omega)
  have hfitN : Fits w n := hw.of_le (by dsimp only [workspaceBound]; omega)
  have hfitMN : Fits w (4 + m + n) := hw.of_le (by dsimp only [workspaceBound]; omega)
  have hfitHRow : Fits w (baseHRowAddr σ m n + Q * t) :=
    hw.of_le (baseHRowAddr_add_Qt_le I.sigma_pos m n)
  have hfit3 : Fits w 3 := hw.of_le (by dsimp only [workspaceBound]; omega)
  have hf2 : Fits w 2 := hfit3.of_le (by decide)
  have hbuf_le_HR : baseBufHAddr m n ≤ baseHRowAddr σ m n :=
    (baseBufHAddr_le_baseTHAddr σ m n).trans ((baseTHAddr_le_baseTVAddr σ m n).trans
      ((baseTVAddr_le_baseUAddr σ m n).trans ((baseUAddr_le_baseVAddr σ m n).trans
        ((baseVAddr_le_baseHAddr σ m n).trans (baseHAddr_le_baseHRowAddr σ m n)))))
  have hreadX : st.mem (4 + i) = (I.src[i]'hi).val := by
    rw [hslow _ (by dsimp only [baseBufHAddr] at hbuf_le_HR; omega)]
    exact hxmem i hi
  let Pin (j : ℕ) (st' : Data 38) : Prop :=
    LayoutRegs σ m n st' ∧ st'.regs rIdx = i ∧ st'.regs rA = (I.src[i]'hi).val ∧
    st'.regs rVCur = vertDiff I.src I.tgt i j ∧
    (∀ a < baseHRowAddr σ m n, st'.mem a = x.mem a) ∧
    (∀ j' < n, st'.mem (baseHRowAddr σ m n + j') =
      if j' < j then horizDiff I.src I.tgt (i + 1) j' else horizDiff I.src I.tgt i j')
  refine WP.exists_execWithin ?_
  have hfAddrX : Fits w (4 + i) := hfitMN.of_le (by omega)
  wram_exec [remOuterBody, hslay.baseX, hi_eq, hreadX, hfAddrX, hf2]
  refine wp_loop_count_zero w 19 (N := n) remInnerBody Pin (fun _ _ h => h.1.rn) (by wram_simp)
    ⟨by repeat first | exact hslay | apply layoutRegs_set (hr := by decide),
      by wram_simp [hi_eq], by wram_simp, by wram_simp [(vertDiff_zero_right hi).symm],
      hslow, fun j' hj' => by simp only [Nat.not_lt_zero, ↓reduceIte]; exact hsrow j' hj'⟩
    (fun st' j ⟨hqlay, hqidx, hqA, hqV, hqlow, hqrow⟩ hj_eq hj => by
      have hreadY : st'.mem (4 + m + j) = (I.tgt[j]'hj).val := by
        rw [hqlow _ (by dsimp only [baseBufHAddr] at hbuf_le_HR; omega)]
        exact hymem j hj
      have hreadH : st'.mem (baseHRowAddr σ m n + j) = horizDiff I.src I.tgt i j := by
        simpa only [Nat.lt_irrefl, ↓reduceIte] using hqrow j hj
      have hfAddrY : Fits w (4 + m + j) := hfitMN.of_le (by omega)
      have hfAddrH : Fits w (baseHRowAddr σ m n + j) := hfitHRow.of_le (by omega)
      have hfIncJ : Fits w (j + 1) := hfitN.of_le (by omega)
      refine WP.exists_execWithin ?_
      wram_exec [remInnerBody, hqlay.baseY, hqlay.baseHRow, hj_eq, hreadY, hreadH,
        hfAddrY, hfAddrH]
      refine WP.name fun s1' hs1' => ?_
      have hl1' : LayoutRegs σ m n s1' :=
        hs1' ▸ by repeat first | exact hqlay | apply layoutRegs_set (hr := by decide)
      have hs1'_a : s1'.regs rA = (I.src[i]'hi).val := hs1' ▸ by wram_simp [hqA]
      have hs1'_hin : s1'.regs rHIn = horizDiff I.src I.tgt i j := hs1' ▸ by wram_simp
      have hs1'_vcur : s1'.regs rVCur = vertDiff I.src I.tgt i j := hs1' ▸ by wram_simp [hqV]
      have hs1'_addr : s1'.regs rAddr = baseHRowAddr σ m n + j := hs1' ▸ by wram_simp
      have hs1'_mem : s1'.mem = st'.mem := hs1' ▸ rfl
      refine wp_cellStep_inc (I.src[i]'hi) (I.tgt[j]'hj) (reg := rRow)
        (by decide) (by decide) (by decide) (by decide) hl1' hs1'_a
        (hs1' ▸ by wram_simp) (hs1' ▸ by wram_simp [hj_eq]) hfit3 hfIncJ
        fun z hzlay hzmem hzv hzrow hzfr => ?_
      refine ⟨le_rfl, ⟨hzlay,
        (hzfr _ (by decide) (by decide) (by decide) (by decide)).trans
          (hs1' ▸ by wram_simp [hqidx]),
        (hzfr _ (by decide) (by decide) (by decide) (by decide)).trans hs1'_a,
        (hzv.trans (by rw [hs1'_hin, hs1'_vcur]; exact (vertDiff_succ_eq hi hj).symm)),
        ?_, ?_⟩, hzrow⟩
      · intro a ha
        rw [hzmem, hs1'_addr, hs1'_mem, Function.update_of_ne (by omega)]
        exact hqlow a ha
      · intro j' hj'
        rw [hzmem, hs1'_addr, hs1'_mem, hs1'_hin, hs1'_vcur]
        by_cases hjj : j' = j
        · rw [hjj, Function.update_self, ite_eq_left (Nat.lt_succ_self j)]
          exact (horizDiff_succ_eq hi hj).symm
        · rw [Function.update_of_ne (by omega), hqrow j' hj']
          by_cases hlt : j' < j
          · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)])
    fun _ ⟨hl2, hs2_idx, _, _, hs2_low, hs2_row⟩ => ?_
  have hfIncI : Fits w (i + 1) := hfitM.of_le (by omega)
  wram_exec [hl2.one, hs2_idx, hfIncI]
  exact ⟨le_rfl, layoutRegs_set hl2 _, by wram_simp, hs2_low, fun j' hj' => by
    simpa only [Data.set_mem, hj', ↓reduceIte] using hs2_row j' hj'⟩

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
  let σ := I.sigma
  let m := I.src.length
  let n := I.tgt.length
  let t := blockSize σ m n
  let P := m / t
  let Q := colBlocks t n
  have ht_pos : 1 ≤ t := blockSize_pos σ m n
  have hPt_le : P * t ≤ m := Nat.div_mul_le_self m t
  have hrem_lt : m - P * t < t := by
    have hdiv := Nat.div_add_mod m t
    have hmod := Nat.mod_lt m ht_pos
    rw [Nat.mul_comm] at hdiv
    dsimp only [P]
    omega
  have hn_le_Qt : n ≤ Q * t := le_colBlocks_mul ht_pos
  have hfitM : Fits w m := hw.of_le (by dsimp only [workspaceBound]; omega)
  have hfitN : Fits w n := hw.of_le (by dsimp only [workspaceBound]; omega)
  have hfitHRow : Fits w (baseHRowAddr σ m n + Q * t) :=
    hw.of_le (baseHRowAddr_add_Qt_le I.sigma_pos m n)
  let Pout (i : ℕ) (st : Data 38) : Prop :=
    LayoutRegs σ m n st ∧
    (∀ a < baseHRowAddr σ m n, st.mem a = x.mem a) ∧
    (∀ j < n, st.mem (baseHRowAddr σ m n + j) = horizDiff I.src I.tgt i j)
  refine WP.exists_execWithin ?_
  have hfPt : Fits w (P * t) := hfitM.of_le hPt_le
  wram_exec [remainderAndSumCode, hlay.rp, hlay.rt, hfPt]
  refine WP.name fun x₀ hx₀ => ?_
  have hx0_idx : x₀.regs rIdx = P * t := hx₀ ▸ by wram_simp [P, t]
  have hx0_inv : Pout (P * t) x₀ :=
    hx₀ ▸ ⟨layoutRegs_set hlay _, fun _ _ => rfl, hrow0⟩
  obtain ⟨x₁, he_rem, hl1, _, hx1_row⟩ :=
    exec_loop_count_from w (21 * n + 7) remOuterBody Pout (fun _ _ h => h.1.rm) hx0_idx hPt_le
      hx0_inv fun st i ⟨hslay, hslow, hsrow⟩ hi_eq hi => by
        obtain ⟨z, hez, hzlay, hzidx, hzlow, hzrow⟩ :=
          exec_remOuterBody I hw hi hslay hi_eq hxmem hymem hslow hsrow
        exact ⟨z, hez, ⟨hzlay, hzlow, hzrow⟩, hzidx⟩
  refine WP.of_execWithin he_rem ?_
  wram_exec [hl1.rm]
  let Psum (k : ℕ) (st : Data 38) : Prop :=
    LayoutRegs σ m n st ∧ st.mem = x₁.mem ∧
    st.regs rOutCode = m + ∑ j ∈ Finset.range k, horizDiff I.src I.tgt m j
  refine wp_loop_count_zero w 4 (N := n) finalSumBody Psum (fun _ _ h => h.1.rn) (by wram_simp)
    ⟨layoutRegs_set (layoutRegs_set hl1 _) _, rfl, by wram_simp⟩
    (fun st k ⟨hslay, hsmem, hsout⟩ hk_eq hk => by
      have hread : st.mem (baseHRowAddr σ m n + k) = horizDiff I.src I.tgt m k := by
        rw [hsmem]
        exact hx1_row k hk
      have hsum_le : ∑ j ∈ Finset.range (k + 1), horizDiff I.src I.tgt m j ≤ 2 * n := by
        calc ∑ j ∈ Finset.range (k + 1), horizDiff I.src I.tgt m j
            ≤ ∑ _j ∈ Finset.range (k + 1), 2 :=
              Finset.sum_le_sum fun j _ => horizDiff_le_two I.src I.tgt m j
          _ = (k + 1) * 2 := by simp
          _ ≤ 2 * n := by omega
      have hfAddr : Fits w (baseHRowAddr σ m n + k) := hfitHRow.of_le (by omega)
      have hfAdd : Fits w (m + ∑ j ∈ Finset.range k, horizDiff I.src I.tgt m j +
          horizDiff I.src I.tgt m k) := by
        rw [Nat.add_assoc, ← Finset.sum_range_succ]
        exact hw.of_le (by dsimp only [workspaceBound]; omega)
      have hfInc : Fits w (k + 1) := hfitN.of_le (by omega)
      wram_exec [finalSumBody, hslay.baseHRow, hslay.one, hsout, hk_eq, hread, hfAddr, hfAdd,
        hfInc]
      refine ⟨⟨by repeat first | exact hslay | apply layoutRegs_set (hr := by decide),
        by wram_simp [hsmem], ?_⟩, by wram_simp⟩
      wram_simp [Finset.sum_range_succ, Nat.add_assoc])
    fun _ ⟨hl3, _, hx3_out⟩ => ?_
  have hfSub : Fits w (m + ∑ j ∈ Finset.range n, horizDiff I.src I.tgt m j - n) := by
    rw [← editDist_eq_sum_horizDiff I.src I.tgt]
    have hle := editDist_unit_le_add I.src I.tgt
    exact hw.of_le (by dsimp only [workspaceBound]; omega)
  wram_exec [hl3.rn, hx3_out, hfSub]
  have hstep : 1 + ((m - P * t) * (21 * n + 7 + 2) + 2) + 2 + (n * (4 + 2) + 2) + 1 ≤
      21 * t * n + 9 * m + 15 * n + 28 := by
    have hmul : (m - P * t) * (21 * n + 9) ≤ t * (21 * n + 9) :=
      Nat.mul_le_mul_right _ hrem_lt.le
    have ht_le : t ≤ m + n + 2 := blockSize_le_add σ m n
    nlinarith
  refine ⟨by dsimp only [P, t, σ, m, n] at hstep ⊢; omega, ?_⟩
  wram_simp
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
theorem exec_fourRussiansEditDistCode {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w) :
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
    rw [hm₂_in _ (by dsimp only [baseBufHAddr]; omega), hm₁]
    exact init_mem_src I hi
  have hx₂_tgt : ∀ j (hj : j < n), x₂.mem (4 + m + j) = (I.tgt[j]'hj).val := fun j hj => by
    rw [hm₂_in _ (by dsimp only [baseBufHAddr]; omega), hm₁]
    exact init_mem_tgt I hj
  have hBuf_U : baseBufHAddr m n ≤ baseUAddr σ m n :=
    (baseBufHAddr_le_baseTHAddr σ m n).trans ((baseTHAddr_le_baseTVAddr σ m n).trans
      (baseTVAddr_le_baseUAddr σ m n))
  have hU_V := baseUAddr_le_baseVAddr σ m n
  have hV_H := baseVAddr_le_baseHAddr σ m n
  have hH_HR := baseHAddr_le_baseHRowAddr σ m n
  obtain ⟨x₃, he₃, hl₃, hm₃_low, hm₃_u⟩ := exec_packUCode I hw hl₂ hx₂_src
  have hx₃_tgt : ∀ j (hj : j < n), x₃.mem (4 + m + j) = (I.tgt[j]'hj).val := fun j hj => by
    rw [hm₃_low _ (lt_of_lt_of_le (by dsimp only [baseBufHAddr]; omega) hBuf_U)]
    exact hx₂_tgt j hj
  obtain ⟨x₄, he₄, hl₄, hm₄_low, hm₄_v⟩ := exec_packVCode I hw hl₃ hx₃_tgt
  obtain ⟨x₅, he₅, hl₅, hm₅_low, hm₅_h0⟩ := exec_initHCode hσ hw hl₄
  have hx₅_tab : ∀ uC vC hInC vInC,
      uC < σ ^ t → vC < σ ^ t → hInC < 3 ^ t → vInC < 3 ^ t →
      x₅.mem (baseTHAddr σ m n + flatBlockIdx σ t uC vC hInC vInC) =
        encodedBlockHOut σ hσ t uC vC hInC vInC ∧
      x₅.mem (baseTVAddr σ m n + flatBlockIdx σ t uC vC hInC vInC) =
        encodedBlockVOut σ hσ t uC vC hInC vInC := by
    intro uC vC hInC vInC hu hv hh hvi
    have hlt : flatBlockIdx σ t uC vC hInC vInC < tableSize σ m n := flatBlockIdx_lt hu hv hh hvi
    have h1 : baseTHAddr σ m n + flatBlockIdx σ t uC vC hInC vInC < baseUAddr σ m n :=
      lt_of_lt_of_le (by dsimp only [baseTVAddr]; omega) (baseTVAddr_le_baseUAddr σ m n)
    have h2 : baseTVAddr σ m n + flatBlockIdx σ t uC vC hInC vInC < baseUAddr σ m n := by
      dsimp only [baseUAddr]; omega
    have hlo (a : ℕ) (ha : a < baseUAddr σ m n) : x₅.mem a = x₂.mem a := by
      rw [hm₅_low a (lt_of_lt_of_le ha (hU_V.trans hV_H)),
        hm₄_low a (lt_of_lt_of_le ha hU_V), hm₃_low a ha]
    rw [hlo _ h1, hlo _ h2]
    exact hm₂_tab uC vC hInC vInC hu hv hh hvi
  have hx₅_u : ∀ p < m / t, x₅.mem (baseUAddr σ m n + p) = srcBlockCode I p := fun p hp => by
    have hp_lt : baseUAddr σ m n + p < baseVAddr σ m n := by
      dsimp only [baseVAddr, t] at hp ⊢; omega
    rw [hm₅_low _ (lt_of_lt_of_le hp_lt hV_H), hm₄_low _ hp_lt]
    exact hm₃_u p hp
  have hx₅_v : ∀ q < colBlocks t n, x₅.mem (baseVAddr σ m n + q) = tgtBlockCode I q :=
    fun q hq => by
      have hq_lt : baseVAddr σ m n + q < baseHAddr σ m n := by
        dsimp only [baseHAddr, t] at hq ⊢; omega
      rw [hm₅_low _ hq_lt]
      exact hm₄_v q hq
  obtain ⟨x₆, he₆, hl₆, hm₆_low, hm₆_H⟩ := exec_tileBlocksCode I hw hl₅ hx₅_tab hx₅_u hx₅_v hm₅_h0
  obtain ⟨x₇, he₇, hl₇, hm₇_low, hm₇_row⟩ := exec_unpackHCode I hw hl₆ hm₆_H
  have hlo₇ (a : ℕ) (ha : a < baseBufHAddr m n) : x₇.mem a = x₂.mem a := by
    have haU : a < baseUAddr σ m n := lt_of_lt_of_le ha hBuf_U
    have haV : a < baseVAddr σ m n := lt_of_lt_of_le haU hU_V
    have haH : a < baseHAddr σ m n := lt_of_lt_of_le haV hV_H
    have haHR : a < baseHRowAddr σ m n := lt_of_lt_of_le haH hH_HR
    rw [hm₇_low a haHR, hm₆_low a haH, hm₅_low a haH, hm₄_low a haV, hm₃_low a haU]
  have hx₇_src : ∀ i (hi : i < m), x₇.mem (4 + i) = (I.src[i]'hi).val := fun i hi => by
    rw [hlo₇ _ (by dsimp only [baseBufHAddr]; omega)]
    exact hx₂_src i hi
  have hx₇_tgt : ∀ j (hj : j < n), x₇.mem (4 + m + j) = (I.tgt[j]'hj).val := fun j hj => by
    rw [hlo₇ _ (by dsimp only [baseBufHAddr]; omega)]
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
    unfold subquadraticEditDistSteps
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

/-- **Fixed-alphabet Word-RAM correctness and step bound:** For any fixed alphabet size `σ ≥ 1`,
`fourRussiansEditDistProgram` computes `editDist Costs.unit I.src I.tgt` on `FinAlphabetPair σ`
at logarithmic word width `fixedLogWidth σ |x| |y| = O(log(|x| + |y|))` within
`subquadraticEditDistSteps σ |x| |y|` instructions. -/
theorem computesInTime_fourRussiansEditDist_fixed (σ : ℕ) (hσ : 1 ≤ σ) :
    fourRussiansEditDistProgram.ComputesInTime
      (fun _ (I : FinAlphabetPair σ) => I.encode)
      (fun I _ => subquadraticEditDistSteps σ I.src.length I.tgt.length)
      (fun I w => FinAlphabetPair.fixedLogWidth σ I.src.length I.tgt.length ≤ w)
      (fun I => editDist Costs.unit I.src I.tgt) :=
  computesInTime_fourRussiansEditDist.recode (FinAlphabetPair.toInstance hσ)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => le_rfl)
    (fun I _ hw => FinAlphabetPair.fitsWidth_of_fixedLogWidth hσ I hw)

/-- Uniform Word-RAM computability for fixed finite alphabet `Fin σ` (`σ ≥ 1`) at logarithmic word
width `O(log(|x| + |y|))`. -/
theorem uniformComputableInTime_fourRussiansEditDist_fixed (σ : ℕ) (hσ : 1 ≤ σ) :
    UniformComputableInTime .standard
      (fun I : FinAlphabetPair σ => editDist Costs.unit I.src I.tgt)
      (fun _ => FinAlphabetPair.encode)
      (fun I _ => subquadraticEditDistSteps σ I.src.length I.tgt.length)
      (fun I w => FinAlphabetPair.fixedLogWidth σ I.src.length I.tgt.length ≤ w) :=
  ⟨38, fourRussiansEditDistProgram, computesInTime_fourRussiansEditDist_fixed σ hσ,
    FinAlphabetPair.inputAdmissible_fixed hσ⟩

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

private theorem blockSize_log_bounds {σ m n : ℕ} (hσ : 1 ≤ σ) (hN4 : 4 ≤ max m n) :
    let N := max m n
    let b := alphabetBits σ
    let t := blockSize σ m n
    Real.log (N : ℝ) ≤ 8 * (b : ℝ) * (t : ℝ) ∧ (t : ℝ) ≤ 6 * Real.log (N : ℝ) := by
  intro N b t
  have hb_pos : 1 ≤ b := le_trans (by decide : 1 ≤ 2) (alphabetBits_ge_two hσ)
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

/-- **Rectangular `O(N² / (log N)²)` step bound (`N = max m n`):** For every fixed finite alphabet
size `σ ≥ 1`, there is an explicit constant `C > 0` such that `subquadraticEditDistSteps σ m n ≤
C · N² / (log N)²` for all `m, n` with `N = max m n ≥ 4`. -/
theorem subquadraticEditDistSteps_rect_le_div_log_sq {σ : ℕ} (hσ : 1 ≤ σ) :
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
  obtain ⟨hlog_le_8bt, ht_upper⟩ := blockSize_log_bounds hσ hN4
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
    have h1 : (21 : ℝ) * (t : ℝ) * (n : ℝ) ≤ 126 * (N : ℝ) * Real.log (N : ℝ) := by
      cast_nlinarith [hnN]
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
    have hmul := mul_le_mul_of_nonneg_left hN_div (by positivity : (0 : ℝ) ≤ 920 * (σ : ℝ) ^ 2 + 555)
    have hnn : 0 ≤ (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by positivity
    linarith [show (3680 * (σ : ℝ) ^ 2 + 2222) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 -
        (920 * (σ : ℝ) ^ 2 + 555) * (4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) =
        2 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) by ring]
  have hcast : (subquadraticEditDistSteps σ m n : ℝ) =
      19 * ((m / t : ℕ) : ℝ) * (colBlocks t n : ℝ) + 21 * (t : ℝ) * (n : ℝ) +
        (220 * ((m : ℝ) + (n : ℝ)) + 920 * (σ : ℝ) ^ 2 + 460) := by
    simp only [subquadraticEditDistSteps, t, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    ring
  rw [hcast]
  linarith [show (1216 * (b : ℝ) ^ 2 + 76) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 +
      3402 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 +
      (3680 * (σ : ℝ) ^ 2 + 2222) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 =
      C * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 by dsimp only [C]; ring]

/-- **Explicit Masek–Paterson `O(n² / (log n)²)` step bound:** For every fixed finite alphabet
size `σ ≥ 1`, `subquadraticEditDistSteps σ n n ≤ C · n² / (log n)²` for all `n ≥ 4`. -/
theorem subquadraticEditDistSteps_le_div_log_sq {σ : ℕ} (hσ : 1 ≤ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 4,
      (subquadraticEditDistSteps σ n n : ℝ) ≤ C * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hrect⟩ := subquadraticEditDistSteps_rect_le_div_log_sq hσ
  refine ⟨C, hC, fun n hn => ?_⟩
  simpa only [max_self] using hrect n n (by simpa only [max_self] using hn)

/-- **Explicit `O(n² / log n)` step bound:** Immediate corollary of the `O(n² / (log n)²)` bound
for every fixed finite alphabet size `σ ≥ 1`. -/
private theorem subquadraticEditDistSteps_le_div_log {σ : ℕ} (hσ : 1 ≤ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 4,
      (subquadraticEditDistSteps σ n n : ℝ) ≤ C * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := subquadraticEditDistSteps_le_div_log_sq hσ
  refine ⟨C, hC, fun n hn => ?_⟩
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
      ≤ C * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := hbound n hn
    _ ≤ C * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
        gcongr
        nlinarith

/-- **Strict sub-quadratic asymptotics (`o(n²)`):** For every fixed finite alphabet `σ ≥ 1`,
`subquadraticEditDistSteps σ n n / n² → 0` as `n → ∞`. -/
theorem tendsto_subquadraticEditDistSteps_div_sq_zero {σ : ℕ} (hσ : 1 ≤ σ) :
    Filter.Tendsto (fun n : ℕ => (subquadraticEditDistSteps σ n n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hbound⟩ := subquadraticEditDistSteps_le_div_log hσ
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

/-- **Eventually strictly beats `n²`:** For every fixed finite alphabet `σ ≥ 1`, there exists `N₀`
such that `subquadraticEditDistSteps σ n n < n²` for all `n ≥ N₀`. -/
theorem exists_subquadraticEditDistSteps_lt_sq {σ : ℕ} (hσ : 1 ≤ σ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, subquadraticEditDistSteps σ n n < n ^ 2 := by
  have htend := tendsto_subquadraticEditDistSteps_div_sq_zero hσ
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
fixed finite alphabet `Fin σ` (`σ ≥ 1`), unit-cost Levenshtein edit distance is uniformly
computable on the standard Word RAM in `O(⌈(max |x| |y|)² / max 1 (log (max |x| |y|))²⌉₊)`
instructions at logarithmic word width `O(log(|x| + |y|))`. -/
theorem uniformComputableInO_fourRussiansEditDist_div_log_sq (σ : ℕ) (hσ : 1 ≤ σ) :
    UniformComputableInO .standard
      (fun I : FinAlphabetPair σ => editDist Costs.unit I.src I.tgt)
      (fun _ => FinAlphabetPair.encode)
      (fun I => max I.src.length I.tgt.length)
      (fun n _ => ⌈(n : ℝ) ^ 2 / max 1 ((Real.log (n : ℝ)) ^ 2)⌉₊)
      (fun I w => FinAlphabetPair.fixedLogWidth σ I.src.length I.tgt.length ≤ w) := by
  obtain ⟨C, hC, hbound⟩ := subquadraticEditDistSteps_rect_le_div_log_sq hσ
  refine ⟨fun I _ => subquadraticEditDistSteps σ I.src.length I.tgt.length,
    uniformComputableInTime_fourRussiansEditDist_fixed σ hσ,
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
For every fixed finite alphabet `Fin σ` (`σ ≥ 1`), there exists a single fixed, width-oblivious,
deterministic (`rand`-free) standard-basis Word-RAM program computing canonical unit-cost
Levenshtein distance `editDist Costs.unit I.src I.tgt` at logarithmic word width
`O(log(|x| + |y|))` in `O((max |x| |y|)² / (log (max |x| |y|))²)` instructions (strictly `o(n²)`
and strictly below `n²` for all sufficiently large equal-length strings). -/
theorem exists_subquadratic_editDistance_wordRAM (σ : ℕ) (hσ : 1 ≤ σ) :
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
    computesInTime_fourRussiansEditDist_fixed σ hσ,
    FinAlphabetPair.inputAdmissible_fixed hσ,
    subquadraticEditDistSteps_rect_le_div_log_sq hσ,
    exists_subquadraticEditDistSteps_lt_sq hσ⟩

end Cslib.Algorithms.WordRAM.EditDistance
