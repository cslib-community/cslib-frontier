/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
public import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Problems decided stage by stage

Delayed diagonalizations decide the `n`-th word (`Cslib.Complexity.Ladner.word`) at stage `n`,
from a table of the earlier stages that is polynomial-time in `n` in unary. The `P`-bi-immune
problem of `CslibFrontier.Computability.Complexity.Classes.Immune.Construction` and the recursive
complexity cores of `CslibFrontier.Computability.Complexity.Classes.Immune.DelayedDiagonal` are
built this way. The word `y` has index below `2 ^ (|y| + 1)`, so the stage of `y` is found by
searching the first `2 * 2 ^ |y|` words, in time polynomial in `|y|` and the padding `2 ^ |y|`
(`Cslib.Complexity.Ladner.searchIndex`). A problem whose stage decisions are polynomial-time is
therefore in `E` (`Cslib.Complexity.Ladner.setOf_index_mem_E_of_computableInPolyTime`, through
`Cslib.Complexity.setOf_mem_E_of_computableInPolyTime_pad`). The same search puts problems with
polynomial-space stage decisions in `EXPSPACE` (`Immune.PolySpaceCore`).

A stage `n` can only afford simulations clocked by `n`. The gate
`Cslib.Complexity.Ladner.capPow_gate_iff` guards a simulation by its clock, computed capped at
`n + 1`.

## Main definitions

* `Cslib.Complexity.Ladner.searchIndex`: the index of a word, found by bounded search.

## Main results

* `Cslib.Complexity.Ladner.setOf_index_mem_E_of_computableInPolyTime`: a problem decided at the
  stage of each word, by a decision polynomial-time in the stage in unary, is in `E`.
* `Cslib.Complexity.Ladner.computableInPolyTime_searchIndex`,
  `Cslib.Complexity.Ladner.searchIndex_two_pow`: the search is polynomial-time, and it finds the
  index of `y` under the padding `2 ^ |y|`.
* `Cslib.Complexity.Ladner.capPow_gate_iff`: the specification of a clock-guarded test.
-/

public section

namespace Cslib.Complexity.Ladner

open Turing.MultiTapeTM

/-- Searching the first `2 * N` words for `y` finds its index, when the index is below `2 * N`. -/
private theorem find?_word_eq {y : List Bool} {N : ℕ} (hN : index y < 2 * N) :
    (List.range (2 * N)).find? (fun j => decide (word j = y)) = some (index y) := by
  rw [List.find?_range_eq_some]
  refine ⟨by simp [word_index], List.mem_range.mpr hN, fun j hj => ?_⟩
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  rintro rfl
  rw [index_word] at hj
  exact lt_irrefl _ hj

/-- The index of the word `p.1`, found among the first `2 * p.2` words. -/
def searchIndex (p : List Bool × ℕ) : ℕ :=
  ((List.range (2 * p.2)).find? fun j => decide (word j = p.1)).getD 0

/-- The index search is polynomial-time in the word and the search bound in unary. -/
theorem computableInPolyTime_searchIndex :
    ComputableInPolyTime searchIndex (encProd encBits encUnary) encUnary := by
  fun_prop [searchIndex]

/-- The padding `2 ^ |y|` is a large enough search bound for `y`. -/
@[simp]
theorem searchIndex_two_pow (y : List Bool) : searchIndex (y, 2 ^ y.length) = index y := by
  have hy : index y < 2 * 2 ^ y.length := by
    have := index_add_two_le y
    rw [pow_succ] at this
    omega
  rw [searchIndex, find?_word_eq hy, Option.getD_some]

/-- **Problems decided stage by stage are in `E`.** If the decision `sel n` at stage `n` is
polynomial-time in `n` in unary, then the words `y` with `sel (index y)` form a problem in `E`. -/
theorem setOf_index_mem_E_of_computableInPolyTime {sel : ℕ → Bool}
    (hsel : ComputableInPolyTime sel encUnary encBool) :
    {y : List Bool | sel (index y) = true} ∈ E encBits := by
  simpa using setOf_mem_E_of_computableInPolyTime_pad (hsel.comp computableInPolyTime_searchIndex)

/-- **The capped-clock gate.** A test `p` of the clock of `e`, run with the clock capped at `n + 1`
and guarded by the capped clock being at most `n`, holds exactly when the clock is at most `n` and
the test holds at the clock itself. The capped clock is polynomial-time in `n` in unary, so this
makes a clocked simulation known at stage `n`. -/
theorem capPow_gate_iff (p : ℕ → Bool) {e l n : ℕ} :
    (decide (capPow (2 * l + 2) e (n + 1) ≤ n) && p (capPow (2 * l + 2) e (n + 1))) = true ↔
      clock e l ≤ n ∧ p (clock e l) = true := by
  rw [Bool.and_eq_true, decide_eq_true_iff, capPow, clock]
  by_cases hc : (2 * l + 2) ^ e ≤ n
  · rw [Nat.min_eq_left (Nat.le_succ_of_le hc)]
  · simp [hc]

end Cslib.Complexity.Ladner
