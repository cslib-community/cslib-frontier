/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness
import CslibFrontier.Computability.Circuit.Boolean.Equality
import CslibFrontier.Computability.Circuit.Boolean.Sorting
import Mathlib.Data.List.FinRange
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Element distinctness by sorting

Sort a power-of-two array of words, compare each word with its predecessor, and reject if any
comparison finds equality. Sorting preserves the multiset, and the neighboring comparisons
suffice because the sorted keys are monotone.

This is the sorting construction at the start of the proof of
[OpenAI2026MatrixExponentNineFourths, Proposition 2.3], using Batcher's network [Batcher1968].
The gate count includes Boolean constants and negations.
-/

namespace Cslib.Circuits.Boolean.ElementDistinctness

open BitonicSort

private def noneSet (n : ℕ) : Formula signature n :=
  (Formula.orList (List.ofFn Formula.input)).not

private def adjacent (n k : ℕ) : Circuit signature (n * k) n :=
  adjacentEqualityCircuit fun i j => finProdFinEquiv (i, j)

/-- Decide whether all `2 ^ d` words of width `k` are distinct by sorting the full words. -/
public def sortingCircuit (d k : ℕ) : Circuit signature (arity d * k) 1 :=
  (noneSet (arity d)).toCircuit.comp ((adjacent (arity d) k).comp
    (bitonicSortCircuit (id : Fin k → Fin k) d true))

private theorem no_adjacent_iff {n k : ℕ} (y : BitString (n * k))
    (ordered : Monotone (fun i => toLex (BitString.block y i))) :
    (∀ i, (adjacent n k).eval interpretation y i ≠ true) ↔
      Function.Injective (BitString.block y) := by
  cases n with
  | zero => simp [Function.Injective]
  | succ n =>
    let f : Fin (n + 1) →o Lex (BitString k) := ⟨_, ordered⟩
    have hf : Function.Injective (BitString.block y) ↔ Function.Injective f := by
      simp only [Function.Injective, f, OrderHom.coe_mk, toLex_inj]
    rw [hf, Fin.orderHom_injective_iff]
    simp only [adjacent, ne_eq, eval_adjacentEqualityCircuit_iff, not_exists]
    constructor
    · intro h i he
      apply h i.succ (Nat.succ_pos _)
      exact (toLex_inj.mp he : BitString.block y i.castSucc = BitString.block y i.succ)
    · intro h i
      refine Fin.cases (by simp) (fun j hj he => h j ?_) i
      exact congrArg toLex he

/-- The sort-and-compare circuit recognizes the native element-distinctness predicate, including
empty words and a singleton list. -/
public theorem eval_sortingCircuit (d k : ℕ) (x : BitString (arity d * k)) :
    (sortingCircuit d k).eval interpretation x 0 = elementDistinctness (arity d) k x := by
  let key := id (α := Fin k)
  let y := (bitonicSortCircuit key d true).eval interpretation x
  have ord : Monotone (fun i => toLex (BitString.block y i)) := monotone_bitonicSortCircuit key d x
  have perm := (bitonicSortCircuit_perm key d true x).nodup_iff
  rw [List.nodup_ofFn, List.nodup_ofFn] at perm
  apply Bool.eq_iff_iff.mpr
  simp only [sortingCircuit, Circuit.eval_comp]
  change (noneSet _).toCircuit.eval interpretation ((adjacent _ _).eval interpretation y) 0 =
    true ↔ _
  simp only [Formula.eval_toCircuit, noneSet, Formula.eval_not, Formula.eval_orList,
    Bool.not_eq_true', List.any_eq_false, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, Formula.eval_input, Bool.not_eq_true, elementDistinctness,
    decide_eq_true_eq]
  simpa only [Bool.not_eq_true] using (no_adjacent_iff y ord).trans perm

/-- The gate count charges one Batcher sort, one equality test per neighboring pair, a false
constant for the first word, and a balanced disjunction followed by negation. -/
public theorem four_mul_size_sortingCircuit (d k : ℕ) :
    4 * (sortingCircuit d k).size =
      d * (d + 1) * 2 ^ d * (if k = 0 then 0 else 12 * k + 2) +
        4 * (1 + (2 ^ d - 1) * (6 * k + 1) + 2 ^ d) := by
  have hpos : 0 < arity d := by simp
  have hf := Formula.size_orList_add_one
    (l := List.ofFn (Formula.input (σ := signature) (n := arity d))) (by simp)
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, Formula.size_input,
    Finset.sum_const_zero, List.length_ofFn, zero_add] at hf
  have ha := cost_program_adjacentEqualityCircuit
    (fun (i : Fin (arity d)) (j : Fin k) => finProdFinEquiv (i, j)) (fun _ => 1)
  simp only [hpos.ne', ↓reduceIte, Program.cost_const, one_mul] at ha
  have hs := four_mul_size_bitonicSortCircuit (id : Fin k → Fin k) d true
  simp only [sortingCircuit, Circuit.size_comp, Formula.size_toCircuit, noneSet,
    Formula.size_not, adjacent, ha]
  rw [hf]
  simp only [arity_eq_two_pow]
  rw [show 6 * k + 6 * k = 12 * k by ring] at hs
  nlinarith only [hs]

end Cslib.Circuits.Boolean.ElementDistinctness
