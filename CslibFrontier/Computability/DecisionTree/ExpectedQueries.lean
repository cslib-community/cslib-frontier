/-
Copyright (c) 2027 Vincent Liew, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Leaves
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.DecisionTree.PathPartition
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpExpect
import CslibFrontier.Foundations.Data.BitString.AgreeExpect

/-!
# Expected distinct queries of a decision tree

A path querying `k` distinct coordinates is reached with probability `2⁻ᵏ` on uniform Boolean
inputs. Thus weighting each input by `2ᵏ` gives one unit of mass per reachable path. Jensen's
inequality turns the bound on the number of reachable paths into a bound on expected query count.

## Main results

* `Cslib.DecisionTree.expect_card_queries_le_logb_leafCount`: the mean number of distinct queries
  is at most the base-two logarithm of the structural leaf count.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Exercise 8.43][ODonnell2014]
  (arXiv:2105.10386v1, §8.7, p. 243).
-/

public section

namespace Cslib.DecisionTree

open Finset
open scoped BigOperators

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

private theorem expect_two_pow_card_queries_eq (t : DecisionTree ι β) :
    (𝔼 x : ι → Bool, (2 : ℝ) ^ (t.queries x).card) = ((univ.image t.path).card : ℝ) := by
  classical
  obtain ⟨r, hr, -⟩ := t.exists_eval_eq_sum_subcube
  let P := univ.image t.path
  have hpart (x : ι → Bool) : (2 : ℝ) ^ (t.queries x).card =
      ∑ p : P, (2 : ℝ) ^ (t.queries (r p)).card *
        (if ∀ i ∈ t.queries (r p), x i = r p i then 1 else 0) := by
    let p : P := ⟨t.path x, mem_image_of_mem _ (mem_univ _)⟩
    have h (q : P) : (∀ i ∈ t.queries (r q), x i = r q i) ↔ p = q := by
      rw [← path_eq_iff_forall_mem_queries, hr, Subtype.ext_iff]
    simp only [h, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    exact congrArg (fun s : Finset ι => (2 : ℝ) ^ s.card)
      (t.queries_eq_of_forall_mem_queries ((h p).2 rfl))
  rw [expect_congr rfl fun x _ => hpart x, expect_sum_comm]
  calc
    _ = ∑ _p : P, (1 : ℝ) := by
      refine sum_congr rfl fun p _ => ?_
      rw [← mul_expect, BitString.expect_ite_forall_mem_eq, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_coe]

/-- **Expected queries versus size** [O'Donnell, Exercise 8.43][ODonnell2014]. On uniform Boolean
inputs a decision tree queries at most `log₂(leafCount)` distinct coordinates in expectation.
Definition 3.13 (p. 73) forbids repeating a coordinate on a root-to-leaf path, and Definition 3.14
(p. 74) counts all leaves. Here repeated queries are allowed: each coordinate is counted only once
per input, and size still counts all leaves, even unreachable ones. The output labels are
arbitrary. -/
theorem expect_card_queries_le_logb_leafCount (t : DecisionTree ι β) :
    (𝔼 x : ι → Bool, ((t.queries x).card : ℝ)) ≤ Real.logb 2 t.leafCount := by
  refine (Real.le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.mpr t.leafCount_pos)).2 ?_
  calc
    (2 : ℝ) ^ (𝔼 x : ι → Bool, ((t.queries x).card : ℝ)) ≤
        𝔼 x : ι → Bool, (2 : ℝ) ^ (t.queries x).card := by
      simpa only [← mul_expect, ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast] using
        (Cslib.ForMathlib.Real.exp_expect_le
          (fun x : ι → Bool => Real.log 2 * ((t.queries x).card : ℝ)))
    _ = ((univ.image t.path).card : ℝ) := expect_two_pow_card_queries_eq t
    _ ≤ (t.leafCount : ℝ) := Nat.cast_le.mpr t.card_image_path_le_leafCount

private example :
    let t : DecisionTree Unit Bool := .node () (.leaf false) (.leaf true)
    (𝔼 x : Unit → Bool, ((t.queries x).card : ℝ)) = Real.logb 2 t.leafCount := by
  let t : DecisionTree Unit Bool := .node () (.leaf false) (.leaf true)
  change (𝔼 x : Unit → Bool, ((t.queries x).card : ℝ)) = Real.logb 2 t.leafCount
  refine le_antisymm t.expect_card_queries_le_logb_leafCount ?_
  have h (x : Unit → Bool) : (t.queries x).card = 1 := by
    simp only [t, queries_node, queries_leaf, Bool.cond_self, insert_empty, card_singleton]
  rw [show t.leafCount = 2 by rfl]
  simp only [h, Nat.cast_one, Fintype.expect_const, Nat.cast_ofNat,
    Real.logb_self_eq_one one_lt_two, le_refl]

private example (x : Unit → Bool) :
    let inner : DecisionTree Unit Bool := .node () (.leaf false) (.leaf true)
    let t := node () inner inner
    (t.queries x).card = 1 ∧ (t.path x).length = 2 := by
  dsimp only
  constructor
  · simp only [queries_node, queries_leaf, Bool.cond_self, insert_empty,
      insert_eq_of_mem (mem_singleton_self ()), card_singleton]
  · simp only [path, Bool.cond_self, List.length_cons, List.length_nil]

end Cslib.DecisionTree
