/-
Copyright (c) 2027 Vincent Liew, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Degree
import CslibFrontier.Computability.DecisionTree.CompositionLowerBound
import CslibFrontier.Computability.QueryComplexity.Midrijanis
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The factor-free cubic degree bound for deterministic query complexity

The minimum deterministic decision tree depth `D(f)` of a total Boolean function is at most
`deg(f)³`. Iterated block composition raises `D(f)` to the corresponding power and increases
degree at most multiplicatively. Applying Midrijānis's bound `D(f) ≤ 2 deg(f)³` to all iterates
then removes the factor of two.

## Main results

* `Cslib.DecisionTree.complexity_le_degree_pow_three`: `D(f) ≤ deg(f)³`, the degree link in
  O'Donnell's Remark 8.68 and the ingredient used in Exercise 8.44(b), not the influence inequality.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], arXiv:2105.10386v1, §3.6
  notes (p. 92), Remark 8.68 (p. 232), and Exercise 8.44(b) (p. 243).
* [G. Midrijānis, *Exact quantum query complexity for total Boolean functions*][Midrijanis2004],
  Theorem 4.
* [A. Tal, *Properties and Applications of Boolean Function Composition*][Tal2013],
  Lemma 3.1(1)–(2).
-/

public section

namespace Cslib.DecisionTree

open BitString QueryComplexity

variable {n : ℕ}

private theorem degree_iterBlockCompose_le_pow (f : BooleanFunction n) (r : ℕ) :
    degree (f.iterBlockCompose r) ≤ degree f ^ r := by
  induction r with
  | zero =>
    rw [pow_zero (degree f), degree_le_iff_mem_lowDegree]
    simpa only [BooleanFunction.iterBlockCompose_zero] using
      (bitVal_mem_lowDegree (R := ℝ) (⟨0, Nat.zero_lt_one⟩ : Fin (n ^ 0)))
  | succ r ih =>
    rw [BooleanFunction.iterBlockCompose_succ, pow_succ (degree f)]
    change @degree (n ^ r * n) ((f.iterBlockCompose r).blockCompose f) ≤ _
    apply degree_le_iff_mem_lowDegree.2
    have hblock (i : Fin (n ^ r)) :
        (fun x : BitString (n ^ r * n) => bitVal ℝ (f (block x i))) ∈
          lowDegree ℝ (Fin (n ^ r * n)) (degree f) :=
      comp_mem_lowDegree (φ := fun x => block x i)
        (fun j => bitVal_mem_lowDegree (finProdFinEquiv (i, j)))
        (degree_le_iff_mem_lowDegree.1 (le_rfl : degree f ≤ degree f))
    simpa only [BooleanFunction.blockCompose_apply] using
      comp_mem_lowDegree_mul (φ := fun x i => f (block x i)) hblock
        (degree_le_iff_mem_lowDegree.1 ih)

/-- The deterministic decision tree complexity of a total Boolean function is at most the cube
of its real polynomial degree [ODonnell2014], §3.6 Notes (arXiv:2105.10386v1, p. 92).
This is the degree bound used in Remark 8.68 and Exercise 8.44(b). -/
theorem complexity_le_degree_pow_three (f : BooleanFunction n) :
    complexity f ≤ degree f ^ 3 := by
  by_cases hd : degree f = 0
  · simpa [hd] using complexity_le_two_mul_degree_pow_three f
  have hpow (r : ℕ) : complexity f ^ r ≤ 2 * (degree f ^ 3) ^ r := by
    rw [← complexity_iterBlockCompose_eq_pow f r]
    calc
      _ ≤ 2 * degree (f.iterBlockCompose r) ^ 3 := complexity_le_two_mul_degree_pow_three _
      _ ≤ 2 * (degree f ^ r) ^ 3 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (degree_iterBlockCompose_le_pow f r) 3)
      _ = 2 * (degree f ^ 3) ^ r := by rw [pow_right_comm (degree f) r 3]
  by_contra h
  have hdegree : (0 : ℝ) < degree f := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hpos : 0 < (degree f : ℝ) ^ 3 := pow_pos hdegree _
  have hlt : degree f ^ 3 < complexity f := lt_of_not_ge h
  have hratio : 1 < (complexity f : ℝ) / (degree f : ℝ) ^ 3 :=
    (one_lt_div hpos).2 (by exact_mod_cast hlt)
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (2 : ℝ) hratio
  rw [div_pow] at hr
  have hle : (complexity f : ℝ) ^ r ≤ 2 * ((degree f : ℝ) ^ 3) ^ r := by
    exact_mod_cast hpow r
  exact (not_lt_of_ge hle) ((lt_div_iff₀ (pow_pos hpos r)).1 hr)

private example : complexity (parity 1) = 1 ∧ degree (parity 1) = 1 := by
  refine ⟨le_antisymm ?_ ?_, degree_parity⟩
  · simpa only [degree_parity, one_pow] using complexity_le_degree_pow_three (parity 1)
  · simpa only [degree_parity] using degree_le_complexity (parity 1)

private example : complexity (parity 0) = 0 ∧ degree (parity 0) = 0 := by
  refine ⟨Nat.eq_zero_of_le_zero ?_, degree_parity⟩
  simpa [degree_parity] using complexity_le_degree_pow_three (parity 0)

end Cslib.DecisionTree
