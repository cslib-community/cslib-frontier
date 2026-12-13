/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.QueryComplexity.Randomized.Promise
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.QueryComplexity.Randomized.Promise`

Concrete witnesses exercising deterministic and randomized promise complexity, the distributional
lower-bound criterion (Yao's principle on a promise), `PromiseProblem` equivalence, and Minsky–
Papert promise-degree lower bounds (weight-bounded parity and Deutsch–Jozsa).
-/

namespace CslibFrontierTests.Computability.QueryComplexity.Randomized.Promise

open Cslib Cslib.QueryComplexity
open scoped NNReal

/-- On equal-bit inputs `x 0 = x 1`, `parity 2` is identically `false`, so a depth-0 leaf computes
it on the promise domain. -/
example :
    DecisionTree.complexityOn {x : BitString 2 | x 0 = x 1} (parity 2) = 0 := by
  refine Nat.eq_zero_of_le_zero (DecisionTree.complexityOn_le_depth (t := .leaf false) ?_)
  intro x hx
  have h1 : x 0 = x 1 := hx
  cases hb : x 1
  · have : x = fun _ => false := by funext i; fin_cases i <;> simp [h1, hb]
    subst this; decide
  · have : x = fun _ => true := by funext i; fin_cases i <;> simp [h1, hb]
    subst this; decide

/-- On the strict promise `{00, 11} ⊂ BitString 2`, distinguishing `11` from `00` has randomized
query complexity `1` at error `1 / 3`, matching a depth-1 tree and a uniform distribution supported
on the promise via `lt_randomizedComplexityOn_of_distributional`. -/
example :
    let prob : Complexity.PromiseProblem (BitString 2) :=
      { yes := {fun _ => true}
        no := {fun _ => false}
        disjoint := Set.disjoint_singleton.2 fun h => by
          have := congrFun h 0
          simp at this }
    promiseRandomizedComplexity (1 / 3 : ℝ≥0) prob = 1 := by
  intro prob
  have hsol : prob.SolvedBy (fun x : BitString 2 => x 0) :=
    ⟨fun x hx => by simp [prob] at hx; simp [hx], fun x hx => by simp [prob] at hx; simp [hx]⟩
  rw [promiseRandomizedComplexity_eq_of_solvedBy (1 / 3 : ℝ≥0) prob hsol]
  refine le_antisymm ?_ ?_
  · let t : DecisionTree (Fin 2) Bool := .node 0 (.leaf false) (.leaf true)
    have hcomp : t.Computes (fun x : BitString 2 => x 0) := by
      rw [DecisionTree.computes_iff]
      funext x
      cases hx : x 0 <;> simp [t, hx]
    calc randomizedComplexityOn (1 / 3 : ℝ≥0) prob.promise (fun x : BitString 2 => x 0)
        ≤ randomizedComplexity (1 / 3 : ℝ≥0) (fun x : BitString 2 => x 0) :=
          randomizedComplexityOn_le_randomizedComplexity _ _ _
      _ ≤ DecisionTree.complexity (fun x : BitString 2 => x 0) :=
          DecisionTree.randomizedComplexity_le_complexity _
      _ ≤ t.depth := DecisionTree.complexity_le_depth hcomp
      _ = 1 := rfl
  · classical
    let x₀ : BitString 2 := fun _ => false
    let x₁ : BitString 2 := fun _ => true
    have hne : x₀ ≠ x₁ := fun h => Bool.false_ne_true (congrFun h 0)
    let w : BitString 2 → ℝ := fun x => if x = x₀ ∨ x = x₁ then 1 / 2 else 0
    have hsum_w : ∀ g : BitString 2 → ℝ,
        ∑ x : BitString 2, w x * g x = (1 / 2 : ℝ) * g x₀ + (1 / 2 : ℝ) * g x₁ := by
      intro g
      rw [← Finset.sum_subset (s₁ := {x₀, x₁}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]; simp [w]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [w, hx.1, hx.2]
    refine lt_randomizedComplexityOn_of_distributional (d := 0) (w := w)
      (fun x => by dsimp [w]; split_ifs <;> norm_num)
      (by have h := hsum_w (fun _ => 1); simp only [mul_one] at h; linarith)
      (fun x hx => by
        dsimp [w]
        rw [ite_eq_right]
        rintro (rfl | rfl)
        · exact absurd (Or.inr rfl) hx
        · exact absurd (Or.inl rfl) hx)
      fun t ht => ?_
    cases t with
    | leaf b =>
      simp only [DecisionTree.eval]
      rw [hsum_w]
      cases b <;> norm_num [x₀, x₁]
    | node _ _ _ => simp [DecisionTree.depth] at ht

/-- Exact promise degree on a non-trivial promise: `parity 2` on inputs of weight at most `1` has
exact promise degree `1` (strictly below its full degree `2`). -/
example :
    degreeOn {x : BitString 2 | BitString.weight x ≤ 1} (parity 2) = 1 := by
  refine le_antisymm ?_ (le_degreeOn_parity_weight_le (n := 2) (m := 1) (by omega))
  have hmem (j : Fin 2) : (fun x : BitString 2 => BitString.bitVal ℝ (x j)) ∈
      BitString.lowDegree ℝ (Fin 2) 1 := by
    convert BitString.monomial_mem_lowDegree (R := ℝ) (S := ({j} : Finset (Fin 2)))
      (D := 1) (by simp) using 1
    ext x
    simp [BitString.monomial]
  refine degreeOn_le_of_mem_lowDegree (Submodule.add_mem _ (hmem 0) (hmem 1)) fun x hx => ?_
  have hw : BitString.weight x ≤ 1 := hx
  cases h0 : x 0 <;> cases h1 : x 1
  · have : x = fun _ => false := by funext i; fin_cases i <;> simp [h0, h1]
    subst this
    have hp : parity 2 (fun _ => false) = false := by decide
    simp [hp]
  · have : x = fun i => decide (i = 1) := by funext i; fin_cases i <;> simp [h0, h1]
    subst this
    have hp : parity 2 (fun i : Fin 2 => decide (i = 1)) = true := by decide
    simp [hp]
  · have : x = fun i => decide (i = 0) := by funext i; fin_cases i <;> simp [h0, h1]
    subst this
    have hp : parity 2 (fun i : Fin 2 => decide (i = 0)) = true := by decide
    simp [hp]
  · have : x = fun _ => true := by funext i; fin_cases i <;> simp [h0, h1]
    subst this
    exact absurd hw (by decide)

/-- Concrete Deutsch–Jozsa promise at `m = 2` (a strict subset of `BitString 4`, omitting weights
`1` and `3`): the constant-vs-balanced indicator has `1 / 3`-approximate promise degree at least
`2`. -/
example :
    2 ≤ approxDegreeOn (1 / 3 : ℝ≥0)
      {x : BitString (2 * 2) | BitString.weight x = 0 ∨
        BitString.weight x = 2 ∨ BitString.weight x = 2 * 2}
      (fun x : BitString (2 * 2) => decide (BitString.weight x ≠ 2)) := by
  refine two_le_approxDegreeOn_deutschJozsa (m := 2) (by omega) (by norm_num)
    (by decide) (by decide) fun x hx => by simp [hx]

/-- Concrete Deutsch–Jozsa promise at `m = 1` (here the promise is `Set.univ`): `x 0 == x 1` has
exact promise degree `2`. -/
example :
    degreeOn {x : BitString (2 * 1) | BitString.weight x = 0 ∨
      BitString.weight x = 1 ∨ BitString.weight x = 2 * 1}
      (fun x : BitString (2 * 1) => x 0 == x 1) = 2 := by
  refine le_antisymm (degreeOn_le_card _ _) ?_
  refine two_le_degreeOn_deutschJozsa (m := 1) le_rfl rfl rfl fun x hx => ?_
  cases h0 : x 0 <;> cases h1 : x 1
  · have : x = fun _ => false := by funext i; fin_cases i <;> simp [h0, h1]
    subst this
    exact absurd hx (by decide)
  · rfl
  · rfl
  · have : x = fun _ => true := by funext i; fin_cases i <;> simp [h0, h1]
    subst this
    exact absurd hx (by decide)

end CslibFrontierTests.Computability.QueryComplexity.Randomized.Promise
