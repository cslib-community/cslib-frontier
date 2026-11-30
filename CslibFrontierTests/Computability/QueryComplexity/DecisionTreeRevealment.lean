/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

import CslibFrontier.Computability.QueryComplexity.DecisionTreeRevealment
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Ring

/-!
# Ordinary-Import Boundary Tests for Decision Tree Revealment

Checks the exact numeric values of `DecisionTree.revealment`, `DecisionTree.maxRevealment`,
`RandomizedDecisionTree.revealment`, `RandomizedDecisionTree.maxRevealment`, and
`RandomizedDecisionTree.avgError` on constant, adaptive short-circuiting, and randomized
half-weight mixture trees.
-/

set_option linter.privateModule false

open Cslib Convexity
open scoped Finset

namespace CslibFrontierTests.Computability.QueryComplexity.DecisionTreeRevealment

/-- A constant leaf queries no coordinates, so every coordinate revealment and `maxRevealment`
vanish. -/
example :
    let t : DecisionTree (Fin 2) Bool := .leaf true
    (∀ i, t.revealment i = 0) ∧ t.maxRevealment = 0 := by
  intro t
  have h0 (i : Fin 2) : t.revealment i = 0 := by simp [t, DecisionTree.revealment]
  refine ⟨h0, le_antisymm ?_ t.maxRevealment_nonneg⟩
  rw [DecisionTree.maxRevealment, Finset.fold_max_le]
  exact ⟨le_rfl, fun i _ => (h0 i).le⟩

/-- A short-circuiting depth-2 tree for `x 0 && x 1` queries coordinate `0` always (`δ_0 = 1`)
and coordinate `1` only when `x 0 = true` (`δ_1 = 1 / 2`), with `maxRevealment = 1`. -/
private def shortCircuitAnd : DecisionTree (Fin 2) Bool :=
  .node 0 (.leaf false) (.node 1 (.leaf false) (.leaf true))

example :
    shortCircuitAnd.revealment 0 = 1 ∧
      shortCircuitAnd.revealment 1 = 1 / 2 ∧
      shortCircuitAnd.maxRevealment = 1 := by
  have h0 : shortCircuitAnd.revealment 0 = 1 := by
    simp [shortCircuitAnd, DecisionTree.revealment]
  have h1 : shortCircuitAnd.revealment 1 = 1 / 2 := by
    rw [DecisionTree.revealment, Fin.expect_univ_cons_bool]
    simp [shortCircuitAnd]
  refine ⟨h0, h1, le_antisymm ?_ (h0 ▸ shortCircuitAnd.revealment_le_maxRevealment 0)⟩
  rw [DecisionTree.maxRevealment, Finset.fold_max_le]
  refine ⟨by norm_num, fun i _ => ?_⟩
  fin_cases i
  · exact h0.le
  · exact h1.le.trans (by norm_num)

/-- A fair mixture of the two single-coordinate projections `x 0` and `x 1` has uniform coordinate
revealment `1 / 2`, `maxRevealment = 1 / 2`, and uniform `avgError = 1 / 4` against
`x 0 && x 1`. -/
private def projTree (i : Fin 2) : DecisionTree (Fin 2) Bool :=
  .node i (.leaf false) (.leaf true)

private noncomputable def halfProjMixture : RandomizedDecisionTree (Fin 2) Bool where
  weights := Finsupp.single (projTree 0) (1 / 2) + Finsupp.single (projTree 1) (1 / 2)
  nonneg _ := add_nonneg
    (by classical simp only [Finsupp.single_apply]; split_ifs <;> norm_num)
    (by classical simp only [Finsupp.single_apply]; split_ifs <;> norm_num)
  total := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    norm_num

example :
    halfProjMixture.revealment 0 = 1 / 2 ∧
      halfProjMixture.revealment 1 = 1 / 2 ∧
      halfProjMixture.maxRevealment = 1 / 2 ∧
      halfProjMixture.avgError (fun x => x 0 && x 1) = 1 / 4 := by
  have hrev (i : Fin 2) : halfProjMixture.revealment i = 1 / 2 := by
    simp only [RandomizedDecisionTree.revealment, halfProjMixture]
    rw [Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring),
      Finsupp.sum_single_index (by ring), Finsupp.sum_single_index (by ring)]
    fin_cases i <;> simp [projTree, DecisionTree.revealment]
  have hmax : halfProjMixture.maxRevealment = 1 / 2 := by
    refine le_antisymm ?_ (hrev 0 ▸ halfProjMixture.revealment_le_maxRevealment 0)
    rw [RandomizedDecisionTree.maxRevealment, Finset.fold_max_le]
    exact ⟨by norm_num, fun i _ => (hrev i).le⟩
  have herr : halfProjMixture.avgError (fun x => x 0 && x 1) = 1 / 4 := by
    have hpt (x : Fin 2 → Bool) :
        halfProjMixture.errorProb (fun y => y 0 && y 1) x =
          if x 0 = x 1 then 0 else 1 / 2 := by
      rw [RandomizedDecisionTree.errorProb_eq_sum]
      dsimp only [halfProjMixture]
      rw [Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring),
        Finsupp.sum_single_index (by ring), Finsupp.sum_single_index (by ring)]
      dsimp only [projTree, DecisionTree.eval]
      have hbool (a b : Bool) :
          (1 / 2 : ℝ) * (if (bif a then true else false) = (a && b) then 0 else 1) +
            (1 / 2 : ℝ) * (if (bif b then true else false) = (a && b) then 0 else 1) =
          if a = b then 0 else 1 / 2 := by
        cases a <;> cases b <;> norm_num
      exact hbool (x 0) (x 1)
    have hval : Finset.univ.expect
        (fun x : Fin 2 → Bool => if x 0 = x 1 then (0 : ℝ) else 1 / 2) = 1 / 4 := by
      rw [Fin.expect_univ_cons_bool]
      simp [Fin.expect_univ_cons_bool]
      norm_num
    rw [RandomizedDecisionTree.avgError]
    simpa only [hpt] using hval
  exact ⟨hrev 0, hrev 1, hmax, herr⟩

end CslibFrontierTests.Computability.QueryComplexity.DecisionTreeRevealment
