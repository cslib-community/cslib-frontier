/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Algorithms.BranchAndBound.Basic

/-!
# Branch-and-Bound Certificate Tree Smoke Tests

Ordinary-import regression test exhibiting an explicit 3-node integral split-disjunction tree
certifying integer-infeasibility of `{x : Fin 1 → ℝ | x 0 = 1 / 2}` and separating `![1 / 2]`.
-/

namespace CslibFrontierTests.BranchAndBound

open Cslib.Algorithms.BranchAndBound

private def halfSingleton : Set (Fin 1 → ℝ) := {x | x 0 = (1 / 2 : ℝ)}
private def splitZero : BBTree 1 := .branch ![1] 0 .leaf .leaf

private theorem splitZero_certifiesInfeas : splitZero.CertifiesInfeas halfSingleton := by
  ext x
  simp only [BBTree.mem_eval_iff, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro hx C hC hxC
  simp only [splitZero, BBTree.leafConstraintSets, List.mem_append, List.mem_map,
    List.mem_singleton, exists_eq_left] at hC
  rcases hC with rfl | rfl
  · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_one,
      Int.cast_zero] at hxC
    have hx0 : x 0 = (1 / 2 : ℝ) := hx
    have h1 : BBTree.castIntVec ![1] 0 = 1 := by simp [BBTree.castIntVec]
    rw [h1, one_mul, hx0] at hxC
    linarith
  · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_one,
      Int.cast_zero, zero_add] at hxC
    have hx0 : x 0 = (1 / 2 : ℝ) := hx
    have h1 : BBTree.castIntVec ![1] 0 = 1 := by simp [BBTree.castIntVec]
    rw [h1, one_mul, hx0] at hxC
    linarith

example : splitZero.size = 3 := by simp [splitZero, BBTree.size]

example : BBdepth (fun _ : Fin 1 => (1 / 2 : ℝ)) halfSingleton ≤ 3 := by
  refine BBdepth_le_of_separates (t := splitZero) ?_
  rw [BBTree.Separates, show splitZero.eval halfSingleton = ∅ from splitZero_certifiesInfeas,
    convexHull_empty]
  exact Set.notMem_empty _

example (c : Fin 1 → ℝ) : BBminSize halfSingleton c ≤ 3 := by
  have hinf : {x ∈ halfSingleton | IsIntegerPoint x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hZ
    obtain ⟨k, hk⟩ := hZ 0
    have hx0 : x 0 = (1 / 2 : ℝ) := hx
    have h2 : (2 : ℝ) * (k : ℝ) = 1 := by linarith
    have h2Z : (2 : ℤ) * k = 1 := by exact_mod_cast h2
    omega
  exact BBminSize_le_of_solves
    ((BBTree.solves_iff_certifiesInfeas_of_infeas splitZero hinf c).2 splitZero_certifiesInfeas)

end CslibFrontierTests.BranchAndBound
