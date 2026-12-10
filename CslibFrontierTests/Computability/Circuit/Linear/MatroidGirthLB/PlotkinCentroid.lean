/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.PlotkinCentroid
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Plotkin–Centroid Branch-Width Lower Bound

Concrete witness checks for
`CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.PlotkinCentroid` under a strict `module`
import.
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.PlotkinCentroid

open Cslib.Circuits.Linear.MatroidGirthLB

/-- `BranchTree.leaves_node` and `BranchTree.leaves_leaf` compute concrete leaf sets, and
`matroidConnectivity` vanishes on `Finset.univ` and is bounded by cardinality. -/
example :
    (BranchTree.node (BranchTree.leaf (0 : Fin 3)) (BranchTree.leaf 1)).leaves = {0, 1} ∧
      matroidConnectivity extendedHamming84 Finset.univ = 0 ∧
      matroidConnectivity extendedHamming84 ({Sum.inl 0, Sum.inr 0} : Finset (Fin 4 ⊕ Fin 4)) ≤
        2 := by
  refine ⟨?_, matroidConnectivity_univ extendedHamming84, ?_⟩
  · rw [BranchTree.leaves_node, BranchTree.leaves_leaf, BranchTree.leaves_leaf]
    rfl
  · exact le_trans (matroidConnectivity_le_card extendedHamming84 _) (by decide)

/-- Basic `ZMod 2` helper lemmas hold on concrete elements. -/
example : ((1 : ZMod 2) ≠ 0) ∧ ((1 : ZMod 2) + 1 = 0) :=
  ⟨(zmod2_ne_zero_iff 1).mpr rfl, zmod2_add_self 1⟩

/-- The Extended Hamming `[8, 4, 4]` systematic matrix has primal and dual girth at least `4`,
so `plotkin_centroid_branchwidth_bound` yields `2 ≤ matroidBranchWidth extendedHamming84 - 1`. -/
example : 2 ≤ matroidBranchWidth extendedHamming84 - 1 := by
  have hwt : ∀ x : Fin 4 → ZMod 2,
      x ≠ 0 → 4 ≤ hammingNorm x + hammingNorm (extendedHamming84.mulVec x) := by
    decide
  have hg : 4 ≤ matroidGirth extendedHamming84 := by
    obtain ⟨x, hx, hkx⟩ := matroidGirth_mem_of_pos (by omega : 1 ≤ 4) extendedHamming84
    rw [← hkx, hammingWeight_eq_hammingNorm, hammingWeight_eq_hammingNorm]
    exact hwt x hx
  have hsym : extendedHamming84.transpose = extendedHamming84 := by
    ext i j
    simp only [Matrix.transpose_apply, extendedHamming84, Matrix.of_apply, eq_comm]
  have hgs : 4 ≤ matroidCogirth extendedHamming84 := by
    simpa only [matroidCogirth, hsym] using hg
  have hbound := plotkin_centroid_branchwidth_bound (m := 4) (n := 4) (by omega) (by omega)
    (by omega) extendedHamming84 (by omega)
  dsimp only at hbound
  omega

end CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.PlotkinCentroid
