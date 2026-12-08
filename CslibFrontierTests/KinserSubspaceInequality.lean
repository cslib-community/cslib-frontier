/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.KinserSubspaceInequality
import Mathlib.FieldTheory.Finite.Basic

/-! # Client Tests for Kinser's Infinite Family of Subspace-Rank Inequalities -/

namespace CslibFrontierTests.KinserSubspaceInequality

open Cslib.Probability.PMF

-- At n = 4, Kinser's expression recovers Ingleton's inequality verbatim.
example (h : Finset (Fin 4) → ℝ) :
    kinserExpr (le_refl 4) h = ingletonExpr h {2} {3} {0} {1} :=
  kinserExpr_four_eq_ingleton h

-- Concrete client: coordinate axes of `Fin 5 → ZMod 2` satisfy Kinser's 5-subspace inequality.
example :
    let W : Fin 5 → Submodule (ZMod 2) (Fin 5 → ZMod 2) := fun i =>
      Submodule.span (ZMod 2) {Pi.single i (1 : ZMod 2)}
    0 ≤ kinserExpr (by omega : 4 ≤ 5) (subspaceRankVec W) := by
  intro W
  exact kinser_ineq_of_subspace_rank (by omega : 4 ≤ 5) W

-- Concrete separation at n = 5 and n = 6: `kinserWitness n ∈ IngletonCone n \ SubspaceRankCone n`.
example :
    kinserWitness 5 ∈ IngletonCone 5 ∧
    kinserWitness 5 ∉ SubspaceRankCone 5 ∧
    kinserExpr (by omega : 4 ≤ 5) (kinserWitness 5) = -1 ∧
    SubspaceRankCone 5 ⊂ IngletonCone 5 :=
  ⟨kinserWitness_mem_ingletonCone (le_refl 5),
   kinserWitness_not_mem_subspaceRankCone (by omega),
   kinserExpr_kinserWitness (by omega),
   subspaceRankCone_ssubset_ingletonCone (le_refl 5)⟩

example : SubspaceRankCone 6 ⊂ IngletonCone 6 :=
  subspaceRankCone_ssubset_ingletonCone (by omega)

-- Independence from all 4-subspace inequalities at n = 5.
example (f : Fin 4 → Finset (Fin 5)) (w : Finset (Fin 4) → ℝ)
    (hw : ∀ g ∈ SubspaceRankCone 4, 0 ≤ ∑ S : Finset (Fin 4), w S * g S) :
    ¬ (∀ h : Finset (Fin 5) → ℝ, h ∅ = 0 →
        ∑ S : Finset (Fin 4), w S * h (S.biUnion f) = kinserExpr (by omega : 4 ≤ 5) h) :=
  kinserExpr_not_pullback_of_lt (le_refl 5) (by omega) f w hw

end CslibFrontierTests.KinserSubspaceInequality
