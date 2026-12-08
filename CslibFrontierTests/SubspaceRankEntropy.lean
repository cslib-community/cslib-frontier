/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.SubspaceRankEntropy
import Mathlib.FieldTheory.Finite.Basic

/-! # Client Tests for Subspace-Rank Cones and Group-Characterizable Entropy -/

namespace CslibFrontierTests.SubspaceRankEntropy

open Cslib.Probability.PMF

-- Concrete client: coordinate axes of `Fin 2 → ZMod 2` form a polymatroid satisfying Ingleton
-- and embed into `GroupCharacterizableRegion 2 ⊆ EntropicRegion 2`.
example :
    let W : Fin 2 → Submodule (ZMod 2) (Fin 2 → ZMod 2) := fun i =>
      Submodule.span (ZMod 2) {Pi.single i (1 : ZMod 2)}
    IsPolymatroid (subspaceRankVec W) ∧
    0 ≤ ingletonExpr (subspaceRankVec W) {0} {1} {0} {1} ∧
    (fun S => Real.logb 2 (Fintype.card (ZMod 2) : ℝ) * subspaceRankVec W S) ∈
      EntropicRegion 2 := by
  intro W
  refine ⟨subspaceRankVec_isPolymatroid W, ingleton_ineq_subspaceRankVec W {0} {1} {0} {1}, ?_⟩
  exact groupCharacterizable_subset_entropic
    (linearEntropic_subset_groupCharacterizable
      ⟨ZMod 2, inferInstance, inferInstance, 2, W, rfl⟩)

-- Concrete `S_5` subgroup witness separates `LinearEntropicRegion`, `SubspaceRankCone`,
-- `GroupCharacterizableRegion`, and `AlmostEntropicCone` for all `n ≥ 4`.
example :
    s5GroupEntVec ∈ GroupCharacterizableRegion 4 ∧
    s5GroupEntVec ∈ EntropicRegion 4 ∧
    ingletonExpr s5GroupEntVec {2} {3} {0} {1} = Real.logb 2 (15 / 16) ∧
    s5GroupEntVec ∉ SubspaceRankCone 4 :=
  ⟨s5GroupEntVec_mem_groupCharacterizable,
   groupCharacterizable_subset_entropic s5GroupEntVec_mem_groupCharacterizable,
   ingletonExpr_s5GroupEntVec,
   s5GroupEntVec_not_mem_subspaceRankCone⟩

example : LinearEntropicRegion 4 ⊂ GroupCharacterizableRegion 4 :=
  linearEntropic_ssubset_groupCharacterizable (by omega)

example : SubspaceRankCone 5 ⊂ AlmostEntropicCone 5 :=
  subspaceRankCone_ssubset_almostEntropic (by omega)

end CslibFrontierTests.SubspaceRankEntropy
