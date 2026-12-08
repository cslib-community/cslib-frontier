/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.IngletonConeFour
import CslibFrontier.Probability.KinserSubspaceInequality
import Mathlib.FieldTheory.Finite.Basic

/-! # Client Tests for Four-Variable Ingleton Characterization and Strict Cone Hierarchy -/

namespace CslibFrontierTests.IngletonConeFour

open Cslib.Probability.PMF

-- Concrete client: `SubspaceRankCone 4 = IngletonCone 4`, and every vector in `IngletonCone 4`
-- lies in `AlmostEntropicCone 4`.
example : SubspaceRankCone 4 = IngletonCone 4 ∧ IngletonCone 4 ⊆ AlmostEntropicCone 4 :=
  ⟨subspaceRankCone_four_eq_ingletonCone, ingletonCone_four_subset_almostEntropic⟩

-- Sharp dimension threshold: equality at `n = 4` versus strict inclusion at `n = 5` (Kinser K₅).
example : SubspaceRankCone 4 = IngletonCone 4 ∧ SubspaceRankCone 5 ⊂ IngletonCone 5 :=
  ⟨subspaceRankCone_four_eq_ingletonCone, subspaceRankCone_ssubset_ingletonCone (by omega)⟩

-- Singleton-Ingleton membership equivalence in action: any vector in `SubspaceRankCone 4`
-- (e.g. a concrete uniform rank-1 polymatroid) satisfies all six singleton Ingleton inequalities,
-- and conversely any 4-variable polymatroid satisfying them lies in `SubspaceRankCone 4`.
example (h : Finset (Fin 4) → ℝ) :
    h ∈ SubspaceRankCone 4 ↔
      IsPolymatroid h ∧
        ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
          0 ≤ ingletonExpr h {i} {j} {k} {l} :=
  mem_subspaceRankCone_four_iff h

-- Concrete 4-variable subspace-rank vector over `ZMod 2` lies in `IngletonCone 4` and hence in
-- `AlmostEntropicCone 4`.
example :
    let W : Fin 4 → Submodule (ZMod 2) (Fin 4 → ZMod 2) := fun i =>
      Submodule.span (ZMod 2) {Pi.single i (1 : ZMod 2)}
    subspaceRankVec W ∈ IngletonCone 4 ∧ subspaceRankVec W ∈ AlmostEntropicCone 4 := by
  intro W
  have hmem : subspaceRankVec W ∈ SubspaceRankCone 4 :=
    IsSubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 4, W, rfl⟩
  rw [subspaceRankCone_four_eq_ingletonCone] at hmem
  exact ⟨hmem, ingletonCone_four_subset_almostEntropic hmem⟩

-- Strict entropic cone hierarchy for `n = 4` and `n = 5`.
example :
    LinearEntropicRegion 4 ⊂ GroupCharacterizableRegion 4 ∧
      GroupCharacterizableRegion 4 ⊆ EntropicRegion 4 ∧
      EntropicRegion 4 ⊂ AlmostEntropicCone 4 ∧
      AlmostEntropicCone 4 ⊂ {h | IsPolymatroid h} ∧
      SubspaceRankCone 4 ⊂ AlmostEntropicCone 4 :=
  entropic_cone_strict_hierarchy (by omega)

example : AlmostEntropicCone 5 ⊂ {h | IsPolymatroid h} :=
  almostEntropicCone_ssubset_polymatroids (by omega)

end CslibFrontierTests.IngletonConeFour
