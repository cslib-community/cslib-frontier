/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.CompletelyBounded

/-!
# Tests for CompletelyBounded
-/

namespace CslibFrontierTests.CompletelyBounded

open Cslib.Analysis.Grothendieck Matrix
open scoped Matrix.Norms.L2Operator

/-- Tomiyama's strict separation between operator norm and completely bounded norm on `M₂(ℂ)`. -/
example :
    ‖LinearMap.toContinuousLinearMap
        ((Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap)‖ <
      cbNorm ((Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap) := by
  rw [opNorm_transpose, cbNorm_transpose]
  norm_num

/-- Transpose on an empty index set has completely bounded norm `0`. -/
example : cbNorm ((Matrix.transposeLinearEquiv Empty Empty ℂ ℂ).toLinearMap) = 0 := by
  rw [cbNorm_transpose]
  simp

/-- The identity Kraus map on `M₂(ℂ)` attains completely bounded norm `1`, and on `Empty`
index sets attains `0`. -/
example :
    cbNorm (krausMap (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℂ))) = 1 ∧
    cbNorm (krausMap (fun _ : Fin 1 => (0 : Matrix Empty Empty ℂ))
      (fun _ : Fin 1 => (0 : Matrix Empty Empty ℂ))) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [cbNorm_kraus_self_eq_norm_one]
    simp [krausMap]
  · rw [cbNorm_kraus_self_eq_norm_one]
    simp [krausMap]

/-- Trace pairing exact operator and completely bounded norms on `M₂(ℂ)`. -/
example :
    bilinOpNorm (traceBilin (Fin 2)) = 2 ∧ bilinCBNorm (traceBilin (Fin 2)) = 2 := by
  rw [bilinOpNorm_traceBilin, bilinCBNorm_traceBilin]
  norm_num

/-- Concrete evaluation and Christensen–Sinclair bound for a sandwiched bilinear form on `M₂(ℂ)`. -/
example :
    sandwichedBilin ![1, 0] (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] 1 1 = 1 ∧
      bilinCBNorm (sandwichedBilin ![1, 0] (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0]) ≤ 1 := by
  constructor
  · simp [sandwichedBilin, dotProduct, mulVec, Fin.sum_univ_two]
  · refine (bilinCBNorm_sandwiched_le ![1, 0] (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0]).trans ?_
    have hnorm : ‖(WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ) : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [hnorm, norm_one]
    norm_num

end CslibFrontierTests.CompletelyBounded
