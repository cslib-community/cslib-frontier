/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Formula.ThresholdAdversaryExact
import Mathlib.Tactic.NormNum

/-!
# Tests for exact threshold and majority negative-weight adversary bounds

Concrete instantiations of the exact `ADV` and `ADV±` identities in
`CslibFrontier.Computability.Circuit.Formula.ThresholdAdversaryExact`.
-/

namespace Cslib.Tests.ThresholdAdversaryExact

open Cslib.BitString Cslib.Quantum

/-- Exact `ADV` and `ADV±` values for `threshold 3 2` (`√(2 * 2) = 2`) and `threshold 5 2`
(`ADV±² = 8`). -/
example :
    spectralAdversary (fun _ => True) (threshold 3 2) = 2 ∧
    generalAdversary (fun _ => True) (threshold 3 2) = 2 ∧
    generalAdversary (fun _ => True) (threshold 5 2) ^ 2 = 8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [spectralAdversary_threshold_eq (by omega) (by omega),
      show ((2 * (3 + 1 - 2) : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [generalAdversary_threshold_eq (by omega) (by omega),
      show ((2 * (3 + 1 - 2) : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [generalAdversary_threshold_sq_eq (by omega) (by omega)]; norm_num

/-- Exact `ADV±(majority n)² = ⌊(n + 1)² / 4⌋` at `n = 0, 1, 3, 4`. -/
example :
    generalAdversary (fun _ => True) (majority 0) ^ 2 = 0 ∧
    generalAdversary (fun _ => True) (majority 1) ^ 2 = 1 ∧
    generalAdversary (fun _ => True) (majority 3) ^ 2 = 4 ∧
    generalAdversary (fun _ => True) (majority 4) ^ 2 = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [generalAdversary_majority_sq_eq] <;> norm_num

/-- Multi-layer bipartite operator-norm ceiling on an explicit nonzero matrix supported on
`(threshold 2 1)⁻¹(true) × (threshold 2 1)⁻¹(false)`. -/
example :
    let M : Matrix (BitString 2) (BitString 2) ℝ :=
      Matrix.of fun x y => if threshold 2 1 x = true ∧ threshold 2 1 y = false then 1 else 0
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ √2 * maxDiffNorm M := by
  intro M
  have hsupp : ∀ x y, M x y ≠ 0 → threshold 2 1 x = true ∧ threshold 2 1 y = false := by
    intro x y hne
    by_contra h
    simp [M, h] at hne
  simpa using opNorm_le_sqrt_mul_maxDiffNorm_of_threshold (n := 2) (k := 1) (by omega) (by omega)
    M hsupp

end Cslib.Tests.ThresholdAdversaryExact
