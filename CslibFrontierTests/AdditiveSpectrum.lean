/-
Copyright (c) 2026 Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.AdditiveSpectrum

/-! The matrix-rank additive point on small two-party tensors: values on unit tensors and direct
sums, a rank-one matrix, and a restriction that the point rules out. -/

set_option linter.privateModule false

namespace CslibFrontierTests.AdditiveSpectrum

open Cslib Cslib.PartyTensor

private noncomputable abbrev F := AdditiveSpectralPoint.matrixRank ℚ

-- Unit tensors are the integers of the restriction semiring.
example : F (unit ℚ (Fin 2) 3) = 3 := F.map_unit 3

-- The point adds on block direct sums.
example : F ((1 : PartyTensor ℚ (Fin 2)).directSum (unit ℚ (Fin 2) 2)) = 3 := by
  rw [F.map_directSum, F.map_unit, F.apply_one]
  norm_num

/-- The all-ones `2 × 2` matrix, a two-party tensor of rank one. -/
private def ones : PartyTensor ℚ (Fin 2) where
  Index _ := Fin 2
  entry _ := 1

-- The all-ones matrix restricts to `1` and back, so the point is `1` there, and `2` at the
-- direct sum of two copies.
example : F ones = 1 ∧ F (ones.directSum ones) = 2 := by
  have h : F ones = 1 := by
    refine le_antisymm ?_ ?_
    · have := F.monotone (le_of_entry_eq (s := ones) (t := 1) (fun _ _ => ()) fun _ => rfl)
      rwa [F.apply_one] at this
    · have := F.monotone (one_le_of_entry_ne_zero (t := ones) (y := fun _ => (0 : Fin 2)) one_ne_zero)
      rwa [F.apply_one] at this
  refine ⟨h, ?_⟩
  rw [F.map_directSum, h]
  norm_num

-- The value agrees with the rank of the coefficient matrix.
example (t : PartyTensor ℚ (Fin 2)) : F t = t.toMatrix.rank :=
  AdditiveSpectralPoint.matrixRank_apply t

-- The point rules out restricting `1` to a unit tensor of size two.
example : ¬ unit ℚ (Fin 2) 2 ≤ 1 := fun h => by
  have := F.monotone h
  rw [F.map_unit, F.apply_one] at this
  norm_num at this

end CslibFrontierTests.AdditiveSpectrum
