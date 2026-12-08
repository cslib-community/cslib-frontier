/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTranspose
import Mathlib.Tactic.FinCases

/-!
# Tests for `CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTranspose`

Concrete asymmetric matrix witnesses exercising `partialTransposeRight` vs `partialTransposeLeft`
(verifying the two conventions differ on asymmetric Kronecker factors), Kronecker action,
trace preservation, and Hermiticity preservation.
-/

public section

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.PartialTranspose

open _root_.Matrix
open scoped Kronecker _root_.Matrix

/-- Concrete asymmetric `2 × 2` Kronecker factors distinguish `partialTransposeRight`,
`partialTransposeLeft`, and full transpose `ᵀ`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, 3]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]
    partialTransposeRight (A ⊗ₖ B) (0, 1) (1, 0) = 2 ∧
    partialTransposeLeft (A ⊗ₖ B) (0, 1) (1, 0) = 0 ∧
    partialTransposeRight (A ⊗ₖ B) ≠ partialTransposeLeft (A ⊗ₖ B) ∧
    (partialTransposeRight (A ⊗ₖ B)).trace = (A ⊗ₖ B).trace := by
  intro A B
  refine ⟨by decide, by decide, ?_, partialTransposeRight_trace (A ⊗ₖ B)⟩
  intro h
  have h0 := congrFun (congrFun h (0, 1)) (1, 0)
  exact absurd h0 (by decide)

/-- A concrete real symmetric `4 × 4` bipartite matrix preserves Hermiticity under both partial
transposes while differing from its partial transposes on off-diagonal blocks. -/
example :
    let E : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
    let H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := E ⊗ₖ Eᵀ + Eᵀ ⊗ₖ E
    H.IsHermitian ∧
    (partialTransposeRight H).IsHermitian ∧
    (partialTransposeLeft H).IsHermitian ∧
    partialTransposeRight H ≠ H := by
  intro E H
  have hH : H.IsHermitian := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> decide
  refine ⟨hH, isHermitian_partialTransposeRight hH, isHermitian_partialTransposeLeft hH, ?_⟩
  intro h
  have h0 := congrFun (congrFun h (0, 0)) (1, 1)
  exact absurd h0 (by decide)

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.PartialTranspose
