/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Hadamard

/-!
# Hadamard's Determinant Inequality
-/

register_result "hadamard-determinant-inequality" where
  title := "Hadamard's determinant inequality"
  topic := "matrix analysis"
  sources := [
    { paper := Mahler1964, theorem := unverified, locator := "pp. 257–262" }
  ]
  theorems := [
    Matrix.hadamard_det_sq_le
  ]
  scope := "Hadamard's determinant inequality ‖A.det‖ ^ 2 <= ∏ i, ∑ j, ‖A i j‖ ^ 2 for square \
    matrices over ℝ and ℂ ([RCLike K]), proved via the Gram matrix and Gram–Schmidt \
    orthogonalization; split from mahler-mignotte-root-separation when Matrix.hadamard_det_sq_le \
    moved to Foundations/LinearAlgebra/Matrix/Hadamard.lean."
