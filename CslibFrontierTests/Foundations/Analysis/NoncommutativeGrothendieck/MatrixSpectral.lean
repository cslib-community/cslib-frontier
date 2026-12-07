/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

-- upstream: local-only (tests)

/-!
# Tests for MatrixSpectral
-/

namespace CslibFrontierTests

open Cslib.Analysis.Grothendieck

example : 0 ≤ bilinOpNorm
    (0 : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ]
         Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] ℂ) := by
  exact bilinOpNorm_nonneg _

end CslibFrontierTests
