/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.MatrixSpectral

/-!
# Tests for `MatrixSpectral`

Client witnesses for the bilinear operator norm on complex matrix algebras.
-/

public section

namespace CslibFrontierTests.Foundations.Analysis.NoncommutativeGrothendieck.MatrixSpectral

open Cslib.Analysis.Grothendieck

theorem bilinOpNorm_zero_nonneg :
    0 ≤ bilinOpNorm
      (0 : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ]
           Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] ℂ) :=
  bilinOpNorm_nonneg _

end CslibFrontierTests.Foundations.Analysis.NoncommutativeGrothendieck.MatrixSpectral
