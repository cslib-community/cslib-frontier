/-
Copyright (c) 2026 Sam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.PlantedClique.EigenvectorPolyTime
import Mathlib.Tactic.NormNum

/-!
# Clients of the native finite-precision eigenvector solver

This ordinary-import client witnesses that the finite probability bound for the actual
recovery program has jointly satisfiable hypotheses in a feasible numerical regime. The large
dimension is used only symbolically; no default filter power or large graph is evaluated here.
Small executable checks live in `PlantedCliqueEigenvectorProgram`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PlantedCliqueEigenvectorPolyTime

open Cslib Cslib.Algorithms.PlantedClique
open Cslib.Probability Cslib.Probability.PlantedClique

-- The complete executable program has the exponential guarantee in a nonempty regime.
example :
    ((searchProblem (uniformPlantedSet ((2 ^ 25) ^ 2) (2 ^ 38) (by norm_num))).experiment
      (fun G => PMF.pure (vertexSet ((2 ^ 25) ^ 2)
        (recoverApproximateEigenvectorInput (RecoveryInput.ofGraph G (2 ^ 38))))) false).toReal ≤
      2 * Real.exp (-(((2 ^ 25) ^ 2 : ℕ) : ℝ)) +
        (((2 ^ 25) ^ 2 : ℕ) : ℝ) * Real.exp (-((2 ^ 38 : ℕ) : ℝ) / 32) := by
  apply searchProblem_recoverApproximateEigenvectorInput_failure_le
  · norm_num
  · norm_num
  · norm_num
  · simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.sqrt_sq (by positivity)]
    norm_num

end CslibFrontierTests.PlantedCliqueEigenvectorPolyTime
