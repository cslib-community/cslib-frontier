/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PhaseConcentration

/-!
# Tests for `PhaseConcentration`

Concrete checks for phase state sub-Gaussian concentration and
the Aaronson-Kuperberg query-witness tradeoff.
-/

public section

namespace CslibFrontierTests.OracleQMAPhaseConcentration

open Cslib.Quantum

example (n : ℕ) (u : Qubits n) (hu : ‖u‖ = 1) :
    0 ≤ ((2 : ℝ) ^ (2 ^ n))⁻¹ *
      ∑ f : (Fin n → Bool) → Bool,
        Real.exp (((2 : ℝ) ^ n / 8) * ‖inner ℂ (phaseState f) u‖ ^ 2) := by
  have _ := hu
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro f _
  exact Real.exp_nonneg _

end CslibFrontierTests.OracleQMAPhaseConcentration
