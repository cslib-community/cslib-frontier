/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.NoisyCircuit
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Circuit.Quantum.NoisyCircuit`

Client tests exercising:
* `depolWeight` and `pauliErrorGate` matrix entries on concrete Pauli errors;
* positive and negative instances of `pairCoordFaulty` on a 2-step, 4-qubit fault trajectory and
  concrete `bernoulliProb` evaluation.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Quantum.NoisyCircuit

open Cslib.Quantum

/-- Concrete single-qubit depolarizing weights and Pauli gate matrix entries. -/
example :
    depolWeight (3 / 10 : ℝ) ⟨false, false⟩ = 7 / 10 ∧
    depolWeight (3 / 10 : ℝ) ⟨true, false⟩ = 1 / 10 ∧
    (pauliErrorGate ⟨true, true⟩ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ => false) (fun _ => true) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [depolWeight, ↓reduceIte]; norm_num
  · simp only [depolWeight, PauliError.mk.injEq, Bool.true_eq_false, and_true, ↓reduceIte]; norm_num
  · simp only [pauliErrorGate_apply, Bool.true_xor, Bool.not_true, Bool.and_self, ↓reduceIte]

/-- Concrete positive/negative `pairCoordFaulty` witnesses (pair `0` fault-free, pair `1` faulty at
step `0` on wire `3`) and `bernoulliProb` evaluation. -/
example :
    let E : FaultTrajectory 2 (2 + 2) := fun t q =>
      if t = 0 ∧ q = 3 then ⟨true, false⟩ else ⟨false, false⟩
    pairCoordFaulty E 0 = false ∧
    pairCoordFaulty E 1 = true ∧
    bernoulliProb (1 / 4 : ℝ) 2 (fun i => decide (i = 0)) = 3 / 16 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold bernoulliProb
  rw [Fin.prod_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, decide_true, h10, decide_false, Bool.false_eq_true]
  norm_num

end CslibFrontierTests.Computability.Circuit.Quantum.NoisyCircuit
