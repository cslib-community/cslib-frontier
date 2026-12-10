/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.CircuitSizeLowerBound.StatePacking

/-!
# Tests for `CslibFrontier.Computability.Circuit.Quantum.CircuitSizeLowerBound.StatePacking`

Strict-`module` client tests exercising `rootFidelity_pureState`, `traceDistance_pureState`,
`traceDistance_pureState_le_norm_sub_smul`, and `exists_state_packing` on concrete states and
qubit counts.
-/

namespace CslibFrontierTests.Computability.Circuit.Quantum.CircuitSizeLowerBound.StatePacking

open Cslib.Quantum

/-- Orthogonal computational basis states `|0⟩` and `|1⟩` have fidelity `0`, trace distance `1`,
and satisfy the projective Euclidean upper bound. -/
example :
    let b0 : EuclideanSpace ℂ Bool := ket false
    let b1 : EuclideanSpace ℂ Bool := ket true
    rootFidelity (pureState b0) (pureState b1) = 0 ∧
    traceDistance (pureState b0) (pureState b1) = 1 ∧
    traceDistance (pureState b0) (pureState b1) ≤ ‖b0 - Complex.I • b1‖ := by
  intro b0 b1
  have h0 : ‖b0‖ = 1 := norm_ket false
  have h1 : ‖b1‖ = 1 := norm_ket true
  have hinner : inner ℂ b0 b1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [b0, b1, dotProduct]
  refine ⟨?_, ?_, ?_⟩
  · rw [rootFidelity_pureState h0 h1, hinner, norm_zero]
  · rw [traceDistance_pureState h0 h1, hinner, norm_zero]
    norm_num
  · exact traceDistance_pureState_le_norm_sub_smul h0 h1 Complex.norm_I

/-- Multiplying a unit state by a global phase `I` preserves root fidelity `1` and gives
trace distance `0`. -/
example :
    let b0 : Qubits 1 := ket (fun _ => false)
    let b0' : Qubits 1 := Complex.I • b0
    rootFidelity (pureState b0) (pureState b0') = 1 ∧
    traceDistance (pureState b0) (pureState b0') = 0 := by
  intro b0 b0'
  have h0 : ‖b0‖ = 1 := norm_ket _
  have h0' : ‖b0'‖ = 1 := by simp [b0', norm_smul, h0]
  have hinner : ‖inner ℂ b0 b0'‖ = 1 := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, h0]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [rootFidelity_pureState h0 h0', hinner]
  · rw [traceDistance_pureState h0 h0', hinner]
    norm_num

/-- Concrete `1`-qubit state packing at `ε = 1 / 24` yields at least `(1 / (12 / 24))² = 4`
pairwise separated unit states. -/
example :
    ∃ P : Finset (Qubits 1),
      4 ≤ P.card ∧
      (∀ ψ ∈ P, ‖ψ‖ = 1) ∧
      (∀ ψ ∈ P, ∀ φ ∈ P, ψ ≠ φ → (1 / 24 : ℝ) < traceDistance (pureState ψ) (pureState φ)) ∧
      (∀ ψ ∈ P, ∀ φ ∈ P, ψ ≠ φ → ∀ z : ℂ, ‖z‖ = 1 → (1 / 24 : ℝ) < ‖ψ - z • φ‖) := by
  obtain ⟨P, hcard, hunit, htd, hproj⟩ := exists_state_packing 1 (ε := 1 / 24) (by norm_num)
  norm_num at hcard
  exact ⟨P, hcard, hunit, htd, hproj⟩

/-- Boundary case `n = 0`: `2 ^ (0 + 1) - 2 = 0`, giving a nonempty packing of unit states. -/
example : ∃ P : Finset (Qubits 0), 1 ≤ P.card ∧ ∀ ψ ∈ P, ‖ψ‖ = 1 := by
  obtain ⟨P, hcard, hunit, _, _⟩ := exists_state_packing 0 (ε := 1 / 2) (by norm_num)
  norm_num at hcard
  exact ⟨P, hcard.card_pos, hunit⟩

end CslibFrontierTests.Computability.Circuit.Quantum.CircuitSizeLowerBound.StatePacking
