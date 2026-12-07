/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.LocalHamiltonian
import Mathlib.Tactic.NormNum

/-!
# Client Witnesses for `LocalHamiltonian`

Concrete finite-dimensional witnesses exercising `CheckHamiltonian`, `checkDefect`,
`involution_anticommute_expect_sq_le_one`, `tTwistUnitary`, `toricHamiltonian`,
`toricDisjointTriples`, and `toricTwistedHamiltonian`.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.LocalHamiltonian

open Cslib.Quantum Matrix

/-- Single-qubit anticommuting Hermitian involutions `(Z₀, X₀)` satisfy the uncertainty bound
and yield a bounded-energy `CheckHamiltonian`. -/
theorem single_qubit_check_witness :
    let A := pauliZPow (Pi.single (0 : Fin 1) true)
    let B := pauliXPow (fun _ : Fin 1 => true)
    let ρ := pureState (ket (fun _ : Fin 1 => false))
    let H : CheckHamiltonian 1 2 :=
      ⟨![A, B], fun j => by fin_cases j <;> simp [A, B, pauliZPow_isHermitian,
        pauliXPow_isHermitian], fun j => by fin_cases j <;> simp [A, B, pauliZPow_mul_self,
        pauliXPow_mul_self]⟩
    ((A * ρ).trace.re) ^ 2 + ((B * ρ).trace.re) ^ 2 ≤ 1 ∧
      0 ≤ H.energy ρ ∧ H.energy ρ ≤ 1 ∧ 0 ≤ checkDefect A ρ ∧ checkDefect A ρ ≤ 1 := by
  intro A B ρ H
  have hρ : IsDensityMatrix ρ := isDensityMatrix_pureState (norm_ket _)
  have hAB : A * B + B * A = 0 := pauliZPow_single_anticommute_pauliXPow (a := fun _ => true) rfl
  exact ⟨involution_anticommute_expect_sq_le_one (pauliZPow_isHermitian _) (pauliZPow_mul_self _)
      (pauliXPow_isHermitian _) (pauliXPow_mul_self _) hAB hρ,
    H.energy_nonneg hρ, H.energy_le_one hρ,
    checkDefect_nonneg (pauliZPow_isHermitian _) (pauliZPow_mul_self _) hρ,
    checkDefect_le_one (pauliZPow_isHermitian _) (pauliZPow_mul_self _) hρ⟩

/-- Single-qubit diagonal `T`-gate twist preserves `Z₀` and splits `X₀` into `(X₀ + Y₀) / √2`. -/
theorem single_qubit_tTwist_witness :
    let S : Finset (Fin 1) := {0}
    let U := tTwistUnitary S
    U.val * pauliZPow (fun _ : Fin 1 => true) * U.valᴴ = pauliZPow (fun _ : Fin 1 => true) ∧
      U.val * pauliXPow (fun _ : Fin 1 => true) * U.valᴴ =
        (1 / (Real.sqrt 2 : ℂ)) •
          (pauliXPow (fun _ : Fin 1 => true) + pauliXWithY (fun _ : Fin 1 => true) 0) :=
  ⟨tTwistUnitary_conj_pauliZPow {0} _,
    tTwistUnitary_conj_pauliXPow {0} _ 0 (Finset.mem_singleton_self 0) fun q hq => by
      simp [Finset.mem_singleton.mp hq]⟩

/-- The `3 × 3` 2D toric code and its `T`-twisted counterpart are commuting and frustration-free,
admit zero-energy states, and have a disjoint triple with anticommuting twisted star check. -/
theorem toric_code_three_witness :
    (toricHamiltonian 3).IsCommuting ∧ (toricHamiltonian 3).IsFrustrationFree ∧
    (toricTwistedHamiltonian 3).IsCommuting ∧ (toricTwistedHamiltonian 3).IsFrustrationFree ∧
    (∃ ρ, IsDensityMatrix ρ ∧ (toricTwistedHamiltonian 3).energy ρ = 0) ∧
    (toricDisjointTriples 3).b1 0 ∩ (toricDisjointTriples 3).b2 0 =
      {(toricDisjointTriples 3).sharedEdge 0} ∧
    pauliZPow (Pi.single ((toricDisjointTriples 3).sharedEdge 0) true) *
        (toricTwistedHamiltonian 3).checks ((toricDisjointTriples 3).a 0) +
      (toricTwistedHamiltonian 3).checks ((toricDisjointTriples 3).a 0) *
        pauliZPow (Pi.single ((toricDisjointTriples 3).sharedEdge 0) true) = 0 :=
  ⟨toricHamiltonian_commuting 3, toricHamiltonian_frustrationFree 3,
    toricTwistedHamiltonian_commuting 3, toricTwistedHamiltonian_frustrationFree 3,
    (toricTwistedHamiltonian_frustrationFree 3).exists_zero_energy_densityMatrix,
    toricDisjointTriples_b1_inter_b2 3 0,
    toricTwistedHamiltonian_anticommute_sharedEdge 3 0⟩

end CslibFrontierTests.Foundations.Quantum.LocalHamiltonian
