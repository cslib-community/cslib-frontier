/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Quantum.FiniteField.Specializations

/-!
# Tests for `CslibFrontier.Computability.Circuit.Quantum.FiniteField.Specializations`

Strict-`module` client tests (no `import all`, no `sorry`, no `native_decide`) exercising:
* `cliffordToF17` values on `ζ₈`, `1/2`, `i`, `√2`, `1/√2`, and conjugate specialization;
* `mapUnitaryBra_mul_mapUnitaryKet` and `mapUnitaryKet_mul_mapUnitaryBra` on Clifford+T+√SWAP gates
  over `𝔽₁₇` and on Fibonacci braiding gates `fibonacciF` and `fibonacciR` over `𝔽₁₁`;
* `fibonacciToF11` values and `fibonacciF_mul_self` / `gateSqrtSWAP_mul_self`;
* `finiteType_gateSetRing` and `exists_finiteField_hom_gateSetRing` on a finite gate set.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Quantum.FiniteField.Specializations

open Cslib.Quantum Cslib.Quantum.FiniteField

/-- Explicit `𝔽₁₇` specialization values for Clifford+T generators. -/
theorem cliffordToF17_values :
    cliffordToF17 ⟨zeta8, zeta8_mem_cliffordRing⟩ = 9 ∧
    cliffordToF17 ⟨(2 : ℂ)⁻¹, half_mem_cliffordRing⟩ = 9 ∧
    cliffordToF17 ⟨Complex.I, I_mem_cliffordRing⟩ = 13 ∧
    cliffordToF17 ⟨(Real.sqrt 2 : ℂ), sqrtTwo_mem_cliffordRing⟩ = 11 ∧
    cliffordToF17 ⟨(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), invSqrtTwo_mem_cliffordRing⟩ = 14 :=
  ⟨ cliffordToF17_zeta8
  , cliffordToF17_half
  , cliffordToF17_I
  , cliffordToF17_sqrtTwo
  , cliffordToF17_invSqrtTwo
  ⟩

/-- Ket–bra unitarity preservation over `𝔽₁₇` for `Gate.hadamard`, `Gate.phaseT`, and
`gateSqrtSWAP`, together with `gateSqrtSWAP * gateSqrtSWAP = gateSWAP`. -/
theorem clifford_ket_bra_unitary_f17 :
    mapUnitaryBra cliffordToF17 star_mem_cliffordRing
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        hasEntriesIn_cliffordRing_hadamard *
      mapUnitaryKet cliffordToF17 (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        hasEntriesIn_cliffordRing_hadamard = 1 ∧
    mapUnitaryKet cliffordToF17 (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        hasEntriesIn_cliffordRing_phaseT *
      mapUnitaryBra cliffordToF17 star_mem_cliffordRing
        (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        hasEntriesIn_cliffordRing_phaseT = 1 ∧
    mapUnitaryBra cliffordToF17 star_mem_cliffordRing
        (gateSqrtSWAP : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        hasEntriesIn_cliffordRing_gateSqrtSWAP *
      mapUnitaryKet cliffordToF17 (gateSqrtSWAP : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        hasEntriesIn_cliffordRing_gateSqrtSWAP = 1 ∧
    gateSqrtSWAP * gateSqrtSWAP = gateSWAP :=
  ⟨ mapUnitaryBra_mul_mapUnitaryKet cliffordToF17 star_mem_cliffordRing Gate.hadamard
      hasEntriesIn_cliffordRing_hadamard
  , mapUnitaryKet_mul_mapUnitaryBra cliffordToF17 star_mem_cliffordRing Gate.phaseT
      hasEntriesIn_cliffordRing_phaseT
  , mapUnitaryBra_mul_mapUnitaryKet cliffordToF17 star_mem_cliffordRing gateSqrtSWAP
      hasEntriesIn_cliffordRing_gateSqrtSWAP
  , gateSqrtSWAP_mul_self
  ⟩

/-- Explicit `𝔽₁₁` specialization values and ket–bra unitarity for Fibonacci anyon gates. -/
theorem fibonacci_f11_checks :
    fibonacciToF11 ⟨zeta10, zeta10_mem_fibonacciRing⟩ = 7 ∧
    fibonacciToF11 ⟨sqrtTau, sqrtTau_mem_fibonacciRing⟩ = 5 ∧
    fibonacciToF11 ⟨tau, tau_mem_fibonacciRing⟩ = 3 ∧
    fibonacciToF11 ⟨(Real.sqrt 5 : ℂ), sqrtFive_mem_fibonacciRing⟩ = 7 ∧
    fibonacciF * fibonacciF = 1 ∧
    mapUnitaryBra fibonacciToF11 star_mem_fibonacciRing
        (fibonacciF : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        hasEntriesIn_fibonacciRing_fibonacciF *
      mapUnitaryKet fibonacciToF11 (fibonacciF : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        hasEntriesIn_fibonacciRing_fibonacciF = 1 ∧
    mapUnitaryBra fibonacciToF11 star_mem_fibonacciRing
        (fibonacciR : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        hasEntriesIn_fibonacciRing_fibonacciR *
      mapUnitaryKet fibonacciToF11 (fibonacciR : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        hasEntriesIn_fibonacciRing_fibonacciR = 1 :=
  ⟨ fibonacciToF11_zeta10
  , fibonacciToF11_sqrtTau
  , fibonacciToF11_tau
  , fibonacciToF11_sqrtFive
  , fibonacciF_mul_self
  , mapUnitaryBra_mul_mapUnitaryKet fibonacciToF11 star_mem_fibonacciRing fibonacciF
      hasEntriesIn_fibonacciRing_fibonacciF
  , mapUnitaryBra_mul_mapUnitaryKet fibonacciToF11 star_mem_fibonacciRing fibonacciR
      hasEntriesIn_fibonacciRing_fibonacciR
  ⟩

/-- Finite-type property and Zariski specialization on `{⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩}`. -/
noncomputable def sampleGateSet : Finset (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩}

theorem sampleGateSet_zariski :
    Algebra.FiniteType ℤ (gateSetRing sampleGateSet) ∧
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (π : gateSetRing sampleGateSet →+* F),
      π 1 ≠ 0 :=
  ⟨ finiteType_gateSetRing sampleGateSet
  , exists_finiteField_hom_gateSetRing sampleGateSet one_ne_zero
  ⟩

end CslibFrontierTests.Computability.Circuit.Quantum.FiniteField.Specializations
