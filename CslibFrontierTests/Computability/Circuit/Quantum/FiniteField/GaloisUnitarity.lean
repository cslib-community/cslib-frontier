/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Quantum.FiniteField.GaloisUnitarity

/-!
# Tests for `CslibFrontier.Computability.Circuit.Quantum.FiniteField.GaloisUnitarity`

Strict-`module` client tests exercising `galoisAut`, `galoisMapMatrix`,
`zeta8_character_orthogonality`, `abs_coeff_le_two_pow_of_unitary`, and
`cliffordT_amplitude_coeff_bound`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Quantum.FiniteField.GaloisUnitarity

open Cslib.Quantum Cslib.Quantum.FiniteField

/-- Basic Galois automorphism checks on `cliffordRing` generators and `√2`. -/
theorem galoisAut_generator_checks (z : cliffordRing) :
    galoisAut 3 (by decide) ⟨(Real.sqrt 2 : ℂ), sqrtTwo_mem_cliffordRing⟩ =
      -⟨(Real.sqrt 2 : ℂ), sqrtTwo_mem_cliffordRing⟩ ∧
    galoisAut 5 (by decide) (star z) = star (galoisAut 5 (by decide) z) ∧
    galoisAut 7 (by decide) (galoisAut 7 (by decide) z) = z :=
  ⟨ galoisAut_three_sqrtTwo
  , galoisAut_star 5 (by decide) z
  , galoisAut_apply_apply 7 (by decide) z
  ⟩

/-- Unitarity preservation and entry norm bound on `Gate.hadamard` under `σ₃`, plus character
orthogonality on `Fin 4`. -/
theorem hadamard_galois_and_orthogonality_checks (y x : Fin 1 → Bool) :
    galoisMapMatrix (oddRep 1) (odd_oddRep 1)
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        hasEntriesIn_cliffordRing_hadamard ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ ∧
    ‖((galoisAut 3 (by decide)
        ⟨(Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x,
          hasEntriesIn_cliffordRing_hadamard y x⟩ : cliffordRing) : ℂ)‖ ≤ 1 ∧
    (∑ k : Fin 4, zeta8 ^ (oddRep k * 0) * (star zeta8) ^ (oddRep k * 0)) = (4 : ℂ) ∧
    (∑ k : Fin 4, zeta8 ^ (oddRep k * 0) * (star zeta8) ^ (oddRep k * 1)) = 0 :=
  ⟨ galoisMapMatrix_mem_unitaryGroup (oddRep 1) (odd_oddRep 1)
      Gate.hadamard hasEntriesIn_cliffordRing_hadamard
  , norm_galoisAut_entry_le_one 3 (by decide) Gate.hadamard hasEntriesIn_cliffordRing_hadamard y x
  , by
      change (∑ k : Fin 4, zeta8 ^ (oddRep k * ((0 : Fin 4) : ℕ)) *
        (star zeta8) ^ (oddRep k * ((0 : Fin 4) : ℕ))) = 4
      rw [zeta8_character_orthogonality]
      norm_num
  , by
      change (∑ k : Fin 4, zeta8 ^ (oddRep k * ((0 : Fin 4) : ℕ)) *
        (star zeta8) ^ (oddRep k * ((1 : Fin 4) : ℕ))) = 0
      rw [zeta8_character_orthogonality]
      norm_num
  ⟩

/-- A concrete 1-qubit Clifford+T circuit (`H` followed by `T`) satisfies the `|a c| ≤ 2^K`
amplitude coefficient bound. -/
noncomputable def htCircuit : Circuit 1 :=
  [⟨1, Gate.hadamard, Function.Embedding.refl _⟩, ⟨1, Gate.phaseT, Function.Embedding.refl _⟩]

theorem htCircuit_isOver_cliffordT : htCircuit.IsOver cliffordTGateSet := by
  intro g hg
  simp only [htCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp [cliffordTGateSet]

theorem htCircuit_coeff_bound (y x : Fin 1 → Bool) :
    open Classical in
    let nH := htCircuit.countP
      (fun g => decide ((⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, Gate.hadamard⟩))
    let K := (nH + 1) / 2
    ∃! a : Fin 4 → ℤ,
      (2 : ℂ) ^ K * (htCircuit.matrix : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
        ∑ c : Fin 4, (a c : ℂ) * zeta8 ^ (c : ℕ) ∧
      ∀ c : Fin 4, |a c| ≤ (2 : ℤ) ^ K :=
  cliffordT_amplitude_coeff_bound htCircuit htCircuit_isOver_cliffordT y x

end CslibFrontierTests.Computability.Circuit.Quantum.FiniteField.GaloisUnitarity
