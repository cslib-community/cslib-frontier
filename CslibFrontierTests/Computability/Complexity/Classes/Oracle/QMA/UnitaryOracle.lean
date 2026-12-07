/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.UnitaryOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Tests for `UnitaryOracle`

Concrete checks for controlled gates (`Gate.controlledGate`), query well-formedness and counts
(`UnitaryOracleQueryCode`, `UnitaryOracleCircuit.queryCount`, `UnitaryOracleCircuit.maxQueryArity`),
uniform unitary-oracle verifier families (`UniformUnitaryOracleVerifierFamily`), classical oracle
embeddings (`languageUnitaryOracle`), and inclusions (`BQP^U ⊆ QCMA^U ⊆ QMA^U`,
`BQP^A ⊆ BQP^{U_A}`).
-/

public section

namespace CslibFrontierTests.OracleQMAUnitaryOracle

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

example : Gate.controlledGate (1 : Gate 2) = 1 := Gate.controlledGate_one 2

example (U : Gate 2) : Gate.controlledGate U⁻¹ = (Gate.controlledGate U)⁻¹ :=
  Gate.controlledGate_inv U

example : UnitaryOracleQueryCode.WellFormed 3 ⟨false, some 0, [1, 2]⟩ := by
  refine ⟨by decide, by decide, fun c hc => ?_⟩
  cases hc
  decide

example :
    UnitaryOracleCircuit.queryCount
      [.gate (false, (false, 0, [])), .query ⟨false, none, [0, 1]⟩] = 1 := by
  decide

example :
    UnitaryOracleCircuit.maxQueryArity
      [.gate (false, (false, 0, [])), .query ⟨true, some 2, [0, 1]⟩] = 2 := by
  decide

/-- Minimal witness-free unitary-oracle verifier that measures qubit `0` directly. -/
def trivialVerifier : UniformUnitaryOracleVerifierFamily where
  description ℓ := ⟨ℓ + 1, 0, []⟩
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription in
    fun_prop
  wellFormed ℓ := ⟨Nat.succ_pos ℓ, Nat.le_succ ℓ, fun _ h => by simp at h⟩

example : ∃ c d : ℕ, ∀ ℓ,
    (trivialVerifier.description ℓ).width + (trivialVerifier.description ℓ).witnessLength +
      (trivialVerifier.description ℓ).instructions.length ≤ c * (ℓ + 1) ^ d :=
  trivialVerifier.exists_poly_bound

example (A : Set (List Bool)) (k : ℕ) :
    (languageUnitaryOracle A k)⁻¹ = languageUnitaryOracle A k :=
  languageUnitaryOracle_inv A k

example (U : UnitaryOracle) (enc : ℕ ↪ List Bool) :
    BQPWithUnitaryOracle U enc ⊆ QMAWithUnitaryOracle U enc :=
  (BQPWithUnitaryOracle_subset_QCMAWithUnitaryOracle U enc).trans
    (QCMAWithUnitaryOracle_subset_QMAWithUnitaryOracle U enc)

example (A : Set (List Bool)) (enc : ℕ ↪ List Bool) :
    BQPWithOracle A enc ⊆ BQPWithUnitaryOracle (languageUnitaryOracle A) enc :=
  BQPWithOracle_subset_BQPWithUnitaryOracle A enc

end CslibFrontierTests.OracleQMAUnitaryOracle
