/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.ClassicalPolynomialBarrier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Tests for `ClassicalPolynomialBarrier`

Concrete strict-`module` checks for `bitTablePerm`, `bitTableUnitaryOracle`,
`classicalOracleQmaAcceptMatrix`, query-model and unitary-oracle polynomial degree bounds, and
approximate-degree bounds via `BitString.equivFin`.
-/

namespace CslibFrontierTests.OracleQMAClassicalPolynomialBarrier

open Cslib Cslib.BitString Cslib.Quantum Cslib.Complexity Cslib.QueryComplexity Turing.MultiTapeTM
open scoped NNReal

private def andTable : (Fin 2 → Bool) → Bool := fun q => q 0 && q 1

/-- Concrete action of `bitTablePerm` on the 2-input AND truth table (flips on `(1, 1)`, fixes on
`(1, 0)`). -/
example :
    bitTablePerm 2 andTable ![true, true, false] = ![true, true, true] ∧
    bitTablePerm 2 andTable ![true, false, false] = ![true, false, false] ∧
    bitTablePerm 2 andTable (bitTablePerm 2 andTable ![true, true, false]) = ![true, true, false] :=
  ⟨by decide, by decide, bitTablePerm_involutive 2 andTable _⟩

/-- Concrete off-arity identity and language-oracle agreement for `bitTableUnitaryOracle`. -/
example (A : Set (List Bool)) :
    bitTableUnitaryOracle 1 (fun q => q 0) 0 = 1 ∧
    bitTableUnitaryOracle 1 (fun q => languageOracleBit A q) 2 = languageUnitaryOracle A 2 :=
  ⟨bitTableUnitaryOracle_ne 1 (fun q => q 0) (by decide),
    bitTableUnitaryOracle_eq_languageUnitaryOracle (n := 1) Nat.one_pos A (fun _ => rfl)⟩

/-- Concrete degree-2 bound for a single controlled inverse query against
`bitTableUnitaryOracle`. -/
example :
    (fun f : (Fin 1 → Bool) → Bool =>
      measureProb
        ((UnitaryOracleCircuit.toCircuit 3 (bitTableUnitaryOracle 1 f)
          [.query ⟨true, some 2, [0, 1]⟩]).eval (ket fun _ => false))
        (accepting 3)) ∈
      lowDegree ℝ (Fin 1 → Bool) 2 := by
  simpa [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt] using
    bitTableUnitaryOracle_measureProb_mem_lowDegree 1 3
      [.query ⟨true, some 2, [0, 1]⟩] (ket fun _ => false) (accepting 3)

/-- Minimal witness-free verifier that performs no queries and measures qubit `0`. -/
public def trivialVerifier : UniformUnitaryOracleVerifierFamily where
  description ℓ := ⟨ℓ + 1, 0, []⟩
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription in
    fun_prop
  wellFormed ℓ := ⟨Nat.succ_pos ℓ, Nat.le_succ ℓ, fun _ h => by simp at h⟩

example (x : List Bool) (ψ : Qubits 0) :
    (fun f : (Fin 2 → Bool) → Bool =>
      trivialVerifier.acceptProb (bitTableUnitaryOracle 2 f) x ψ) ∈
      lowDegree ℝ (Fin 2 → Bool) 0 := by
  simpa [trivialVerifier, UnitaryOracleCircuit.queryCountAt] using
    bitTableUnitaryOracle_qma_witness_poly_degree_le trivialVerifier 2 x ψ

/-- Concrete zero-query approximate-degree bound using `BitString.equivFin`. -/
example : approxDegree (0 : ℝ≥0) (fun _ : BitString 2 => false) ≤ 0 := by
  have h0 :
      ∀ x : BitString 2,
        |measureProb
            ((UnitaryOracleCircuit.toCircuit 1
              (bitTableUnitaryOracle 1 (x ∘ BitString.equivFin 1)) []).eval
              (ket fun _ => false))
            (accepting 1) -
          bitVal ℝ false| ≤ (0 : ℝ≥0) := by
    intro x
    have hprob : measureProb (ket (fun _ : Fin 1 => false)) (accepting 1) = 0 := by
      rw [measureProb]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hy0 : y 0 = true := by simpa [accepting, onesAt] using hy
      have hne : y ≠ fun _ => false := fun h => by rw [h] at hy0; cases hy0
      simp [ket_apply, hne]
    simp [UnitaryOracleCircuit.toCircuit, Circuit.eval_nil, hprob, bitVal]
  simpa [UnitaryOracleCircuit.queryCountAt] using
    bitTableUnitaryOracle_approxDegree_le_two_mul (n := 1) (W := 1)
      (F := fun _ => false) (ε := 0) [] (ket fun _ => false) h0

end CslibFrontierTests.OracleQMAClassicalPolynomialBarrier
