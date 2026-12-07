/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.ErrorCorrection.KnillLaflamme
import Mathlib.Tactic.FinCases

/-!
# Client Witnesses for `KnillLaflamme`

Concrete finite-dimensional witnesses exercising `IsCodeProjector`, `codeDim`, `IsCPTP`,
`KnillLaflammeCondition`, `ExistsRecoveryChannel`, `knillLaflamme_iff_exists_recovery`,
`HasDistance`, `oneLocalOp_isSupportedOn`, and `transversalMatrix_one`.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.ErrorCorrection.KnillLaflamme

open Cslib.Quantum.ErrorCorrection Matrix

/-- A 1-dimensional qubit code projector `diag(1, 0)` satisfies `IsCodeProjector`, has
`Tr(P) = codeDim P`, and admits a recovery channel for the identity channel via
`knillLaflamme_iff_exists_recovery`. -/
theorem qubit_diag_projector_witness :
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let E : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ => 1
    IsCodeProjector P ∧ P.trace = (codeDim P : ℂ) ∧ IsCPTP E ∧
      KnillLaflammeCondition P E ∧ ExistsRecoveryChannel P E := by
  intro P E
  have hP : IsCodeProjector P := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [P]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hE : IsCPTP E := by simp [IsCPTP, E]
  have hKL : KnillLaflammeCondition P E := ⟨1, fun _ _ => by simp [E, hP.idempotent]⟩
  exact ⟨hP, hP.trace_eq_codeDim, hE, hKL, (knillLaflamme_iff_exists_recovery hP hE).mp hKL⟩

/-- Multi-qudit register operations satisfy `HasDistance 1`, `oneLocalOp_isSupportedOn`, and
`transversalMatrix_one` on `2` qubits. -/
theorem two_qubit_register_witness :
    HasDistance (1 : QuditOp 2 2) 1 ∧
      IsSupportedOn ({0} : Finset (Fin 2)) (oneLocalOp (n := 2) (q := 2) 0 1) ∧
      transversalMatrix (fun _ : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 :=
  ⟨HasDistance.one ⟨isHermitian_one, Matrix.one_mul 1⟩,
    oneLocalOp_isSupportedOn 0 1, transversalMatrix_one⟩

end CslibFrontierTests.Foundations.Quantum.ErrorCorrection.KnillLaflamme
