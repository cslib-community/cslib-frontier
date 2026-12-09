/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.AdviceSeparation

/-!
# Tests for `Oracle.QMA.AdviceSeparation`

Concrete witnesses exercising `blockPair`, `leftHalf`, `rightHalf`, `blockReflectGate`
(positive, negative, and empty-word boundaries of `unitaryBlockMarkedLanguage`), and the
simultaneous advice and proof separation consequences.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.AdviceSeparation

open Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

-- Concrete `blockPair` / `leftHalf` / `rightHalf` round-trip witness at `n = 2`.
example :
    let x : Fin 2 → Bool := ![true, false]
    let z : Fin 2 → Bool := ![false, true]
    leftHalf (blockPair x z) = x ∧ rightHalf (blockPair x z) = z :=
  ⟨leftHalf_blockPair _ _, rightHalf_blockPair _ _⟩

-- Concrete `IsBlockReflectionOracle` and positive / negative / empty-word boundary witnesses for
-- `unitaryBlockMarkedLanguage` at `n = 1` with `g x := x 0`.
example :
    let g1 : (Fin 1 → Bool) → Bool := fun x => x 0
    let ψ1 : Qubits 1 := ket ![false]
    let U : UnitaryOracle := fun r =>
      if h : r = 2 then h ▸ blockReflectGate g1 ψ1 (norm_ket _) else 1
    IsBlockReflectionOracle U ∧
    [true] ∈ unitaryBlockMarkedLanguage U ∧
    [false] ∉ unitaryBlockMarkedLanguage U ∧
    ([] : List Bool) ∉ unitaryBlockMarkedLanguage U := by
  intro g1 ψ1 U
  have hU2 : U 2 = blockReflectGate g1 ψ1 (norm_ket _) := by simp [U]
  have hIs : IsBlockReflectionOracle U := by
    refine ⟨fun n hn => ?_, fun r hr => ?_⟩
    · by_cases h1 : n = 1
      · subst h1
        exact ⟨g1, ψ1, norm_ket _, hU2⟩
      · refine ⟨fun _ => false, ket (fun _ => false), norm_ket _, ?_⟩
        have hne : 2 * n ≠ 2 := by omega
        simp [U, hne, blockReflectGate_const_false]
    · have hne : r ≠ 2 := by omega
      simp [U, hne]
  refine ⟨hIs, ?_, ?_, fun h => by simp [unitaryBlockMarkedLanguage] at h⟩
  · exact (mem_unitaryBlockMarkedLanguage_iff (n := 1) le_rfl (norm_ket _) hU2 [true] rfl).mpr rfl
  · rw [mem_unitaryBlockMarkedLanguage_iff (n := 1) le_rfl (norm_ket _) hU2 [false] rfl]
    decide

-- Simultaneous separation consequence: one unitary oracle witnesses `BQP^U/qpoly ⊄ QCMA^U/poly`
-- and `QCMA^U ⊂ QMA^U`.
example : ∃ U : UnitaryOracle,
    (¬ BQPWithUnitaryOracleQPoly U encBits ⊆ QCMAWithUnitaryOraclePoly U encBits) ∧
    QCMAWithUnitaryOracle U encBits ⊂ QMAWithUnitaryOracle U encBits := by
  obtain ⟨U, _, hQMA, hnot⟩ := exists_simultaneous_advice_and_proof_separations
  exact ⟨U, hnot, hQMA⟩

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.AdviceSeparation
