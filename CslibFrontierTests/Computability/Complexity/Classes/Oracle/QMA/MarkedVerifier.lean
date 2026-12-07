/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.MarkedVerifier

/-!
# Tests for `MarkedVerifier`

Concrete witnesses exercising `markedStateVerifier_queryCount`, exact completeness
(`markedStateVerifier_acceptProb_yes`), exact soundness (`markedStateVerifier_acceptProb_no_of_one`,
`markedStateVerifier_acceptProb_no_of_not_all_true`), and
`unitaryMarkedLanguage_mem_QMAWithUnitaryOracle`.
-/

public section

namespace CslibFrontierTests.OracleQMAMarkedVerifier

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

/-- Concrete reflection oracle planting a 1-qubit `|+⟩` reflection at arity `1`. -/
noncomputable def oneQubitReflectionOracle : UnitaryOracle :=
  plantReflection (fun _ => 1) 1 (phaseState fun _ => false) (norm_phaseState _)

private theorem isReflectionOracle_oneQubit : IsReflectionOracle oneQubitReflectionOracle := by
  intro n
  by_cases hn : n = 1
  · subst hn
    exact Or.inr ⟨phaseState fun _ => false, norm_phaseState _, plantReflection_self _ _ _ _⟩
  · exact Or.inl (plantReflection_ne _ _ _ hn)

example : (markedStateVerifier.description 0).instructions.queryCount = 0 :=
  markedStateVerifier_queryCount 0

example : (markedStateVerifier.description 3).instructions.queryCount = 1 :=
  markedStateVerifier_queryCount 3

example :
    ∃ w : Qubits (markedStateVerifier.description [true].length).witnessLength,
      ‖w‖ = 1 ∧ markedStateVerifier.acceptProb oneQubitReflectionOracle [true] w = 1 :=
  markedStateVerifier_acceptProb_yes (n := 1) le_rfl (norm_phaseState _)
    (plantReflection_self _ _ _ _)

example (w : Qubits (markedStateVerifier.description [true, true].length).witnessLength) :
    markedStateVerifier.acceptProb oneQubitReflectionOracle [true, true] w = 0 :=
  markedStateVerifier_acceptProb_no_of_one [true, true] (by decide)
    (plantReflection_ne _ _ _ (by decide)) w

example (w : Qubits (markedStateVerifier.description [true, false].length).witnessLength) :
    markedStateVerifier.acceptProb oneQubitReflectionOracle [true, false] w = 0 :=
  markedStateVerifier_acceptProb_no_of_not_all_true oneQubitReflectionOracle [true, false]
    (Or.inr rfl) w

example (w : Qubits (markedStateVerifier.description [].length).witnessLength) :
    markedStateVerifier.acceptProb oneQubitReflectionOracle [] w = 0 :=
  markedStateVerifier_acceptProb_no_of_not_all_true oneQubitReflectionOracle [] (Or.inl rfl) w

example :
    unitaryMarkedLanguage oneQubitReflectionOracle ∈
      QMAWithUnitaryOracle oneQubitReflectionOracle encBits :=
  unitaryMarkedLanguage_mem_QMAWithUnitaryOracle isReflectionOracle_oneQubit

end CslibFrontierTests.OracleQMAMarkedVerifier
