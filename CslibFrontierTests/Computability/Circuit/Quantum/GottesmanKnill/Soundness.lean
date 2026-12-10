/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Soundness

/-!
# Tests for Gottesman–Knill Tableau Soundness

Concrete witnesses exercising `opsToCircuit_isOver_cliffordGateSet`,
`conj_toMatrix_opsToCircuit`, `tableauStabilizes_applyOps`, and
`clifford_circuit_tableau_soundness` on the 2-qubit Bell-state Clifford circuit `[H 0, CNOT 0 1]`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Quantum.GottesmanKnill.Soundness

open Cslib.Quantum Cslib.Quantum.GottesmanKnill

/-- The 2-qubit Bell-state Clifford gate sequence `[H 0, CNOT 0 1]`. -/
private def bellOps : List (CliffordOp 2) :=
  [.h 0, .cnot 0 1 (by decide)]

/-- Concrete tableau soundness for the 2-qubit Bell circuit: the compiled circuit is over
`cliffordGateSet`, its length is `2`, the resulting tableau is valid, it stabilizes
`(opsToCircuit bellOps).run |00⟩`, and its stabilizer rows are `X₀ X₁` and `Z₀ Z₁`. -/
example :
    let C := opsToCircuit bellOps
    let T := applyOps bellOps (Tableau.init 2)
    C.IsOver cliffordGateSet ∧
      C.length = 2 ∧
      T.IsValid ∧
      TableauStabilizes T (C.run (fun _ => false)) ∧
      (T.stab 0).x 0 = true ∧ (T.stab 0).x 1 = true ∧ (T.stab 0).r = false ∧
      (T.stab 1).z 0 = true ∧ (T.stab 1).z 1 = true ∧ (T.stab 1).r = false := by
  intro C T
  refine ⟨opsToCircuit_isOver_cliffordGateSet bellOps, opsToCircuit_length bellOps,
    applyOps_isValid bellOps (Tableau.init_isValid 2),
    tableauStabilizes_applyOps bellOps (init_tableauStabilizes_ket_zero 2),
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Structural `clifford_circuit_tableau_soundness` instantiation on `opsToCircuit bellOps` and
Heisenberg-picture conjugation `conj_toMatrix_opsToCircuit` on `Z₀`. -/
example :
    let C := opsToCircuit bellOps
    (∃ ops : List (CliffordOp 2),
      ops.length = 2 ∧ opsToCircuit ops = C ∧
      ∀ x : Fin 2 → Bool,
        (applyOps ops (Tableau.initBasis x)).IsValid ∧
        TableauStabilizes (applyOps ops (Tableau.initBasis x)) (C.run x)) ∧
    ((C.matrix : Matrix _ _ ℂ) * ((Tableau.init 2).stab 0).toMatrix *
        star (C.matrix : Matrix _ _ ℂ)) =
      (bellOps.foldl (fun acc op => applyOpRow op acc) ((Tableau.init 2).stab 0)).toMatrix := by
  intro C
  have hsound := clifford_circuit_tableau_soundness (opsToCircuit_isOver_cliffordGateSet bellOps)
  simp only [opsToCircuit_length, bellOps, List.length_cons, List.length_nil] at hsound
  exact ⟨hsound, conj_toMatrix_opsToCircuit bellOps ((Tableau.init 2).stab 0)⟩

end CslibFrontierTests.Computability.Circuit.Quantum.GottesmanKnill.Soundness
