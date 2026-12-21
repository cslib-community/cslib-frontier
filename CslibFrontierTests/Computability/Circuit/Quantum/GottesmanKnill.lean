/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Measurement
import Mathlib.Tactic.NormNum

/-!
# Tests for Gottesman–Knill stabilizer simulation (`Tableau`, `Soundness`, `Measurement`)

Consolidates concrete witnesses on the 2-qubit Bell circuit `[H 0, CNOT 0 1]` and 1-qubit `T |+⟩`:
* CHP tableau validity, stabilizer rows `+X₀X₁`, `+Z₀Z₁`, modulo-4 `rowsum` phase (`-Y₀Y₁`), and
  deterministic (`|10⟩`) vs. random (`Bell`) measurement updates;
* compiled circuit soundness (`TableauStabilizes`, Heisenberg conjugation);
* exact CHP Born-rule probabilities (`P(00) = P(11) = 1/2`, `P(01) = P(10) = 0`, marginal `1/2`)
  and non-Clifford impossibility for `T |+⟩`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Quantum.GottesmanKnill

open Cslib.Quantum Cslib.Quantum.GottesmanKnill

/-- The 2-qubit Bell-state Clifford gate sequence `[H 0, CNOT 0 1]`. -/
private def bellOps : List (CliffordOp 2) :=
  [.h 0, .cnot 0 1 (by decide)]

/-- Bell-state tableau algebra (`+X₀X₁`, `+Z₀Z₁`, `rowsum = -Y₀Y₁`), compiled circuit soundness,
and random measurement collapse on qubit `0`. -/
example :
    let C := opsToCircuit bellOps
    let bell := applyOps bellOps (Tableau.init 2)
    C.IsOver cliffordGateSet ∧
      bell.IsValid ∧
      TableauStabilizes bell (C.run (fun _ => false)) ∧
      bell.stab 0 = ⟨![true, true], ![false, false], false⟩ ∧
      bell.stab 1 = ⟨![false, false], ![true, true], false⟩ ∧
      sympInner (bell.stab 0) (bell.stab 1) = false ∧
      rowsum (bell.stab 0) (bell.stab 1) = ⟨![true, true], ![true, true], true⟩ ∧
      firstAnticommutingStab bell 0 = some 0 ∧
      (measureUpdateRandom bell 0 0 true).IsValid ∧
      (measureUpdateRandom bell 0 0 true).stab 0 = PauliRow.singleZSign 0 true := by
  intro C bell
  have hval : bell.IsValid := applyOps_isValid bellOps (Tableau.init_isValid 2)
  refine ⟨opsToCircuit_isOver_cliffordGateSet bellOps, hval,
    tableauStabilizes_applyOps bellOps (init_tableauStabilizes_ket_zero 2),
    PauliRow.ext (funext fun i => by fin_cases i <;> decide)
      (funext fun i => by fin_cases i <;> decide) (by decide),
    PauliRow.ext (funext fun i => by fin_cases i <;> decide)
      (funext fun i => by fin_cases i <;> decide) (by decide),
    by decide,
    PauliRow.ext (funext fun i => by fin_cases i <;> decide)
      (funext fun i => by fin_cases i <;> decide) (by decide),
    by decide, measureUpdateRandom_isValid true hval (by decide), rfl⟩

/-- Deterministic measurement on computational basis state `|10⟩`: `firstAnticommutingStab = none`,
`deterministicSign = true` (`-1`), and `deterministicAcc = -Z₀`. -/
example :
    let T := Tableau.initBasis ![true, false]
    firstAnticommutingStab T 0 = none ∧
      deterministicSign T 0 = true ∧
      deterministicAcc T 0 = PauliRow.singleZSign 0 true :=
  ⟨by decide, by decide,
    deterministicAcc_eq_singleZSign (Tableau.initBasis_isValid _) 0 (by decide)⟩

/-- Exact CHP Born-rule probabilities on the 2-qubit Bell circuit started on `|00⟩`:
`P(00) = P(11) = 1 / 2`, `P(01) = P(10) = 0`, and marginal `P(q₀ = 0) = 1 / 2`. -/
example :
    let C := opsToCircuit bellOps
    let z0 : Fin 2 → Bool := fun _ => false
    measureProb (C.run z0) {![false, false]} = 1 / 2 ∧
      measureProb (C.run z0) {![true, true]} = 1 / 2 ∧
      measureProb (C.run z0) {![false, true]} = 0 ∧
      measureProb (C.run z0) {![true, false]} = 0 ∧
      measureProb (C.run z0) (bitOutcome 0 false) = 1 / 2 := by
  intro C z0
  let T := applyOps bellOps (Tableau.initBasis z0)
  have h00 : (multiMeasureAux 2 le_rfl T ![false, false]).map Prod.snd = some 1 := by decide
  have h11 : (multiMeasureAux 2 le_rfl T ![true, true]).map Prod.snd = some 1 := by decide
  have h01 : (multiMeasureAux 2 le_rfl T ![false, true]).map Prod.snd = none := by decide
  have h10 : (multiMeasureAux 2 le_rfl T ![true, false]).map Prod.snd = none := by decide
  have hmarg : firstAnticommutingStab T 0 = some 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [measureProb_opsToCircuit_singleton, tableauOutcomeProb_eq_of_map_snd, h00]
    norm_num
  · rw [measureProb_opsToCircuit_singleton, tableauOutcomeProb_eq_of_map_snd, h11]
    norm_num
  · rw [measureProb_opsToCircuit_singleton, tableauOutcomeProb_eq_of_map_snd, h01]
  · rw [measureProb_opsToCircuit_singleton, tableauOutcomeProb_eq_of_map_snd, h10]
  · rw [measureProb_opsToCircuit_single, singleMeasureProb, hmarg]

/-- Non-Clifford impossibility witnesses on the 1-qubit Hadamard circuit `[H 0]` vs. `T |+⟩`. -/
example :
    let H1 : Circuit 1 := opsToCircuit [.h 0]
    (∀ c : ℂ, H1.run (fun _ => false) ≠ c • tPlusCircuit.run (fun _ => false)) ∧
      measureProb ((H1 ++ [PlacedGate.mk 1 Gate.hadamard (wire1 0)]).run (fun _ => false))
        (bitOutcome 0 false) ≠ (2 + Real.sqrt 2) / 4 := by
  intro H1
  have hH1 : H1.IsOver cliffordGateSet := opsToCircuit_isOver_cliffordGateSet [.h 0]
  exact ⟨fun c => tPlus_not_clifford_preparable hH1 (fun _ => false) c,
    tPlus_marginal_not_clifford_preparable hH1 (fun _ => false) 0⟩

end CslibFrontierTests.Computability.Circuit.Quantum.GottesmanKnill
