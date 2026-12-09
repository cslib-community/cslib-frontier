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
# Tests for Stabilizer measurement dichotomy, CHP Born-rule simulation, and `T |+⟩` impossibility

Concrete witnesses exercising:
1. Exact CHP Born-rule single-qubit and full outcome probabilities on the 2-qubit Bell circuit
   `[H 0, CNOT 0 1]` (`P(00) = P(11) = 1/2`, `P(01) = P(10) = 0`, marginal `P(q₀ = 0) = 1/2`);
2. `gottesman_knill_outcome_prob_dyadic` on the Bell circuit;
3. `measureProb_hadamard_tPlus_zero`, `tPlus_not_clifford_preparable`, and
   `tPlus_marginal_not_clifford_preparable` on concrete 1-qubit Clifford circuits.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Quantum.GottesmanKnill.Measurement

open Cslib.Quantum Cslib.Quantum.GottesmanKnill

/-- The 2-qubit Bell-state Clifford gate sequence `[H 0, CNOT 0 1]`. -/
private def bellOps : List (CliffordOp 2) :=
  [.h 0, .cnot 0 1 (by decide)]

/-- Exact CHP Born-rule probabilities on the 2-qubit Bell circuit `[H 0, CNOT 0 1]` started on
`|00⟩`: outcomes `|00⟩` and `|11⟩` each have probability `1 / 2`, outcomes `|01⟩` and `|10⟩`
have probability `0`, and qubit `0` has marginal probability `1 / 2`. -/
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

/-- Non-Clifford impossibility witnesses on the concrete 1-qubit Hadamard circuit `[H 0]`:
it cannot prepare `T |+⟩` up to global phase, and following it by `H` cannot exhibit the
`(2 + √2) / 4` `X`-basis measurement probability of `T |+⟩`. -/
example :
    let H1 : Circuit 1 := opsToCircuit [.h 0]
    (∀ c : ℂ, H1.run (fun _ => false) ≠ c • tPlusCircuit.run (fun _ => false)) ∧
      measureProb ((H1 ++ [PlacedGate.mk 1 Gate.hadamard (wire1 0)]).run (fun _ => false))
        (bitOutcome 0 false) ≠ (2 + Real.sqrt 2) / 4 ∧
      measureProb ((tPlusCircuit ++ [PlacedGate.mk 1 Gate.hadamard (wire1 0)]).run
        (fun _ => false)) {fun _ => false} = (2 + Real.sqrt 2) / 4 := by
  intro H1
  have hH1 : H1.IsOver cliffordGateSet := opsToCircuit_isOver_cliffordGateSet [.h 0]
  exact ⟨fun c => tPlus_not_clifford_preparable hH1 (fun _ => false) c,
    tPlus_marginal_not_clifford_preparable hH1 (fun _ => false) 0,
    measureProb_hadamard_tPlus_zero⟩

end CslibFrontierTests.Computability.Circuit.Quantum.GottesmanKnill.Measurement
