/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Quantum.NoisyCircuit
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Circuit.Quantum.NoisyCircuit`

Strict-`module` client tests exercising:
* `depolWeight`, `sum_depolWeight`, and `pauliErrorGate_apply` on concrete Pauli errors;
* `noisyMeasureProb_zero`, `isDensityMatrix_noisyCircuitDensity`, and
  `noisyMeasureProb_eq_density_trace` on concrete circuits;
* `pairDisjointLayeredCircuit` depth, pairwise disjointness, arity bounds, positive and negative
  instances of `pairCoordFaulty`, and `pairDisjoint_noisyEval_support_agreeOff`;
* `bernoulliProb`, `sum_bernoulliProb_eq_one`, `bernoulliProb_split`, and
  `sum_faultTrajectoryProb_pairCoordFaulty`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Quantum.NoisyCircuit

open Cslib.Quantum

/-- Concrete single-qubit depolarizing weights and Pauli gate matrix entries. -/
example :
    depolWeight (3 / 10 : ℝ) ⟨false, false⟩ = 7 / 10 ∧
    depolWeight (3 / 10 : ℝ) ⟨true, false⟩ = 1 / 10 ∧
    (∑ e : PauliError, depolWeight (3 / 10 : ℝ) e) = 1 ∧
    (pauliErrorGate ⟨true, true⟩ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ => false) (fun _ => true) = -1 := by
  refine ⟨?_, ?_, sum_depolWeight, ?_⟩
  · simp only [depolWeight, ↓reduceIte]; norm_num
  · simp only [depolWeight, PauliError.mk.injEq, Bool.true_eq_false, and_true, ↓reduceIte]; norm_num
  · simp only [pauliErrorGate_apply, Bool.true_xor, Bool.not_true, Bool.and_self, ↓reduceIte]

/-- Zero-noise recovery, CPTP density-matrix preservation, and trajectory/density equivalence on a
single-qubit NOT layer applied to `|0⟩`. -/
example :
    let L : List (List (PlacedGate 1)) := [[PlacedGate.mk 1 Gate.not (wire1 0)]]
    let ψ : Qubits 1 := ket (fun _ => false)
    let S : Finset (Fin 1 → Bool) := {fun _ => true}
    IsDensityMatrix (noisyCircuitDensity L (pureState ψ) (1 / 10)) ∧
    noisyMeasureProb L ψ (1 / 10) S =
      ∑ y ∈ S, (noisyCircuitDensity L (pureState ψ) (1 / 10) y y).re ∧
    noisyMeasureProb L ψ 0 S = measureProb (Circuit.eval L.flatten ψ) S := by
  intro L ψ S
  refine ⟨isDensityMatrix_noisyCircuitDensity L (by norm_num) (by norm_num)
      (isDensityMatrix_pureState (norm_ket _)),
    noisyMeasureProb_eq_density_trace L ψ (1 / 10) S,
    noisyMeasureProb_zero L ψ S⟩

/-- Concrete `M = 2` pair-disjoint circuit structural bounds and positive/negative `pairCoordFaulty`
witnesses (pair `0` fault-free, pair `1` faulty at step `0` on wire `3`). -/
example :
    let G₁ : Fin 2 → Gate 2 := fun _ => Gate.cnot
    let G₂ : Fin 2 → Gate 1 := fun _ => Gate.not
    let E : FaultTrajectory 2 (2 + 2) := fun t q =>
      if t = 0 ∧ q = 3 then ⟨true, false⟩ else ⟨false, false⟩
    (pairDisjointLayeredCircuit G₁ G₂).length = 2 ∧
    (∀ L ∈ pairDisjointLayeredCircuit G₁ G₂,
      L.Pairwise fun g₁ g₂ => ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j) ∧
    (∀ L ∈ pairDisjointLayeredCircuit G₁ G₂, ∀ g ∈ L, g.arity ≤ 2) ∧
    pairCoordFaulty E 0 = false ∧
    pairCoordFaulty E 1 = true := by
  intro G₁ G₂ E
  refine ⟨pairDisjointLayeredCircuit_depth G₁ G₂,
    pairDisjointLayeredCircuit_pairwise G₁ G₂,
    pairDisjointLayeredCircuit_arity G₁ G₂,
    by decide, by decide⟩

/-- Fault isolation on the `M = 2` pair-disjoint circuit: when only pair `1` suffers a fault,
every outcome in the noisy support agrees on pair `0`'s data wire with an ideal-support outcome. -/
example (u : Fin (2 + 2) → Bool)
    (hu : (noisyEval (pairDisjointLayeredCircuit (fun _ : Fin 2 => Gate.cnot)
      (fun _ : Fin 2 => Gate.not)) (ket (fun _ => false))
      (fun t q => if t = 0 ∧ q = 3 then ⟨true, false⟩ else ⟨false, false⟩)).ofLp u ≠ 0) :
    ∃ v : Fin (2 + 2) → Bool,
      (Circuit.eval (pairDisjointLayeredCircuit (fun _ : Fin 2 => Gate.cnot)
        (fun _ : Fin 2 => Gate.not)).flatten (ket (fun _ => false))).ofLp v ≠ 0 ∧
      u ⟨2, by decide⟩ = v ⟨2, by decide⟩ := by
  obtain ⟨v, hv, hagree⟩ := pairDisjoint_noisyEval_support_agreeOff
    (fun _ : Fin 2 => Gate.cnot) (fun _ : Fin 2 => Gate.not) (ket (fun _ => false))
    (fun t q => if t = 0 ∧ q = 3 then ⟨true, false⟩ else ⟨false, false⟩) u hu
  exact ⟨v, hv, hagree 0 (by decide)⟩

/-- Concrete `bernoulliProb` evaluation, block split, and exact Bernoulli pushforward of
`pairCoordFaulty`. -/
example :
    bernoulliProb (1 / 4 : ℝ) 2 (fun i => decide (i = 0)) = 3 / 16 ∧
    (∑ f : Fin 2 → Bool, bernoulliProb (1 / 4 : ℝ) 2 f) = 1 ∧
    bernoulliProb (1 / 4 : ℝ) (2 * 2) (fun _ => false) =
      ∏ _i : Fin 2, bernoulliProb (1 / 4 : ℝ) 2 (fun _ => false) ∧
    (∑ E ∈ Finset.univ.filter (fun E : FaultTrajectory 0 (1 + 1) => pairCoordFaulty E 0 = false),
      faultTrajectoryProb (1 / 10 : ℝ) E) =
    ∑ f ∈ Finset.univ.filter (fun f : Fin 1 → Bool => f 0 = false),
      bernoulliProb (1 - (1 - (1 / 10 : ℝ)) ^ (2 * (0 + 2))) 1 f := by
  refine ⟨?_, sum_bernoulliProb_eq_one _ 2, bernoulliProb_split (1 / 4 : ℝ) 2 2 (fun _ => false),
    sum_faultTrajectoryProb_pairCoordFaulty (1 / 10 : ℝ) (fun f : Fin 1 → Bool => f 0 = false)⟩
  unfold bernoulliProb
  rw [Fin.prod_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, decide_true, h10, decide_false, Bool.false_eq_true]
  norm_num

end CslibFrontierTests.Computability.Circuit.Quantum.NoisyCircuit
