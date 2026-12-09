/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Foundations.Quantum.PhaseWalsh
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for `CslibFrontier.Foundations.Quantum.PhaseWalsh` -/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Quantum.PhaseWalsh

open Cslib.Quantum

/-- Concrete 3-qubit evaluations of `phaseWalshSum Complex.I` across all Hamming weights and exact
uniform measurement probability `1 / 8` under `hadamardPhaseSandwich`. -/
example :
    phaseWalshSum Complex.I (fun _ : Fin 3 => false) = -2 + 2 * Complex.I ∧
    phaseWalshSum Complex.I (![true, false, false] : Fin 3 → Bool) = 2 + 2 * Complex.I ∧
    phaseWalshSum Complex.I (![true, true, false] : Fin 3 → Bool) = 2 - 2 * Complex.I ∧
    phaseWalshSum Complex.I (fun _ : Fin 3 => true) = -2 - 2 * Complex.I ∧
    measureProb (hadamardPhaseSandwich Complex.I Complex.norm_I
      (ket (![true, false, true] : Fin 3 → Bool))) {![false, true, true]} = 1 / 8 := by
  have hc : Fintype.card (Fin 3) = 2 * 1 + 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [phaseWalshSum_I_odd hc, show hammingNorm (fun _ : Fin 3 => false) = 0 by decide]
    linear_combination 2 * Complex.I_sq
  · rw [phaseWalshSum_I_odd hc, show hammingNorm (![true, false, false] : Fin 3 → Bool) = 1
      by decide]
    norm_num [Complex.I_sq, Complex.I_pow_three]; ring
  · rw [phaseWalshSum_I_odd hc, show hammingNorm (![true, true, false] : Fin 3 → Bool) = 2
      by decide]
    norm_num [Complex.I_pow_three]; linear_combination -2 * Complex.I_sq
  · rw [phaseWalshSum_I_odd hc, show hammingNorm (fun _ : Fin 3 => true) = 3 by decide]
    norm_num [pow_succ, Complex.I_pow_four]; ring
  · rw [measureProb_hadamardPhaseSandwich_I_ket_singleton]; norm_num

/-- Concrete 4-qubit Clifford `S` (`c = i`), Pauli-`Z` (`c = -1`), matrix-vector bridge, and
2-qubit non-Clifford `T`-gate (`c = exp (i π / 4)`) evaluations. -/
example :
    let cT : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
    have hcT : ‖cT‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.pi / 4)
    phaseWalshSum Complex.I (fun _ : Fin 4 => false) = -4 ∧
    phaseWalshSum Complex.I (![true, false, false, false] : Fin 4 → Bool) = 4 * Complex.I ∧
    phaseWalshSum Complex.I (![true, true, false, false] : Fin 4 → Bool) = 4 ∧
    phaseWalshSum Complex.I (fun _ : Fin 4 => true) = -4 ∧
    phaseLayerMatrix (K := Fin 4) Complex.I ∈ Matrix.unitaryGroup (Fin 4 → Bool) ℂ ∧
    (phaseLayer cT hcT (ket (![true, false] : Fin 2 → Bool))).ofLp =
      Matrix.mulVec (phaseLayerMatrix cT) (ket (![true, false] : Fin 2 → Bool)).ofLp ∧
    (hadamardPhaseSandwich (-1 : ℂ) (by norm_num) (ket (0 : Fin 4 → Bool))).ofLp
      (fun _ : Fin 4 => true) = 1 ∧
    (hadamardPhaseSandwich cT hcT (ket (0 : Fin 2 → Bool))).ofLp (![true, false] : Fin 2 → Bool) =
      (1 - cT ^ 2) / 4 := by
  intro cT hcT
  have hc : Fintype.card (Fin 4) = 2 * 2 := by decide
  refine ⟨?_, ?_, ?_, ?_, phaseLayerMatrix_mem_unitaryGroup Complex.norm_I,
    phaseLayer_ofLp_eq_mulVec hcT _, ?_, ?_⟩
  · rw [phaseWalshSum_I_even hc, show hammingNorm (fun _ : Fin 4 => false) = 0 by decide]
    norm_num [Complex.I_sq]
  · rw [phaseWalshSum_I_even hc, show hammingNorm (![true, false, false, false] : Fin 4 → Bool) = 1
      by decide]
    norm_num [Complex.I_pow_three]; ring
  · rw [phaseWalshSum_I_even hc, show hammingNorm (![true, true, false, false] : Fin 4 → Bool) = 2
      by decide]
    norm_num [Complex.I_pow_four]
  · rw [phaseWalshSum_I_even hc, show hammingNorm (fun _ : Fin 4 => true) = 4 by decide]
    norm_num [pow_succ, Complex.I_pow_four]
  · rw [hadamardPhaseSandwich_ket_apply_hammingDist,
      show hammingDist (0 : Fin 4 → Bool) (fun _ => true) = 4 by decide]
    norm_num
  · rw [hadamardPhaseSandwich_ket_apply_hammingDist, Fintype.card_fin,
      show hammingDist (0 : Fin 2 → Bool) ![true, false] = 1 by decide]
    ring

/--
info: 'Cslib.Quantum.phaseWalshSum_eq_pow_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Quantum.phaseWalshSum_eq_pow_mul_pow

/--
info: 'Cslib.Quantum.norm_phaseWalshSum_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Quantum.norm_phaseWalshSum_I

/--
info: 'Cslib.Quantum.measureProb_hadamardPhaseSandwich_I_ket_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Quantum.measureProb_hadamardPhaseSandwich_I_ket_singleton

end CslibFrontierTests.Foundations.Quantum.PhaseWalsh
