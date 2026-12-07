/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.StabilizerNullity
import Mathlib.Tactic.NormNum

/-!
# Client Witnesses for `StabilizerNullity`

Concrete finite-dimensional witnesses exercising `pauliSymp`, `hermPauliOp`,
`stabilizerNullity_adaptive_le`, `magicLocalHamiltonian_adaptive_tGate_lb`,
`toricTwisted_adaptive_tGate_lb`, `stabilizerRenyi2_energy_nonRobust`, and `psiK_nullity_vs_renyi2`.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.StabilizerNullity

open Cslib.Quantum Matrix

/-- Single-qubit `X` and `Z` symplectic vectors have `pauliSymp = 1` and anticommute. -/
theorem pauliSymp_single_qubit_witness :
    let px : PauliVec 1 := (fun _ => 1, 0)
    let pz : PauliVec 1 := (0, fun _ => 1)
    pauliSymp px pz = 1 ∧
      hermPauliOp px * hermPauliOp pz = -(hermPauliOp pz * hermPauliOp px) := by
  intro px pz
  have hsymp : pauliSymp px pz = 1 := rfl
  have hcomm := hermPauliOp_mul_comm_iff px pz
  rw [hsymp] at hcomm
  refine ⟨hsymp, ?_⟩
  simpa only [one_ne_zero, ↓reduceIte, neg_smul, one_smul] using hcomm

/-- A concrete `T`-free adaptive circuit on `magicLocalHamiltonian 2` satisfies the energy lower
bound `(2 - 0) / 2 * ((2 - √2) / 4)` and produces valid output density matrices with nullity `0`. -/
theorem adaptive_circuit_witness :
    let C : AdaptiveCliffordT (2 + 0) 0 := .halt
    IsDensityMatrix (C.outputSystemState 2 0) ∧
      (∀ b ∈ C.branches (ket (fun _ => false)), 0 < b.1 ∧ ‖b.2‖ = 1 ∧ stabilizerNullity b.2 ≤ 0) ∧
      (2 - Real.sqrt 2) / 4 ≤ (magicLocalHamiltonian 2).energy (C.outputSystemState 2 0) := by
  intro C
  have hlb := magicLocalHamiltonian_adaptive_tGate_lb C
  norm_num at hlb
  exact ⟨C.isDensityMatrix_outputSystemState, stabilizerNullity_adaptive_le C, hlb⟩

/-- Concrete instances of `toricTwisted_adaptive_tGate_lb`, `magicLocalHamiltonian_frustrationFree`,
`stabilizerRenyi2_energy_nonRobust`, and `psiK_nullity_vs_renyi2`. -/
theorem separation_and_toric_witness :
    let C : AdaptiveCliffordT (2 * 3 * 3 + 0) 0 := .halt
    ((toricTwistedHamiltonian 3).energy (C.outputSystemState (2 * 3 * 3) 0) >
        ((((3 / 3) ^ 2 : ℕ) : ℝ) / (4 * (3 : ℝ) * (3 : ℝ))) * ((2 - Real.sqrt 2) / 4)) ∧
    (∃ ψ : Qubits 1, ‖ψ‖ = 1 ∧
      (magicLocalHamiltonian 1).energy (pureState ψ) ≤ 1 / 8 ∧
      stabilizerRenyi2 ψ ≤ 4 * Real.logb 2 8 + 4) ∧
    (‖psiK 1‖ = 1 ∧ stabilizerNullity (psiK 1) = 1 ∧ stabilizerRenyi2 (psiK 1) < 16) := by
  intro C
  refine ⟨?_, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hlb := toricTwisted_adaptive_tGate_lb (by omega) C hle
    norm_num at hlb
  · obtain ⟨ψ, hnorm, he, _, hm2⟩ :=
      stabilizerRenyi2_energy_nonRobust (magicLocalHamiltonian 1)
        (magicLocalHamiltonian_frustrationFree 1) (ε := 1 / 8) (by norm_num) (by norm_num)
    refine ⟨ψ, hnorm, he, ?_⟩
    simpa only [one_div_div, div_one] using hm2
  · obtain ⟨hn, _, hnull, _, hm2⟩ := psiK_nullity_vs_renyi2 (K := 1) le_rfl
    exact ⟨hn, hnull, hm2⟩

end CslibFrontierTests.Foundations.Quantum.StabilizerNullity
