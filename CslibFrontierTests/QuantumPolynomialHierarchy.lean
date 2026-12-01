/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import CslibFrontier.Computability.Complexity.Classes.QPH
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

set_option linter.privateModule false

namespace CslibFrontierTests.QuantumPolynomialHierarchy

open Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM

private noncomputable def basisProof (b : Bool) : MixedProof 1 :=
  ⟨pureState (ket (fun _ => b)), isDensityMatrix_pureState (norm_ket _)⟩

private theorem basisProof_ne : basisProof false ≠ basisProof true := by
  intro h
  have hh := congrArg (fun s : MixedProof 1 => s.val (fun _ => false) (fun _ => false)) h
  have hbits : (fun _ : Fin 1 => false) ≠ fun _ => true :=
    fun h => Bool.false_ne_true (congrFun h 0)
  simp [basisProof, ket_apply, hbits] at hh

/-- In the universal-first prefix, the second proof can depend on the first one. -/
example : quantifiedProofs (MixedProof 1) 2 false (fun ρ => ρ 0 = ρ 1) := by
  change ∀ ρ : MixedProof 1, ∃ σ : MixedProof 1, ρ = σ
  exact fun ρ => ⟨ρ, rfl⟩

/-- Reversing the prefix fails because there are distinct one-qubit states. -/
example : ¬ quantifiedProofs (MixedProof 1) 2 true (fun ρ => ρ 0 = ρ 1) := by
  change ¬ (∃ ρ : MixedProof 1, ∀ σ : MixedProof 1, ρ = σ)
  rintro ⟨ρ, hρ⟩
  exact basisProof_ne ((hρ _).symm.trans (hρ _))

/-- Negation duality turns a refuted existential-first formula into a valid universal-first one. -/
example : quantifiedProofs (MixedProof 1) 2 false (fun ρ => ¬ ρ 0 = ρ 1) := by
  refine (not_quantifiedProofs (MixedProof 1) 2 true (fun ρ => ρ 0 = ρ 1)).mp ?_
  change ¬ (∃ ρ : MixedProof 1, ∀ σ : MixedProof 1, ρ = σ)
  rintro ⟨ρ, hρ⟩
  exact basisProof_ne ((hρ _).symm.trans (hρ _))

private abbrev verifier : UniformQuantifiedVerifier 2 where
  width n := n + 2
  gates _ := []
  computableInPolyTime_width := ComputableInPolyTime.unary_succ.comp .unary_succ
  computableInPolyTime_gates := .const []
  le_width _ := Nat.le_add_right _ _
  width_pos _ := by omega
  wellFormed := by simp
  proofWidth _ := 1
  computableInPolyTime_proofWidth := .const 1
  add_proofWidth_le _ := le_rfl

/-- The verifier can initialize its two positions with different proof states. -/
example : IsDensityMatrix (verifier.inputDensity [] ![basisProof true, basisProof false]) :=
  verifier.isDensityMatrix_inputDensity _ _

private abbrev firstBitFamily : UniformCircuitFamily where
  width n := n + 1
  gates _ := []
  computableInPolyTime_width := ComputableInPolyTime.unary_succ
  computableInPolyTime_gates := .const []
  le_width _ := Nat.le_succ _
  width_pos _ := Nat.succ_pos _
  wellFormed := by simp

private def firstBitLanguage : Set (List Bool) :=
  {x | x.getD 0 false = true}

private theorem firstBitFamily_acceptProb (x : List Bool) :
    firstBitFamily.acceptProb x = if x.getD 0 false = true then 1 else 0 := by
  change measureProb (Circuit.run (Circuit.ofCodes (x.length + 1) [])
    (inputState (x.length + 1) x)) (accepting (x.length + 1)) = _
  simp [Circuit.ofCodes, Circuit.run, measureProb_ket, mem_accepting, inputState]

private theorem firstBitLanguage_mem_BQP : firstBitLanguage ∈ BQP encBits := by
  refine ⟨firstBitFamily, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hx' : (encBits x).getD 0 false = true := hx
    rw [firstBitFamily_acceptProb, ite_eq_left hx']
    norm_num
  · have hx' : ¬ (encBits x).getD 0 false = true := hx
    rw [firstBitFamily_acceptProb, ite_eq_right hx']
    norm_num

/-- Non-vacuous witness: `firstBitLanguage` has both yes- and no-instances (including `[]`) and
lies in `QPH` via `BQP_subset_QPH`. -/
example : [true] ∈ firstBitLanguage ∧ [] ∉ firstBitLanguage ∧ firstBitLanguage ∈ QPH encBits :=
  ⟨rfl, by simp [firstBitLanguage], BQP_subset_QPH encBits firstBitLanguage_mem_BQP⟩

/-- Lifting a base-level problem through levels `0 → 1 → 2` and dualizing to `QΠ₂`. -/
example : (PromiseProblem.ofSet firstBitLanguage)ᶜ ∈ PromiseQPHLevel encBits 2 false := by
  have h0 : PromiseProblem.ofSet firstBitLanguage ∈ PromiseQPHLevel encBits 0 true := by
    refine ⟨UniformQuantifiedVerifier.ofPhaseCircuitFamily 0 firstBitFamily.toPhaseFamily,
      fun _ => 2 / 3, fun _ => 1 / 3, 3, 0, .const (2 / 3), .const (1 / 3), by omega,
      fun _ => by norm_num, ?_, ?_⟩
    · intro a ha
      have ha' : a.getD 0 false = true := ha
      rw [quantifiedProofs,
        UniformQuantifiedVerifier.acceptProb_of_mul_eq_zero _ _ (Nat.zero_mul _)]
      change ((2 / 3 : ℚ) : ℝ) ≤
        measureProb (Circuit.run (Circuit.ofPhaseCodes (firstBitFamily.width a.length)
          ((firstBitFamily.gates a.length).map fun g => (false, g)))
          (inputState (firstBitFamily.width a.length) a))
          (accepting (firstBitFamily.width a.length))
      rw [Circuit.ofPhaseCodes_map]
      change ((2 / 3 : ℚ) : ℝ) ≤ firstBitFamily.acceptProb a
      rw [firstBitFamily_acceptProb, ite_eq_left ha']
      norm_num
    · intro a ha
      have ha' : ¬ a.getD 0 false = true := ha
      rw [quantifiedProofs,
        UniformQuantifiedVerifier.acceptProb_of_mul_eq_zero _ _ (Nat.zero_mul _)]
      change measureProb (Circuit.run (Circuit.ofPhaseCodes (firstBitFamily.width a.length)
          ((firstBitFamily.gates a.length).map fun g => (false, g)))
          (inputState (firstBitFamily.width a.length) a))
          (accepting (firstBitFamily.width a.length)) ≤ ((1 / 3 : ℚ) : ℝ)
      rw [Circuit.ofPhaseCodes_map]
      change firstBitFamily.acceptProb a ≤ ((1 / 3 : ℚ) : ℝ)
      rw [firstBitFamily_acceptProb, ite_eq_right ha']
      norm_num
  have h1 := PromiseQPHLevel_subset_succ encBits 0 true h0
  have h2 := PromiseQPHLevel_subset_succ encBits 1 true h1
  exact compl_mem_PromiseQPHLevel_iff.mpr h2

end CslibFrontierTests.QuantumPolynomialHierarchy
