/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.CSSCode

/-!
# Client Witnesses for `CSSCode`

Concrete finite-dimensional witnesses exercising `Cslib.Quantum.CSSCode` on the `[[4, 2, 2]]`
four-qubit CSS error-detecting code (`hx = hz = ![true, true, true, true]`).
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.CSSCode

open Cslib.Quantum Matrix

/-- The `[[4, 2, 2]]` four-qubit CSS code with one all-ones `X`-check and one all-ones `Z`-check.
-/
def code422 : CSSCode 4 1 1 where
  hx _ _ := true
  hz _ _ := true
  orth _ _ := by decide

/-- Dimension, cardinality, locality, and coset-cluster identities for `code422`. -/
theorem code422_structure_witness :
    2 ≤ code422.logicalDim ∧
      Nat.card code422.stabX * Nat.card code422.stabZ * 2 ^ code422.logicalDim = 2 ^ 4 ∧
      code422.IsLocal 4 ∧
      (∃ reps : Fin (2 ^ code422.logicalDim) → Fin 4 → Bool,
        (Finset.univ.biUnion fun i => code422.clusterZ 0 (reps i)) =
          Finset.univ.filter fun z => codeDist code422.codeZ z ≤ 0) := by
  refine ⟨?_, code422.card_stabX_mul_card_stabZ, ⟨fun _ => ?_, fun _ => ?_⟩, ?_⟩
  · simpa using code422.n_sub_mX_sub_mZ_le_logicalDim
  · rw [← Cslib.BitString.weight_eq_hammingNorm]; exact Cslib.BitString.weight_le_length _
  · rw [← Cslib.BitString.weight_eq_hammingNorm]; exact Cslib.BitString.weight_le_length _
  · obtain ⟨reps, hmem, _, hcov⟩ := code422.exists_cosetRepsZ
    exact ⟨reps, code422.biUnion_clusterZ_eq 0 reps hmem hcov⟩

/-- Check Hamiltonian commutativity, frustration-freeness, and energy-syndrome identity for
`code422` on `|0000⟩⟨0000|`. -/
theorem code422_hamiltonian_witness :
    let ρ := pureState (ket (0 : Fin 4 → Bool))
    code422.toCheckHamiltonian.IsCommuting ∧
      code422.toCheckHamiltonian.IsFrustrationFree ∧
      ((1 + 1 : ℕ) : ℝ) * code422.toCheckHamiltonian.energy ρ =
        (∑ x : Fin 4 → Bool, diagProbX ρ x * (hammingNorm (code422.hx *ᵥ x) : ℝ)) +
        (∑ z : Fin 4 → Bool, diagProbZ ρ z * (hammingNorm (code422.hz *ᵥ z) : ℝ)) := by
  intro ρ
  exact ⟨code422.toCheckHamiltonian_commuting, code422.toCheckHamiltonian_frustrationFree,
    code422.energy_eq_expected_syndrome (isDensityMatrix_pureState (norm_ket _))⟩

/-- Concrete Markov concentration witness: `code422` is self-dual and its Markov bound applies to
`|0000⟩⟨0000|`. -/
theorem code422_markov_witness :
    let ρ := pureState (ket (0 : Fin 4 → Bool))
    code422.dual = code422 ∧
      ∑ z ∈ Finset.univ.filter (fun z : Fin 4 → Bool => z ∉ code422.codeZ), diagProbZ ρ z ≤
        ((1 + 1 : ℕ) : ℝ) * code422.toCheckHamiltonian.energy ρ := by
  intro ρ
  exact ⟨rfl, code422.markov_notMem_codeZ_le (isDensityMatrix_pureState (norm_ket _))⟩

end CslibFrontierTests.Foundations.Quantum.CSSCode
