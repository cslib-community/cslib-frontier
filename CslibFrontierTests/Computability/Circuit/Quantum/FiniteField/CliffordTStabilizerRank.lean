/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Quantum.FiniteField.CliffordTStabilizerRank

/-!
# Tests for `CslibFrontier.Computability.Circuit.Quantum.FiniteField.CliffordTStabilizerRank`

Strict-`module` client tests exercising `magicStateT_tensor_two_eq_pairStab`,
`tensorMagicState_eq_sum_pairStab`, `gadgetizeCliffordT_isOver_cliffordPure`,
`postselectAncillaZero_gadgetizeCliffordT`, `cliffordT_eval_eq_sum_stabilizer`,
`tGateCount_hadamardSandwich`, and `pair_stabilizer_rank_le_two_pow`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Quantum.FiniteField.CliffordTStabilizerRank

open Cslib.Quantum Cslib.Quantum.FiniteField

/-- A concrete 1-qubit Clifford+T circuit (`H` followed by `T`). -/
noncomputable def sampleHT : Circuit 1 :=
  [⟨1, Gate.hadamard, Function.Embedding.refl _⟩, ⟨1, Gate.phaseT, Function.Embedding.refl _⟩]

theorem sampleHT_isOver_cliffordSingleT : sampleHT.IsOver cliffordSingleTGateSet := by
  intro g hg
  simp only [sampleHT, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp [cliffordSingleTGateSet, cliffordPureGateSet]

/-- Checks `tGateCount`, pure-Clifford gadgetization, length bound, and post-selection recovery on
`sampleHT`. -/
theorem sampleHT_gadget_checks (ψ : Qubits 1) :
    tGateCount sampleHT = 1 ∧
    (gadgetizeCliffordT sampleHT).IsOver cliffordPureGateSet ∧
    (gadgetizeCliffordT sampleHT).length ≤ sampleHT.length + 2 * tGateCount sampleHT ∧
    postselectAncillaZero
      ((gadgetizeCliffordT sampleHT).eval
        (tensorQubits ψ (tensorMagicState (tGateCount sampleHT)))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (tGateCount sampleHT) • sampleHT.eval ψ := by
  have hH : Circuit.IsOver cliffordPureGateSet
      ([⟨1, Gate.hadamard, Function.Embedding.refl _⟩] : Circuit 1) := by
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    simp [cliffordPureGateSet]
  have ht : tGateCount sampleHT = 1 := by
    have hsplit : sampleHT =
        [⟨1, Gate.hadamard, Function.Embedding.refl _⟩] ++
          [⟨1, Gate.phaseT, Function.Embedding.refl _⟩] := rfl
    rw [hsplit, tGateCount_append, tGateCount_eq_zero_of_isOver_cliffordPure hH,
      tGateCount_cons_of_isNonCliffordT (Or.inl rfl), tGateCount_nil]
  exact ⟨ht, gadgetizeCliffordT_isOver_cliffordPure sampleHT_isOver_cliffordSingleT,
    length_gadgetizeCliffordT_le sampleHT, postselectAncillaZero_gadgetizeCliffordT sampleHT ψ⟩

/-- Checks the 2-term pair stabilizer decomposition, inductive `t = 3` expansion, Hadamard
sandwich `T`-count preservation, and arithmetic crossover bounds. -/
theorem pairStab_and_crossover_checks (x : Fin 1 → Bool) (b : Fin (2 ^ ((3 + 1) / 2))) :
    tensorQubits magicStateT magicStateT =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pairStabPhi0 +
      (zeta8 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • pairStabPhi1 ∧
    (pairStabCircuit 3 b).IsOver cliffordPureGateSet ∧
    (pairStabCircuit 3 b).length ≤ 3 * ((3 + 1) / 2) ∧
    tensorMagicState 3 =
      ∑ c : Fin (2 ^ ((3 + 1) / 2)),
        (pairStabCoeff 3 c : ℂ) • (pairStabCircuit 3 c).run (fun _ => false) ∧
    sampleHT.eval (ket x) =
      ∑ c : Fin (2 ^ ((tGateCount sampleHT + 1) / 2)),
        ((Real.sqrt 2 : ℂ) ^ (tGateCount sampleHT) *
          (pairStabCoeff (tGateCount sampleHT) c : ℂ)) •
          postselectAncillaZero ((gadgetizeCliffordT sampleHT).eval
            (tensorQubits (ket x)
              ((pairStabCircuit (tGateCount sampleHT) c).run (fun _ => false)))) ∧
    tGateCount (hadamardInputLayer 1 1 ++ ([] : Circuit (1 + 1)) ++
      hadamardInputLayer 1 1) = 0 ∧
    2 ^ ((4 + 1) / 2) * 2 ^ 1 ≤ 2 ^ 3 ∧
    (2 ^ ((2 + 1) / 2)) ^ 2 * 2 ^ 1 ≤ 2 ^ 3 :=
  ⟨ magicStateT_tensor_two_eq_pairStab
  , pairStabCircuit_isOver_cliffordPure 3 b
  , length_pairStabCircuit_le 3 b
  , tensorMagicState_eq_sum_pairStab 3
  , cliffordT_eval_eq_sum_stabilizer sampleHT x
  , by rw [tGateCount_hadamardSandwich, tGateCount_nil]
  , pair_stabilizer_rank_le_two_pow (by omega)
  , general_pair_rank_sq_le_two_pow (by omega)
  ⟩

end CslibFrontierTests.Computability.Circuit.Quantum.FiniteField.CliffordTStabilizerRank
