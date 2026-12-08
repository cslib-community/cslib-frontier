/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification

/-!
# Tests for `SubsetVerification`

Concrete strict-`module` witnesses for `targetPrefix`, `preimageSet`, YES/NO preimage permutations
(`Equiv.refl` vs `bitFlip0`), `subsetPreimageVerifier` query counts and forward-only access, and
completeness / soundness on concrete `n = 6` inputs.
-/

namespace CslibFrontierTests.OracleQMASubsetVerification

open Cslib.Quantum Cslib.Complexity

/-- Concrete cardinalities and positive/negative YES/NO classification at `n = 6`. -/
example :
    (targetPrefix 6).card = 8 ∧
    (preimageSet (bitFlip0 6)).card = 8 ∧
    IsYesPreimagePerm (Equiv.refl (Fin 6 → Bool)) ∧
    ¬IsNoPreimagePerm (Equiv.refl (Fin 6 → Bool)) ∧
    IsNoPreimagePerm (bitFlip0 6) ∧
    ¬IsYesPreimagePerm (bitFlip0 6) := by
  have hyes : IsYesPreimagePerm (Equiv.refl (Fin 6 → Bool)) :=
    isYesPreimagePerm_refl (by decide)
  have hno : IsNoPreimagePerm (bitFlip0 6) := isNoPreimagePerm_bitFlip0 (by decide)
  exact ⟨by rw [card_targetPrefix]; decide,
    by rw [card_preimageSet]; decide,
    hyes,
    fun h => not_isYes_and_isNo hyes h,
    hno,
    fun h => not_isYes_and_isNo h hno⟩

/-- Concrete query-count boundary (`ℓ = 5` vs `ℓ = 6`) and forward-only witness for
`subsetPreimageVerifier`. -/
public theorem subsetPreimageVerifier_queryCount_witness :
    subsetPreimageVerifier.IsForwardOnly ∧
    (subsetPreimageVerifier.description 5).instructions.queryCount = 0 ∧
    (subsetPreimageVerifier.description 6).instructions.queryCount = 4 :=
  ⟨subsetPreimageVerifier_isForwardOnly,
    by rw [subsetPreimageVerifier_queryCount]; decide,
    by rw [subsetPreimageVerifier_queryCount]; decide⟩

/-- Concrete completeness (`= 1`) on `Equiv.refl`, soundness (`≤ 81 / 256`) on `bitFlip0`, and
zero acceptance on non-all-`true` input at `n = 6`. -/
example :
    (∃ w : Qubits (subsetPreimageVerifier.description (List.replicate 6 true).length).witnessLength,
      ‖w‖ = 1 ∧
      subsetPreimageVerifier.acceptProb (ofPermFamily fun _ => Equiv.refl _)
        (List.replicate 6 true) w = 1) ∧
    (∀ w : Qubits (subsetPreimageVerifier.description (List.replicate 6 true).length).witnessLength,
      ‖w‖ = 1 →
      subsetPreimageVerifier.acceptProb (ofPermFamily bitFlip0) (List.replicate 6 true) w ≤
        81 / 256) ∧
    (∀ w : Qubits (subsetPreimageVerifier.description 6).witnessLength,
      subsetPreimageVerifier.acceptProb (ofPermFamily bitFlip0)
        [true, false, true, true, true, true] w = 0) := by
  have hsub : targetPrefix 6 ⊆ halfZero 6 := by
    have h := isYesPreimagePerm_refl (n := 6) (by decide)
    simpa [IsYesPreimagePerm, preimageSet] using h
  obtain ⟨w, hw, hacc⟩ := subsetPreimageVerifier_completeness (n := 6) le_rfl hsub
    (card_targetPrefix 6)
  refine ⟨⟨w, hw, hacc (ofPermFamily fun _ => Equiv.refl _) (Equiv.refl _) rfl (by
    ext x
    simp [mem_preimageSet])⟩,
    fun w hw => subsetPreimageVerifier_soundness (n := 6) le_rfl (U := ofPermFamily bitFlip0)
      (σ := bitFlip0 6) rfl (isNoPreimagePerm_bitFlip0 (by decide)) w hw,
    fun w => subsetPreimageVerifier_soundness_not_all_true (ofPermFamily bitFlip0)
      [true, false, true, true, true, true] (Or.inr (by decide)) w⟩

end CslibFrontierTests.OracleQMASubsetVerification
