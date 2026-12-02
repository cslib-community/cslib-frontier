/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.AuthCodes
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Unconditional Authentication Codes

Executable `decide` checks and exact `ℝ≥0∞` probability proofs for
`CslibFrontier.Crypto.Primitives.AuthCodes`:
- concrete cyclic non-Cartesian code `toyAuthCode` over `Fin 2 → Fin 3` exercising `AuthCode.valid`,
  `AuthCode.consistentKeys`, `subCondProb_mul_impProb`, `sum_impProb`, `exists_impProb_ge`,
  `sum_subCondProb_erase`, `exists_subCondProb_ge`, and `card_le_card_key_mul_source`;
- optimal pairwise-independent `affineAuthCode` over `ZMod 5` and `ZMod 7` hitting tight
  `impProb = |F|⁻¹`, `subCondProb = |F|⁻¹`, and Stinson's `|T|^2 = |K|` bound;
- negative structural boundary `linearAuthCode` showing deterministic impersonation (`impProb = 1`
  at `s = 0`) and deterministic key recovery/substitution (`subCondProb = 1` for `s ≠ 0`) when
  `|K| = |T| < |T|^2`.
-/

public section

namespace CslibFrontierTests.Crypto.AuthCodes

open scoped ENNReal
open Cslib.Crypto.Primitives.AuthCodes

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Cyclic 3-key non-Cartesian authentication code encoding 2 source states into 3 messages via
`encode k s = k + s (mod 3)`. -/
@[expose] def toyAuthCode : AuthCode (Fin 2) (Fin 3) (Fin 3) where
  encode k s := ⟨(k.val + s.val) % 3, Nat.mod_lt _ (by decide)⟩
  encode_injective k s₁ s₂ h := by revert k s₁ s₂ h; decide

/-- Nonemptiness witness that message `0 : Fin 3` has at least one consistent key in `toyAuthCode`
(`k = 0`). -/
theorem toyAuthCodeConsistent0Nonempty : (toyAuthCode.consistentKeys 0).Nonempty :=
  ⟨0, by decide⟩

/-- Concrete decidability, consistent-key, impersonation, substitution, and Bayes conditioning
checks on the non-Cartesian `toyAuthCode`. -/
theorem toyAuthCodeChecks :
    toyAuthCode.valid 0 1 ∧
    ¬ toyAuthCode.valid 0 2 ∧
    (toyAuthCode.consistentKeys 0).card = 2 ∧
    (∀ m : Fin 3, impProb toyAuthCode m = (2 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹) ∧
    subCondProb toyAuthCode 0 1 toyAuthCodeConsistent0Nonempty = (2 : ℝ≥0∞)⁻¹ ∧
    subCondProb toyAuthCode 0 2 toyAuthCodeConsistent0Nonempty = (2 : ℝ≥0∞)⁻¹ ∧
    subJointProb toyAuthCode 0 1 = (3 : ℝ≥0∞)⁻¹ := by
  have hdec01 : toyAuthCode.valid 0 1 := by decide
  have hdec02 : ¬ toyAuthCode.valid 0 2 := by decide
  have hcard0 : (toyAuthCode.consistentKeys 0).card = 2 := by decide
  have himp : ∀ m : Fin 3, impProb toyAuthCode m = (2 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ := by
    intro m
    rw [impProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
    have hcard : (Finset.univ.filter fun k : Fin 3 => toyAuthCode.valid k m).card = 2 := by
      revert m; decide
    have hK : Fintype.card (Fin 3) = 3 := by decide
    simp only [hcard, hK, Set.mem_ofPred_eq]
    norm_num
  have hsub1 : subCondProb toyAuthCode 0 1 toyAuthCodeConsistent0Nonempty = (2 : ℝ≥0∞)⁻¹ := by
    rw [subCondProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset]
    have hfilt :
        ((toyAuthCode.consistentKeys 0).filter fun k : Fin 3 => toyAuthCode.valid k 1).card =
          1 := by decide
    have hc : (toyAuthCode.consistentKeys 0).card = 2 := by decide
    simp only [Set.mem_ofPred_eq, hfilt, hc, Nat.cast_one, one_mul]
    norm_num
  have hsub2 : subCondProb toyAuthCode 0 2 toyAuthCodeConsistent0Nonempty = (2 : ℝ≥0∞)⁻¹ := by
    rw [subCondProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset]
    have hfilt :
        ((toyAuthCode.consistentKeys 0).filter fun k : Fin 3 => toyAuthCode.valid k 2).card =
          1 := by decide
    have hc : (toyAuthCode.consistentKeys 0).card = 2 := by decide
    simp only [Set.mem_ofPred_eq, hfilt, hc, Nat.cast_one, one_mul]
    norm_num
  have hjoint : subJointProb toyAuthCode 0 1 = (3 : ℝ≥0∞)⁻¹ := by
    rw [← subCondProb_mul_impProb toyAuthCode 0 1 toyAuthCodeConsistent0Nonempty, hsub1, himp 0,
      ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  exact ⟨hdec01, hdec02, hcard0, himp, hsub1, hsub2, hjoint⟩

/-- Simmons sum and pigeonhole lower bounds instantiated on `toyAuthCode`. -/
theorem toyAuthCodeSimmonsBounds :
    ∑ m : Fin 3, impProb toyAuthCode m = 2 ∧
    (∃ m : Fin 3, (2 : ℝ≥0∞) / 3 ≤ impProb toyAuthCode m) ∧
    ∑ m' ∈ Finset.univ.erase (0 : Fin 3),
        subCondProb toyAuthCode 0 m' toyAuthCodeConsistent0Nonempty = 1 ∧
    (∃ m' : Fin 3, m' ≠ 0 ∧ (1 : ℝ≥0∞) / 2 ≤
        subCondProb toyAuthCode 0 m' toyAuthCodeConsistent0Nonempty) ∧
    Fintype.card (Fin 3) ≤ Fintype.card (Fin 3) * Fintype.card (Fin 2) := by
  have hsum : ∑ m : Fin 3, impProb toyAuthCode m = 2 := by
    simpa using sum_impProb toyAuthCode
  have hex : ∃ m : Fin 3, (2 : ℝ≥0∞) / 3 ≤ impProb toyAuthCode m := by
    simpa using exists_impProb_ge toyAuthCode
  have hsubsum :
      ∑ m' ∈ Finset.univ.erase (0 : Fin 3),
          subCondProb toyAuthCode 0 m' toyAuthCodeConsistent0Nonempty = 1 := by
    simpa using sum_subCondProb_erase toyAuthCode 0 toyAuthCodeConsistent0Nonempty
  have hsubex :
      ∃ m' : Fin 3, m' ≠ 0 ∧ (1 : ℝ≥0∞) / 2 ≤
          subCondProb toyAuthCode 0 m' toyAuthCodeConsistent0Nonempty := by
    simpa using exists_subCondProb_ge (by decide : 1 < Fintype.card (Fin 3))
      toyAuthCode 0 toyAuthCodeConsistent0Nonempty
  have hkey := card_le_card_key_mul_source toyAuthCode fun m => by
    have hcardS : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    have hcardM : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    rcases toyAuthCodeChecks with ⟨_, _, _, himp, _⟩
    rw [hcardS, hcardM, himp m, div_eq_mul_inv]
    norm_num
  exact ⟨hsum, hex, hsubsum, hsubex, hkey⟩

/-- Concrete tag evaluation, `Decidable` validity, consistent-key cardinality, exact `5⁻¹` / `7⁻¹`
impersonation & conditional substitution, and tight Stinson `|T|^2 = |K|` optimality for
`affineAuthCode` over `ZMod 5` and `ZMod 7`. -/
theorem affineAuthCodeChecks :
    (affineAuthCode (ZMod 5)).tag (2, 3) 4 = 1 ∧
    (affineAuthCode (ZMod 5)).toAuthCode.valid (2, 3) (4, 1) ∧
    ¬ (affineAuthCode (ZMod 5)).toAuthCode.valid (2, 3) (4, 2) ∧
    ((affineAuthCode (ZMod 5)).toAuthCode.consistentKeys (1, 2)).card = 5 ∧
    (affineAuthCode (ZMod 7)).tag (3, 5) 4 = 3 ∧
    (affineAuthCode (ZMod 7)).toAuthCode.valid (3, 5) (4, 3) ∧
    ((affineAuthCode (ZMod 7)).toAuthCode.consistentKeys (2, 6)).card = 7 ∧
    impProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) = (5 : ℝ≥0∞)⁻¹ ∧
    subCondProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) (3, 4)
      (affineAuthCode_consistentKeys_nonempty (ZMod 5) 1 2) = (5 : ℝ≥0∞)⁻¹ ∧
    subJointProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) (3, 4) =
      (5 : ℝ≥0∞)⁻¹ * (5 : ℝ≥0∞)⁻¹ ∧
    impProb (affineAuthCode (ZMod 7)).toAuthCode (2, 6) = (7 : ℝ≥0∞)⁻¹ ∧
    subCondProb (affineAuthCode (ZMod 7)).toAuthCode (2, 6) (5, 1)
      (affineAuthCode_consistentKeys_nonempty (ZMod 7) 2 6) = (7 : ℝ≥0∞)⁻¹ ∧
    Fintype.card (ZMod 5) ≤ Fintype.card (ZMod 5 × ZMod 5) ∧
    Fintype.card (ZMod 5) ^ 2 = Fintype.card (ZMod 5 × ZMod 5) ∧
    Fintype.card (ZMod 7) ^ 2 = Fintype.card (ZMod 7 × ZMod 7) := by
  have ht5 : (affineAuthCode (ZMod 5)).tag (2, 3) 4 = 1 := by decide
  have hv5 : (affineAuthCode (ZMod 5)).toAuthCode.valid (2, 3) (4, 1) := by decide
  have hnv5 : ¬ (affineAuthCode (ZMod 5)).toAuthCode.valid (2, 3) (4, 2) := by decide
  have hc5 : ((affineAuthCode (ZMod 5)).toAuthCode.consistentKeys (1, 2)).card = 5 := by decide
  have ht7 : (affineAuthCode (ZMod 7)).tag (3, 5) 4 = 3 := by decide
  have hv7 : (affineAuthCode (ZMod 7)).toAuthCode.valid (3, 5) (4, 3) := by decide
  have hc7 : ((affineAuthCode (ZMod 7)).toAuthCode.consistentKeys (2, 6)).card = 7 := by decide
  have himp5 : impProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) = (5 : ℝ≥0∞)⁻¹ := by
    simpa [ZMod.card] using affineAuthCode_impProb (ZMod 5) 1 2
  have hsub5 :
      subCondProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) (3, 4)
          (affineAuthCode_consistentKeys_nonempty (ZMod 5) 1 2) =
        (5 : ℝ≥0∞)⁻¹ := by
    simpa [ZMod.card] using affineAuthCode_subCondProb (ZMod 5) (by decide : (1 : ZMod 5) ≠ 3) 2 4
  have hjoint5 :
      subJointProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) (3, 4) =
        (5 : ℝ≥0∞)⁻¹ * (5 : ℝ≥0∞)⁻¹ := by
    rw [← subCondProb_mul_impProb _ _ _ (affineAuthCode_consistentKeys_nonempty (ZMod 5) 1 2),
      hsub5, himp5]
  have himp7 : impProb (affineAuthCode (ZMod 7)).toAuthCode (2, 6) = (7 : ℝ≥0∞)⁻¹ := by
    simpa [ZMod.card] using affineAuthCode_impProb (ZMod 7) 2 6
  have hsub7 :
      subCondProb (affineAuthCode (ZMod 7)).toAuthCode (2, 6) (5, 1)
          (affineAuthCode_consistentKeys_nonempty (ZMod 7) 2 6) =
        (7 : ℝ≥0∞)⁻¹ := by
    simpa [ZMod.card] using affineAuthCode_subCondProb (ZMod 7) (by decide : (2 : ZMod 7) ≠ 5) 6 1
  have htag5 : Fintype.card (ZMod 5) ≤ Fintype.card (ZMod 5 × ZMod 5) :=
    CartesianAuthCode.card_tag_le_card_key (affineAuthCode (ZMod 5)) 1 fun u => by
      simpa using (affineAuthCode_impProb (ZMod 5) 1 u).le
  have hsq5 : Fintype.card (ZMod 5) ^ 2 ≤ Fintype.card (ZMod 5 × ZMod 5) :=
    CartesianAuthCode.sq_card_tag_le_card_key (affineAuthCode (ZMod 5)) 1 3 2
      (fun u => (affineAuthCode_impProb (ZMod 5) 1 u).le)
      (affineAuthCode_consistentKeys_nonempty (ZMod 5) 1 2)
      (fun t' => (affineAuthCode_subCondProb (ZMod 5) (by decide : (1 : ZMod 5) ≠ 3) 2 t').le)
  have htight5 : Fintype.card (ZMod 5) ^ 2 = Fintype.card (ZMod 5 × ZMod 5) := by
    exact le_antisymm hsq5 (by decide)
  have htight7 : Fintype.card (ZMod 7) ^ 2 = Fintype.card (ZMod 7 × ZMod 7) := by decide
  exact ⟨ht5, hv5, hnv5, hc5, ht7, hv7, hc7, himp5, hsub5, hjoint5, himp7, hsub7, htag5,
    htight5, htight7⟩

/-- Cartesian sum and pairwise-independent bridge identities instantiated directly on
`affineAuthCode (ZMod 5)`. -/
theorem affineAuthCodeCartesianBounds :
    ∑ t : ZMod 5, impProb (affineAuthCode (ZMod 5)).toAuthCode (1, t) = 1 ∧
    (∃ t : ZMod 5, (5 : ℝ≥0∞)⁻¹ ≤ impProb (affineAuthCode (ZMod 5)).toAuthCode (1, t)) ∧
    ∑ t' : ZMod 5, subCondProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) (3, t')
        (affineAuthCode_consistentKeys_nonempty (ZMod 5) 1 2) = 1 ∧
    (∃ t' : ZMod 5, (5 : ℝ≥0∞)⁻¹ ≤
        subCondProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) (3, t')
          (affineAuthCode_consistentKeys_nonempty (ZMod 5) 1 2)) ∧
    impProb (affineAuthCode (ZMod 5)).toAuthCode (0, 0) = (5 : ℝ≥0∞)⁻¹ ∧
    subCondProb (affineAuthCode (ZMod 5)).toAuthCode (0, 0) (1, 0)
        (affineAuthCode_consistentKeys_nonempty (ZMod 5) 0 0) = (5 : ℝ≥0∞)⁻¹ := by
  have hpi := isPairwiseIndependentHash_affineAuthCode (ZMod 5)
  have hsum := CartesianAuthCode.sum_impProb (affineAuthCode (ZMod 5)) 1
  have hex : ∃ t : ZMod 5, (5 : ℝ≥0∞)⁻¹ ≤ impProb (affineAuthCode (ZMod 5)).toAuthCode (1, t) := by
    simpa [ZMod.card] using CartesianAuthCode.exists_impProb_ge (affineAuthCode (ZMod 5)) 1
  have hsubsum := CartesianAuthCode.sum_subCondProb (affineAuthCode (ZMod 5)) 1 3 2
    (affineAuthCode_consistentKeys_nonempty (ZMod 5) 1 2)
  have hsubex :
      ∃ t' : ZMod 5, (5 : ℝ≥0∞)⁻¹ ≤
          subCondProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) (3, t')
            (affineAuthCode_consistentKeys_nonempty (ZMod 5) 1 2) := by
    have h0 := CartesianAuthCode.exists_subCondProb_ge (affineAuthCode (ZMod 5)) 1 3 2
      (affineAuthCode_consistentKeys_nonempty (ZMod 5) 1 2)
    simpa [ZMod.card] using h0
  have himp0 :
      impProb (affineAuthCode (ZMod 5)).toAuthCode (0, 0) = (5 : ℝ≥0∞)⁻¹ := by
    simpa [ZMod.card] using impProb_of_isPairwiseIndependentHash (affineAuthCode (ZMod 5)) hpi 0 0
  have hsub0 :
      subCondProb (affineAuthCode (ZMod 5)).toAuthCode (0, 0) (1, 0)
          (affineAuthCode_consistentKeys_nonempty (ZMod 5) 0 0) =
        (5 : ℝ≥0∞)⁻¹ := by
    simpa [ZMod.card] using subCondProb_of_isPairwiseIndependentHash (affineAuthCode (ZMod 5))
      hpi (by decide : (0 : ZMod 5) ≠ 1) 0 0
      (affineAuthCode_consistentKeys_nonempty (ZMod 5) 0 0)
  exact ⟨hsum, hex, hsubsum, hsubex, himp0, hsub0⟩

/-- Negative boundary tests on `linearAuthCode` over `ZMod 5` and `ZMod 7`: `(0, 0)` always
validates (`impProb = 1`), `(0, 1)` never validates (`consistentKeys = ∅`), and any nonzero query
determines the single key so substitution hits `subCondProb = 1` (strictly exceeding `|F|⁻¹`). -/
theorem linearAuthCodeNegativeChecks :
    impProb (linearAuthCode (ZMod 5)).toAuthCode (0, 0) = 1 ∧
    (linearAuthCode (ZMod 5)).toAuthCode.consistentKeys (0, 1) = ∅ ∧
    impProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) = (5 : ℝ≥0∞)⁻¹ ∧
    ((3 : ZMod 5) * 2⁻¹ * 4 = 1) ∧
    subCondProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) (4, 1)
      (linearAuthCode_consistentKeys_nonempty (ZMod 5) (by decide : (2 : ZMod 5) ≠ 0) 3) = 1 ∧
    (5 : ℝ≥0∞)⁻¹ <
      subCondProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) (4, 1)
        (linearAuthCode_consistentKeys_nonempty (ZMod 5) (by decide : (2 : ZMod 5) ≠ 0) 3) ∧
    impProb (linearAuthCode (ZMod 7)).toAuthCode (0, 0) = 1 ∧
    subCondProb (linearAuthCode (ZMod 7)).toAuthCode (3, 2) (5, (2 : ZMod 7) * 3⁻¹ * 5)
      (linearAuthCode_consistentKeys_nonempty (ZMod 7) (by decide : (3 : ZMod 7) ≠ 0) 2) = 1 ∧
    Fintype.card (ZMod 5) < Fintype.card (ZMod 5) ^ 2 := by
  have hz5 : impProb (linearAuthCode (ZMod 5)).toAuthCode (0, 0) = 1 :=
    linearAuthCode_impProb_zero (ZMod 5)
  have hempty5 : (linearAuthCode (ZMod 5)).toAuthCode.consistentKeys (0, 1) = ∅ := by decide
  have hnz5 : impProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) = (5 : ℝ≥0∞)⁻¹ := by
    simpa [ZMod.card] using
      linearAuthCode_impProb_nonzero (ZMod 5) (by decide : (2 : ZMod 5) ≠ 0) 3
  have harith5 : (3 : ZMod 5) * 2⁻¹ * 4 = 1 := by
    rw [inv_eq_of_mul_eq_one_right (by decide : (2 : ZMod 5) * 3 = 1)]
    decide
  have hsub5 :
      subCondProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) (4, 1)
          (linearAuthCode_consistentKeys_nonempty (ZMod 5) (by decide : (2 : ZMod 5) ≠ 0) 3) =
        1 := by
    have h0 := linearAuthCode_subCondProb_eq_one (ZMod 5) (by decide : (2 : ZMod 5) ≠ 0) 3 4
    simpa [harith5] using h0
  have hlt5 :
      (5 : ℝ≥0∞)⁻¹ <
        subCondProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) (4, 1)
          (linearAuthCode_consistentKeys_nonempty (ZMod 5) (by decide : (2 : ZMod 5) ≠ 0) 3) := by
    rw [hsub5]
    norm_num
  have hz7 : impProb (linearAuthCode (ZMod 7)).toAuthCode (0, 0) = 1 :=
    linearAuthCode_impProb_zero (ZMod 7)
  have hsub7 :
      subCondProb (linearAuthCode (ZMod 7)).toAuthCode (3, 2) (5, (2 : ZMod 7) * 3⁻¹ * 5)
          (linearAuthCode_consistentKeys_nonempty (ZMod 7) (by decide : (3 : ZMod 7) ≠ 0) 2) =
        1 :=
    linearAuthCode_subCondProb_eq_one (ZMod 7) (by decide : (3 : ZMod 7) ≠ 0) 2 5
  have hcard5 : Fintype.card (ZMod 5) < Fintype.card (ZMod 5) ^ 2 := by decide
  exact ⟨hz5, hempty5, hnz5, harith5, hsub5, hlt5, hz7, hsub7, hcard5⟩

end CslibFrontierTests.Crypto.AuthCodes
