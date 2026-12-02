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

Executable `decide` checks, non-vacuity witnesses, and negative boundaries for
`CslibFrontier.Crypto.Primitives.AuthCodes`:

* `toyAuthCodeChecks`: decidability of `AuthCode.valid`, non-Cartesian evaluation, and exact
  impersonation, conditional substitution, and joint substitution over `Fin 2 → Fin 3`.
* `affineAuthCodeChecks`: `ZMod 5` tag evaluation, consistent-key cardinality, exact `5⁻¹`
  impersonation and substitution probabilities, and a non-vacuity witness for
  `CartesianAuthCode.sq_card_tag_le_card_key`.
* `linearAuthCodeNegativeChecks`: negative boundary witnesses over `ZMod 5` for one-parameter
  multiplicative tags `tag a s := a * s` (`impProb = 1` at `s = 0`, `consistentKeys (0, 1) = ∅`,
  and unique key recovery giving `subCondProb = 1 > 5⁻¹` at `s ≠ 0`).
-/

public section

namespace CslibFrontierTests.Crypto.AuthCodes

open scoped ENNReal
open Cslib.Crypto.Primitives.AuthCodes

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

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

/-- Concrete `ZMod 5` tag evaluation, consistent-key cardinality, exact `5⁻¹` impersonation &
conditional substitution, and non-vacuity witness for
`CartesianAuthCode.sq_card_tag_le_card_key`. -/
theorem affineAuthCodeChecks :
    (affineAuthCode (ZMod 5)).tag (2, 3) 4 = 1 ∧
    (affineAuthCode (ZMod 5)).toAuthCode.valid (2, 3) (4, 1) ∧
    ¬ (affineAuthCode (ZMod 5)).toAuthCode.valid (2, 3) (4, 2) ∧
    ((affineAuthCode (ZMod 5)).toAuthCode.consistentKeys (1, 2)).card = 5 ∧
    impProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) = (5 : ℝ≥0∞)⁻¹ ∧
    subCondProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) (3, 4)
      (CartesianAuthCode.consistentKeys_nonempty (affineAuthCode (ZMod 5))
        (isPairwiseIndependentHash_affineAuthCode (ZMod 5)) 1 2) = (5 : ℝ≥0∞)⁻¹ ∧
    subJointProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) (3, 4) =
      (5 : ℝ≥0∞)⁻¹ * (5 : ℝ≥0∞)⁻¹ ∧
    Fintype.card (ZMod 5) ^ 2 ≤ Fintype.card (ZMod 5 × ZMod 5) := by
  have ht5 : (affineAuthCode (ZMod 5)).tag (2, 3) 4 = 1 := by decide
  have hv5 : (affineAuthCode (ZMod 5)).toAuthCode.valid (2, 3) (4, 1) := by decide
  have hnv5 : ¬ (affineAuthCode (ZMod 5)).toAuthCode.valid (2, 3) (4, 2) := by decide
  have hc5 : ((affineAuthCode (ZMod 5)).toAuthCode.consistentKeys (1, 2)).card = 5 := by decide
  have hm := CartesianAuthCode.consistentKeys_nonempty (affineAuthCode (ZMod 5))
    (isPairwiseIndependentHash_affineAuthCode (ZMod 5)) 1 2
  have himp5 : impProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) = (5 : ℝ≥0∞)⁻¹ := by
    simpa [ZMod.card] using affineAuthCode_impProb (ZMod 5) 1 2
  have hsub5 : subCondProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) (3, 4) hm =
      (5 : ℝ≥0∞)⁻¹ := by
    simpa [ZMod.card] using affineAuthCode_subCondProb (ZMod 5) (by decide : (1 : ZMod 5) ≠ 3) 2 4
  have hjoint5 : subJointProb (affineAuthCode (ZMod 5)).toAuthCode (1, 2) (3, 4) =
      (5 : ℝ≥0∞)⁻¹ * (5 : ℝ≥0∞)⁻¹ := by
    rw [← subCondProb_mul_impProb _ _ _ hm, hsub5, himp5]
  have hsq5 : Fintype.card (ZMod 5) ^ 2 ≤ Fintype.card (ZMod 5 × ZMod 5) :=
    CartesianAuthCode.sq_card_tag_le_card_key (affineAuthCode (ZMod 5)) 1 3 2
      (fun u => (affineAuthCode_impProb (ZMod 5) 1 u).le) hm
      (fun t' => (affineAuthCode_subCondProb (ZMod 5) (by decide : (1 : ZMod 5) ≠ 3) 2 t').le)
  exact ⟨ht5, hv5, hnv5, hc5, himp5, hsub5, hjoint5, hsq5⟩

/-- Negative boundary Cartesian code over `F` with one-parameter linear tag `a * s`. Note that
because `tag a 0 = 0` for every key `a`, it already fails impersonation at `s = 0` (`impProb = 1`),
so it does not separate impersonation optimality from substitution optimality. -/
@[expose] def linearAuthCode (F : Type*) [Mul F] : CartesianAuthCode F F F where
  tag a s := a * s

/-- Nonemptiness witness that `(2, 3)` has consistent key `4` in `linearAuthCode (ZMod 5)`. -/
theorem linearAuthCodeConsistent23Nonempty :
    ((linearAuthCode (ZMod 5)).toAuthCode.consistentKeys (2, 3)).Nonempty :=
  ⟨4, by decide⟩

/-- Negative boundary witnesses for `linearAuthCode (ZMod 5)`: `(0, 0)` validates under every key
(`impProb = 1`), `(0, 1)` has `consistentKeys = ∅`, and `(2, 3)` determines key `4 = 3 * 2⁻¹`
making substitution to `(4, 1)` succeed with `subCondProb = 1 > 5⁻¹`. -/
theorem linearAuthCodeNegativeChecks :
    impProb (linearAuthCode (ZMod 5)).toAuthCode (0, 0) = 1 ∧
    (linearAuthCode (ZMod 5)).toAuthCode.consistentKeys (0, 1) = ∅ ∧
    impProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) = (5 : ℝ≥0∞)⁻¹ ∧
    subCondProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) (4, 1)
      linearAuthCodeConsistent23Nonempty = 1 ∧
    (5 : ℝ≥0∞)⁻¹ < subCondProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) (4, 1)
      linearAuthCodeConsistent23Nonempty := by
  have hz5 : impProb (linearAuthCode (ZMod 5)).toAuthCode (0, 0) = 1 := by
    rw [impProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
    have hall : (Finset.univ.filter fun k : ZMod 5 =>
        k ∈ {k | (linearAuthCode (ZMod 5)).toAuthCode.valid k (0, 0)}).card = 5 := by decide
    have hK : Fintype.card (ZMod 5) = 5 := ZMod.card 5
    rw [hall, hK, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hempty5 : (linearAuthCode (ZMod 5)).toAuthCode.consistentKeys (0, 1) = ∅ := by decide
  have hnz5 : impProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) = (5 : ℝ≥0∞)⁻¹ := by
    rw [impProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
    have h1 : (Finset.univ.filter fun k : ZMod 5 =>
        k ∈ {k | (linearAuthCode (ZMod 5)).toAuthCode.valid k (2, 3)}).card = 1 := by decide
    have hK : Fintype.card (ZMod 5) = 5 := ZMod.card 5
    rw [h1, hK, Nat.cast_one, one_mul]
    norm_num
  have hsub5 : subCondProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) (4, 1)
      linearAuthCodeConsistent23Nonempty = 1 := by
    rw [subCondProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset]
    have hfilt : (((linearAuthCode (ZMod 5)).toAuthCode.consistentKeys (2, 3)).filter
        fun k : ZMod 5 => k ∈ {k | (linearAuthCode (ZMod 5)).toAuthCode.valid k (4, 1)}).card =
          1 := by decide
    have hc : ((linearAuthCode (ZMod 5)).toAuthCode.consistentKeys (2, 3)).card = 1 := by decide
    rw [hfilt, hc, Nat.cast_one, one_mul, inv_one]
  have hlt5 : (5 : ℝ≥0∞)⁻¹ < subCondProb (linearAuthCode (ZMod 5)).toAuthCode (2, 3) (4, 1)
      linearAuthCodeConsistent23Nonempty := by
    rw [hsub5]
    norm_num
  exact ⟨hz5, hempty5, hnz5, hsub5, hlt5⟩

end CslibFrontierTests.Crypto.AuthCodes
