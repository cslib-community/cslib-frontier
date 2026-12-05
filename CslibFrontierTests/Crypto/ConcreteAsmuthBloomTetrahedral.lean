/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.SecretSharing.AsmuthBloomConcrete
public import CslibFrontier.Crypto.Protocols.OT.TetrahedralConcrete

/-!
# Checked concrete security tests for Asmuth–Bloom sharing and tetrahedral OT

Exercises all concrete `Game.IndistinguishableWithin`, `Game.SuccWithin`, advantage-`1` attack,
and arbitrary-class refutation theorems in
`CslibFrontier.Crypto.Protocols.SecretSharing.AsmuthBloomConcrete` and
`CslibFrontier.Crypto.Protocols.OT.TetrahedralConcrete` on concrete checked parameters, with zero
assumed or refutable premises.
-/

namespace CslibFrontierTests.Crypto.ConcreteAsmuthBloomTetrahedral

open Cslib Cslib.Probability Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.OT
open Cslib.Crypto.Protocols.OT.Tetrahedral
open scoped NNReal

public section

section SecretSharingInstances

/-- Concrete `AsmuthBloomParams 3` instance (`p = 3`, moduli `[5, 7, 11]`, threshold `2`). -/
@[expose] def testAb23 : AsmuthBloomParams 3 where
  threshold := 2
  one_le_threshold := by decide
  threshold_le := by decide
  secretMod := 3
  secretMod_pos := by decide
  modulus := ![5, 7, 11]
  modulus_pos i := by fin_cases i <;> decide
  modulus_strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  modulus_coprime i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  secretMod_coprime i := by fin_cases i <;> decide
  asmuth_bloom_cond := by decide

/-- Concrete `AsmuthBloomParams 4` instance (`p = 3`, moduli `[11, 13, 17, 19]`, threshold `3`). -/
@[expose] def testAb34 : AsmuthBloomParams 4 where
  threshold := 3
  one_le_threshold := by decide
  threshold_le := by decide
  secretMod := 3
  secretMod_pos := by decide
  modulus := ![11, 13, 17, 19]
  modulus_pos i := by fin_cases i <;> decide
  modulus_strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  modulus_coprime i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  secretMod_coprime i := by fin_cases i <;> decide
  asmuth_bloom_cond := by decide

/-- Concrete `MignotteParams 3` instance (`moduli = [5, 7, 11]`, threshold `2`). -/
@[expose] def testMignotte23 : MignotteParams 3 where
  threshold := 2
  one_le_threshold := by decide
  threshold_le := by decide
  modulus := ![5, 7, 11]
  modulus_pos i := by fin_cases i <;> decide
  modulus_strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  modulus_coprime i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  mignotte_gap := by decide

private lemma testAb23_liftBound_eq : testAb23.liftBound = 11 := by
  decide

private lemma testAb23_prod_two_eq :
    ∏ i ∈ ({2} : Finset (Fin 3)), testAb23.modulus i = 11 := by
  decide

/-- Degenerate empty-coalition boundary: `∅` has modulus product `1 ∣ liftBound`, yielding exact
`0`-error privacy. -/
theorem ab23_empty_indistinguishable (s₀ s₁ : ℕ → ZMod testAb23.secretMod) :
    Game.IndistinguishableWithin
      (asmuthBloomShareGame (fun _ => testAb23) (fun _ => ∅) s₀)
      (asmuthBloomShareGame (fun _ => testAb23) (fun _ => ∅) s₁)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  asmuthBloom_indistinguishableWithin_of_dvd (fun _ => testAb23) (fun _ => ∅)
    (fun _ => by simp) s₀ s₁ _

/-- In `testAb23` (`A = 11`), party `2` (`m_2 = 11 ∣ 11`) enjoys exact `0`-error privacy. -/
theorem ab23_party2_zero_privacy (s₀ s₁ : ℕ → ZMod testAb23.secretMod) :
    Game.IndistinguishableWithin
      (asmuthBloomShareGame (fun _ => testAb23) (fun _ => {2}) s₀)
      (asmuthBloomShareGame (fun _ => testAb23) (fun _ => {2}) s₁)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  asmuthBloom_indistinguishableWithin_of_dvd (fun _ => testAb23) (fun _ => {2})
    (fun _ => by rw [testAb23_prod_two_eq, testAb23_liftBound_eq]) s₀ s₁ _

/-- General remainder privacy on party `0` of `testAb23` (`A = 11, m_0 = 5`): advantage is at
most `min (11 % 5) (5 - 11 % 5) / 11 = 1 / 11`. -/
theorem ab23_party0_remainder_privacy (s₀ s₁ : ℕ → ZMod testAb23.secretMod) :
    Game.IndistinguishableWithin
      (asmuthBloomShareGame (fun _ => testAb23) (fun _ => {0}) s₀)
      (asmuthBloomShareGame (fun _ => testAb23) (fun _ => {0}) s₁)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 11) := by
  have hmin := asmuthBloom_indistinguishableWithin_min (fun _ => testAb23) (fun _ => {0}) s₀ s₁
    (fun (_ : ℕ) (_ : Unit) _ => True)
  have hval :
      ((min (testAb23.liftBound % ∏ i ∈ ({0} : Finset (Fin 3)), testAb23.modulus i)
        ((∏ i ∈ ({0} : Finset (Fin 3)), testAb23.modulus i) -
          testAb23.liftBound % ∏ i ∈ ({0} : Finset (Fin 3)), testAb23.modulus i) : ℕ) : ℝ≥0) /
          (testAb23.liftBound : ℝ≥0) = (1 : ℝ≥0) / 11 := by
    have hm : ∏ i ∈ ({0} : Finset (Fin 3)), testAb23.modulus i = 5 := by decide
    rw [hm, testAb23_liftBound_eq]
    norm_num
  simpa only [hval] using hmin

/-- Under-threshold `topProd / (2 * liftBound)` privacy on coalition `{0, 1}` (`2 < 3`) of
`testAb34`. -/
theorem ab34_pair_under_threshold_privacy (s₀ s₁ : ℕ → ZMod testAb34.secretMod) :
    Game.IndistinguishableWithin
      (asmuthBloomShareGame (fun _ => testAb34) (fun _ => {0, 1}) s₀)
      (asmuthBloomShareGame (fun _ => testAb34) (fun _ => {0, 1}) s₁)
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => (((testAb34.topProd / 2 : ℕ) : ℝ≥0) / (testAb34.liftBound : ℝ≥0))) :=
  asmuthBloom_indistinguishableWithin_of_lt (fun _ => testAb34) (fun _ => {0, 1})
    (fun _ => by decide) s₀ s₁ _

/-- Uniform-secret prediction bound on party `0` (`1 < 2`) of `testAb23`. -/
theorem ab23_party0_predict_bound :
    Game.SuccWithin (asmuthBloomPredictGame (fun _ => testAb23) (fun _ => {0}))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => (testAb23.secretMod : ℝ≥0)⁻¹ +
        (((testAb23.topProd / 2 : ℕ) : ℝ≥0) / (testAb23.liftBound : ℝ≥0))) :=
  asmuthBloom_succWithin_predict (fun _ => testAb23) (fun _ => {0}) (fun _ => by decide) _

/-- Authorized pair `{0, 1}` (`2 ≤ 2`) in `testAb23` separates `0` from `2` with advantage `1` and
refutes any bound `< 1` on a singleton class admitting `asmuthBloomReconstructTest`. -/
theorem ab23_pair_threshold_break :
    Game.advantage
      (asmuthBloomShareGame (fun _ => testAb23) (fun _ => {0, 1}) (fun _ => (0 : ZMod 3))
        (asmuthBloomReconstructTest (fun _ => testAb23) (fun _ => {0, 1}) fun _ => 0) 0)
      (asmuthBloomShareGame (fun _ => testAb23) (fun _ => {0, 1}) (fun _ => (2 : ZMod 3))
        (asmuthBloomReconstructTest (fun _ => testAb23) (fun _ => {0, 1}) fun _ => 0) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin
        (asmuthBloomShareGame (fun _ => testAb23) (fun _ => {0, 1}) fun _ => (0 : ZMod 3))
        (asmuthBloomShareGame (fun _ => testAb23) (fun _ => {0, 1}) fun _ => (2 : ZMod 3))
        (fun (_ : ℕ) (_ : Unit) D =>
          D = asmuthBloomReconstructTest (fun _ => testAb23) (fun _ => {0, 1}) fun _ => 0)
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨advantage_asmuthBloomShareGame_reconstructTest (fun _ => testAb23) (fun _ => {0, 1})
      (fun _ => 0) (fun _ => 2) 0 (by decide) (by decide),
    not_indistinguishableWithin_asmuthBloom (fun _ => testAb23) (fun _ => {0, 1})
      (fun _ => 0) (fun _ => 2)
      (fun (_ : ℕ) (_ : Unit) D =>
        D = asmuthBloomReconstructTest (fun _ => testAb23) (fun _ => {0, 1}) fun _ => 0)
      (fun _ _ => (1 / 2 : ℝ≥0)) 0 () (by decide) (by decide) rfl (by norm_num)⟩

/-- Contrast with Mignotte sharing: even a single share `{0}` of `testMignotte23` distinguishes
valid secrets `12` and `13` (`< botProd = 35`) with advantage `1`. -/
theorem mignotte23_single_share_break :
    Game.advantage
      (mignotteSingleShareGame (fun _ => testMignotte23) (fun _ => 0) (fun _ => 12)
        (mignotteSingleShareTest (fun _ => testMignotte23) (fun _ => 0) fun _ => 12) 0)
      (mignotteSingleShareGame (fun _ => testMignotte23) (fun _ => 0) (fun _ => 13)
        (mignotteSingleShareTest (fun _ => testMignotte23) (fun _ => 0) fun _ => 12) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin
        (mignotteSingleShareGame (fun _ => testMignotte23) (fun _ => 0) fun _ => 12)
        (mignotteSingleShareGame (fun _ => testMignotte23) (fun _ => 0) fun _ => 13)
        (fun (_ : ℕ) (_ : Unit) D =>
          D = mignotteSingleShareTest (fun _ => testMignotte23) (fun _ => 0) fun _ => 12)
        (fun _ _ => (3 / 4 : ℝ≥0)) :=
  ⟨advantage_mignotteSingleShareGame_eq_one (fun _ => testMignotte23) (fun _ => 0)
      (fun _ => 12) (fun _ => 13) 0 (by decide),
    not_indistinguishableWithin_mignotteSingleShare (fun _ => testMignotte23) (fun _ => 0)
      (fun _ => 12) (fun _ => 13)
      (fun (_ : ℕ) (_ : Unit) D =>
        D = mignotteSingleShareTest (fun _ => testMignotte23) (fun _ => 0) fun _ => 12)
      (fun _ _ => (3 / 4 : ℝ≥0)) 0 () (by decide) rfl (by norm_num)⟩

end SecretSharingInstances

section TetrahedralOTInstances

/-- Random tetrahedral OT satisfies exact `0`-error concrete privacy for both Alice and Bob. -/
theorem rot_privacy_checked :
    Game.IndistinguishableWithin (rotAliceGame false) (rotAliceGame true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin (rotBobGame false) (rotBobGame true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨rotAlice_indistinguishableWithin _, rotBob_indistinguishableWithin _⟩

/-- Colluding random-OT views break unselected-bit hiding with advantage `1`. -/
theorem rot_joint_collusion_break :
    Game.advantage (rotJointGame false rotJointUnselectedTest 0)
      (rotJointGame true rotJointUnselectedTest 0) = 1 ∧
      ¬ Game.IndistinguishableWithin (rotJointGame false) (rotJointGame true)
        (fun (_ : ℕ) (_ : Unit) D => D = rotJointUnselectedTest) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨advantage_rotJointGame_unselectedTest 0,
    not_indistinguishableWithin_rotJoint
      (fun (_ : ℕ) (_ : Unit) D => D = rotJointUnselectedTest)
      (fun _ _ => (1 / 2 : ℝ≥0)) 0 () rfl (by norm_num)⟩

/-- Chosen-input tetrahedral OT satisfies exact `0`-error sender privacy (`c = false` vs `true`)
and exact `0`-error receiver privacy when inputs agree on the chosen index (`(true, false)` vs
`(true, true)` at `c = false`). -/
theorem chosen_ot_privacy_checked :
    Game.IndistinguishableWithin
      (chosenAliceGame (fun _ => (true, false)) (fun _ => false))
      (chosenAliceGame (fun _ => (true, false)) (fun _ => true))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (chosenBobGame (fun _ => (true, false)) (fun _ => false))
      (chosenBobGame (fun _ => (true, true)) (fun _ => false))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨chosenAlice_indistinguishableWithin _ _ _ _,
    chosenBob_indistinguishableWithin (fun _ => (true, false)) (fun _ => (true, true))
      (fun _ => false) (fun _ => rfl) _⟩

/-- Chosen-bit sharpness on `(true, false)` vs `(false, true)` at `c = false`: `chosenBobBitTest`
achieves advantage `1` and refutes bounds `< 1`, with view recovery checked on deal `0`. -/
theorem chosen_ot_sharpness_checked :
    recoverChosenOutput (chosenBobView 0 (true, false) true) = false ∧
      Game.advantage
        (chosenBobGame (fun _ => (true, false)) (fun _ => false)
          (chosenBobBitTest fun _ => otSelect (true, false) false) 0)
        (chosenBobGame (fun _ => (false, true)) (fun _ => false)
          (chosenBobBitTest fun _ => otSelect (true, false) false) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin
        (chosenBobGame (fun _ => (true, false)) (fun _ => false))
        (chosenBobGame (fun _ => (false, true)) (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) D =>
          D = chosenBobBitTest fun _ => otSelect (true, false) false)
        (fun _ _ => (0 : ℝ≥0)) :=
  ⟨recoverChosenOutput_chosenBobView 0 (true, false) true,
    advantage_chosenBobGame_bitTest (fun _ => (true, false)) (fun _ => (false, true))
      (fun _ => false) 0 (by decide),
    not_indistinguishableWithin_chosenBob (fun _ => (true, false)) (fun _ => (false, true))
      (fun _ => false)
      (fun (_ : ℕ) (_ : Unit) D =>
        D = chosenBobBitTest fun _ => otSelect (true, false) false)
      (fun _ _ => 0) 0 () (by decide) rfl (by norm_num)⟩

end TetrahedralOTInstances

end

end CslibFrontierTests.Crypto.ConcreteAsmuthBloomTetrahedral
