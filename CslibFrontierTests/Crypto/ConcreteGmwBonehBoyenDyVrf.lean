/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Computational.GMW.Concrete
import CslibFrontier.Crypto.Computational.BonehBoyenSig.Concrete
import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Concrete

/-!
# Concrete Finite Tests for GMW, Full Boneh–Boyen Signatures, and Dodis–Yampolskiy VRF

Exercises finite parameter instantiations for the `Game.SuccWithin`, `Game.IndistinguishableWithin`,
and lower-bound attack theorems in `CslibFrontier/Crypto/Computational/GMW/Concrete.lean`,
`CslibFrontier/Crypto/Computational/BonehBoyenSig/Concrete.lean`, and
`CslibFrontier/Crypto/Computational/DodisYampolskiyVRF/Concrete.lean`.
-/

namespace CslibFrontierTests.Crypto.ConcreteGmwBonehBoyenDyVrf

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Logic.PL Cslib.Probability
open scoped NNReal ENNReal

section GMW

open Cslib.Crypto.GMW

private def tripleGen (s : List Bool) : List Bool :=
  s ++ s ++ s ++ [false]

private def tripleLen (k : ℕ) : ℕ :=
  3 * k + 1

private theorem tripleGen_len (seed : List Bool) :
    (tripleGen seed).length = tripleLen seed.length := by
  simp only [tripleGen, tripleLen, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem tripleLen_stretch (k : ℕ) : 3 * k + 1 ≤ tripleLen k :=
  le_rfl

private def satFormula : Unit → CNF ℕ :=
  fun _ => [[(0, true)]]

private def unsatFormula : Unit → CNF ℕ :=
  fun _ => [[(0, false)], [(0, true)]]

private theorem satFormula_verifies :
    ThreeSAT.verifier (satFormula (), [true]) = true := by
  decide

private theorem unsatFormula_not_mem : unsatFormula () ∉ ThreeSAT := by
  rintro ⟨_, σ, hσ⟩
  simp only [unsatFormula, CNF.eval, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
    Literal.eval] at hσ
  cases hσ0 : σ 0 <;> simp [hσ0] at hσ

private theorem unsatFormula_width : ∀ c ∈ unsatFormula (), c.length ≤ 3 := by
  intro c hc
  simp only [unsatFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> decide

private theorem unsatFormula_allFalse_fails :
    ∃ c ∈ unsatFormula (), c.eval (fun _ => false) = false := by
  refine ⟨[(0, true)], by simp [unsatFormula], ?_⟩
  decide

theorem gmw_single_complete_test :
    Game.succProbability
      (gmwSingleGame tripleGen tripleLen satFormula ()
        (gmwProver tripleGen (0 + 7) (tripleLen (0 + 7)) (satFormula ()) [true]) 0) = 1 :=
  succProbability_gmwSingleGame_gmwProver tripleGen_len satFormula 0 () satFormula_verifies

theorem gmw_seq_complete_test :
    Game.succProbability
      (gmwSeqGame tripleGen tripleLen satFormula (fun _ => 2) ()
        (gmwSeqProver tripleGen (0 + 7) (tripleLen (0 + 7)) (satFormula ()) [true] 2) 0) = 1 :=
  succProbability_gmwSeqGame_gmwSeqProver tripleGen_len satFormula (fun _ => 2) 0 ()
    satFormula_verifies

theorem gmw_single_soundWithin_test
    {Resource : Type} (Within : ℕ → Resource → Prover Unit → Prop) :
    Game.SuccWithin (gmwSingleGame tripleGen tripleLen unsatFormula ()) Within
      (fun _ _ => 1 / 3) :=
  gmwSingle_succWithin tripleGen_len tripleLen_stretch unsatFormula () unsatFormula_not_mem Within

theorem gmw_seq_soundWithin_test
    {Resource : Type} (Within : ℕ → Resource → Prover Unit → Prop) :
    Game.SuccWithin (gmwSeqGame tripleGen tripleLen unsatFormula (fun _ => 2) ()) Within
      (fun _ _ => (1 / 3 : ℝ≥0) ^ 2) :=
  gmwSeq_succWithin tripleGen_len tripleLen_stretch unsatFormula (fun _ => 2) ()
    unsatFormula_not_mem Within

theorem gmw_single_cheatProver_eq_test :
    Game.succProbability
      (gmwSingleGame tripleGen tripleLen unsatFormula ()
        (gmwCheatProver tripleGen (0 + 7) (tripleLen (0 + 7)) (unsatFormula ())) 0) = 1 / 8 :=
  gmwSingleGame_cheatProver_eq tripleGen_len unsatFormula 0 () unsatFormula_width
    unsatFormula_allFalse_fails

theorem gmw_seq_cheatProver_eq_test :
    Game.succProbability
      (gmwSeqGame tripleGen tripleLen unsatFormula (fun _ => 2) ()
        (gmwSeqCheatProver tripleGen (0 + 7) (tripleLen (0 + 7)) (unsatFormula ())) 0) =
      (1 / 8 : ℝ≥0) ^ 2 :=
  gmwSeqGame_cheatProver_eq tripleGen_len unsatFormula (fun _ => 2) 0 () unsatFormula_width
    unsatFormula_allFalse_fails

theorem gmw_single_not_subThreshold_test :
    ¬ Game.SuccWithin (gmwSingleGame tripleGen tripleLen unsatFormula ())
      (fun n (_ : Unit) P =>
        P = gmwCheatProver tripleGen (n + 7) (tripleLen (n + 7)) (unsatFormula ()))
      (fun _ _ => 1 / 9) :=
  not_gmwSingle_succWithin_of_admits tripleGen_len unsatFormula (n := 0) () () unsatFormula_width
    (fun n (_ : Unit) P =>
      P = gmwCheatProver tripleGen (n + 7) (tripleLen (n + 7)) (unsatFormula ()))
    rfl (by norm_num)

theorem gmw_seq_not_subThreshold_test :
    ¬ Game.SuccWithin (gmwSeqGame tripleGen tripleLen unsatFormula (fun _ => 2) ())
      (fun n (_ : Unit) P =>
        P = gmwSeqCheatProver tripleGen (n + 7) (tripleLen (n + 7)) (unsatFormula ()))
      (fun _ _ => 1 / 65) :=
  not_gmwSeq_succWithin_of_admits tripleGen_len unsatFormula (fun _ => 2) (n := 0) () ()
    unsatFormula_width
    (fun n (_ : Unit) P =>
      P = gmwSeqCheatProver tripleGen (n + 7) (tripleLen (n + 7)) (unsatFormula ()))
    rfl (by norm_num)

end GMW

private instance factPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

section BonehBoyen

open Cslib.Crypto.BonehBoyenSig

private abbrev zmod7BBSetup : Setup 7 where
  G₁ := ZMod 7
  G₂ := ZMod 7
  GT := ZMod 7
  pair := LinearMap.mul (ZMod 7) (ZMod 7)
  g₁ := 1
  g₂ := 1
  hz := by decide
  hnondeg a ha := by simpa using ha

private def sk7 : SecretKey 7 :=
  ⟨2, 3, by decide⟩

private def zmod7Leak (_ : ℕ) (pk : zmod7BBSetup.G₂ × zmod7BBSetup.G₂) :
    (ZMod 7 × FullSig zmod7BBSetup.G₁ 7) × (ZMod 7 × FullSig zmod7BBSetup.G₁ 7) :=
  ((1 - pk.1, fullSignVal zmod7BBSetup.g₁ pk.1 pk.2 (1 - pk.1) 0),
    (1 - pk.1 - pk.2, fullSignVal zmod7BBSetup.g₁ pk.1 pk.2 (1 - pk.1 - pk.2) 1))

private theorem zmod7Leak_valid (_ : ℕ) (sk : SecretKey 7) :
    ValidCollidingPair zmod7BBSetup sk (zmod7Leak 0 (zmod7BBSetup.pk sk)) := by
  have heq : zmod7Leak 0 (zmod7BBSetup.pk sk) = canonicalCollidingPair zmod7BBSetup sk := by
    simp [zmod7Leak, Setup.pk, zmod7BBSetup, canonicalCollidingPair, smul_eq_mul]
  rw [heq]
  exact validCollidingPair_canonical zmod7BBSetup sk

theorem bb_single_sig_mass_test :
    Game.succProbability
      ((ProbComp.eval (fullSignProb zmod7BBSetup.g₁ sk7.x sk7.y 1 sk7.hy)).map
        fun s => decide (s = fullSignVal zmod7BBSetup.g₁ sk7.x sk7.y 1 1)) =
      (6 : ℝ≥0)⁻¹ :=
  succProbability_fullSignProb_apply_mem zmod7BBSetup sk7 (by decide)

theorem bb_salt_subset_bound_test :
    Game.succProbability
      ((ProbComp.eval (fullSignProb zmod7BBSetup.g₁ sk7.x sk7.y 1 sk7.hy)).map
        fun s => decide (s.salt ∈ ({0, 1} : Finset (ZMod 7)))) ≤
      (2 : ℝ≥0) / 6 := by
  simpa using succProbability_fullSignProb_salt_mem_le zmod7BBSetup sk7 1 {0, 1}

theorem bb_canonical_colliding_test :
    ValidCollidingPair zmod7BBSetup sk7 (canonicalCollidingPair zmod7BBSetup sk7) :=
  validCollidingPair_canonical zmod7BBSetup sk7

theorem bb_retargetSig_test :
    fullVerify zmod7BBSetup.pair zmod7BBSetup.g₁ zmod7BBSetup.g₂
      (sk7.x • zmod7BBSetup.g₂) (sk7.y • zmod7BBSetup.g₂) 4
      (retargetSig sk7.y 0 (fullSignVal zmod7BBSetup.g₁ sk7.x sk7.y 0 0) 4) := by
  have hv0 : fullVerify zmod7BBSetup.pair zmod7BBSetup.g₁ zmod7BBSetup.g₂
      (sk7.x • zmod7BBSetup.g₂) (sk7.y • zmod7BBSetup.g₂) 0
      (fullSignVal zmod7BBSetup.g₁ sk7.x sk7.y 0 0) :=
    fullVerify_fullSignVal zmod7BBSetup.pair zmod7BBSetup.g₁ zmod7BBSetup.g₂ (by decide)
  exact fullVerify_retargetSig zmod7BBSetup sk7 hv0

theorem bb_keyRecovery_canonical_test :
    Game.succProbability
      (bbCollidingPairKeyRecoveryGame (q := fun _ => 7) (fun _ => zmod7BBSetup)
        (fun _ => PMF.pure sk7)
        (fun _ sk => pure (canonicalCollidingPair zmod7BBSetup sk))
        (bbCollisionRecoverAttacker (fun _ => zmod7BBSetup)) 0) = 1 :=
  succProbability_bbCollidingKeyRecovery_eq_one _ _ _
    (fun _ sk pairs hmem => by
      change pairs ∈ (PMF.pure (canonicalCollidingPair zmod7BBSetup sk)).support at hmem
      rw [PMF.mem_support_pure_iff] at hmem
      subst hmem
      exact validCollidingPair_canonical zmod7BBSetup sk) 0

theorem bb_leakPairForger_oneQuery_eq_one_test :
    Game.succProbability
      (bbSufCmaGame (q := fun _ => 7) (fun _ => zmod7BBSetup) (fun _ => PMF.pure sk7)
        (bbLeakPairForger (fun _ => zmod7BBSetup) zmod7Leak) 0) = 1 :=
  succProbability_bbLeakPairForger_eq_one (fun _ => zmod7BBSetup) (fun _ => PMF.pure sk7)
    zmod7Leak zmod7Leak_valid 0

theorem bb_leakPairForger_not_withinQueries_test :
    ¬ Game.SuccWithin (bbSufCmaGame (q := fun _ => 7) (fun _ => zmod7BBSetup)
        (fun _ => PMF.pure sk7))
      WithinQueries (fun _ _ => 1 / 2) :=
  not_bbSufCma_succWithin_of_admits (fun _ => zmod7BBSetup) (fun _ => PMF.pure sk7)
    zmod7Leak zmod7Leak_valid WithinQueries
    (withinQueries_bbLeakPairForger (fun _ => zmod7BBSetup) zmod7Leak 0) (by norm_num)

end BonehBoyen

section DodisYampolskiy

open Cslib.Crypto.DodisYampolskiyVRF

private abbrev zmod7VRFParams : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  pair := LinearMap.mul (ZMod 7) (ZMod 7)
  g₁ := 1
  g₂ := 1

private abbrev zmod7VRFSetup : Setup 7 where
  G₁ := ZMod 7
  G₂ := ZMod 7
  GT := ZMod 7
  params := zmod7VRFParams
  hnd a ha := by simpa [zmod7VRFParams] using ha
  hz := by decide

private theorem zmod7VRF_card : Fintype.card zmod7VRFSetup.GT = 7 := by
  change Fintype.card (ZMod 7) = 7
  exact ZMod.card 7

theorem dy_uniqueness_zero_test
    {Resource : Type} (Within : ℕ → Resource →
      VRFUniquenessAdversary (q := fun _ => 7) (fun _ => zmod7VRFSetup) → Prop) :
    Game.SuccWithin (dyVRFUniquenessGame (fun _ => zmod7VRFSetup) (fun _ => PMF.pure 2))
      Within (fun _ _ => 0) :=
  dyVRFUniqueness_succWithin _ _ Within

theorem dy_consistency_zero_test
    {Resource : Type} (Within : ℕ → Resource →
      VRFConsistencyAdversary (q := fun _ => 7) (fun _ => zmod7VRFSetup) → Prop) :
    Game.SuccWithin (dyVRFConsistencyGame (fun _ => zmod7VRFSetup) (fun _ => PMF.pure 2))
      Within (fun _ _ => 0) :=
  dyVRFConsistency_succWithin _ _ Within

theorem dy_nonzeroSpan_indist_test
    {Resource : Type} (Within : ℕ → Resource →
      VRFPointDistinguisher (q := fun _ => 7) (fun _ => zmod7VRFSetup) → Prop) :
    Game.IndistinguishableWithin
      (dyVRFRealGame (fun _ => zmod7VRFSetup))
      (dyVRFIdealNonzeroGame (fun _ => zmod7VRFSetup)) Within (fun _ _ => 0) :=
  dyVRFPointPR_indistinguishableWithin_nonzeroSpan _ Within

theorem dy_zeroTarget_advantage_test :
    Game.advantage
      (dyVRFRealGame (q := fun _ => 7) (fun _ => zmod7VRFSetup)
        (zeroTargetDistinguisher (fun _ => zmod7VRFSetup)) 0)
      (dyVRFFullGroupIdealGame (q := fun _ => 7) (fun _ => zmod7VRFSetup)
        (zeroTargetDistinguisher (fun _ => zmod7VRFSetup)) 0) =
      (7 : ℝ≥0)⁻¹ := by
  simpa [zmod7VRF_card] using
    advantage_dyVRF_zeroTargetDistinguisher (q := fun _ => 7) (fun _ => zmod7VRFSetup)
      (fun _ => zmod7VRF_card) 0

theorem dy_zeroTarget_not_fullGroup_test :
    ¬ Game.IndistinguishableWithin
      (dyVRFRealGame (q := fun _ => 7) (fun _ => zmod7VRFSetup))
      (dyVRFFullGroupIdealGame (q := fun _ => 7) (fun _ => zmod7VRFSetup))
      (fun _ (_ : Unit) D => D = zeroTargetDistinguisher (fun _ => zmod7VRFSetup))
      (fun _ _ => 1 / 8) :=
  not_dyVRF_indistinguishableWithin_fullGroup_of_admits (q := fun _ => 7)
    (fun _ => zmod7VRFSetup) (fun _ => zmod7VRF_card)
    (fun _ (_ : Unit) D => D = zeroTargetDistinguisher (fun _ => zmod7VRFSetup))
    (n := 0) (r := ()) rfl (by rw [zmod7VRF_card]; norm_num)

end DodisYampolskiy

end CslibFrontierTests.Crypto.ConcreteGmwBonehBoyenDyVrf
