/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.BonehBoyenSig.Concrete
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Finite Boundary Tests for Boneh–Boyen Signatures

Standalone private finite tests on `ZMod 7` exercising:

1. Finding 1 regression: `bbFreshSDHGame` rejects replaying a queried `(m, s)` pair (`= PMF.pure
   false`, probability `0`).
2. Non-trivial `pk`-reading `WithinQueries` witnesses across security parameters `n` and
   preservation under `bbCollisionExtractor`.
3. Non-vacuous static-batch splitting via `joint_succProbability_bbStaticCMAGame_le`.
4. Game-supplied colliding-pair key recovery and fresh third retargeted forgery
   (`bbLeakedPairForger` on `bbLeakedPairForgeryGame`, distinct from `{cp.msg₁, cp.msg₂}` and
   query pairs).
5. Non-vacuous salt-collision subset bounds (`succProbability_fullSignProb_salt_mem_le`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteBonehBoyenSig

open Cslib Cslib.Crypto Cslib.Crypto.BonehBoyenSig Cslib.Probability
open scoped NNReal ENNReal

private instance factPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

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

private def canonicalPairGen7 (_ : ℕ) (sk : SecretKey 7) :
    ProbComp (SignedPair zmod7BBSetup.G₁ 7) :=
  pure (canonicalCollidingPair zmod7BBSetup.g₁ sk.x sk.y)

private theorem canonicalPairGen7_valid (n : ℕ) (sk : SecretKey 7) (cp : SignedPair (ZMod 7) 7)
    (hmem : cp ∈ (ProbComp.eval (canonicalPairGen7 n sk)).support) :
    ValidCollidingPair zmod7BBSetup.pair zmod7BBSetup.g₁ zmod7BBSetup.g₂ sk.x sk.y cp := by
  change cp ∈ (PMF.pure (canonicalCollidingPair zmod7BBSetup.g₁ sk.x sk.y)).support at hmem
  rw [PMF.mem_support_pure_iff] at hmem
  subst hmem
  exact validCollidingPair_canonical zmod7BBSetup.pair zmod7BBSetup.g₁ zmod7BBSetup.g₂ sk.x sk.y

/-! ### 1. Regression test for `bbFreshSDHGame` transcript replay rejection -/

private noncomputable def replayForger : ChosenMsgForger (fun _ : ℕ => zmod7BBSetup) where
  State _ := Unit
  queries _ _ := pure ([0], ())
  finish _ _ sigs := pure (0, sigs.headD ⟨1, 0⟩)

private theorem bb_freshSDHGame_replay_eq_pure_false :
    bbFreshSDHGame (fun _ : ℕ => zmod7BBSetup) (fun _ => PMF.pure sk7) replayForger 0 =
      PMF.pure false := by
  rw [bbFreshSDHGame, runChosenMsgGame]
  simp only [replayForger, signMessageList_cons, signMessageList_nil, ProbComp.eval_pure,
    ProbComp.eval_bind, PMF.pure_bind]
  rw [PMF.bind_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
  simp only [PMF.pure_bind, List.headD_cons, queryPairSet, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  congr 1
  rw [decide_eq_false_iff_not, not_and]
  intro _ hnotin
  exact absurd (Finset.mem_image_of_mem _ (Finset.mem_singleton_self (0, s.salt))) hnotin.1

private theorem bb_freshSDHGame_replay_succProbability_eq_zero :
    Game.succProbability
      (bbFreshSDHGame (fun _ : ℕ => zmod7BBSetup) (fun _ => PMF.pure sk7) replayForger 0) =
      0 := by
  rw [bb_freshSDHGame_replay_eq_pure_false]
  simp [Game.succProbability]

/-! ### 2. Non-trivial `pk`-reading `WithinQueries` witness across parameters `n` -/

private def pkReadingForger : ChosenMsgForger (fun _ : ℕ => zmod7BBSetup) where
  State _ := ZMod 7
  queries _ pk := pure (if pk.1 = 0 then [0] else [pk.1, pk.2], pk.2)
  finish _ y' sigs := pure (1, retargetSig y' 0 (sigs.headD ⟨1, 0⟩) 1)

private theorem pkReadingForger_withinQueries (n : ℕ) :
    WithinQueries n 2 pkReadingForger := by
  intro pk ms st hmem
  have hEq : ms = (if pk.1 = 0 then [0] else [pk.1, pk.2]) := by
    have hp := by simpa [pkReadingForger] using hmem
    exact (Prod.mk.inj hp).1
  rw [hEq]
  split_ifs
  · simp
  · simp

private theorem bbCollisionExtractor_pkReadingForger_withinQueries (n : ℕ) :
    WithinQueries n 2 (bbCollisionExtractor pkReadingForger) :=
  withinQueries_bbCollisionExtractor (pkReadingForger_withinQueries n)

/-! ### 3. Static-batch splitting witness via `joint_succProbability_bbStaticCMAGame_le` -/

private def fixedValidForger : ChosenMsgForger (fun _ : ℕ => zmod7BBSetup) where
  State _ := Unit
  queries _ _ := pure ([0], ())
  finish _ _ _ := pure (1, fullSignVal 1 sk7.x sk7.y 1 0)

private theorem bb_staticCMA_fixedValid_eq_one :
    Game.succProbability
      (bbStaticCMAGame (fun _ : ℕ => zmod7BBSetup) (fun _ => PMF.pure sk7)
        fixedValidForger 0) = 1 := by
  have hpure :
      bbStaticCMAGame (fun _ : ℕ => zmod7BBSetup) (fun _ => PMF.pure sk7)
        fixedValidForger 0 = PMF.pure true := by
    rw [bbStaticCMAGame, runChosenMsgGame]
    dsimp only [fixedValidForger]
    simp only [signMessageList_cons, signMessageList_nil, ProbComp.eval_pure, ProbComp.eval_bind,
      PMF.pure_bind]
    rw [PMF.bind_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
    have hv : fullVerify (LinearMap.mul (ZMod 7) (ZMod 7)) (1 : ZMod 7) (1 : ZMod 7)
        sk7.x sk7.y 1 (fullSignVal (1 : ZMod 7) sk7.x sk7.y 1 0) := by
      simpa only [zmod7BBSetup, smul_eq_mul, mul_one] using
        fullVerify_fullSignVal zmod7BBSetup.pair zmod7BBSetup.g₁ zmod7BBSetup.g₂ (by decide)
    have hne : ((1 : ZMod 7), (fullSignVal (1 : ZMod 7) sk7.x sk7.y 1 0).salt) ∉
        queryPairSet [(0 : ZMod 7)] [s] := by
      simp [queryPairSet]
    simp [smul_eq_mul, mul_one, hv, hne]
  rw [hpure]
  simp [Game.succProbability]

private theorem bb_staticCMA_splitting_nonvacuous_test :
    (1 : ℝ≥0) ≤
      Game.succProbability (bbKeyRecoveryGame (fun _ : ℕ => zmod7BBSetup)
        (fun _ => PMF.pure sk7) (bbCollisionExtractor fixedValidForger) 0) +
        Game.succProbability (bbFreshSDHGame (fun _ : ℕ => zmod7BBSetup)
          (fun _ => PMF.pure sk7) fixedValidForger 0) := by
  simpa only [bb_staticCMA_fixedValid_eq_one] using
    joint_succProbability_bbStaticCMAGame_le (fun _ : ℕ => zmod7BBSetup)
      (fun _ => PMF.pure sk7) fixedValidForger 0

/-! ### 4. Game-supplied colliding-pair key recovery and fresh third retargeted forgery -/

private theorem bb_keyRecovery_canonical_eq_one :
    Game.succProbability
      (bbCollidingPairKeyRecoveryGame (q := fun _ => 7) (fun _ => zmod7BBSetup)
        (fun _ => PMF.pure sk7) canonicalPairGen7
        (bbCollisionRecoverAttacker (fun _ => zmod7BBSetup)) 0) = 1 :=
  succProbability_bbCollidingKeyRecovery_eq_one _ _ _ canonicalPairGen7_valid 0

private theorem bb_leakedPairForgery_eq_one :
    Game.succProbability
      (bbLeakedPairForgeryGame (q := fun _ => 7) (fun _ => zmod7BBSetup)
        (fun _ => PMF.pure sk7) canonicalPairGen7
        (bbLeakedPairForger (fun _ => zmod7BBSetup)) 0) = 1 :=
  succProbability_bbLeakedPairForgery_eq_one _ _ _ canonicalPairGen7_valid (by decide)

private theorem bb_leakedPair_concrete_witness_test :
    let cp := canonicalCollidingPair zmod7BBSetup.g₁ sk7.x sk7.y
    let y' := recoverY cp.msg₁ cp.sig₁.salt cp.msg₂ cp.sig₂.salt
    let mStar := freshThirdMsg cp.msg₁ cp.msg₂
    let sStar := retargetSig y' cp.msg₁ cp.sig₁ mStar
    y' = sk7.y ∧
      (mStar, sStar.salt) ≠ (cp.msg₁, cp.sig₁.salt) ∧
      (mStar, sStar.salt) ≠ (cp.msg₂, cp.sig₂.salt) ∧
      fullVerify zmod7BBSetup.pair zmod7BBSetup.g₁ zmod7BBSetup.g₂
        (sk7.x • zmod7BBSetup.g₂) (sk7.y • zmod7BBSetup.g₂) mStar sStar := by
  have hcp := validCollidingPair_canonical zmod7BBSetup.pair zmod7BBSetup.g₁ zmod7BBSetup.g₂
    sk7.x sk7.y
  have hy : recoverY (canonicalCollidingPair zmod7BBSetup.g₁ sk7.x sk7.y).msg₁
      (canonicalCollidingPair zmod7BBSetup.g₁ sk7.x sk7.y).sig₁.salt
      (canonicalCollidingPair zmod7BBSetup.g₁ sk7.x sk7.y).msg₂
      (canonicalCollidingPair zmod7BBSetup.g₁ sk7.x sk7.y).sig₂.salt = sk7.y :=
    recoverY_of_sig_eq zmod7BBSetup.pair zmod7BBSetup.g₁ zmod7BBSetup.g₂ zmod7BBSetup.hz
      hcp.1 hcp.2.1 hcp.2.2.1 hcp.2.2.2
  have hne₁ : freshThirdMsg (canonicalCollidingPair zmod7BBSetup.g₁ sk7.x sk7.y).msg₁
      (canonicalCollidingPair zmod7BBSetup.g₁ sk7.x sk7.y).msg₂ ≠
      (canonicalCollidingPair zmod7BBSetup.g₁ sk7.x sk7.y).msg₁ := by
    decide
  have hne₂ : freshThirdMsg (canonicalCollidingPair zmod7BBSetup.g₁ sk7.x sk7.y).msg₁
      (canonicalCollidingPair zmod7BBSetup.g₁ sk7.x sk7.y).msg₂ ≠
      (canonicalCollidingPair zmod7BBSetup.g₁ sk7.x sk7.y).msg₂ := by
    decide
  refine ⟨hy, fun h => hne₁ (congrArg Prod.fst h), fun h => hne₂ (congrArg Prod.fst h), ?_⟩
  rw [hy]
  exact fullVerify_retargetSig zmod7BBSetup.pair zmod7BBSetup.g₁ zmod7BBSetup.g₂ sk7.hy hcp.1

/-! ### 5. Non-vacuous salt-collision subset bounds on `ZMod 7` -/

private theorem bb_salt_subset_nonvacuous_bound_test :
    Game.succProbability
      ((ProbComp.eval (fullSignProb zmod7BBSetup.g₁ sk7.x sk7.y 1 sk7.hy)).map
        fun s => decide (s.salt ∈ ({0, 1} : Finset (ZMod 7)))) < 1 := by
  have hle := succProbability_fullSignProb_salt_mem_le zmod7BBSetup.g₁ sk7.x sk7.y sk7.hy 1 {0, 1}
  have hcard : ({0, 1} : Finset (ZMod 7)).card = 2 := by decide
  rw [hcard] at hle
  exact lt_of_le_of_lt hle (by norm_num)

private theorem bb_salt_empty_outerMeasure_eq_zero :
    (ProbComp.eval (fullSignProb zmod7BBSetup.g₁ sk7.x sk7.y 1 sk7.hy)).toOuterMeasure
      {s | s.salt ∈ (∅ : Finset (ZMod 7))} = 0 := by
  have hle :=
    toOuterMeasure_fullSignProb_salt_mem_le zmod7BBSetup.g₁ sk7.x sk7.y sk7.hy 1 ∅
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, nonpos_iff_eq_zero] at hle
  exact hle

end CslibFrontierTests.Crypto.ConcreteBonehBoyenSig
