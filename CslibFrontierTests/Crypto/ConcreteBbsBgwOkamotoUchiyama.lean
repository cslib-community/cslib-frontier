/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.BBSPlusSig.Concrete
public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc.Concrete
public import CslibFrontier.Crypto.Computational.OkamotoUchiyama.Concrete
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Game.Concrete
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Concrete Bounds and Attacks for BBS+, BGW Broadcast Encryption, and Okamoto–Uchiyama

Concrete finite-parameter checks with `0` `False`/refutable premises for:
* `CslibFrontier/Crypto/Computational/BBSPlusSig/Concrete.lean` (`ZMod 7`, `r = 2`): `0`-error
  commitment hiding vs. unblinded `s = 0` advantage-`1` break, `1 / 6` valid-nonce and `1 / 42`
  full-signature guessing bounds with matching constant-guesser refutations, `0`-error same-nonce
  double-signature consistency, and `1`-probability known-key forgery.
* `CslibFrontier/Crypto/Computational/BGWBroadcastEnc/Concrete.lean` (`ZMod 7`, `n = 3`,
  `S = {0, 2}`): `0`-error session-key and header-`c₀` marginal uniformity, `1 / 7` key-guessing
  bound with matching break, `0` vs. `1` nonzero-scalar recovery between excluded user `1 ∉ S` and
  authorized user `0 ∈ S`, and `6 / 7` KEM distinguishing break vs. `0` revoked-user advantage.
* `CslibFrontier/Crypto/Computational/OkamotoUchiyama/Concrete.lean` (`p = 3`, `q = 5`, `n = 45`,
  `g = 2`): `0`-error additive homomorphism equivalence and subgroup mismatch consistency, `0`-error
  rerandomization and randomness hiding, and certified `1`-query IND-CCA2 homomorphic-malleability
  refutations over both `ouCCAGameWith` and `ouSubgroupCCAGame`.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteBbsBgwOkamotoUchiyama

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. BBS+ Concrete Checks (`ZMod 7`, `r = 2`) -/

section BBSPlusTests

open Cslib.Crypto.BBSPlusSig

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Multiplication pairing over `ZMod 7` used for concrete finite BBS+ checks. -/
@[expose] def zmodMulPair7 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7 where
  toFun a := a • LinearMap.id
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Concrete `ZMod 7`, `r = 2` BBS+ parameter bundle. -/
@[expose] def params7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 2 :=
  ⟨1, 3, ![2, 5], 2, zmodMulPair7⟩

/-- First concrete `2`-coordinate message vector over `ZMod 7`. -/
@[expose] def m7a : Fin 2 → ZMod 7 := ![2, 5]

/-- Second concrete `2`-coordinate message vector over `ZMod 7`. -/
@[expose] def m7b : Fin 2 → ZMod 7 := ![3, 5]

/-- Over `ZMod 7` (`r = 2`), `msgCommitGame` hides `m7a` vs. `m7b` with `0` error, while unblinded
`msgCommitZeroBlindingGame` loses advantage `1` below `ε = 1 / 2`. -/
theorem bbs_commitment_hiding_and_unblinded_break :
    Game.IndistinguishableWithin (msgCommitGame params7 m7a) (msgCommitGame params7 m7b)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin (msgCommitZeroBlindingGame params7 m7a)
        (msgCommitZeroBlindingGame params7 m7b)
        (fun _ (_ : Unit) D => D = msgCommitEqDistinguisher (msgCommit params7 0 m7a))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, ?_⟩
  · exact indistinguishableWithin_msgCommitGame params7 (by decide) (ZMod.card 7) m7a m7b _
  · exact not_indistinguishableWithin_msgCommitZeroBlindingGame params7
      (by decide : msgCommit params7 0 m7a ≠ msgCommit params7 0 m7b)
      (n := 0) (res := ()) rfl (by norm_num)

/-- Over `ZMod 7`, valid-nonce guessing obeys `1 / 6` and full-signature guessing obeys `1 / 42`,
both refuted strictly below those rates by explicit constant guessers. -/
theorem bbs_guessing_concrete_bounds :
    Game.SuccWithin (nonceGuessGame params7 3 m7a)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (6 : ℝ≥0)⁻¹) ∧
    ¬ Game.SuccWithin (nonceGuessGame params7 3 m7a)
        (fun _ (_ : Unit) A => A = nonceConstGuesser (1 - (3 : ZMod 7)))
        (fun _ _ => (12 : ℝ≥0)⁻¹) ∧
    Game.SuccWithin (signGuessGame params7 3 m7a)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (42 : ℝ≥0)⁻¹) ∧
    ¬ Game.SuccWithin (signGuessGame params7 3 m7a)
        (fun _ (_ : Unit) A => A = signConstGuesser (signVal params7 3 m7a 2 1))
        (fun _ _ => (84 : ℝ≥0)⁻¹) := by
  have h6 : ((7 - 1 : ℕ) : ℝ≥0)⁻¹ = (6 : ℝ≥0)⁻¹ := by norm_num
  have h42 : (((7 - 1) * 7 : ℕ) : ℝ≥0)⁻¹ = (42 : ℝ≥0)⁻¹ := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [h6] using succWithin_nonceGuessGame params7 3 m7a (fun _ (_ : Unit) _ => True)
  · exact not_succWithin_nonceGuessGame params7 3 m7a (n := 0) (res := ()) rfl
      (by norm_num : (12 : ℝ≥0)⁻¹ < ((7 - 1 : ℕ) : ℝ≥0)⁻¹)
  · simpa only [h42] using succWithin_signGuessGame params7 3 m7a (fun _ (_ : Unit) _ => True)
  · exact not_succWithin_signGuessGame params7 3 m7a (e₀ := 2) (s₀ := 1) (by decide)
      (n := 0) (res := ()) rfl (by norm_num : (84 : ℝ≥0)⁻¹ < (((7 - 1) * 7 : ℕ) : ℝ≥0)⁻¹)

/-- Over `ZMod 7`, same-nonce distinct valid signatures have `0` success probability, while knowing
secret key `x = 3` gives `1`-probability forging via both `bbsSignValForger` and `signDist`. -/
theorem bbs_uniqueness_and_known_key_forge :
    Game.SuccWithin (bbsSameNonceDoubleForgeGame params7 3)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.succProbability (bbsForgeGame params7 ((3 : ZMod 7) • params7.g₂)
      (bbsSignValForger params7 3 m7a 2 1) 0) = 1 ∧
    ¬ Game.SuccWithin (bbsForgeGame params7 ((3 : ZMod 7) • params7.g₂))
        (fun _ (_ : Unit) A => A = bbsSignValForger params7 3 m7a 2 1)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hnd : ∀ a : ZMod 7, params7.pair a params7.g₂ = 0 → a = 0 := by decide
  refine ⟨succWithin_bbsSameNonceDoubleForgeGame params7 hnd 3 _, ?_, ?_⟩
  · exact succProbability_bbsForgeGame_signDist_eq_one params7 3 m7a
      (bbsSignValForger params7 3 m7a 2 1) 0 fun p hp => by
        simp only [bbsSignValForger, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
        subst hp
        exact ⟨rfl, (mem_support_signDist_iff params7 3 m7a _).mpr ⟨2, 1, by decide, rfl⟩⟩
  · exact not_succWithin_bbsForgeGame_of_knownKey params7 3 m7a (e := 2) (s := 1) (by decide)
      (n := 0) (res := ()) rfl (by norm_num)

end BBSPlusTests

/-! ### 2. BGW Broadcast Encryption Concrete Checks (`ZMod 7`, `n = 3`, `S = {0, 2}`) -/

section BGWTests

open Cslib.Crypto.BGWBroadcastEnc

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Multiplication pairing over `ZMod 7` used for concrete finite BGW checks. -/
@[expose] def mulPairing7 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7 where
  toFun a := a • LinearMap.id
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Authorized recipient subset `{0, 2}` for `3`-user BGW checks. -/
@[expose] def bgwS7 : Finset (Fin 3) := {0, 2}

/-- Over `ZMod 7`, `sessionKey` and `hdr.c₀` have `0` distinguishing advantage against uniform,
while key guessing obeys exact `1 / 7` (refuted at `1 / 14`). -/
theorem bgw_marginal_and_guessing_concrete :
    Game.IndistinguishableWithin (sessionKeyRealGame mulPairing7 (1 : ZMod 7) 1 3 3)
      (sessionKeyIdealGame (GT := ZMod 7)) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin (headerC0RealGame (q := 7) (1 : ZMod 7) (n := 3) 3 5 bgwS7)
      (headerC0IdealGame (G₂ := ZMod 7)) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.SuccWithin (sessionKeyGuessGame mulPairing7 (1 : ZMod 7) 1 3 3)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (7 : ℝ≥0)⁻¹) ∧
    ¬ Game.SuccWithin (sessionKeyGuessGame mulPairing7 (1 : ZMod 7) 1 3 3)
        (fun _ (_ : Unit) A => A = bgwConstKeyGuesser (0 : ZMod 7))
        (fun _ _ => (14 : ℝ≥0)⁻¹) := by
  have hpair : mulPairing7 (1 : ZMod 7) 1 ≠ 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact indistinguishableWithin_sessionKeyGame mulPairing7 1 1 3 (by decide) hpair
      (ZMod.card 7) _
  · exact indistinguishableWithin_headerC0Game 1 3 5 bgwS7 (by decide) (ZMod.card 7) _
  · simpa only [ZMod.card, Nat.cast_ofNat] using succWithin_sessionKeyGuessGame mulPairing7
      1 1 3 (by decide) hpair (ZMod.card 7) (fun _ (_ : Unit) _ => True)
  · exact not_succWithin_sessionKeyGuessGame mulPairing7 1 1 3 (by decide) hpair
      (ZMod.card 7) (0 : ZMod 7) (secParam := 0) (res := ()) rfl
      (by rw [ZMod.card, Nat.cast_ofNat]; norm_num)

/-- Over `ZMod 7` (`S = {0, 2}`), revoked user `1 ∉ S` succeeds with exact probability `0` on
nonzero scalars and has `0` KEM advantage, whereas authorized user `0 ∈ S` recovers with
probability `1` and achieves KEM distinguishing advantage `6 / 7` (refuting `ε = 1 / 2`). -/
theorem bgw_authorized_vs_revoked_concrete :
    Game.SuccWithin (bgwNonzeroKeyRecoveryGame mulPairing7 (1 : ZMod 7) 1 (n := 3) 3 5 bgwS7)
      (fun _ (_ : Unit) A => A = bgwHonestDecapsulator mulPairing7 1 3 5 bgwS7 (1 : Fin 3))
      (fun _ _ => 0) ∧
    Game.succProbability (bgwNonzeroKeyRecoveryGame mulPairing7 (1 : ZMod 7) 1 (n := 3) 3 5 bgwS7
      (bgwHonestDecapsulator mulPairing7 1 3 5 bgwS7 (0 : Fin 3)) 0) = 1 ∧
    Game.advantage
      (bgwKEMRealGame mulPairing7 (1 : ZMod 7) 1 (n := 3) 3 5 bgwS7
        (bgwAuthorizedDistinguisher mulPairing7 1 3 5 bgwS7 (1 : Fin 3)) 0)
      (bgwKEMIdealGame (q := 7) (1 : ZMod 7) (n := 3) 3 5 bgwS7
        (bgwAuthorizedDistinguisher mulPairing7 1 3 5 bgwS7 (1 : Fin 3)) 0) = 0 ∧
    ¬ Game.IndistinguishableWithin
        (bgwKEMRealGame mulPairing7 (1 : ZMod 7) 1 (n := 3) 3 5 bgwS7)
        (bgwKEMIdealGame (q := 7) (1 : ZMod 7) (n := 3) 3 5 bgwS7)
        (fun _ (_ : Unit) D => D = bgwAuthorizedDistinguisher mulPairing7 1 3 5 bgwS7 (0 : Fin 3))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hpair : mulPairing7 (1 : ZMod 7) 1 ≠ 0 := by decide
  have hmem : (0 : Fin 3) ∈ bgwS7 := by decide
  have hnot : (1 : Fin 3) ∉ bgwS7 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact succWithin_bgwNonzeroKeyRecovery_notMem_zero mulPairing7 1 1 (α := 3) (γ := 5)
      hnot (by decide) hpair _ fun _ _ _ h => h
  · exact succProbability_bgwNonzeroKeyRecovery_mem_eq_one mulPairing7 1 1 3 5 hmem 0
  · exact advantage_bgwKEMGame_notMem_eq_zero mulPairing7 1 1 (α := 3) (γ := 5)
      hnot (by decide) hpair (ZMod.card 7) 0
  · refine not_indistinguishableWithin_bgwKEMGame mulPairing7 1 1 3 5 hmem (secParam := 0)
      (res := ()) rfl ?_
    have hle : ((7 : ℝ≥0)⁻¹ : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
    rw [ZMod.card, Nat.cast_ofNat, ← NNReal.coe_lt_coe, NNReal.coe_sub hle]
    push_cast
    norm_num

end BGWTests

/-! ### 3. Okamoto–Uchiyama Concrete Checks (`p = 3`, `q = 5`, `n = 45`, `g = 2`) -/

section OkamotoUchiyamaTests

open Cslib.Crypto.OkamotoUchiyama

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Unit generator `2 ∈ (ZMod 45)ˣ` for Okamoto–Uchiyama concrete checks. -/
@[expose] def ouGUnit45 : (ZMod (modulus 3 5))ˣ := ZMod.unitOfCoprime 2 (by decide)

private theorem ouValidKey45 : ValidKey 3 5 (ouGUnit45 : ZMod (modulus 3 5)) := by
  have hcoe : (ouGUnit45 : ZMod (modulus 3 5)) = 2 := ZMod.coe_unitOfCoprime _ _
  rw [hcoe]
  decide

/-- Over `(p = 3, q = 5, g = 2)`, additive homomorphism equivalence and subgroup add/pow mismatch
consistency hold with `0` error, and `rerandSubgroup` hides randomness with `0` error. -/
theorem ou_homomorphism_and_rerand_concrete :
    Game.IndistinguishableWithin
      (ouAddDecGame 3 5 (ouGUnit45 : ZMod (modulus 3 5)) 1 2 4 7)
      (ouDirectDecGame 3 5 (ouGUnit45 : ZMod (modulus 3 5)) 1 2 11)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.SuccWithin (ouSubgroupAddMismatchGame (p := 3) (q := 5) ouGUnit45 1 2)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.SuccWithin (ouSubgroupPowMismatchGame (p := 3) (q := 5) ouGUnit45 2 4)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (ouRerandFreshGame 3 5 (ouGUnit45 : ZMod (modulus 3 5)) (publicHUnit 3 5 ouGUnit45) 2)
      (ouRerandTwiceGame 3 5 (ouGUnit45 : ZMod (modulus 3 5)) (publicHUnit 3 5 ouGUnit45) 2)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (ouRerandFixedGame 3 5 (ouGUnit45 : ZMod (modulus 3 5)) (publicHUnit 3 5 ouGUnit45) 2 1)
      (ouRerandFixedGame 3 5 (ouGUnit45 : ZMod (modulus 3 5)) (publicHUnit 3 5 ouGUnit45) 2
        ⟨publicHUnit 3 5 ouGUnit45, Subgroup.mem_zpowers _⟩)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨indistinguishableWithin_ouAddDecGame (by decide) ouValidKey45 1 2 4 7 11 _,
   succWithin_ouSubgroupAddMismatch_zero ouValidKey45 1 2 _,
   succWithin_ouSubgroupPowMismatch_zero ouValidKey45 2 4 _,
   indistinguishableWithin_ouRerandGame _ _ 2 _,
   indistinguishableWithin_ouRerandFixedGame _ _ 2 _ _ _⟩

/-- Over `(p = 3, q = 5, g = 2)`, `ouMaulCCAAdversary` is `1`-query bounded and breaks IND-CCA2
with advantage `1` below `1 / 2` over both `ouCCAGameWith` and `ouSubgroupCCAGame`. -/
theorem ou_one_query_cca_malleability_breaks :
    (ouMaulCCAAdversary 3 5 (ouGUnit45 : ZMod (modulus 3 5)) 1 0 1).IsQueryBounded 1 ∧
    ¬ Game.IndistinguishableWithin
        (ouCCAGameWith 3 5 (ouGUnit45 : ZMod (modulus 3 5)) (PMF.pure 2) 0 1 false)
        (ouCCAGameWith 3 5 (ouGUnit45 : ZMod (modulus 3 5)) (PMF.pure 2) 0 1 true)
        (fun _ (_ : Unit) A => A = ouMaulCCAAdversary 3 5 (ouGUnit45 : ZMod (modulus 3 5)) 1)
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (ouSubgroupCCAGame 3 5 ouGUnit45 0 1 false)
        (ouSubgroupCCAGame 3 5 ouGUnit45 0 1 true)
        (fun _ (_ : Unit) A =>
          A = ouMaulCCAAdversary 3 5 (ouGUnit45 : ZMod (modulus 3 5)) (1 : ZMod 3).val)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨isQueryBounded_ouMaulCCAAdversary 3 5 _ 1 0 1, ?_, ?_⟩
  · exact not_indistinguishableWithin_ouCCAGame (by decide) ouValidKey45 (PMF.pure 2)
      (by decide : ((0 : ℕ) : ZMod 3) ≠ ((1 : ℕ) : ZMod 3))
      (secParam := 0) (res := ()) rfl (by norm_num)
  · exact not_indistinguishableWithin_ouSubgroupCCAGame ouValidKey45
      (by decide : (0 : ZMod 3) ≠ (1 : ZMod 3))
      (secParam := 0) (res := ()) rfl (by norm_num)

end OkamotoUchiyamaTests

end CslibFrontierTests.Crypto.ConcreteBbsBgwOkamotoUchiyama
