/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Primitives.ChameleonHashConcrete
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-! Usability and boundary-separation checks for
`CslibFrontier.Crypto.Primitives.ChameleonHashConcrete` over `ZMod 7`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteChameleonHash

open Cslib Cslib.Crypto Probability Probability.ControlTime Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped NNReal

private abbrev p7 : PrimeDesc := ⟨7, by decide⟩

private noncomputable def p7Setup : ℕ → PMF PrimeDesc :=
  fun _ => PMF.pure p7

private def p7WordProbe :
    ChameleonHash.TrapdoorAdversary (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) where
  choose _ _ := pure ([], [true], [])
  guess _ _ p := pure (decide (p.2 = [false, true]))

private def p7Collider :
    ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool)) :=
  fun _ _ => pure (([], []), ([true], [false, true]))

private theorem p7_validKey_3 :
    (primeFields.dlChameleonHash p7).ValidKey (3 : ZMod 7) 3 :=
  ⟨by decide, by change (3 • (1 : ZMod 7)) = 3; decide⟩

example :
    ((3 : ZMod (primeFields.order p7)), (3 : ZMod (primeFields.order p7))) ∈
      (primeFields.dlValidKeyDist p7).support := by
  have : Nontrivial (ZMod (primeFields.order p7)) :=
    ZMod.nontrivial_iff.mpr (primeFields.prime_order p7).ne_one
  have : Nonempty {sk : ZMod (primeFields.order p7) // sk ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨⟨3, by decide⟩, ?_, ?_⟩
  · simp [PMF.uniformOfFintype_apply]
  · exact Prod.ext (show (3 • (1 : ZMod 7)) = 3 by decide) rfl

example :
    ((0 : ZMod (primeFields.order p7)), (0 : ZMod (primeFields.order p7))) ∉
      (primeFields.dlValidKeyDist p7).support :=
  fun h => (primeFields.validKey_of_mem_support_dlValidKeyDist h).1 rfl

example :
    Game.IndistinguishableWithin (primeFields.dlWordTrapdoorRealGame p7Setup)
      (primeFields.dlWordTrapdoorIdealGame p7Setup) (fun _ (bound : ℕ) _ => 1 ≤ bound)
      (fun _ _ => 0) ∧
      Game.advantage (primeFields.dlWordTrapdoorRealGame p7Setup p7WordProbe 0)
        (primeFields.dlWordTrapdoorIdealGame p7Setup p7WordProbe 0) = 0 :=
  ⟨primeFields.dlWordTrapdoorIndistinguishableWithin_zero p7Setup _, by
    simp [Game.advantage, Game.succProbability,
      primeFields.dlWordTrapdoorRealGame_eq_idealGame p7Setup p7WordProbe 0]⟩

example :
    primeFields.isWordDLChameleonCollision p7 (primeFields.encode p7 (3 : ZMod 7))
        (([], []), ([true], [false, true])) = true ∧
      ProbComp.eval (primeFields.dlChameleonToDLAdversary p7Collider 0
        (p7, primeFields.encode p7 (3 : ZMod 7))) =
        PMF.pure (3 : ℕ).bits := by
  have hinv3 : (3 : ZMod 7)⁻¹ = 5 := by
    have hmul : (3 : ZMod 7) * 5 = 1 := by decide
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact inv_eq_of_mul_eq_one_right hmul
  have hforge : (primeFields.dlChameleonHash p7).forge 3 0 0 1 = (2 : ZMod 7) := by
    change (0 : ZMod 7) + (0 - 1) * (3 : ZMod 7)⁻¹ = 2
    rw [hinv3]
    decide
  have hhash : (primeFields.dlChameleonHash p7).hash (3 : ZMod 7) 0 0 =
      (primeFields.dlChameleonHash p7).hash (3 : ZMod 7) 1 2 := by
    simpa [hforge] using ((primeFields.dlChameleonHash p7).hash_forge p7_validKey_3 0 0 1).symm
  have hcoll :
      primeFields.isWordDLChameleonCollision p7 (primeFields.encode p7 (3 : ZMod 7))
        (([], []), ([true], [false, true])) = true := by
    rw [primeFields.isWordDLChameleonCollision_encode_iff]
    refine ⟨⟨by decide, by rfl⟩, ⟨by decide, by rfl⟩,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, Or.inl (by decide), ?_⟩
    simpa [ofBits] using hhash
  refine ⟨hcoll, ?_⟩
  simp only [PrimeOrderGroupFamily.dlChameleonToDLAdversary, p7Collider, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind]
  rw [hcoll]
  simp only [↓reduceIte]
  rfl

example {setup : ℕ → PMF PrimeDesc} {ε : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (primeFields.discreteLogGame setup)
      (PrimeOrderGroupFamily.WithinDiscreteLogControl primeFields) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    primeFields.DiscreteLog setup ∧
      (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
        Game.SuccWithin (primeFields.dlChameleonCollisionGame setup)
          primeFields.WithinChameleonCollisionControl
          (fun n B => ε n (PrimeOrderGroupFamily.dlChameleonToDLControlProfile
            kGlue sGlue c dGlue B)) ∧
        Game.SuccWithin (primeFields.dlChameleonValidCollisionGame setup)
          primeFields.WithinChameleonCollisionControl
          (fun n B => 2 * ε n (PrimeOrderGroupFamily.dlChameleonToDLControlProfile
            kGlue sGlue c dGlue B)) ∧
        ∀ {b : ControlProfile}, PolynomiallyBounded b.profile →
          PolynomiallyBounded (PrimeOrderGroupFamily.dlChameleonToDLControlProfile
            kGlue sGlue c dGlue b).profile) ∧
      Negligible fun n =>
        Game.succProbability (primeFields.dlChameleonValidCollisionGame setup p7Collider n) := by
  have hppt : IsPPTOn (encProd encUnary encBits) PrimeOrderGroupFamily.encWordDLCollision
      (fun input => p7Collider input.1 input.2) := by
    unfold p7Collider
    realize_ppt
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hmap⟩ :=
    primeFields.exists_withinControlProfile_dlChameleonToDLAdversary
  have hdlog' := primeFields.discreteLog_of_controlWithin hdlog hneg
  refine ⟨hdlog', ⟨kGlue, sGlue, c, dGlue, hc, hd, fun n B adv hA => ?_, fun n B adv hA => ?_,
      fun hb => PrimeOrderGroupFamily.polynomiallyBounded_dlChameleonToDLSteps hb⟩,
    primeFields.dlChameleonValidCollisionResistant_of_discreteLog hdlog' p7Collider hppt⟩
  · exact (primeFields.succProbability_dlChameleonCollisionGame_le_discreteLogGame
      setup adv n).trans (hdlog n _ _ (hmap n B adv hA))
  · refine le_trans
      (primeFields.succProbability_dlChameleonValidCollisionGame_le_two_mul_discreteLogGame
        setup adv n) ?_
    exact mul_le_mul_of_nonneg_left (hdlog n _ _ (hmap n B adv hA)) (by simp)

example :
    ¬ Game.SuccWithin
        ((primeFields.dlChameleonHash p7).collisionGame (fun _ => PMF.pure (3 : ZMod 7)))
        (fun _ (bound : ℕ) _ => 1 ≤ bound) (fun _ _ => (1 : ℝ≥0) / 2) :=
  Game.SuccWithin.not_of_lt 0 (1 : ℕ)
    ((primeFields.dlChameleonHash p7).trapdoorCollider 3 0 0 1) (by decide) <| by
    rw [(primeFields.dlChameleonHash p7).succProbability_collisionGame_trapdoorCollider_eq_one
      p7_validKey_3 (by decide : (0 : ZMod 7) ≠ 1) 0 0]
    norm_num

example :
    ¬ Game.SuccWithin (primeFields.dlWordKeyCollisionGame p7 (3 : ZMod 7))
        primeFields.WithinChameleonCollisionControl (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hppt : IsPPTOn (encProd encUnary encBits) PrimeOrderGroupFamily.encWordDLCollision
      (fun input => primeFields.dlWordTrapdoorCollider p7 (3 : ZMod 7) input.1 input.2) := by
    unfold PrimeOrderGroupFamily.dlWordTrapdoorCollider
    realize_ppt
  obtain ⟨b, _, hw⟩ := exists_withinControlProfile_of_isPPTOn hppt
  exact Game.SuccWithin.not_of_lt 0 b (primeFields.dlWordTrapdoorCollider p7 3) (hw 0) <| by
    rw [primeFields.succProbability_dlWordKeyCollisionGame_trapdoorCollider_eq_one p7
      p7_validKey_3 0]
    norm_num

example :
    ¬ Game.IndistinguishableWithin
        ((primeFields.dlChameleonHash p7).trapdoorRealGame (State := primeFields.Carrier p7)
          (fun _ => PMF.pure ((1 : ZMod 7), 0)))
        ((primeFields.dlChameleonHash p7).trapdoorIdealGame (State := primeFields.Carrier p7)
          (fun _ => PMF.pure ((1 : ZMod 7), 0)))
        (fun _ (bound : ℕ) _ => 1 ≤ bound) (fun _ _ => (1 : ℝ≥0) / 2) :=
  have hbad : ¬ (primeFields.dlChameleonHash p7).ValidKey (1 : ZMod 7) 0 := fun h => h.1 rfl
  Game.IndistinguishableWithin.not_of_lt 0 (1 : ℕ) (primeFields.dlInvalidKeyDistinguisher p7)
    (by decide) <| by
    rw [primeFields.advantage_trapdoor_dlInvalidKeyDistinguisher_eq_one p7 hbad 0]
    norm_num

example :
    ¬ Game.IndistinguishableWithin
        ((primeFields.dlChameleonHash p7).trapdoorRealGame (State := primeFields.Carrier p7)
          (fun _ => PMF.pure ((3 : ZMod 7), 2)))
        ((primeFields.dlChameleonHash p7).trapdoorIdealGame (State := primeFields.Carrier p7)
          (fun _ => PMF.pure ((3 : ZMod 7), 2)))
        (fun _ (bound : ℕ) _ => 1 ≤ bound) (fun _ _ => (1 : ℝ≥0) / 2) :=
  have hbad : ¬ (primeFields.dlChameleonHash p7).ValidKey (3 : ZMod 7) 2 := by
    rintro ⟨_, hpk⟩
    revert hpk
    change ((2 • (1 : ZMod 7)) = 3) → False
    decide
  Game.IndistinguishableWithin.not_of_lt 0 (1 : ℕ) (primeFields.dlInvalidKeyDistinguisher p7)
    (by decide) <| by
    rw [primeFields.advantage_trapdoor_dlInvalidKeyDistinguisher_eq_one p7 hbad 0]
    norm_num

end CslibFrontierTests.Crypto.ConcreteChameleonHash
