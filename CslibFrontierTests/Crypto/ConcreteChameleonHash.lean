/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Primitives.ChameleonHashConcrete
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Concrete Security and Separation Tests for Chameleon Hash Functions

Finite concrete witnesses over `PrimeFieldGroups.primeFields` (`q = 11` and `q = 7`) and
non-vacuous instantiations exercising all public declarations of
`CslibFrontier.Crypto.Primitives.ChameleonHashConcrete`:

1. Zero-error generic (`trapdoorIndistinguishableWithin_zero`, `trapdoorIndistinguishable`) and
   setup-parameterized word-level (`dlWordTrapdoorIndistinguishableWithin_zero`) trapdoor
   indistinguishability on `dlValidKeyDist`.
2. Concrete typed (`dlChameleonCollisionToDiscreteLog`) and word-level
   (`dlChameleonToDLAdversary`, `isPPTOn_dlChameleonToDLAdversary`) collision-to-DLOG reductions
   and concrete `Game.SuccWithin` transfers (`loss = 1` on `dlChameleonCollisionGame` and
   `loss = 2` on `dlChameleonValidCollisionGame`).
3. Concrete `= 1` trapdoor collision breaks (`trapdoorCollider`, `dlWordTrapdoorCollider`) and
   `= 1` `ValidKey` boundary separations covering both `sk = 0` (`(0, 0)`) and mismatched
   `sk • g ≠ pk` (`(3 • 1, 2)`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteChameleonHash

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open CslibFrontierTests.Crypto.PrimeFieldGroups
open Probability Turing.MultiTapeTM
open scoped NNReal

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev d11 : PrimeDesc := ⟨11, Fact.out⟩

private abbrev d7 : PrimeDesc := ⟨7, Fact.out⟩

private def sampleTrapdoorAdv :
    ChameleonHash.TrapdoorAdversary (ZMod 11) (ZMod 11) (ZMod 11) (ZMod 11) Unit where
  choose _ _ := pure (4, 2, ())
  guess _ _ p := pure (decide (p.1 = 3))

private def wordSampleTrapdoorAdv :
    ChameleonHash.TrapdoorAdversary
      (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  choose _ _ := pure ((4 : ℕ).bits, (2 : ℕ).bits, [])
  guess _ _ p := pure (decide (p.1 = (3 : ℕ).bits))

private def zeroWordCollider :
    ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool)) :=
  fun _ _ => pure (([], []), ([], []))

private def constTypedCollider (d : PrimeDesc) (sk : ZMod d.val) :
    primeFields.Carrier d → ProbComp ((ZMod d.val × ZMod d.val) × (ZMod d.val × ZMod d.val)) :=
  fun _ => pure ((4, 5), (2, (primeFields.dlChameleonHash d).forge sk 4 5 2))

/-! ### 1. Zero-error trapdoor indistinguishability & valid key distribution -/

example : (3 • (1 : ZMod 11), (3 : ZMod 11)) ∈ (primeFields.dlValidKeyDist d11).support := by
  have : (3 : ZMod 11) ≠ 0 := by decide
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨⟨3, this⟩, by simp, rfl⟩

example (hmem : (3 • (1 : ZMod 11), (3 : ZMod 11)) ∈ (primeFields.dlValidKeyDist d11).support) :
    (primeFields.dlChameleonHash d11).ValidKey (3 • 1) 3 :=
  primeFields.validKey_of_mem_support_dlValidKeyDist hmem

example :
    (primeFields.dlChameleonHash d11).trapdoorRealGame
        (fun _ => primeFields.dlValidKeyDist d11) sampleTrapdoorAdv 0 =
      (primeFields.dlChameleonHash d11).trapdoorIdealGame
        (fun _ => primeFields.dlValidKeyDist d11) sampleTrapdoorAdv 0 :=
  (primeFields.dlChameleonHash d11).trapdoorRealGame_eq_idealGame _
    (fun _ _ _ h => primeFields.validKey_of_mem_support_dlValidKeyDist h) sampleTrapdoorAdv 0

example :
    Game.IndistinguishableWithin
      ((primeFields.dlChameleonHash d11).trapdoorRealGame
        (fun _ => primeFields.dlValidKeyDist d11))
      ((primeFields.dlChameleonHash d11).trapdoorIdealGame
        (fun _ => primeFields.dlValidKeyDist d11))
      (fun (_ t : ℕ) (_ : ChameleonHash.TrapdoorAdversary
          (ZMod 11) (ZMod 11) (ZMod 11) (ZMod 11) Unit) => t ≤ 8)
      (fun _ _ => 0) :=
  (primeFields.dlChameleonHash d11).trapdoorIndistinguishableWithin_zero _
    (fun _ _ _ h => primeFields.validKey_of_mem_support_dlValidKeyDist h) _

example :
    Game.Indistinguishable
      ((primeFields.dlChameleonHash d11).trapdoorRealGame
        (fun _ => primeFields.dlValidKeyDist d11))
      ((primeFields.dlChameleonHash d11).trapdoorIdealGame
        (fun _ => primeFields.dlValidKeyDist d11))
      (fun (_ : ChameleonHash.TrapdoorAdversary
        (ZMod 11) (ZMod 11) (ZMod 11) (ZMod 11) Unit) => True) :=
  (primeFields.dlChameleonHash d11).trapdoorIndistinguishable _
    (fun _ _ _ h => primeFields.validKey_of_mem_support_dlValidKeyDist h) _

example :
    primeFields.dlWordTrapdoorRealGame (fun _ => PMF.pure d11) wordSampleTrapdoorAdv 0 =
      primeFields.dlWordTrapdoorIdealGame (fun _ => PMF.pure d11) wordSampleTrapdoorAdv 0 :=
  primeFields.dlWordTrapdoorRealGame_eq_idealGame _ wordSampleTrapdoorAdv 0

example :
    Game.IndistinguishableWithin
      (primeFields.dlWordTrapdoorRealGame (fun _ => PMF.pure d11))
      (primeFields.dlWordTrapdoorIdealGame (fun _ => PMF.pure d11))
      (fun (n q : ℕ) (_ : ChameleonHash.TrapdoorAdversary
          (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) => n + 1 ≤ q)
      (fun _ _ => 0) :=
  primeFields.dlWordTrapdoorIndistinguishableWithin_zero _ _

/-! ### 2. Typed & word-level collision-to-DLOG reductions -/

example :
    ProbComp.eval
        (primeFields.dlChameleonCollisionToDiscreteLog d11 (constTypedCollider d11 3) (3 • 1)) =
      PMF.pure (3 : ZMod 11) := by
  have hv : (primeFields.dlChameleonHash d11).ValidKey (3 • 1) 3 := ⟨by decide, rfl⟩
  have hinv3 : (3 : ZMod 11)⁻¹ = 4 :=
    inv_eq_of_mul_eq_one_right (show (3 : ZMod 11) * 4 = 1 by decide)
  have hforge : (primeFields.dlChameleonHash d11).forge 3 4 5 2 = 2 := by
    change dlChameleonForge 11 3 4 5 2 = 2
    rw [dlChameleonForge, hinv3]
    decide
  have hinv8 : ((2 - 5 : ZMod 11))⁻¹ = 7 :=
    inv_eq_of_mul_eq_one_right (show (2 - 5 : ZMod 11) * 7 = 1 by decide)
  have heq : (primeFields.dlChameleonHash d11).hash 3 4 5 =
      (primeFields.dlChameleonHash d11).hash 3 2
        ((primeFields.dlChameleonHash d11).forge 3 4 5 2) := by
    simpa using ((primeFields.dlChameleonHash d11).hash_forge hv 4 5 2).symm
  have hne : ((4 : ZMod 11), (5 : ZMod 11)) ≠
      (2, (primeFields.dlChameleonHash d11).forge 3 4 5 2) := by
    intro h
    have : (4 : ZMod 11) = 2 := congrArg Prod.fst h
    contradiction
  have hrec : (((primeFields.dlChameleonHash d11).forge 3 4 5 2) - 5)⁻¹ * (4 - 2) =
      (3 : ZMod 11) := by
    rw [hforge, hinv8]
    decide
  simp [dlChameleonCollisionToDiscreteLog, constTypedCollider, hne, heq, hrec]

example :
    Game.succProbability
      ((primeFields.dlChameleonHash d11).collisionGame
        (fun _ => (PMF.uniformOfFintype (ZMod (primeFields.order d11))).map
          (· • primeFields.generator d11))
        (fun _ => constTypedCollider d11 3) 0) ≤
      dlAdvantage (primeFields.order d11) (primeFields.generator d11)
        (primeFields.dlChameleonCollisionToDiscreteLog d11 (constTypedCollider d11 3)) := by
  convert primeFields.succProbability_dlChameleonCollision_le_dlAdvantage d11
    (constTypedCollider d11 3)

example :
    primeFields.isWordDLChameleonCollision d7 (primeFields.encode d7 (2 • 1))
      (((4 : ℕ).bits, (5 : ℕ).bits),
        ((2 : ℕ).bits, ((primeFields.dlChameleonHash d7).forge 2 4 5 2).val.bits)) = true := by
  rw [primeFields.isWordDLChameleonCollision_encode_iff]
  have hv : (primeFields.dlChameleonHash d7).ValidKey (2 • 1) 2 := ⟨by decide, rfl⟩
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by rw [ofBits_bits]; exact ZMod.val_lt _, by rw [ofBits_bits]⟩, Or.inl (by decide), ?_⟩
  have hhash := ((primeFields.dlChameleonHash d7).hash_forge hv 4 5 2).symm
  simpa [show ofBits (Nat.bits 4) = 4 from by decide,
    show ofBits (Nat.bits 5) = 5 from by decide,
    show ofBits (Nat.bits 2) = 2 from by decide,
    ofBits_bits] using hhash

example :
    ComputableInPolyTime
      (fun p : (PrimeDesc × List Bool) × ((List Bool × List Bool) × (List Bool × List Bool)) =>
        primeFields.isWordDLChameleonCollision p.1.1 p.1.2 p.2)
      (encProd (encProd encPrime encBits) encWordDLCollision) encBool :=
  primeFields.computableInPolyTime_isWordDLChameleonCollision

example :
    IsPPTOn (encProd encUnary (encProd encPrime encBits)) encBits
      (fun input => primeFields.dlChameleonToDLAdversary zeroWordCollider input.1 input.2) := by
  refine primeFields.isPPTOn_dlChameleonToDLAdversary ?_
  unfold zeroWordCollider
  ppt

example {setup : ℕ → PMF PrimeDesc} :
    Game.succProbability (primeFields.dlChameleonCollisionGame setup zeroWordCollider 0) ≤
      Game.succProbability
        (primeFields.discreteLogGame setup
          (primeFields.dlChameleonToDLAdversary zeroWordCollider) 0) :=
  primeFields.succProbability_dlChameleonCollisionGame_le_discreteLogGame setup zeroWordCollider 0

example {setup : ℕ → PMF PrimeDesc} :
    Game.succProbability (primeFields.dlChameleonValidCollisionGame setup zeroWordCollider 0) ≤
      2 * Game.succProbability
        (primeFields.discreteLogGame setup
          (primeFields.dlChameleonToDLAdversary zeroWordCollider) 0) :=
  primeFields.succProbability_dlChameleonValidCollisionGame_le_two_mul_discreteLogGame setup
    zeroWordCollider 0

example {setup : ℕ → PMF PrimeDesc}
    {SourceWithin : ℕ → ℕ → (ℕ → PrimeDesc × List Bool → ProbComp (List Bool)) → Prop}
    {TargetWithin : ℕ → ℕ →
      (ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool))) → Prop}
    (hdlog : Game.SuccWithin (primeFields.discreteLogGame setup) SourceWithin
      (fun _ q => (q : ℝ≥0) / 100))
    (hmap : ∀ n r adv, TargetWithin n r adv →
      SourceWithin n (r + 1) (primeFields.dlChameleonToDLAdversary adv)) :
    Game.SuccWithin (primeFields.dlChameleonCollisionGame setup) TargetWithin
      (fun _ r => ((r + 1 : ℕ) : ℝ≥0) / 100) ∧
      Game.SuccWithin (primeFields.dlChameleonValidCollisionGame setup) TargetWithin
        (fun _ r => 2 * (((r + 1 : ℕ) : ℝ≥0) / 100)) :=
  ⟨primeFields.succWithin_dlChameleonCollisionGame_of_discreteLog hdlog (fun _ r => r + 1) hmap,
   primeFields.succWithin_dlChameleonValidCollisionGame_of_discreteLog hdlog
     (fun _ r => r + 1) hmap⟩

example {setup : ℕ → PMF PrimeDesc} (hdlog : primeFields.DiscreteLog setup) :
    Negligible fun n =>
      Game.succProbability (primeFields.dlChameleonCollisionGame setup zeroWordCollider n) :=
  primeFields.dlChameleonCollisionResistant_of_discreteLog hdlog zeroWordCollider (by
    unfold zeroWordCollider
    ppt)

/-! ### 3. Concrete trapdoor breaks and `ValidKey` boundary separations -/

example :
    Game.succProbability
      ((primeFields.dlChameleonHash d11).collisionGame (fun _ => PMF.pure (3 • 1))
        ((primeFields.dlChameleonHash d11).trapdoorCollider 3 4 5 2) 0) = 1 := by
  have hv : (primeFields.dlChameleonHash d11).ValidKey (3 • 1) 3 := ⟨by decide, rfl⟩
  exact (primeFields.dlChameleonHash d11).succProbability_collisionGame_trapdoorCollider_eq_one
    hv (by decide : (4 : ZMod 11) ≠ 2) 5 0

example :
    ¬ Game.SuccWithin
      ((primeFields.dlChameleonHash d11).collisionGame (fun _ => PMF.pure (3 • 1)))
      (fun (_ : ℕ) (_ : Unit) adv =>
        adv = (primeFields.dlChameleonHash d11).trapdoorCollider 3 4 5 2)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hv : (primeFields.dlChameleonHash d11).ValidKey (3 • 1) 3 := ⟨by decide, rfl⟩
  exact (primeFields.dlChameleonHash d11).not_collisionSuccWithin_of_validKey
    hv (by decide : (4 : ZMod 11) ≠ 2) 5
    (Within := fun (_ : ℕ) (_ : Unit) adv =>
      adv = (primeFields.dlChameleonHash d11).trapdoorCollider 3 4 5 2)
    (ε := fun _ _ => (1 / 2 : ℝ≥0))
    0 () rfl (by norm_num)

example :
    Game.succProbability
      (primeFields.dlWordKeyCollisionGame d11 (3 • 1)
        (primeFields.dlWordTrapdoorCollider d11 3) 0) = 1 := by
  have hv : (primeFields.dlChameleonHash d11).ValidKey (3 • 1) 3 := ⟨by decide, rfl⟩
  exact primeFields.succProbability_dlWordKeyCollisionGame_trapdoorCollider_eq_one d11 hv 0

example :
    ¬ Game.SuccWithin (primeFields.dlWordKeyCollisionGame d11 (3 • 1))
      (fun (_ : ℕ) (_ : Unit) adv => adv = primeFields.dlWordTrapdoorCollider d11 3)
      (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have hv : (primeFields.dlChameleonHash d11).ValidKey (3 • 1) 3 := ⟨by decide, rfl⟩
  exact primeFields.not_dlWordKeyCollisionSuccWithin_of_trapdoor d11 hv
    (Within := fun (_ : ℕ) (_ : Unit) adv => adv = primeFields.dlWordTrapdoorCollider d11 3)
    (ε := fun _ _ => (3 / 4 : ℝ≥0))
    0 () rfl (by norm_num)

example :
    Game.advantage
      ((primeFields.dlChameleonHash d11).trapdoorRealGame (fun _ => PMF.pure (0, 0))
        (primeFields.dlInvalidKeyDistinguisher d11) 0)
      ((primeFields.dlChameleonHash d11).trapdoorIdealGame (fun _ => PMF.pure (0, 0))
        (primeFields.dlInvalidKeyDistinguisher d11) 0) = 1 := by
  have hbad : ¬ (primeFields.dlChameleonHash d11).ValidKey 0 0 := fun h => h.1 rfl
  exact primeFields.advantage_trapdoor_dlInvalidKeyDistinguisher_eq_one d11 hbad 0

example :
    ¬ Game.IndistinguishableWithin
      ((primeFields.dlChameleonHash d11).trapdoorRealGame (fun _ => PMF.pure (0, 0)))
      ((primeFields.dlChameleonHash d11).trapdoorIdealGame (fun _ => PMF.pure (0, 0)))
      (fun (_ : ℕ) (_ : Unit) adv => adv = primeFields.dlInvalidKeyDistinguisher d11)
      (fun _ _ => (1 / 3 : ℝ≥0)) := by
  have hbad : ¬ (primeFields.dlChameleonHash d11).ValidKey 0 0 := fun h => h.1 rfl
  exact primeFields.not_dlTrapdoorIndistinguishableWithin_of_invalidKey d11 hbad
    (Within := fun (_ : ℕ) (_ : Unit) adv => adv = primeFields.dlInvalidKeyDistinguisher d11)
    (ε := fun _ _ => (1 / 3 : ℝ≥0))
    0 () rfl (by norm_num)

example :
    ¬ Game.IndistinguishableWithin
      ((primeFields.dlChameleonHash d11).trapdoorRealGame (fun _ => PMF.pure (3 • 1, 2)))
      ((primeFields.dlChameleonHash d11).trapdoorIdealGame (fun _ => PMF.pure (3 • 1, 2)))
      (fun (_ : ℕ) (_ : Unit) adv => adv = primeFields.dlInvalidKeyDistinguisher d11)
      (fun _ _ => (2 / 3 : ℝ≥0)) := by
  have hbad : ¬ (primeFields.dlChameleonHash d11).ValidKey (3 • 1) 2 :=
    fun h => absurd h.2 (by decide)
  exact primeFields.not_dlTrapdoorIndistinguishableWithin_of_invalidKey d11 hbad
    (Within := fun (_ : ℕ) (_ : Unit) adv => adv = primeFields.dlInvalidKeyDistinguisher d11)
    (ε := fun _ _ => (2 / 3 : ℝ≥0))
    0 () rfl (by norm_num)

end CslibFrontierTests.Crypto.ConcreteChameleonHash
