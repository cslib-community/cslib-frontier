/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.DiscreteLog.GroupHashConcrete
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Checked concrete and asymptotic small-order collision tests for `groupHash`

Direct `ZMod 5` (`order = 5 < 2 ^ 3 = 8`) boundary witnesses exercising:
* `succProbability_groupHashCollisionGame_smallOrderCollider` (exact probability `1`),
* `not_groupHash_collision_succWithin_of_smallOrder` (concrete `Game.SuccWithin` refutation at
  `ε = 1 / 2 < 1`), and
* `not_collisionResistantForOn_groupHash_of_smallOrder` (uniform strict-PPT asymptotic refutation
  of `CollisionResistantForOn` with constant `blockLen := fun _ => 3`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteGroupHash

open Cslib Cslib.Crypto Cslib.Probability
  Cslib.Crypto.PrimeOrderGroupFamily CslibFrontierTests.Crypto.PrimeFieldGroups
  Turing.MultiTapeTM
open scoped NNReal

private def primeFive : PrimeDesc := ⟨5, by decide⟩

/-- Exact probability-`1` collision check on `ZMod 5` with `blockLen = 3` (`5 < 2 ^ 3 = 8`). -/
theorem zmod5_groupHash_smallOrder_succProbability_one :
    Game.succProbability
      (groupHashCollisionGame primeFields (fun _ => PMF.pure ⟨5, by decide⟩) (fun _ => 3)
        (smallOrderCollider primeFields (fun _ => 3)) 0) = 1 :=
  succProbability_groupHashCollisionGame_smallOrderCollider primeFields
    (fun _ => PMF.pure primeFive) (fun _ => 3) 0 fun d hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      decide

/-- Concrete `Game.SuccWithin` refutation on `ZMod 5` with `blockLen = 3` (`5 < 2 ^ 3 = 8`,
`ε = 1 / 2 < 1`). -/
theorem zmod5_groupHash_smallOrder_refutation :
    ¬ Game.SuccWithin
      (groupHashCollisionGame primeFields (fun _ => PMF.pure ⟨5, by decide⟩) (fun _ => 3))
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => 1 / 2) :=
  not_groupHash_collision_succWithin_of_smallOrder primeFields (fun _ => PMF.pure primeFive)
    (fun _ => 3) 0 0 (fun d hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      decide)
    trivial (by norm_num)

/-- Unconditional asymptotic `CollisionResistantForOn` refutation on `ZMod 5` with constant
`blockLen = 3` (`5 < 2 ^ 3 = 8`). -/
theorem zmod5_groupHash_not_collisionResistant :
    ¬ CollisionResistantForOn (Param := PrimeDesc × List Bool) (Digest := fun _ => List Bool)
      (encProd primeFields.encDesc encBits)
      (primeFields.groupHashSetup (fun _ => PMF.pure ⟨5, by decide⟩))
      (primeFields.groupHash (fun _ => 3))
      (primeFields.validGroupHashInput (fun _ => 3)) :=
  not_collisionResistantForOn_groupHash_of_smallOrder primeFields (fun _ => PMF.pure primeFive)
    (ComputableInPolyTime.const (3 : ℕ))
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ d hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      decide))

end CslibFrontierTests.Crypto.ConcreteGroupHash
