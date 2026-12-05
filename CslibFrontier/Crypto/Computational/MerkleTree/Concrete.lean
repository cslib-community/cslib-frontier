/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MerkleTree.Binding
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete `(t, ε)` position binding for Merkle trees

This module lifts the loss-free reduction of
`CslibFrontier.Crypto.Computational.MerkleTree.Binding` (`succProbability_merkleBindingGame_le`)
from Merkle position binding to keyed collision finding into the concrete `Game.SuccWithin`
framework of `CslibFrontier.Crypto.Game.Concrete`, without modifying existing source files or
introducing new hardness assumption predicates.

Both games hand the adversary an `n`-bit key `k`, so both resource predicates bound the running
time on every auxiliary input of length at most `n`
(`Game.WithinTimeUpTo _ (fun n => n)`). The reduction `merkleCollisionFinder` loses nothing: a
binding adversary breaking binding at any depth `d` of its choice yields a collision with the same
probability, so the concrete bound is independent of the tree height. A collision-resistance
error `ε` that is negligible along polynomial time schedules gives `CollisionResistantOn` and,
through `CollisionResistantOn.merklePositionBinding` ([BonehShoup2023], Theorem 8.8), Merkle
position binding.

## Main results

* `Cslib.Crypto.succProbability_merkleBindingGame_le_of_withinTimeUpTo`: per-adversary concrete
  bound `ε n t` from the time `t` of the induced collision finder `merkleCollisionFinder`.
* `Cslib.Crypto.succWithin_merkleBindingGame`: the concrete `Game.SuccWithin` form against
  binding adversaries running within `t` steps on `n`-bit keys, with the reduction schedule
  `redTime` explicit.
* `Cslib.Crypto.collisionResistantOn_of_succWithinTimeUpTo`: concrete collision resistance with
  negligible error gives `CollisionResistantOn`.
* `Cslib.Crypto.merklePositionBinding_of_succWithinTimeUpTo`: asymptotic recovery of
  `MerklePositionBinding` from concrete collision resistance on `merkleHashDomain leafSpace`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 8.9,
  Attack Game 8.2 and Theorem 8.8.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- **Concrete loss-free binding bound.** If keyed collision finding on
`merkleHashDomain leafSpace` is `(Game.WithinTimeUpTo _ (fun n => n), ε)`-hard and the induced
collision finder `merkleCollisionFinder H adversary` runs within `t` steps on `n`-bit keys, then
`adversary` breaks Merkle position binding at `n` with probability at most `ε n t`, at every tree
depth. -/
theorem succProbability_merkleBindingGame_le_of_withinTimeUpTo
    {H : List Bool → List Bool → List Bool} {leafSpace : ℕ → List Bool → Bool}
    (hlen : ∀ k x, (H k x).length = k.length) {ε : ℕ → ℕ → ℝ≥0}
    (hCR : Game.SuccWithin
      (fun B n => ProbComp.eval (collisionGame H (merkleHashDomain leafSpace) B n))
      (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)) ε)
    (adversary : MerkleBindingAdversary) {n t : ℕ}
    (ht : Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n) n t
      (merkleCollisionFinder H adversary)) :
    Game.succProbability (ProbComp.eval (merkleBindingGame H leafSpace adversary n)) ≤ ε n t :=
  (succProbability_merkleBindingGame_le hlen adversary n).trans (hCR n t _ ht)

/-- **Concrete `(t, ε)` Merkle position binding.** Against binding adversaries running within `t`
steps on `n`-bit keys whose induced collision finder runs within `redTime n t` steps on `n`-bit
keys, the binding probability is at most `ε n (redTime n t)`. -/
theorem succWithin_merkleBindingGame
    {H : List Bool → List Bool → List Bool} {leafSpace : ℕ → List Bool → Bool}
    (hlen : ∀ k x, (H k x).length = k.length) {ε : ℕ → ℕ → ℝ≥0}
    (hCR : Game.SuccWithin
      (fun B n => ProbComp.eval (collisionGame H (merkleHashDomain leafSpace) B n))
      (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)) ε)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (merkleBindingGame H leafSpace A n))
      (fun n t A => Game.WithinTimeUpTo encMerkleBindingOutput (fun n => n) n t A ∧
        Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n) n (redTime n t)
          (merkleCollisionFinder H A))
      (fun n t => ε n (redTime n t)) :=
  fun _ _ adversary ⟨_, hred⟩ =>
    succProbability_merkleBindingGame_le_of_withinTimeUpTo hlen hCR adversary hred

/-- **Concrete-to-asymptotic collision resistance.** Concrete keyed collision resistance on `valid`
against finders running within `t` steps on `n`-bit keys, with error negligible along every
polynomial time schedule, gives `CollisionResistantOn H valid`. -/
theorem collisionResistantOn_of_succWithinTimeUpTo
    {H : List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {ε : ℕ → ℕ → ℝ≥0}
    (hCR : Game.SuccWithin (fun B n => ProbComp.eval (collisionGame H valid B n))
      (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n))) :
    CollisionResistantOn H valid := by
  have hasym := Game.Indistinguishable.of_timeBounded_upTo (fun n => n) PolynomiallyBounded.id ε
    ((Game.indistinguishableWithin_pure_false_iff _ _ _).mpr hCR) hneg
  exact CollisionResistantOn.of_negligible fun adversary hadversary => by
    simpa only [Game.advantage_pure_false] using hasym adversary hadversary

/-- **Asymptotic Merkle position binding from concrete collision resistance** (helper combining
`collisionResistantOn_of_succWithinTimeUpTo` with `CollisionResistantOn.merklePositionBinding`):
a polynomial-time keyed hash with `n`-bit digests whose concrete collision-finding error on
`merkleHashDomain leafSpace` is negligible along every polynomial time schedule gives position
binding. -/
theorem merklePositionBinding_of_succWithinTimeUpTo
    {H : List Bool → List Bool → List Bool} {leafSpace : ℕ → List Bool → Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = k.length) {ε : ℕ → ℕ → ℝ≥0}
    (hCR : Game.SuccWithin
      (fun B n => ProbComp.eval (collisionGame H (merkleHashDomain leafSpace) B n))
      (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n))) :
    MerklePositionBinding H leafSpace :=
  (collisionResistantOn_of_succWithinTimeUpTo hCR hneg).merklePositionBinding hH hlen

end Cslib.Crypto
