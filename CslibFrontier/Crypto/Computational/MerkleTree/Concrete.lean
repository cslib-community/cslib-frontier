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
# Conditional concrete `(t, ε)` position-binding steps for Merkle trees

This module lifts the loss-free reduction of
`CslibFrontier.Crypto.Computational.MerkleTree.Binding` (`succProbability_merkleBindingGame_le`)
from Merkle position binding to keyed collision finding into the concrete `Game.SuccWithin`
framework of `CslibFrontier.Crypto.Game.Concrete`, without modifying existing source files or
introducing new hardness assumption predicates.

Both `merkleBindingGame` and `collisionGame` hand the adversary an `n`-bit key `k`, so both
resource predicates bound the running time on every auxiliary input of length at most `n`
(`Game.WithinTimeUpTo _ (fun n => n)`). Every win by a binding adversary breaking binding at any
depth `d` of its choice yields a collision on `merkleHashDomain leafSpace`, so
`merkleCollisionFinder H adversary` succeeds with probability **at least** the binding violation
probability of `adversary` (`succProbability_merkleBindingGame_le`), independent of tree height.
These are **conditional reduction steps**: the halting-time transfer from `adversary` to
`merkleCollisionFinder H adversary` is taken explicitly (`ht` or `hred`) rather than compiled across
the monadic continuation in `merkleCollisionFinder`. Because pointwise transition-only
`Game.WithinTimeUpTo` budgets admit per-parameter lookup machines without code-size accounting
(#5285), no asymptotic `CollisionResistantOn` or `MerklePositionBinding` theorem is claimed from
pointwise `Game.WithinTimeUpTo` premises.

Unlike the fixed-list authenticated data structure of [BonehShoup2023], Section 8.9 (Attack
Game 8.2 and Theorem 8.8), `merkleBindingGame` uses a keyed hash family with uniform `n`-bit keys,
unary position encoding `encMerkleBindingOutput`, and lets the adversary choose the tree depth `d`.

## Main results

* `Cslib.Crypto.succProbability_merkleBindingGame_le_of_reduction_le`: step helper giving the
  per-adversary binding bound `ε n t` from a `Game.WithinTimeUpTo` hypothesis on
  `merkleCollisionFinder H adversary`.
* `Cslib.Crypto.succWithin_merkleBindingGame_of_reduction_within`: step helper via
  `Game.SuccWithin.of_reduction` transferring `(Game.WithinTimeUpTo _ (fun n => n), ε)` collision
  resistance to `Game.WithinTimeUpTo encMerkleBindingOutput (fun n => n)` binding adversaries,
  conditional on an explicit reduction-time transfer `hred`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 8.9,
  Attack Game 8.2 and Theorem 8.8.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- Step helper: per-adversary conditional concrete binding bound ([BonehShoup2023], Section 8.9,
Attack Game 8.2 and Theorem 8.8, in the keyed variable-depth formalization of `merkleBindingGame`).
Assumes keyed collision finding on `merkleHashDomain leafSpace` is
`(Game.WithinTimeUpTo _ (fun n => n), ε)`-hard and directly takes the step budget `ht` on the
constructed collision finder `merkleCollisionFinder H adversary` rather than deriving it from
`adversary`. -/
theorem succProbability_merkleBindingGame_le_of_reduction_le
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

/-- Step helper: conditional `Game.SuccWithin` reduction transfer for Merkle position binding
([BonehShoup2023], Section 8.9, Attack Game 8.2 and Theorem 8.8, keyed variable-depth game) via
`Game.SuccWithin.of_reduction`. Transfers `(Game.WithinTimeUpTo _ (fun n => n), ε)` collision
resistance on `merkleHashDomain leafSpace` to `Game.WithinTimeUpTo encMerkleBindingOutput
(fun n => n)` binding adversaries, conditional on the explicit reduction-time transfer `hred`. -/
theorem succWithin_merkleBindingGame_of_reduction_within
    {H : List Bool → List Bool → List Bool} {leafSpace : ℕ → List Bool → Bool}
    (hlen : ∀ k x, (H k x).length = k.length) {ε : ℕ → ℕ → ℝ≥0}
    (hCR : Game.SuccWithin
      (fun B n => ProbComp.eval (collisionGame H (merkleHashDomain leafSpace) B n))
      (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)) ε)
    (redTime : ℕ → ℕ → ℕ)
    (hred : ∀ n t (A : MerkleBindingAdversary),
      Game.WithinTimeUpTo encMerkleBindingOutput (fun n => n) n t A →
      Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n) n (redTime n t)
        (merkleCollisionFinder H A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (merkleBindingGame H leafSpace A n))
      (Game.WithinTimeUpTo encMerkleBindingOutput (fun n => n))
      (fun n t => ε n (redTime n t)) := by
  refine (hCR.of_reduction (merkleCollisionFinder H) redTime
    (fun _ _ => 1) (fun _ _ => 0) hred
    fun n _ adversary _ => ?_).mono fun _ _ => by simp
  simpa only [one_mul, add_zero] using succProbability_merkleBindingGame_le hlen adversary n

end Cslib.Crypto
