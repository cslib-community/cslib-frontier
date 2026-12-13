/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.IdealCipher.Compression
import CslibFrontier.Crypto.Primitives.IdealCipher.CompressionVariants

/-!
# Query-bounded concrete collision resistance in the Ideal Cipher Model

This module lifts the Ideal-Cipher compression bounds and inverse-query attacks of
`CslibFrontier.Crypto.Primitives.IdealCipher.Compression` and
`CslibFrontier.Crypto.Primitives.IdealCipher.CompressionVariants` into `Game.SuccWithin` over
oracle-query budgets `IsQueryBounded q`, without runtime bounds.

## Main results

* `Cslib.IdealCipher.succWithin_daviesMeyerCollisionGame`: query-bounded Davies–Meyer collision
  upper bound `2 * ((q + 2).choose 2) / |Block n|` ([KatzLindell2020], Theorem 7.5, locator not
  verified; [BonehShoup2023], Theorem 8.4).
* `Cslib.IdealCipher.isQueryBounded_cipherOutputAdversary`: `2`-query bound for
  `cipherOutputAdversary`.
* `Cslib.IdealCipher.not_succWithin_cipherOutputCollisionGame`,
  `Cslib.IdealCipher.not_succWithin_keyMaskedCollisionGame`,
  `Cslib.IdealCipher.not_succWithin_keyMaskedInputCollisionGame`: `2`-query (`2 ≤ q₀`) inverse-query
  refutations of `Game.SuccWithin` for `cipherOutput`, `keyMasked`, and `keyMaskedInput` whenever
  `ε n₀ q₀ < 1`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 7.3.1,
  Figure 7.11, Theorem 7.5, Exercises 7.23(a) and 7.23(c) (locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.5.2 (p. 301), Section 8.5.3, Theorem 8.4 (p. 302), Exercise 8.11 (p. 349).
-/

public section

namespace Cslib.IdealCipher

open Cslib.Crypto Cslib.Crypto.BlockCipherCompression Cslib.OracleComp Cslib.Probability
open scoped ENNReal NNReal

section DaviesMeyer

/-- Query-bounded concrete Ideal-Cipher collision resistance for Davies–Meyer (`daviesMeyer`,
[KatzLindell2020], Section 7.3.1, Theorem 7.5, locator not verified; [BonehShoup2023],
Section 8.5.3, Theorem 8.4, p. 302): every adaptive `CollisionFinder` making at most `q`
forward/inverse queries wins with probability at most `2 * ((q + 2).choose 2) / |Block n|`. No
bound on local running time is required. -/
theorem succWithin_daviesMeyerCollisionGame {Key Block : ℕ → Type}
    [∀ n, DecidableEq (Key n)] [∀ n, Fintype (Key n)]
    [∀ n, DecidableEq (Block n)] [∀ n, Fintype (Block n)] [∀ n, AddGroup (Block n)] :
    Game.SuccWithin
      (fun (A : ∀ n, CollisionFinder (Key n) (Block n)) n =>
        collisionGame (daviesMeyer (K := Key n) (B := Block n)) (A n))
      (fun n q A => (A n).IsQueryBounded q)
      (fun n q =>
        2 * ((Nat.choose (q + 2) 2 : ℕ) : ℝ≥0) / (Fintype.card (Block n) : ℝ≥0)) := by
  intro n q A hQ
  rw [← NNReal.coe_le_coe, Game.coe_succProbability]
  have h := daviesMeyer_collisionGame_le (Key := Key n) (Block := Block n) hQ
  push_cast [div_eq_mul_inv] at h ⊢
  exact h

end DaviesMeyer

section Refutations

/-- `cipherOutputAdversary` makes at most `2` ideal-cipher queries on every execution path. -/
theorem isQueryBounded_cipherOutputAdversary {Key Block : Type} (k1 k2 : Key) (y : Block) :
    (cipherOutputAdversary k1 k2 y).IsQueryBounded 2 :=
  IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
    IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
      IsCostBounded.pure _ 0

private theorem not_succWithin_collisionGame_of_twoQuery {Key Block : ℕ → Type}
    [∀ n, DecidableEq (Key n)] [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    [∀ n, DecidableEq (Block n)] [∀ n, Fintype (Block n)] [∀ n, Nonempty (Block n)]
    (comp : ∀ n, (Key n → Equiv.Perm (Block n)) → Key n × Block n → Block n)
    {ε : ℕ → ℕ → ℝ≥0} {n₀ q₀ : ℕ} (hq : 2 ≤ q₀)
    (adv : CollisionFinder (Key n₀) (Block n₀))
    (hQ : adv.IsQueryBounded 2) (hwins : collisionGame (comp n₀) adv = PMF.pure true)
    (hε : ε n₀ q₀ < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ n, CollisionFinder (Key n) (Block n)) n => collisionGame (comp n) (A n))
      (fun n q A => (A n).IsQueryBounded q) ε := by
  classical
  intro hsucc
  let A : ∀ n, CollisionFinder (Key n) (Block n) := fun n =>
    if hn : n = n₀ then hn ▸ adv
    else
      let k := Classical.arbitrary (Key n)
      let b := Classical.arbitrary (Block n)
      (pure ((k, b), (k, b)) : ProbOracleComp (Spec (Key n) (Block n)) _)
  have hQ' : (A n₀).IsQueryBounded q₀ := by
    simpa [A] using hQ.mono hq
  have h1 : Game.succProbability (collisionGame (comp n₀) (A n₀)) = 1 := by
    simp [A, hwins, Game.succProbability]
  exact not_le_of_gt hε (h1 ▸ hsucc n₀ q₀ A hQ')

/-- **Exercise 7.23(a) refutation** ([KatzLindell2020], Section 7.3.1, Exercise 7.23(a), locator
not verified): over any nontrivial finite key space `Key n₀`, `cipherOutputAdversary` makes `2`
queries (`2 ≤ q₀`) and wins `collisionGame cipherOutput` with probability `1`, refuting
`Game.SuccWithin` at `< 1`. -/
theorem not_succWithin_cipherOutputCollisionGame {Key Block : ℕ → Type}
    [∀ n, DecidableEq (Key n)] [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    [∀ n, DecidableEq (Block n)] [∀ n, Fintype (Block n)] [∀ n, Nonempty (Block n)]
    {ε : ℕ → ℕ → ℝ≥0} {n₀ q₀ : ℕ} [Nontrivial (Key n₀)] (hq : 2 ≤ q₀) (hε : ε n₀ q₀ < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ n, CollisionFinder (Key n) (Block n)) n =>
        collisionGame (cipherOutput (B := Block n)) (A n))
      (fun n q A => (A n).IsQueryBounded q) ε := by
  obtain ⟨k1, k2, hk⟩ := exists_pair_ne (Key n₀)
  let y := Classical.arbitrary (Block n₀)
  exact not_succWithin_collisionGame_of_twoQuery (fun n => cipherOutput (B := Block n)) hq
    (cipherOutputAdversary k1 k2 y) (isQueryBounded_cipherOutputAdversary k1 k2 y)
    (cipherOutputAdversary_wins hk y) hε

/-- **Exercise 7.23(c) / `h₄` refutation** ([KatzLindell2020], Section 7.3.1, Exercise 7.23(c),
locator not verified; [BonehShoup2023], Section 8.5.2, p. 301 and Exercise 8.11, p. 349): over any
nontrivial finite additive group `Block n₀`, `keyMaskedAdversary` makes `2` queries (`2 ≤ q₀`) and
wins `collisionGame keyMasked` with probability `1`, refuting `Game.SuccWithin` at `< 1`. -/
theorem not_succWithin_keyMaskedCollisionGame {Block : ℕ → Type}
    [∀ n, DecidableEq (Block n)] [∀ n, Fintype (Block n)] [∀ n, AddGroup (Block n)]
    {ε : ℕ → ℕ → ℝ≥0} {n₀ q₀ : ℕ} [Nontrivial (Block n₀)] (hq : 2 ≤ q₀) (hε : ε n₀ q₀ < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ n, CollisionFinder (Block n) (Block n)) n =>
        collisionGame (keyMasked (B := Block n)) (A n))
      (fun n q A => (A n).IsQueryBounded q) ε := by
  obtain ⟨k1, k2, hk⟩ := exists_pair_ne (Block n₀)
  exact not_succWithin_collisionGame_of_twoQuery (fun n => keyMasked (B := Block n)) hq
    (keyMaskedAdversary k1 k2 0) (isQueryBounded_keyMaskedAdversary k1 k2 0)
    (keyMaskedAdversary_wins hk 0) hε

/-- **Exercise 8.11 / `h₅` refutation** ([BonehShoup2023], Section 8.5.2, p. 301 and Exercise 8.11,
p. 349): over any nontrivial finite additive group `Block n₀`, `keyMaskedInputAdversary` makes `2`
queries (`2 ≤ q₀`) and wins `collisionGame keyMaskedInput` with probability `1`, refuting
`Game.SuccWithin` at `< 1`. -/
theorem not_succWithin_keyMaskedInputCollisionGame {Block : ℕ → Type}
    [∀ n, DecidableEq (Block n)] [∀ n, Fintype (Block n)] [∀ n, AddGroup (Block n)]
    {ε : ℕ → ℕ → ℝ≥0} {n₀ q₀ : ℕ} [Nontrivial (Block n₀)] (hq : 2 ≤ q₀) (hε : ε n₀ q₀ < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ n, CollisionFinder (Block n) (Block n)) n =>
        collisionGame (keyMaskedInput (B := Block n)) (A n))
      (fun n q A => (A n).IsQueryBounded q) ε := by
  obtain ⟨k1, k2, hk⟩ := exists_pair_ne (Block n₀)
  exact not_succWithin_collisionGame_of_twoQuery (fun n => keyMaskedInput (B := Block n)) hq
    (keyMaskedInputAdversary k1 k2 0) (isQueryBounded_keyMaskedInputAdversary k1 k2 0)
    (keyMaskedInputAdversary_wins hk 0) hε

end Refutations

end Cslib.IdealCipher
