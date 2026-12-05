/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Stretch
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Conditional concrete `(t, ε)` security steps for polynomial PRG stretch

This module lifts the exact hybrid loss (`PRGStretch.advantage_eq`) and linear bound
(`PRGStretch.advantage_le`) of `CslibFrontier.Crypto.Computational.Stretch` into
`Game.IndistinguishableWithin`, without modifying existing source files or introducing new hardness
assumption predicates.

The one-bit generator `generator` maps `n`-bit seeds to `(n + 1)`-bit outputs (`hlen`), matching
the ideal distribution `BitString.uniformList (n + 1)` on challenges of length at most `n + 1`
(`Game.WithinTimeUpTo encBool (fun n => n + 1)`), while `stretch generator count` produces
`(n + count n)`-bit outputs matching `Game.WithinTimeUpTo encBool (fun n => n + count n)`. Running
`count n` seed expansions loses the dyadic sampling range `2 ^ (Nat.log 2 (count n) + 1)` of the
hop reduction `PRGStretch.reduction` (`≤ 2 * count n` when `0 < count n`; [B. Barak,
*CS 127: Pseudorandomness*, Chapter 3 ("Pseudorandom generators", length extension)][Barak2016PRG]).
These are **conditional reduction steps**: the halting-time transfer from `adversary` to
`PRGStretch.reduction generator count adversary` is taken explicitly (`ht` or `hred`). Because
pointwise transition-only `Game.WithinTimeUpTo` budgets admit per-parameter lookup machines
distinguishing an `(n + 1)`-bit PRG output from uniform with constant advantage without code-size
accounting (#5285), no asymptotic `PseudorandomGenerator` recovery is claimed from pointwise
`Game.WithinTimeUpTo` premises.

## Main results

* `Cslib.Crypto.PRGStretch.advantage_le_of_reduction_le`,
  `Cslib.Crypto.PRGStretch.advantage_le_two_mul_of_reduction_le`: step helpers giving per-adversary
  concrete bounds `2 ^ (Nat.log 2 (count n) + 1) * ε n t` and `2 * count n * ε n t` (via
  `PRGStretch.advantage_le`) from a `Game.WithinTimeUpTo` hypothesis on `PRGStretch.reduction`.
* `Cslib.Crypto.PRGStretch.indistinguishableWithin_stretch_of_reduction_within`: step helper via
  `Game.IndistinguishableWithin.of_reduction` transferring `(Game.WithinTimeUpTo encBool
  (fun n => n + 1), ε)` one-bit PRG security to `Game.WithinTimeUpTo encBool (fun n => n + count n)`
  distinguishers, conditional on an explicit reduction-time transfer `hred`.
* `Cslib.Crypto.PRGStretch.indistinguishableWithin_stretch_zero`: exact zero-expansion boundary
  with no seed expansions.

## References

* [B. Barak, *Pseudorandomness*, CS 127][Barak2016PRG], Chapter 3 (length extension for PRGs).
-/

public section

namespace Cslib.Crypto.PRGStretch

open ProbComp Probability BitString Turing.MultiTapeTM
open scoped NNReal

/-- Step helper: exact dyadic per-adversary concrete step for `PRGStretch.stretch`
([Barak2016PRG], Chapter 3). Assumes the one-bit generator maps `n`-bit seeds to `(n + 1)`-bit
outputs (`hlen`) and is concretely `(Game.WithinTimeUpTo encBool (fun n => n + 1), ε)`-secure, and
directly takes the step budget `ht` on `reduction generator count adversary` rather than
deriving it from `adversary`. -/
theorem advantage_le_of_reduction_le {generator : List Bool → List Bool} {n t : ℕ}
    (hlen : ∀ seed : List Bool, seed.length = n → (generator seed).length = n + 1)
    {ε : ℕ → ℕ → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun n => n + 1) a n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) ε)
    (count : ℕ → ℕ) (adversary : Distinguisher)
    (ht : Game.WithinTimeUpTo encBool (fun n => n + 1) n t
      (reduction generator count adversary)) :
    Game.advantage (ProbComp.eval (prgRealGame (stretch generator count) adversary n))
        (ProbComp.eval (prgIdealGame (fun n => n + count n) adversary n)) ≤
      (2 ^ (Nat.log 2 (count n) + 1) : ℕ) * ε n t := by
  let _ := hlen
  rw [advantage_eq]
  exact mul_le_mul_of_nonneg_left (hprg n t _ ht) zero_le

/-- Step helper: linear per-adversary concrete step for `PRGStretch.stretch` ([Barak2016PRG],
Chapter 3), reusing `PRGStretch.advantage_le` when `0 < count n`. Directly takes the step budget
`ht` on the constructed reduction `reduction generator count adversary`. -/
theorem advantage_le_two_mul_of_reduction_le {generator : List Bool → List Bool}
    {n t : ℕ} (hlen : ∀ seed : List Bool, seed.length = n → (generator seed).length = n + 1)
    {ε : ℕ → ℕ → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun n => n + 1) a n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) ε)
    (count : ℕ → ℕ) (adversary : Distinguisher) (hpositive : 0 < count n)
    (ht : Game.WithinTimeUpTo encBool (fun n => n + 1) n t
      (reduction generator count adversary)) :
    Game.advantage (ProbComp.eval (prgRealGame (stretch generator count) adversary n))
        (ProbComp.eval (prgIdealGame (fun n => n + count n) adversary n)) ≤
      (2 * count n : ℕ) * ε n t := by
  let _ := hlen
  exact (advantage_le generator count adversary n hpositive).trans
    (mul_le_mul_of_nonneg_left (hprg n t _ ht) zero_le)

/-- Step helper: conditional `Game.IndistinguishableWithin` reduction transfer for
`PRGStretch.stretch` ([Barak2016PRG], Chapter 3) via `Game.IndistinguishableWithin.of_reduction`.
Transfers `(Game.WithinTimeUpTo encBool (fun n => n + 1), ε)` security of an `(n + 1)`-bit
output-length generator (`hlen`) to `Game.WithinTimeUpTo encBool (fun n => n + count n)`
distinguishers, conditional on the explicit reduction-time transfer `hred`. -/
theorem indistinguishableWithin_stretch_of_reduction_within {generator : List Bool → List Bool}
    (hlen : ∀ n (seed : List Bool), seed.length = n → (generator seed).length = n + 1)
    {ε : ℕ → ℕ → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun n => n + 1) a n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) ε)
    (count : ℕ → ℕ) (redTime : ℕ → ℕ → ℕ)
    (hred : ∀ n t (a : Distinguisher),
      Game.WithinTimeUpTo encBool (fun n => n + count n) n t a →
      Game.WithinTimeUpTo encBool (fun n => n + 1) n (redTime n t)
        (reduction generator count a)) :
    Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame (stretch generator count) a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun n => n + count n) a n))
      (Game.WithinTimeUpTo encBool (fun n => n + count n))
      (fun n t => (2 ^ (Nat.log 2 (count n) + 1) : ℕ) * ε n (redTime n t)) := by
  let _ := hlen
  refine (hprg.of_reduction (reduction generator count) redTime
    (fun n _ => (2 ^ (Nat.log 2 (count n) + 1) : ℕ)) (fun _ _ => 0) hred
    fun n _ adversary _ => ?_).mono fun _ _ => by simp
  rw [advantage_eq, add_zero]

/-- **Zero-expansion boundary.** With no seed expansion, the stretched generator is the identity
on seeds and every adversary, of any resource, has advantage exactly `0`. -/
theorem indistinguishableWithin_stretch_zero (generator : List Bool → List Bool)
    {Resource : Type*} (Within : ℕ → Resource → Distinguisher → Prop) :
    Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame (stretch generator fun _ => 0) a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun n => n + 0) a n))
      Within (fun _ _ => 0) := by
  intro n r adversary _
  have hid : stretch generator (fun _ => 0) = id := funext fun _ => rfl
  have hens : generatorEnsemble (stretch generator fun _ => 0) n = uniformList (n + 0) := by
    rw [hid, generatorEnsemble, PMF.map_id]
    rfl
  dsimp only
  rw [eval_prgRealGame, eval_prgIdealGame, hens]
  exact (Game.advantage_self _).le

end Cslib.Crypto.PRGStretch
