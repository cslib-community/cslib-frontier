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
# Concrete `(t, ε)` security for polynomial PRG stretch

This module lifts the exact hybrid loss of `CslibFrontier.Crypto.Computational.Stretch`
(`PRGStretch.advantage_eq`) into the concrete `Game.IndistinguishableWithin` framework of
`CslibFrontier.Crypto.Game.Concrete`, without modifying existing source files or introducing new
hardness assumption predicates.

The one-bit generator `generator` is assumed concretely secure against distinguishers running
within `t` steps on every challenge of length at most `n + 1`
(`Game.WithinTimeUpTo encBool (fun n => n + 1)`). Running `count n` seed expansions then loses
exactly the dyadic sampling range `2 ^ (Nat.log 2 (count n) + 1)` of the single uniform hop
reduction `PRGStretch.reduction`, which is at most `2 * count n` whenever `0 < count n`
([B. Barak, *Pseudorandomness*][Barak2016PRG], length extension for PRGs). The stretched outputs
are measured against distinguishers running within `t` steps on every challenge of length at most
`n + count n`.

## Main results

* `Cslib.Crypto.PRGStretch.advantage_le_of_withinTimeUpTo`,
  `Cslib.Crypto.PRGStretch.advantage_le_two_mul_of_withinTimeUpTo`: per-adversary concrete bounds
  `2 ^ (Nat.log 2 (count n) + 1) * ε n t` and `2 * count n * ε n t` from the time `t` of the
  explicit reduction `PRGStretch.reduction`.
* `Cslib.Crypto.PRGStretch.indistinguishableWithin_stretch`: the concrete
  `Game.IndistinguishableWithin` bound for the stretched generator against the challenge-length
  time predicate `Game.WithinTimeUpTo encBool (fun n => n + count n)`, with the reduction
  schedule `redTime` explicit.
* `Cslib.Crypto.PRGStretch.indistinguishableWithin_stretch_zero`: the exact zero-error boundary
  with no expansion.
* `Cslib.Crypto.PRGStretch.pseudorandomGenerator_of_withinTimeUpTo`: asymptotic recovery of
  `PRGStretch.pseudorandomGenerator` from concrete one-bit PRG security.

## References

* [B. Barak, *Pseudorandomness*, CS 127][Barak2016PRG], length extension for PRGs.
-/

public section

namespace Cslib.Crypto.PRGStretch

open ProbComp Probability BitString Turing.MultiTapeTM
open scoped NNReal

/-- **Exact concrete loss for PRG stretch.** If the one-bit generator is
`(Game.WithinTimeUpTo encBool (fun n => n + 1), ε)`-secure and the uniform hop reduction for
`adversary` runs within `t` steps on challenges of length at most `n + 1`, then the stretched
generator's advantage at `n` is at most `2 ^ (Nat.log 2 (count n) + 1) * ε n t`. -/
theorem advantage_le_of_withinTimeUpTo {generator : List Bool → List Bool}
    {ε : ℕ → ℕ → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun n => n + 1) a n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) ε)
    (count : ℕ → ℕ) (adversary : Distinguisher) {n t : ℕ}
    (ht : Game.WithinTimeUpTo encBool (fun n => n + 1) n t
      (reduction generator count adversary)) :
    Game.advantage (ProbComp.eval (prgRealGame (stretch generator count) adversary n))
        (ProbComp.eval (prgIdealGame (fun n => n + count n) adversary n)) ≤
      (2 ^ (Nat.log 2 (count n) + 1) : ℕ) * ε n t := by
  rw [advantage_eq]
  exact mul_le_mul_of_nonneg_left (hprg n t _ ht) zero_le

/-- **Linear concrete loss for PRG stretch.** With at least one expansion, the dyadic loss of
`advantage_le_of_withinTimeUpTo` is at most `2 * count n`. -/
theorem advantage_le_two_mul_of_withinTimeUpTo {generator : List Bool → List Bool}
    {ε : ℕ → ℕ → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun n => n + 1) a n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) ε)
    (count : ℕ → ℕ) (adversary : Distinguisher) {n t : ℕ} (hpositive : 0 < count n)
    (ht : Game.WithinTimeUpTo encBool (fun n => n + 1) n t
      (reduction generator count adversary)) :
    Game.advantage (ProbComp.eval (prgRealGame (stretch generator count) adversary n))
        (ProbComp.eval (prgIdealGame (fun n => n + count n) adversary n)) ≤
      (2 * count n : ℕ) * ε n t := by
  refine (advantage_le_of_withinTimeUpTo hprg count adversary ht).trans ?_
  have hpow : 2 ^ (Nat.log 2 (count n) + 1) ≤ 2 * count n :=
    pow_succ' 2 _ ▸ Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hpositive.ne')
  exact mul_le_mul_of_nonneg_right (mod_cast hpow) zero_le

/-- **Concrete `(t, ε)` security of PRG stretch.** Against distinguishers running within `t` steps
on challenges of length at most `n + count n` whose uniform hop reduction runs within `redTime n t`
steps on challenges of length at most `n + 1`, the stretched generator has advantage at most
`2 ^ (Nat.log 2 (count n) + 1) * ε n (redTime n t)`. -/
theorem indistinguishableWithin_stretch {generator : List Bool → List Bool}
    {ε : ℕ → ℕ → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun n => n + 1) a n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) ε)
    (count : ℕ → ℕ) (redTime : ℕ → ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame (stretch generator count) a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun n => n + count n) a n))
      (fun n t a => Game.WithinTimeUpTo encBool (fun n => n + count n) n t a ∧
        Game.WithinTimeUpTo encBool (fun n => n + 1) n (redTime n t)
          (reduction generator count a))
      (fun n t => (2 ^ (Nat.log 2 (count n) + 1) : ℕ) * ε n (redTime n t)) :=
  fun _ _ adversary ⟨_, hred⟩ => advantage_le_of_withinTimeUpTo hprg count adversary hred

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

/-- **Asymptotic recovery of polynomial stretch from concrete one-bit security.** A
polynomial-time one-bit generator whose concrete error `ε` is negligible along every polynomial
time schedule yields a pseudorandom generator under every positive efficiently computed number of
seed expansions. -/
theorem pseudorandomGenerator_of_withinTimeUpTo {generator : List Bool → List Bool}
    {count : ℕ → ℕ}
    (hpoly : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ seed, (generator seed).length = seed.length + 1)
    (hcount : ComputableInPolyTime count encUnary encUnary) (hpositive : ∀ n, 0 < count n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun n => n + 1) a n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n))) :
    PseudorandomGenerator (stretch generator count) (fun n => n + count n) := by
  have hasym := Game.Indistinguishable.of_timeBounded_upTo (fun n => n + 1)
    (PolynomiallyBounded.id.add (.const 1)) ε hprg hneg
  have hone : PseudorandomGenerator generator (fun n => n + 1) :=
    PseudorandomGenerator.of_indistinguishable hpoly hlen (fun n => Nat.lt_succ_self n)
      (fun adversary hadversary => by
        simpa only [eval_prgRealGame, eval_prgIdealGame] using hasym adversary hadversary)
  exact pseudorandomGenerator hone hcount hpositive

end Cslib.Crypto.PRGStretch
