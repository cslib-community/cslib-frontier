/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.FarIndistinguishable
public import CslibFrontier.Crypto.Computational.Stretch
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete hybrid step, zero-expansion boundary, and exhaustive breaks for PRG stretch

Concrete finite-resource properties for polynomial PRG stretch `Cslib.Crypto.PRGStretch.stretch`
([Barak2016PRG], Chapter 3):

* **Zero-expansion boundary (`PRGStretch.indistinguishableWithin_stretch_zero`)**: whenever
  `count n = 0` for all `n` (`hzero : ∀ n, count n = 0`), `stretch generator count` has
  distinguishing advantage `0` against `uniformList n` over arbitrary resource predicates
  `{Within}`.
* **Image-membership lower bound (`PRGStretch.advantage_stretch_generatorImageDist_ge`)**: for
  every deterministic `generator` and `count`, the distinguisher
  `generatorImageDist (stretch generator count)`, which tests membership in the image of the
  `n`-bit seeds, has advantage at least `1 - (2 : ℝ≥0)⁻¹ ^ count n` (at least `2⁻¹` whenever
  `1 ≤ count n`), so bounds for positive stretch need a computational restriction on `{Within}`.
  This is `advantage_prg_generatorImageDist_ge` at the stretched generator.
* **Concrete-to-asymptotic recovery (`PseudorandomGenerator.of_indistinguishableWithin`)**: lift any
  concrete `Game.IndistinguishableWithin` bound for `generatorEnsemble generator` against
  `uniformList ∘ length` along a `PolyResource` schedule class directly to `PseudorandomGenerator`.
* **Conditional hybrid step (`PRGStretch.indistinguishableWithin_stretch_of_reduction_within`)**:
  parameterized over arbitrary `{TargetWithin}` and `{SourceWithin}` with explicit `hwithin`, giving
  the unified linear loss factor `(2 * count n : ℕ)` across all `count : ℕ → ℕ` (including exact
  `0` at `count n = 0`, without a separate `0 < count n` side condition).

Note on `#5285`: `PRGStretch.indistinguishableWithin_stretch_of_reduction_within` is a conditional
algebraic hybrid step lifting `PRGStretch.advantage_le` into `Game.IndistinguishableWithin`, with
no machine halting-time or finite-control description-size certificate (`#4088`, `#5285`).

## Main results

* `Cslib.Crypto.PRGStretch.indistinguishableWithin_stretch_zero`: exact zero-expansion boundary.
* `Cslib.Crypto.PRGStretch.advantage_stretch_generatorImageDist_ge`,
  `Cslib.Crypto.PRGStretch.not_indistinguishableWithin_stretch_of_generatorImageDist`: concrete
  positive-stretch lower bound `1 - (2 : ℝ≥0)⁻¹ ^ count n` and refutation of
  `Game.IndistinguishableWithin`.
* `Cslib.Crypto.PseudorandomGenerator.of_indistinguishableWithin`: concrete-to-asymptotic PRG
  recovery.
* `Cslib.Crypto.PRGStretch.indistinguishableWithin_stretch_of_reduction_within`: polymorphic
  conditional `Game.IndistinguishableWithin` hybrid step (`#4088`, `#5285`).

## References

* [B. Barak, *Pseudorandomness*, CS 127][Barak2016PRG], Chapter 3 (length extension for PRGs).
-/

public section

namespace Cslib.Crypto

open Probability BitString Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete-to-asymptotic recovery for `PseudorandomGenerator` -/

/-- Recover asymptotic `PseudorandomGenerator generator length` from a concrete
`Game.IndistinguishableWithin` bound along any polynomial resource schedule class `PolyResource`.
-/
theorem PseudorandomGenerator.of_indistinguishableWithin {Resource : Type*}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hpoly : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ seed : List Bool, (generator seed).length = length seed.length)
    (hstretch : ∀ n, n < length n)
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (hind : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame generator A n))
      (fun A n => ProbComp.eval (prgIdealGame length A n))
      Within ε)
    (hsched : ∀ adversary : Distinguisher, IsPPT encBool adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ᶠ n in Filter.atTop, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    PseudorandomGenerator generator length :=
  PseudorandomGenerator.of_indistinguishable hpoly hlen hstretch fun adv hadv => by
    have hcomp := (Game.IndistinguishableWithin.indistinguishable PolyResource hind hsched hneg)
      adv hadv
    simpa only [eval_prgRealGame, eval_prgIdealGame] using hcomp

namespace PRGStretch

/-! ### Zero-expansion boundary and image-membership lower bound -/

/-- At a parameter with `count n = 0`, every distinguisher has advantage `0` between
`stretch generator count` and the uniform distribution: the first hybrid is also the last. -/
private theorem advantage_stretch_eq_zero_of_count_eq_zero (generator : List Bool → List Bool)
    {count : ℕ → ℕ} (adversary : Distinguisher) {n : ℕ} (h : count n = 0) :
    Game.advantage (ProbComp.eval (prgRealGame (stretch generator count) adversary n))
      (ProbComp.eval (prgIdealGame (fun n => n + count n) adversary n)) = 0 := by
  simp only [eval_prgRealGame, eval_prgIdealGame, distinguishingGame_eq_bind,
    PMF.monad_bind_eq_bind]
  rw [← hybrid_zero generator count n, h, hybrid_last]
  exact Game.advantage_self _

/-- Whenever `count n = 0` for every security parameter `n` (`hzero : ∀ n, count n = 0`),
`stretch generator count` equals the identity on `n`-bit seeds, so every distinguisher has exact
`0` advantage against `uniformList n`. -/
theorem indistinguishableWithin_stretch_zero {Resource : Type*}
    (generator : List Bool → List Bool) {count : ℕ → ℕ} (hzero : ∀ n, count n = 0)
    (Within : ℕ → Resource → Distinguisher → Prop) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame (stretch generator count) A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => n + count n) A n))
      Within (fun _ _ => 0) :=
  fun n _ adversary _ =>
    (advantage_stretch_eq_zero_of_count_eq_zero generator adversary (hzero n)).le

/-- For every deterministic `generator` and expansion `count`, the image-membership distinguisher
`generatorImageDist (stretch generator count)` has advantage at least
`1 - (2 : ℝ≥0)⁻¹ ^ count n` at parameter `n` (at least `2⁻¹` whenever `1 ≤ count n`), so bounds
for positive stretch need a computational restriction on `{Within}`. -/
theorem advantage_stretch_generatorImageDist_ge (generator : List Bool → List Bool)
    (count : ℕ → ℕ) (n : ℕ) :
    (1 : ℝ≥0) - ((2 : ℝ≥0)⁻¹) ^ count n ≤ Game.advantage
      (ProbComp.eval (prgRealGame (stretch generator count)
        (generatorImageDist (stretch generator count)) n))
      (ProbComp.eval (prgIdealGame (fun m => m + count m)
        (generatorImageDist (stretch generator count)) n)) := by
  have hpow : (2 : ℝ≥0) ^ n / 2 ^ (n + count n) = (2 : ℝ≥0)⁻¹ ^ count n := by
    rw [pow_add, div_mul_cancel_left₀ (pow_ne_zero n two_ne_zero), inv_pow]
  rw [← hpow]
  exact advantage_prg_generatorImageDist_ge (stretch generator count) (fun m => m + count m) n

/-- No concrete `Game.IndistinguishableWithin` bound `ε n r < 1 - (2 : ℝ≥0)⁻¹ ^ count n` can hold
against a predicate admitting `generatorImageDist (stretch generator count)` at `(n, r)`. -/
theorem not_indistinguishableWithin_stretch_of_generatorImageDist {Resource : Type*}
    (generator : List Bool → List Bool) (count : ℕ → ℕ)
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource)
    (hadmit : Within n r (generatorImageDist (stretch generator count)))
    (hε : ε n r < 1 - ((2 : ℝ≥0)⁻¹) ^ count n) :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (prgRealGame (stretch generator count) A m))
        (fun A m => ProbComp.eval (prgIdealGame (fun m => m + count m) A m))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (generatorImageDist (stretch generator count)) hadmit
    (lt_of_lt_of_le hε (advantage_stretch_generatorImageDist_ge generator count n))

/-! ### Conditional polynomial-stretch hybrid step in `Game.IndistinguishableWithin` -/

/-- **Conditional algebraic hybrid step, not the cited theorem** (a step of [Barak2016PRG],
Chapter 3; open `#5285`). It lifts `PRGStretch.advantage_le` to `Game.IndistinguishableWithin`,
assumes the class map `hwithin` from `TargetWithin` into `SourceWithin`, and carries no machine
halting-time or finite-control description-size certificate for `reduction generator count`.

Over arbitrary resource predicates `{TargetWithin}` and `{SourceWithin}`: for every `count : ℕ → ℕ`,
if one-bit expansion `generator` satisfies `Game.IndistinguishableWithin` under `SourceWithin` with
error `ε` and `reduction generator count` maps `TargetWithin n r` into
`SourceWithin n (mapRes n r)`, then `stretch generator count` satisfies
`Game.IndistinguishableWithin` under `TargetWithin` with bound
`(2 * count n : ℕ) * ε n (mapRes n r)` (which vanishes identically when `count n = 0`).
Instantiating with size-unbounded computational predicates does not yield an asymptotic reduction
(`#5285`). -/
theorem indistinguishableWithin_stretch_of_reduction_within
    {TargetResource SourceResource : Type*}
    {generator : List Bool → List Bool} (count : ℕ → ℕ)
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    {SourceWithin : ℕ → SourceResource → Distinguisher → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prgRealGame generator B n))
      (fun B n => ProbComp.eval (prgIdealGame (fun n => n + 1) B n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      SourceWithin n (mapRes n r) (reduction generator count adversary)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame (stretch generator count) A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => n + count n) A n))
      TargetWithin (fun n r => ((2 * count n : ℕ) : ℝ≥0) * ε n (mapRes n r)) := by
  simpa only [add_zero] using
    Game.IndistinguishableWithin.of_reduction hPRG (reduction generator count) mapRes
      (fun n _ => ((2 * count n : ℕ) : ℝ≥0)) (fun _ _ => 0) hwithin
      fun n _ adversary _ => by
        by_cases hpos : 0 < count n
        · simpa only [add_zero] using advantage_le generator count adversary n hpos
        · exact (advantage_stretch_eq_zero_of_count_eq_zero generator adversary
            (Nat.eq_zero_of_not_pos hpos)).le.trans zero_le

end PRGStretch

end Cslib.Crypto
