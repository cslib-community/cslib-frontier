/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay.Repeated
public import CslibFrontier.Crypto.Computational.OneWay.Iterate
public import CslibFrontier.Crypto.Computational.OneWay.WeakNotStrong
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.Collision
import CslibFrontier.Crypto.Computational.OneWay.Collision

/-!
# Concrete Game-Based Bounds and Refutations for One-Way Functions

Concrete `Game.SuccWithin` resource-transfer helper steps (`#4088`, `#5285`) and quantitative
separation/collision barriers for the one-way function constructions in `OneWay/`:

* **Repeated inversion (`OneWay.Repeated`, Attack Game 13.3 / Lemma 13.5):**
  `succWithin_repeatedInversionGameOn_of_reduction_le` transfers `Game.SuccWithin` bounds from
  `inversionGameOn` with loss `dyadicSize (t n)` over caller-supplied `(SourceWithin, mapRes)`.
* **Iterated permutations (`OneWay.Iterate`):**
  `succWithin_inversionGame_iterateByLength_of_reduction_le` gives exact `iterateInverter` transfer
  when `k n ≠ 0` and `f` is a length-preserving bijection.
* **Weak-vs-strong separation (`OneWay.WeakNotStrong`, [Goldreich2007DraftR4], Ex. 7.3):**
  `succWithin_inversionGame_easyHalf_of_reduction_le` gives the concrete `2⁻¹ + 2⁻¹ * ε`
  conditional transfer on `easyHalf f`, paired with `not_succWithin_inversionGame_easyHalf`
  refuting `Game.SuccWithin` below `2⁻¹` for every `f`.
* **Output collision barrier (`OneWay.Collision`):**
  `not_succWithin_inversionGame_of_collision_ge` refutes `Game.SuccWithin` below
  `PMF.collisionProbability ((BitString.uniformList n).map f)` against blind uniform guessing.

The conditional `*_of_reduction_le` theorems are helper steps rather than standalone concrete or
asymptotic security reductions: they quantify over a caller-supplied reduction admissibility premise
and do not recover asymptotic `OneWay` / `OneWayOn` / `WeakOneWay` over transition-only time bounds
because explicit halting schedules omit machine description-size budgets (`#4088`, `#5285`).

## Main results

* `Cslib.Crypto.succWithin_repeatedInversionGameOn_of_reduction_le`: conditional repeated-inversion
  helper step with factor `dyadicSize (t n)`.
* `Cslib.Crypto.succWithin_inversionGame_iterateByLength_of_reduction_le`: conditional
  iterated-permutation helper step.
* `Cslib.Crypto.succWithin_inversionGame_easyHalf_of_reduction_le`: conditional weak-to-strong
  `easyHalf` helper step (`2⁻¹ + 2⁻¹ * ε`).
* `Cslib.Crypto.not_succWithin_inversionGame_easyHalf`: unconditional `2⁻¹` barrier against
  `easyHalf`.
* `Cslib.Crypto.not_succWithin_inversionGame_of_collision_ge`: unconditional collision-probability
  inversion barrier.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 13.4.1, Attack Game 13.3 and Lemma 13.5, pp. 539–540.
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft
  2007-01-08][AroraBarak07], Chapter 10, Exercise 3, printed p. 204.
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*][Goldreich2007DraftR4],
  Exercise 7.3.
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal ENNReal

section RepeatedInversion

/-- **Conditional concrete repeated-inversion helper step** (this helper step is not the cited
result; machine/circuit description-size accounting remains open in `#4088`, `#5285`): transfer
`Game.SuccWithin` security of `inversionGameOn f valid` along caller-supplied `(SourceWithin,
mapRes)` to `repeatedInversionGameOn f valid t` with loss factor `dyadicSize (t n)` via
`repeatedInverter`. Requires `hvalid` on all `n`-bit inputs. -/
theorem succWithin_repeatedInversionGameOn_of_reduction_le
    {SourceResource TargetResource : Type*}
    (f : List Bool → List Bool) (valid : ℕ → List Bool → Bool) (t : ℕ → ℕ)
    (SourceWithin : ℕ → SourceResource → Inverter → Prop)
    (TargetWithin : ℕ → TargetResource → RevealInverter → Prop)
    (mapRes : ℕ → TargetResource → SourceResource)
    (ε : ℕ → SourceResource → ℝ≥0)
    (hvalid : ∀ n (x : List Bool), x.length = n → valid n x = true)
    (hsource : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGameOn f valid adv n))
      SourceWithin ε)
    (hwithin : ∀ n r adv, TargetWithin n r adv →
      SourceWithin n (mapRes n r) (repeatedInverter f t adv)) :
    Game.SuccWithin (fun adv n => ProbComp.eval (repeatedInversionGameOn f valid t adv n))
      TargetWithin (fun n r => dyadicSize (t n) * ε n (mapRes n r)) := by
  simpa only [add_zero] using hsource.of_reduction (repeatedInverter f t) mapRes
    (fun n _ => dyadicSize (t n)) (fun _ _ => 0) hwithin fun n _ adv _ => by
      simpa only [add_zero] using succProbability_repeatedInversionGameOn_le f t adv (hvalid n)

end RepeatedInversion

section IterateAndWeakNotStrong

/-- **Conditional concrete iterated-permutation helper step** (this helper step is not the cited
result; machine/circuit description-size accounting remains open in `#4088`, `#5285`): transfer
`Game.SuccWithin` of `inversionGame f` to `inversionGame (iterateByLength f k)` via
`iterateInverter` whenever `k n ≠ 0` and `f` is a length-preserving bijection. -/
theorem succWithin_inversionGame_iterateByLength_of_reduction_le
    {SourceResource TargetResource : Type*}
    {f : List Bool → List Bool} {k : ℕ → ℕ}
    (hlen : ∀ word, (f word).length = word.length) (hf : Function.Bijective f)
    (hk : ∀ n, k n ≠ 0)
    (SourceWithin : ℕ → SourceResource → Inverter → Prop)
    (TargetWithin : ℕ → TargetResource → Inverter → Prop)
    (mapRes : ℕ → TargetResource → SourceResource)
    (ε : ℕ → SourceResource → ℝ≥0)
    (hsource : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
      SourceWithin ε)
    (hwithin : ∀ n r adv, TargetWithin n r adv →
      SourceWithin n (mapRes n r) (iterateInverter f k adv)) :
    Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame (iterateByLength f k) adv n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using hsource.of_reduction (iterateInverter f k) mapRes
    (fun _ _ => 1) (fun _ _ => 0) hwithin fun n _ adv _ => by
      simpa only [one_mul, add_zero] using by
        rw [eval_inversionGame_iterateByLength hlen hf adv (hk n)]

/-- **Conditional concrete weak-to-strong helper step** (this helper step is not the cited result;
machine/circuit description-size accounting remains open in `#4088`, `#5285`): transfer
`Game.SuccWithin` of `inversionGame f` at parameter `n` to
`inversionGame (OneWayEasyHalf.easyHalf f)` at length `n + 1` with bound
`2⁻¹ + 2⁻¹ * ε n (mapRes n r)` via `OneWayEasyHalf.tailInverter`. -/
theorem succWithin_inversionGame_easyHalf_of_reduction_le
    {SourceResource TargetResource : Type*}
    (f : List Bool → List Bool)
    (SourceWithin : ℕ → SourceResource → Inverter → Prop)
    (TargetWithin : ℕ → TargetResource → Inverter → Prop)
    (mapRes : ℕ → TargetResource → SourceResource)
    (ε : ℕ → SourceResource → ℝ≥0)
    (hsource : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
      SourceWithin ε)
    (hwithin : ∀ n r adv, TargetWithin n r adv →
      SourceWithin n (mapRes n r) (OneWayEasyHalf.tailInverter adv)) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval (inversionGame (OneWayEasyHalf.easyHalf f) adv (n + 1)))
      TargetWithin (fun n r => (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ * ε n (mapRes n r)) := by
  intro n r adv hadv
  have hred := OneWayEasyHalf.succProbability_inversionGame_succ_le f adv n
  have hs := hsource n (mapRes n r) (OneWayEasyHalf.tailInverter adv) (hwithin n r adv hadv)
  dsimp only at hs
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat]
  rw [one_div] at hred
  have hsR := NNReal.coe_le_coe.mpr hs
  have hmul : (2 : ℝ)⁻¹ *
      (Game.succProbability (ProbComp.eval (inversionGame f (OneWayEasyHalf.tailInverter adv) n)) :
        ℝ) ≤ (2 : ℝ)⁻¹ * (ε n (mapRes n r) : ℝ) :=
    mul_le_mul_of_nonneg_left hsR (by norm_num)
  exact hred.trans (add_le_add_right hmul (2⁻¹ : ℝ))

/-- Unconditional weak-vs-strong separation barrier ([Goldreich2007DraftR4], Ex. 7.3): for every
`f`, returning the challenge inverts `OneWayEasyHalf.easyHalf f` at length `n + 1` with probability
at least `2⁻¹`, refuting `Game.SuccWithin` whenever `ε n r₀ < 2⁻¹`. -/
theorem not_succWithin_inversionGame_easyHalf {Resource : Type*}
    (f : List Bool → List Bool)
    (Within : ℕ → Resource → Inverter → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r₀ : Resource}
    (hWithin : Within n r₀ (fun _ image => pure image)) (hε : ε n r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
        (fun adv m => ProbComp.eval (inversionGame (OneWayEasyHalf.easyHalf f) adv (m + 1)))
        Within ε := by
  intro hsucc
  have hle := hsucc n r₀ (fun _ image => pure image) hWithin
  have hge := OneWayEasyHalf.half_le_succProbability_inversionGame_id f n
  rw [one_div] at hge
  exact not_lt_of_ge (hge.trans hle) hε

end IterateAndWeakNotStrong

section CollisionBarrier

/-- Output-collision lower-bound refutation: if `ε n r₀` lies strictly below the `n`-bit output
collision probability of `f` and `Within n r₀` admits blind uniform guessing
`fun m _ => BitString.sampleList m`, then `Game.SuccWithin` fails for `ε`. -/
theorem not_succWithin_inversionGame_of_collision_ge {Resource : Type*}
    (f : List Bool → List Bool) (Within : ℕ → Resource → Inverter → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r₀ : Resource}
    (hWithin : Within n r₀ (fun m _ => BitString.sampleList m))
    (hε : (ε n r₀ : ℝ) < Probability.PMF.collisionProbability ((BitString.uniformList n).map f)) :
    ¬ Game.SuccWithin (fun adv m => ProbComp.eval (inversionGame f adv m)) Within ε := by
  intro hsucc
  have hle := NNReal.coe_le_coe.mpr (hsucc n r₀ (fun m _ => BitString.sampleList m) hWithin)
  rw [← output_collision_eq_inversion] at hle
  exact not_lt_of_ge hle hε

end CollisionBarrier

end Cslib.Crypto
