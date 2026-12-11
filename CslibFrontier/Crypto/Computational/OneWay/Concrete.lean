/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay.WeakNotStrong
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.Collision
import CslibFrontier.Crypto.Computational.OneWay.Collision

/-!
# Concrete Game-Based Refutations for One-Way Functions

Unconditional quantitative separation and collision barriers for the one-way function constructions
in `OneWay/`:

* **Weak-vs-strong separation (`OneWay.WeakNotStrong`, [Goldreich2007DraftR4], Ex. 7.3):**
  `not_succWithin_inversionGame_easyHalf` refutes `Game.SuccWithin` below `2⁻¹` on `easyHalf f`
  for every `f`.
* **Output collision barrier (`OneWay.Collision`):**
  `not_succWithin_inversionGame_of_lt_collisionProbability` refutes `Game.SuccWithin` strictly below
  `PMF.collisionProbability ((BitString.uniformList n).map f)` against blind uniform guessing.

## Main results

* `Cslib.Crypto.not_succWithin_inversionGame_easyHalf`: unconditional `2⁻¹` barrier against
  `easyHalf`.
* `Cslib.Crypto.not_succWithin_inversionGame_of_lt_collisionProbability`: unconditional
  collision-probability inversion barrier.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*][Goldreich2007DraftR4],
  Exercise 7.3.
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal

section WeakNotStrong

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

end WeakNotStrong

section CollisionBarrier

/-- Output-collision lower-bound refutation: if `ε n r₀` lies strictly below the `n`-bit output
collision probability of `f` and `Within n r₀` admits blind uniform guessing
`fun m _ => BitString.sampleList m`, then `Game.SuccWithin` fails for `ε`. -/
theorem not_succWithin_inversionGame_of_lt_collisionProbability {Resource : Type*}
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
