/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.Basic
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.ConstructedSeed
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.PowerAmplification
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.SeparationArithmetic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Superquadratic sensitivity separation: separation

The final separation statements. For each depth `d ≥ 1` there is a nonconstant Boolean function
whose block sensitivity at the all-false input is at least `2 ^ d / (4 * (d + 2) ^ 2)` times the
square of its sensitivity. Consequently block sensitivity is not bounded by `C * sensitivity ^ 2`
for any constant `C`, and amplifying the depth-nine seed (`M = 9 ^ 10`) yields a fixed exponent
`α > 2` with `s(f) ^ α ≤ bs(f, 0)` along a family of functions of unbounded block sensitivity.
Here `s(f)` is `sensitivity f` and `bs(f, 0)` is the block sensitivity at the all-false input.

## Main results

* `quantitative_separation`: for `d ≥ 1`, some nonconstant function has
  `bs(f, 0) / s(f) ^ 2 ≥ 2 ^ d / (4 * (d + 2) ^ 2)`.
* `unbounded_quadratic_separation`: for every `C`, some nonconstant function has
  `C * s(f) ^ 2 < bs(f, 0)`.
* `fixed_power_separation`: for a fixed `α > 2`, a family of nonconstant functions with
  `s(F m) ^ α ≤ bs(F m, 0)` and unbounded block sensitivity at the all-false input.

## References

* Adapted from OpenAI's formalization [OpenAI2026Sensitivity] at revision
  adc7f1241b42e322a6451854ab7e4b4c146bf78a (files
  lean/OAI/Combinatorics/Sensitivity/SeedAmplification.lean and
  lean/OAI/Combinatorics/Sensitivity/Separation.lean), via the complexitylib port
  [Schlesinger2026Sensitivity] at revision add0aca8ee0d71e68969f2cb45cf91554a50f787.
-/

public section

namespace Cslib.QueryComplexity.SensitivitySeparation.Internal

/-- There are `α > 2` and Boolean functions `F m` on `n m > 0` variables, each nonconstant and
vanishing at the all-false input, such that
`sensitivity (F m) ^ α ≤ blockSensitivityAt (F m) (fun _ => false)` and
`(128 / 121) ^ m ≤ blockSensitivity (F m) / sensitivity (F m) ^ 2` for every `m`, and
`blockSensitivityAt (F m) (fun _ => false)` tends to infinity. -/
private theorem constructed_power_family :
    ∃ α : ℝ, 2 < α ∧
      ∃ (n : ℕ → ℕ) (F : ∀ m : ℕ, (Fin (n m) → Bool) → Bool),
        (∀ m : ℕ,
          0 < n m ∧ F m (fun _ => false) = false ∧
          (∃ x y, F m x ≠ F m y) ∧
          (sensitivity (F m) : ℝ) ^ α ≤ (blockSensitivityAt (F m) (fun _ => false) : ℝ) ∧
          ((128 : ℝ) / 121) ^ m ≤
            (blockSensitivity (F m) : ℝ) / (sensitivity (F m) : ℝ) ^ 2) ∧
        Filter.Tendsto
          (fun m : ℕ => (blockSensitivityAt (F m) (fun _ => false) : ℝ))
          Filter.atTop Filter.atTop := by
  let M : ℕ := 9 ^ 10
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨f, _, hf, _, hs, hb⟩ := exists_constructed_seed 9 M (by norm_num) (by rfl)
  change sensitivity f ≤ 22 * M ^ 10 at hs
  obtain ⟨hA, hB⟩ := depth_nine_seed_gap M hM
  obtain ⟨hα, hall, hlim⟩ := power_amplification f hf (22 * M ^ 10)
    (M ^ 2 * (2 * M ^ 2 + 1) ^ 9) hs hb hA hB
  refine ⟨_, hα, _, fun m => iterateFin f m, fun m => ?_, hlim⟩
  obtain ⟨hn, hzero, hnc, hpow, hratio⟩ := hall m
  refine ⟨hn, hzero, hnc, hpow, (pow_le_pow_left₀ (by norm_num) ?_ m).trans hratio⟩
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
    depth_nine_seed_ratio (Nat.cast_pos.mpr hM)

/-- For `1 ≤ d` there is a nonconstant `f : (Fin n → Bool) → Bool` with `0 < n`,
`f (fun _ => false) = false` and
`2 ^ d / (4 * (d + 2) ^ 2) ≤ blockSensitivityAt f (fun _ => false) / sensitivity f ^ 2`. -/
theorem quantitative_separation (d : ℕ) (hd : 1 ≤ d) :
    ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
      0 < n ∧ f (fun _ => false) = false ∧
      (∃ x y : Fin n → Bool, f x ≠ f y) ∧
      (2 : ℝ) ^ d / (4 * ((d : ℝ) + 2) ^ 2) ≤
        (blockSensitivityAt f (fun _ => false) : ℝ) / (sensitivity f : ℝ) ^ 2 := by
  obtain ⟨f, hn, hf, hnc, hs, hb⟩ := exists_constructed_seed d (9 ^ (d + 1)) hd le_rfl
  exact ⟨_, f, hn, hf, hnc, quantitative_ratio_of_bounds f d _ (by positivity) hnc hs hb⟩

/-- For every `C` there is a nonconstant `f : (Fin n → Bool) → Bool` with `0 < n`,
`f (fun _ => false) = false` and `C * sensitivity f ^ 2 < blockSensitivityAt f (fun _ => false)`. -/
theorem unbounded_quadratic_separation (C : ℝ) :
    ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
      0 < n ∧ f (fun _ => false) = false ∧
      (∃ x y : Fin n → Bool, f x ≠ f y) ∧
      C * (sensitivity f : ℝ) ^ 2 < (blockSensitivityAt f (fun _ => false) : ℝ) := by
  obtain ⟨d, hd, hlarge⟩ := ((Filter.eventually_ge_atTop (1 : ℕ)).and
    (quantitative_ratio_tendsto.eventually_gt_atTop C)).exists
  obtain ⟨n, f, hn, hf, hnc, hratio⟩ := quantitative_separation d hd
  exact ⟨n, f, hn, hf, hnc, (lt_div_iff₀ (pow_pos
    (Nat.cast_pos.mpr (sensitivity_pos_of_nonconstant f hnc)) 2)).mp (hlarge.trans_le hratio)⟩

/-- There are `α > 2` and Boolean functions `F m` on `n m` variables such that for every `m`,
`0 < n m`, `F m` is nonconstant, vanishes at the all-false input and satisfies
`sensitivity (F m) ^ α ≤ blockSensitivityAt (F m) (fun _ => false)`, while
`blockSensitivityAt (F m) (fun _ => false)` tends to infinity. -/
theorem fixed_power_separation :
    ∃ α : ℝ, 2 < α ∧
      ∃ (n : ℕ → ℕ) (F : ∀ m : ℕ, (Fin (n m) → Bool) → Bool),
        (∀ m : ℕ,
          0 < n m ∧ F m (fun _ => false) = false ∧
          (∃ x y : Fin (n m) → Bool, F m x ≠ F m y) ∧
          (sensitivity (F m) : ℝ) ^ α ≤
            (blockSensitivityAt (F m) (fun _ => false) : ℝ)) ∧
        Filter.Tendsto
          (fun m : ℕ => (blockSensitivityAt (F m) (fun _ => false) : ℝ))
          Filter.atTop Filter.atTop := by
  obtain ⟨α, hα, n, F, hall, hlim⟩ := constructed_power_family
  exact ⟨α, hα, n, F, fun m => (hall m).imp_right (.imp_right (.imp_right And.left)), hlim⟩

end Cslib.QueryComplexity.SensitivitySeparation.Internal
