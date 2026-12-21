/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Online.SkiRental.Continuous
import CslibFrontier.DataStructure.Online.SkiRental.Randomized
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for deterministic, randomized, and continuous-time ski rental

Concrete `decide` runs, boundary witnesses (`ValidSchedule`, `x = t`, `B = 1/2/3`, nonzero
additive constant at fixed `B = 10`), and tight adversary/impossibility checks.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SkiRental

open Cslib.DataStructure.Online Cslib.DataStructure.Online.SkiRental MeasureTheory
open scoped ENNReal

section Deterministic

-- Concrete costs, tight break-even equality `10 * 19 = 19 * 10`, and irreversible purchase.
example :
    (breakEven 10).cost false (List.replicate 3 ()) = 3 ∧
    (breakEven 10).cost false (List.replicate 12 ()) = 19 ∧
    (rentThenBuy 10 0).cost false [()] = 10 ∧
    (problem 10).scheduleCost false (List.replicate 4 ()) (List.replicate 4 false) = 4 ∧
    (problem 10).scheduleCost false (List.replicate 12 ()) (List.replicate 12 true) = 10 ∧
    10 * (breakEven 10).cost false (List.replicate 10 ()) =
      19 * (problem 10).scheduleCost false (List.replicate 10 ()) (List.replicate 10 true) := by
  decide

example : ¬ (problem 10).ValidSchedule false [(), ()] [true, false] :=
  fun h => Bool.false_ne_true (h.2.1 rfl)

end Deterministic

section Continuous

-- Boundary `x = t` buys (`t + B`), `x < t` rents (`x`), break-even at `x = B` is exact `2 * OPT`.
example (B t : ℝ) :
    continuousCost B t t = t + B ∧ continuousCost B B B = 2 * continuousOpt B B := by
  simp only [continuousCost, lt_self_iff_false, ↓reduceIte, continuousOpt, min_self]
  exact ⟨trivial, by ring⟩

example : continuousCost 1 1 (1 / 2) = 1 / 2 := by
  unfold continuousCost; norm_num

-- Point-mass impossibility at `3/2 < e / (e - 1)` and finite-`B` additive-constant contrast.
example : ¬ ∀ x ≥ 0,
    ∫⁻ t, ENNReal.ofReal (continuousCost 1 t x) ∂(Measure.dirac (1 : ℝ)) ≤
      ENNReal.ofReal (3 / 2) * ENNReal.ofReal (continuousOpt 1 x) := by
  intro h
  have hsupp : Measure.dirac (1 : ℝ) (Set.Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ Set.Iio 0)]
  have hle := exp_div_exp_sub_one_le_of_continuous_competitive one_pos (Measure.dirac 1) hsupp h
  have hreal : Real.exp 1 / (Real.exp 1 - 1) ≤ 3 / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle
  have hlt : 3 / 2 < Real.exp 1 / (Real.exp 1 - 1) := by
    rw [lt_div_iff₀ (by linarith [Real.exp_one_gt_d9])]
    linarith [Real.exp_one_lt_d9]
  linarith

example : RandStrategy.IsCompetitive (PMF.pure (breakEven 10)) (1 : ℕ) (9 : ℕ) :=
  (RandStrategy.isCompetitive_pure_iff _ 1 9).mpr (breakEven_isCompetitive_one 10)

end Continuous

section Randomized

-- Exact `B = 1, 2, 3` ratios, weights, adversary dists, tight cost `27`, and `5/4 < 4/3` failure.
example :
    buyWeight 2 0 = 1 ∧ buyWeight 2 1 = 2 ∧
    buyWeight 3 0 = 4 ∧ buyWeight 3 1 = 6 ∧ buyWeight 3 2 = 9 ∧
    advWeight 2 none = 1 ∧ advWeight 2 (some 0) = 1 ∧
    advDays 2 none = 3 ∧ advDays 2 (some 0) = 1 ∧
    advWeight 3 (some 0) = 3 ∧ advWeight 3 (some 1) = 2 ∧ advWeight 3 none = 4 ∧
    advDays 3 (some 0) = 1 ∧ advDays 3 (some 1) = 2 ∧ advDays 3 none = 5 := by
  decide

example : randomizedRatio 1 = 1 ∧ randomizedRatio 2 = 4 / 3 ∧ randomizedRatio 3 = 27 / 19 := by
  rw [randomizedRatio_eq le_rfl, randomizedRatio_eq (by norm_num), randomizedRatio_eq (by norm_num)]
  norm_num

example : ∑ o, advWeight 3 o * (breakEven 3).cost false (List.replicate (advDays 3 o) ()) = 27 := by
  simp only [Fintype.sum_option, cost_rentThenBuy, List.length_replicate]
  decide

example (μ : RandStrategy (problem 2)) :
    ¬ RandStrategy.IsCompetitive μ (ENNReal.ofReal (5 / 4)) 0 := by
  refine not_isCompetitive_of_lt μ ((ENNReal.ofReal_lt_ofReal_iff ?_).mpr ?_) <;>
    rw [randomizedRatio_eq (by norm_num)] <;> norm_num

end Randomized

end CslibFrontierTests.SkiRental
