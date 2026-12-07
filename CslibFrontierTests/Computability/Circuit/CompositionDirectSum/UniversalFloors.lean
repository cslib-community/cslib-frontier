/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.CompositionDirectSum.UniversalFloors

/-!
# Tests for `CslibFrontier.Computability.Circuit.CompositionDirectSum.UniversalFloors`

Concrete sanity checks and API typechecks for the exponential–logarithmic endpoint bounds,
`BoundedSmallCover` and its cover-split theorems, `OR_m` boundary characterization, and
`Thr_k^m` single-witness advantage bounds.
-/

namespace CslibFrontierTests.Computability.Circuit.CompositionDirectSum.UniversalFloors

open Cslib Cslib.Circuits.CompositionDirectSum

-- Concrete checks for `orFn`, `andFn`, `norFn`, `nandFn`, and `orFn_eq_threshold_one`.
example :
    orFn 3 ![false, true, false] = true ∧
      andFn 3 ![true, true, false] = false ∧
      norFn 2 ![false, false] = true ∧
      nandFn 2 ![true, false] = true ∧
      orFn 3 = Cslib.threshold 3 1 :=
  ⟨by decide, by decide, by decide, by decide, orFn_eq_threshold_one 3⟩

-- Witnessing `Cslib.Threshold.IsSmall` from the non-vacuous `exampleBoundedSmallCover`.
example :
    Cslib.Threshold.IsSmall (1 / 4 : ℝ)
      ({{(0 : Fin 4), 1}, {(2 : Fin 4), 3}} : Finset (Finset (Fin 4))) :=
  exampleBoundedSmallCover.isSmall

-- Boundary `Δ_g(p) = 1` characterization, counterexample at `p = 1 / 2`, and `< 1 / e` bound.
example :
    (singleWitnessAdv (orFn 3) 0 = 1) ∧
      singleWitnessAdv (orFn 3) (1 / 2) = 1 / 8 ∧
      singleWitnessAdv (orFn 3) (1 / 2) < singleWitnessAdv (Cslib.threshold 3 2) (1 / 2) ∧
      thresholdPeak 4 2 = (1 - 1 / (4 : ℚ)) ^ 4 ∧
      (singleWitnessAdv (Cslib.threshold 4 2) (1 / 3) : ℝ) < (Real.exp 1)⁻¹ := by
  refine ⟨?_, singleWitnessAdv_or3_lt_threshold3_2.1, singleWitnessAdv_or3_lt_threshold3_2.2.2,
    thresholdPeak_two_eq (by decide), thresholdAdv_lt_inv_exp (by decide) (by decide) (by norm_num)
      (by norm_num)⟩
  exact (singleWitnessAdv_eq_one_iff (by decide) (monotone_orFn 3) (by decide) (by norm_num)
    (by norm_num)).mpr ⟨rfl, rfl⟩

-- Pre-planting `k - 1` true bits restricts `Thr_k^m` to `OR_{m - k + 1}`, and log/exp bounds.
example (v : BitString (5 - 3 + 1)) :
    Cslib.threshold 5 3 (fun j : Fin 5 =>
      if h : j.val < 3 - 1 then true else v ⟨j.val - (3 - 1), by omega⟩) =
      orFn (5 - 3 + 1) v :=
  threshold_preplant_restrict_eq_or (by decide) (by decide) v

example :
    1 / (Real.exp 1 * Real.log 2) < 1 ∧
      (1 / 4 : ℝ) * Real.logb 2 (Real.exp 1 / (1 / 4 : ℝ)) ≤
        (1 / 2 : ℝ) * Real.logb 2 (2 * Real.exp 1) ∧
      (1 / 4 : ℝ) * Real.logb 2 (1 / (1 / 4 : ℝ)) ≤ 1 / (Real.exp 1 * Real.log 2) :=
  ⟨inv_exp_one_mul_log_two_le.2.2.2,
    endpoint_rho_log_bound (by linarith [Real.exp_pos 1]) (by norm_num) (by norm_num),
    rho_mul_logb_inv_le (by norm_num)⟩

end CslibFrontierTests.Computability.Circuit.CompositionDirectSum.UniversalFloors
