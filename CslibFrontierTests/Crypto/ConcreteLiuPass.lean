/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.OneWay.LiuPass.Concrete

/-!
# Concrete tests for LiuPass

Concrete `n = 2` instantiations covering `OneWay/LiuPass/Concrete.lean` with zero `False` or
refutable premises:

* `K^t` monotonicity, `= 1` large-window boundary break, and `= 1` constant/small-range inversion
  attacks over `fun _ _ _ => True`.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteLiuPass

open Cslib Cslib.Probability Cslib.Crypto
open scoped NNReal

/-- Concrete `n = 2` Liu–Pass checks: exact `≤` one-sided `≤` approx accuracy monotonicity,
`= 1` large-window `maxComplexity` boundary break, and `= 1` constant/small-range inversion
attacks over `fun _ _ _ => True`. -/
theorem liupass_concrete_bounds_and_breaks_test :
    (Game.succProbability (kolmogorovExactGame (fun m => m + 1) constZeroHeuristic 2) ≤
      Game.succProbability (kolmogorovOneSidedGame (fun m => m + 1) (fun _ => 1)
        constZeroHeuristic 2)) ∧
    (Game.succProbability (kolmogorovOneSidedGame (fun m => m + 1) (fun _ => 1)
        constZeroHeuristic 2) ≤
      Game.succProbability (kolmogorovApproxGame (fun m => m + 1) (fun _ => 1)
        constZeroHeuristic 2)) ∧
    (Game.succProbability (kolmogorovApproxGame (fun m => m + 1)
      LiuPassConverse.maxComplexity constZeroHeuristic 2) = 1) ∧
    (¬ Game.SuccWithin (kolmogorovApproxGame (fun m => m + 1) LiuPassConverse.maxComplexity)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (3 / 4 : ℝ≥0))) ∧
    (¬ Game.SuccWithin (fun A m => ProbComp.eval (inversionGame constEmptyFun A m))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (¬ Game.SuccWithin (fun A m => ProbComp.eval (OneWayReindex.familyInversionGame
      LiuPassConverse.inputSchedule trivialTargetCore A m))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (¬ Game.SuccWithin (kolmogorovPointGame (fun m => m + 1) (fun m => List.replicate m false))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0))) :=
  ⟨kolmogorovExact_succ_le_oneSided _ _ _ _,
   kolmogorovOneSided_succ_le_approx _ _ _ _,
   succProbability_kolmogorovApprox_largeWindow_eq_one (by omega) le_rfl,
   not_kolmogorovApprox_largeWindow_succWithin (r := ()) (n := 2) (by omega) le_rfl trivial
     (by norm_num),
   not_inversion_constEmpty_succWithin (r := ()) (n := 2) trivial (by norm_num),
   not_familyInversion_trivialTargetCore_succWithin (r := ()) (n := 2) trivial (by norm_num),
   not_kolmogorovPoint_constAllFalse_succWithin (r := ()) (n := 2) trivial (by norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteLiuPass
