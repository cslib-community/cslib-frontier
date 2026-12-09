/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.Basic
public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.SwapWalk

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.HighDimExpander.SwapWalk`

Concrete sanity checks on swap walks and constant function action.
-/

public section

namespace CslibFrontierTests.Foundations.Combinatorics.HighDimExpander.SwapWalk

open Cslib.HighDimExpander Finset

/-- Concrete check on `swapWalk` applied to a constant function on `Fin 3`. -/
example :
    (WeightedPureComplex.uniform (PureComplex.complete (Finset.univ : Finset (Fin 3)) 2
      (by decide))).swapWalk 1 1 (fun _ => (5 : ℝ)) ({0} : Finset (Fin 3)) = 5 := by
  refine WeightedPureComplex.swapWalk_const _ (by decide) 5 ?_
  dsimp only [WeightedPureComplex.uniform]
  rw [PureComplex.complete_level Finset.univ (by decide) (by decide)]
  decide

end CslibFrontierTests.Foundations.Combinatorics.HighDimExpander.SwapWalk
