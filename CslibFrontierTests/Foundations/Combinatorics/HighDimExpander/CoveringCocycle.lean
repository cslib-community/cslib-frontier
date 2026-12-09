/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.HighDimExpander.CoveringCocycle
import CslibFrontier.Init

/-!
# Tests for covering cocycle equivalence and collapse

Concrete checks for `PureComplex.edgeAdj` on the complete `2`-uniform complex on `Fin 3`.
-/

namespace CslibFrontierTests.CoveringCocycle

open Cslib.HighDimExpander

/-- Concrete adjacency check on the `Fin 3` triangle complex. -/
example : (PureComplex.complete (Finset.univ : Finset (Fin 3)) 2 (by decide)).edgeAdj 0 1 := by
  unfold PureComplex.edgeAdj
  rw [PureComplex.complete_level Finset.univ (by decide) (by decide)]
  decide

/-- Concrete symmetry check on the `Fin 3` triangle complex. -/
example : (PureComplex.complete (Finset.univ : Finset (Fin 3)) 2 (by decide)).edgeAdj 1 0 := by
  refine PureComplex.edgeAdj_symm _ ?_
  unfold PureComplex.edgeAdj
  rw [PureComplex.complete_level Finset.univ (by decide) (by decide)]
  decide

end CslibFrontierTests.CoveringCocycle
