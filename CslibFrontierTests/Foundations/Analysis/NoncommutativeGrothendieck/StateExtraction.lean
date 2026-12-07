/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released underApache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.StateExtraction

/-!
# Tests for StateExtraction
-/

namespace CslibFrontierTests

open Cslib.Analysis.Grothendieck
open Cslib.Quantum

example : IsDensityMatrix (maxMixedState (Fin 1)) := by
  have h := isDensityMatrix_maxMixedState (p := Fin 1)
  exact h

end CslibFrontierTests
