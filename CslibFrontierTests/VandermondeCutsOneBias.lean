/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeCuts.OneBias

/-! One-bias tests: the centering error, and a caller supplying the flag-level sources. -/

public section

namespace CslibFrontierTests.VandermondeCutsOneBias

open Cslib Cslib.Circuits

-- The centering error is at most `1/d` from `d = 432` on.
example : FlagSources.centeringError 432 ≤ 1 / 432 := centeringError_le le_rfl

-- They give the cut bound.
example (K : Type) [Field K] (S : NoPortsFlagSources K) : NoPortsCutBound K :=
  noPortsCutBound_of_noPortsFlagSources S

end CslibFrontierTests.VandermondeCutsOneBias
