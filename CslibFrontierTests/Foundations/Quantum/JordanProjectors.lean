/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.JordanProjectors

/-!
# Client Witnesses for `JordanProjectors`

Concrete instances and tests for `transitionBits` bijection.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.JordanProjectors

open Cslib.Quantum

/-- `transitionBits` is bijective for `T = 2`. -/
theorem transitionBits_bijective_two : Function.Bijective (transitionBits (T := 2)) :=
  transitionBits_bijective 2

end CslibFrontierTests.Foundations.Quantum.JordanProjectors
