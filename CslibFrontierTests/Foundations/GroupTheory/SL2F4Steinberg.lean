/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.GroupTheory.SL2F4Steinberg

/-!
# Tests for `CslibFrontier.Foundations.GroupTheory.SL2F4Steinberg`

Concrete checks for the characteristic-2 modular Steinberg representation of `SL₂(𝔽₄)`,
its `SL₄(𝔽₂)` descent, traces, and injectivity properties.
-/

public section

namespace CslibFrontierTests.SL2F4Steinberg

open Cslib.GF4

-- The Steinberg representation maps the identity to the identity matrix.
example : steinbergRep (1 : SL2) = 1 := by
  decide

-- The Steinberg representation F2 descent maps the identity to the identity matrix.
example : steinbergRepF2 (1 : SL2) = 1 := by
  decide

-- Injectivity and properties of steinbergRep.
example : Function.Injective steinbergRep := steinbergRep_injective

-- Injectivity of steinbergRepF2.
example : Function.Injective steinbergRepF2 := steinbergRepF2_injective

end CslibFrontierTests.SL2F4Steinberg
