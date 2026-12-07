/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.GeometricLocality

namespace Cslib.Quantum.Tests

/-! # Tests for GeometricLocality -/

example : openCoordDist (0 : Fin 5) (3 : Fin 5) = 3 := by rfl

example : toricCoordDist 5 (0 : Fin 5) (4 : Fin 5) = 1 := by rfl

end Cslib.Quantum.Tests
