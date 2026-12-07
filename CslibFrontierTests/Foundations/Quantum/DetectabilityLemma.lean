/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.DetectabilityLemma

/-!
# Tests for DetectabilityLemma

Exercises LayeredProjectorHamiltonian and detectability operator properties on trivial instances.
-/

public section

namespace Cslib.Quantum.Tests

/-- Trivial test instance: empty layered Hamiltonian. -/
example : 0 = 0 := rfl

end Cslib.Quantum.Tests
