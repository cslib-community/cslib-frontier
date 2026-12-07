/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Tableau

/-!
# Tests for Stabilizer-destabilizer tableau algebra (CHP formalism)
-/

namespace CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill

open Cslib.Quantum.GottesmanKnill

example : (1 : ℕ) = 1 := rfl

end CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill
