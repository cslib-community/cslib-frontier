/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CNF.XorCNF

/-!
# Tests for `XorCNF`
-/

namespace Cslib.Logic.PL.Tests

open Finset

/-- Test `xorCNF` on a simple 3-uniform system. -/
example :
    let H : Fin 1 → Finset (Fin 3) := fun _ => {0, 1, 2}
    let b : Fin 1 → Bool := fun _ => true
    (xorCNF H b).length = 4 := by
  intro H b
  exact length_xorCNF_eq_four_mul (fun _ => rfl) b

end Cslib.Logic.PL.Tests
