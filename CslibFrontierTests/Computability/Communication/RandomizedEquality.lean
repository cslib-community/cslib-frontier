/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.RandomizedEquality

/-!
# Tests for `CslibFrontier.Computability.Communication.RandomizedEquality`

Concrete witnesses exercising `eqHashProtocol`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.RandomizedEquality

open Cslib Cslib.Communication

/-- Concrete deterministic 1-hash equality check on `BitString 2`: depth `≤ 2`, always accepts
equal inputs, and rejects unequal inputs distinguished by bit `0`. -/
example :
    let h : Fin 1 → BitString 2 → Bool := fun _ x => x 0
    (eqHashProtocol h).depth ≤ 2 ∧
    (∀ x : BitString 2, (eqHashProtocol h).run x x = true) ∧
    (eqHashProtocol h).run (fun _ => false) (fun _ => true) = false := by
  intro h
  refine ⟨depth_eqHashProtocol_le h, fun x => by simp [run_eqHashProtocol], ?_⟩
  simp [run_eqHashProtocol, h]

end CslibFrontierTests.Computability.Communication.RandomizedEquality
