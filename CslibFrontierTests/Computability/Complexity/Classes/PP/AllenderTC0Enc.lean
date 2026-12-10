/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- `import all`: reads private `WireStepIn`, `encWireStepIn`, `WireQuery`, and `encWireQuery`
-- from `Classes.PP.AllenderTC0` to check its private right-nested `enc_structure` layout by `rfl`.
import all CslibFrontier.Computability.Complexity.Classes.PP.AllenderTC0

/-!
# Encoding layout tests for `Classes.PP.AllenderTC0`

Checks by `rfl` that the private helper `enc_structure` encoding `encWireStepIn` (for
`WireStepIn`) expands to the documented right-nested `encProd` tuple encoding (no public
encoded words change).
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.PP.AllenderTC0Enc

open Cslib.Complexity
open Turing.MultiTapeTM

example (query : WireQuery) (witness : List Bool) (slotZero hasSlot slotTrue : Bool) :
    encWireStepIn ⟨query, witness, slotZero, hasSlot, slotTrue⟩ =
      encProd encWireQuery (encProd encBits (encProd encBool (encProd encBool encBool)))
        (query, witness, slotZero, hasSlot, slotTrue) := rfl

end CslibFrontierTests.Computability.Complexity.Classes.PP.AllenderTC0Enc
