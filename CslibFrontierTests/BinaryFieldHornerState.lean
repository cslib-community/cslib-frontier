/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

-- `import all` inspects the private `HornerState` and `encHornerState` definitions to check
-- encoded-word equality with the former tuple encoding while keeping both private.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BinaryFieldHorner

/-!
# Word-equality regression test for private `Turing.BinaryField.encHornerState`

This companion test module uses `import all` on `BinaryFieldHorner` solely to read the private
`HornerState` structure and `encHornerState` encoding and check definitional equality with the
former tuple encoding while keeping both declarations private.
-/

set_option linter.privateModule false

open Turing.BinaryField Turing.MultiTapeTM

/-- `encHornerState` produces the exact bit-string of the former tuple encoding
`encProd encHornerInput (encProd encNat encCoefficients)`. -/
example (s : HornerState) :
    encHornerState s =
      encProd encHornerInput (encProd encNat encCoefficients) (s.input, s.remaining, s.acc) :=
  rfl
