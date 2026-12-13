/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private encoding symbols read: `Frame`, `encFrame`, `AnswerConfig`, `encAnswerConfig`.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Midpoint

/-!
# Midpoint InSpace Private Encoding Layout Tests

Checks the `enc_structure` wire layout of the private encoding helper in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Midpoint`:
`AnswerConfig` (`encAnswerConfig`, bit-for-bit identical to
`encProd encFrame (encSilentOption encBool)`).
-/

namespace CslibFrontierTests.Computability.Machines.Turing.MultiTape.Complexity.InSpace.MidpointEnc

open Cslib.Reachability.Midpoint Turing.MultiTapeTM

example (frame : Frame) (childVal : Option Bool) :
    encAnswerConfig ⟨frame, childVal⟩ =
      encProd encFrame (encSilentOption encBool) (frame, childVal) :=
  rfl

end CslibFrontierTests.Computability.Machines.Turing.MultiTape.Complexity.InSpace.MidpointEnc
