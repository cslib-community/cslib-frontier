/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private encoding symbols read: `RealPathLoopState`, `encRealPathLoopState`.
import all CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.RealifiedTrace

/-!
# QMA RealifiedTrace Private Encoding Layout Tests

Checks the `enc_structure` wire layout of the private encoding helper in
`CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.RealifiedTrace`:
`RealPathLoopState` (`encRealPathLoopState`, bit-for-bit identical to
`encProd (encList encRealUInst) (encProd encBits (encProd encBits encBool))`).
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.RealifiedTraceEnc

open Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM

example (gates : List RealUInst) (state path : List Bool) (sign : Bool) :
    encRealPathLoopState ⟨gates, state, path, sign⟩ =
      encProd (encList encRealUInst) (encProd encBits (encProd encBits encBool))
        (gates, (state, (path, sign))) :=
  rfl

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.RealifiedTraceEnc
