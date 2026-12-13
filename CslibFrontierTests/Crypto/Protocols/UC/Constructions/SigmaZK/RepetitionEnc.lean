/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layouts of private `enc_structure` encodings
-- `encRepSimIn` (`RepSimIn`) and `encRepVerIn` (`RepVerIn`) in
-- `Crypto.Protocols.UC.Constructions.SigmaZK.Repetition`.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Repetition

/-!
# Encoding Layout Tests for `SigmaZK.Repetition`

Checked `rfl` equalities verifying that the private `enc_structure` definitions `encRepSimIn`
(`RepSimIn`) and `encRepVerIn` (`RepVerIn`) in
`CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Repetition` match their former nested
`encProd` wire layouts bit-for-bit.
-/

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Turing.MultiTapeTM

example (x : RepSimIn) :
    encRepSimIn x =
      SigmaProtocol.encSimulatorWordInput encUnary (x.secParam, x.stmt, x.chals) := rfl

example (x : RepVerIn) :
    encRepVerIn x =
      encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))
        (x.secParam, x.stmt, x.commits, x.chals, x.resps) := rfl

end Cslib.Crypto.Protocols.UC
