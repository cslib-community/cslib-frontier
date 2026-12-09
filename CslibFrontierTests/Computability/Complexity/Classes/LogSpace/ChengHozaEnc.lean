/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of private
-- `CHWalkIn` / `encCHWalkIn` in `LogSpace.Randomized.ChengHoza` without exposing private
-- declarations.
import all CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.ChengHoza

/-!
# Encoding-word regression test for `LogSpace.Randomized.ChengHoza`

Checks by `rfl` that private `encCHWalkIn` on `CHWalkIn` agrees bit-for-bit with the former
`encProd encNat (encProd encCHSeedPair enc)` tuple encoding.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.LogSpace.ChengHozaEnc

open Cslib.Complexity Turing.MultiTapeTM

example {α : Type} (enc : α ↪ List Bool) (x : CHWalkIn α) :
    encCHWalkIn α enc x =
      encProd encNat (encProd encCHSeedPair enc) (x.round, x.seedPair, x.input) := rfl

end CslibFrontierTests.Computability.Complexity.Classes.LogSpace.ChengHozaEnc
