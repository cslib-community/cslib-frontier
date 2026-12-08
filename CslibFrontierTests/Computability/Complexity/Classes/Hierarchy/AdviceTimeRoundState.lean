/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (encoding-word regression test)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `AdviceTime.RoundState` `enc_structure` migration without exposing private declarations.
import all CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime

/-!
# Encoding-word regression test for private `AdviceTime.RoundState`

Checks by `rfl` that `encRoundState` (declared via `private enc_structure`) agrees bit-for-bit
with the former right-nested `encProd` tuple encoding. Ordinary-import client checks remain in
`CslibFrontierTests.Computability.Complexity.Classes.Hierarchy.AdviceTime`.
-/

namespace CslibFrontierTests.AdviceTimeRoundState

open Cslib.Complexity.AdviceTime Turing.MultiTapeTM

-- `encRoundState` agrees bit-for-bit with the former right-nested tuple encoding.
example (st : RoundState) :
    encRoundState st =
      encProd encBlockParams (encProd encBits (encProd (encList encBits) encBool))
        (st.params, st.pos, st.active, st.answer) := rfl

end CslibFrontierTests.AdviceTimeRoundState
