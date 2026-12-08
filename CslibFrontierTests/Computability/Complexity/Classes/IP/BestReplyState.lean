/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `Interaction.BestState` `enc_structure` migration without exposing private declarations.
import all CslibFrontier.Computability.Complexity.Classes.IP.BestReply

/-!
# Encoding-word regression test for private `Interaction.BestState`

Checks by `rfl` that `encBestState` (declared via `private enc_structure`) agrees bit-for-bit with
the former right-nested `encProd` tuple encoding. Ordinary-import client checks remain in
`CslibFrontierTests.Computability.Complexity.Classes.IP.BestReply`.
-/

namespace CslibFrontierTests.IPBestReplyState

open Cslib.Complexity.Interaction Turing.MultiTapeTM

-- `encBestState` agrees bit-for-bit with the former right-nested tuple encoding.
example {α : Type} (enc : α ↪ List Bool) (s : BestState α) :
    encBestState enc s =
      encProd (encReplyInput enc) (encProd encBits (encProd encBits encNat))
        (s.query, s.code, s.bestCode, s.bestValue) := rfl

end CslibFrontierTests.IPBestReplyState
