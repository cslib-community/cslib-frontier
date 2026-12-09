/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `SymAnd.JoinPayload` `enc_structure` migration without exposing private declarations.
import all CslibFrontier.Computability.Circuit.Boolean.SymAnd.Evaluate

/-!
# Encoding-word regression test for private `SymAnd.JoinPayload`

Checks by `rfl` that `encJoinPayload` (declared via `private enc_structure`) and the derived
`encJoinItem` agree bit-for-bit with the former right-nested `encProd` tuple encodings.
Ordinary-import client checks remain in
`CslibFrontierTests.Computability.Circuit.Boolean.SymAnd.Evaluate`.
-/

namespace CslibFrontierTests.SymAndJoinItem

open Cslib.Circuits.Boolean.SymAnd Turing.MultiTapeTM

-- `encJoinPayload` agrees bit-for-bit with the former right-nested tuple encoding.
example (p : JoinPayload) :
    encJoinPayload p =
      encProd encBool (encProd encNat encBool) (p.isQuery, p.index, p.bit) := rfl

-- `encJoinItem` preserves the former `(key, (isQuery, (index, bit)))` encoding word-for-word.
example (item : JoinItem) :
    encJoinItem item =
      encProd encBits (encProd encBool (encProd encNat encBool))
        (item.1, (item.2.isQuery, (item.2.index, item.2.bit))) := rfl

end CslibFrontierTests.SymAndJoinItem
