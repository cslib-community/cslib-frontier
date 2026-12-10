/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- `import all`: reads private `CollectOpenIn` and `encCollectOpenIn` from
-- `ROBridgePolyTime.Core` to check word-level equality against the former tuple encoding.
import all CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Core

/-!
# Encoding word-preservation tests for `ROBridgePolyTime.Core`

Checks by `rfl` that the private `enc_structure` encoding `encCollectOpenIn` (for
`CollectOpenIn`) produces identical bitstrings to the former 6-level `encProd` tuple encoding.
-/

namespace CslibFrontierTests.Crypto.Protocols.AnonymousToken.ROBridgeCoreEnc

open Cslib.Crypto.AnonymousToken
open Turing.MultiTapeTM

example (d : ℕ) (n : ℕ) (iv : List Bool) (openKeys coms : List (List Bool))
    (hidden : Fin (2 ^ d)) (tr : WordLeafTrace d) :
    encCollectOpenIn d ⟨n, iv, openKeys, coms, hidden, tr⟩ =
      encProd encUnary (encProd encBits (encProd (encList encBits) (encProd (encList encBits)
        (encProd (encFinEnum (Fin (2 ^ d))) (encWordLeafTrace d)))))
        (n, iv, openKeys, coms, hidden, tr) := rfl

end CslibFrontierTests.Crypto.Protocols.AnonymousToken.ROBridgeCoreEnc
