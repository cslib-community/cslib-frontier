/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- `import all`: reads private `ACTPartyState`, `encACTPartyState`, and `encACTState` from
-- `AnonymousCreditToken.PPT` to check word-level equality against the former tuple encoding.
import all CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.PPT

/-!
# Encoding word-preservation tests for `AnonymousCreditToken.PPT`

Checks by `rfl` that the private `enc_structure` encoding `encACTPartyState` (for
`ACTPartyState`) produces identical bitstrings to the former `encProd` tuple encoding.
-/

namespace CslibFrontierTests.Crypto.Protocols.UC.Functionality.AnonymousCreditTokenPPTEnc

open Cslib.Crypto.Protocols.UC
open Turing.MultiTapeTM

example (n : ℕ) (party : Fin (n + 1)) (state : ACTState n) :
    encACTPartyState n ⟨party, state⟩ =
      encProd (encFinEnum (Fin (n + 1))) (encACTState n) (party, state) := rfl

end CslibFrontierTests.Crypto.Protocols.UC.Functionality.AnonymousCreditTokenPPTEnc
