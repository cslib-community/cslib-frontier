/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- `import all`: reads private `ResumeAfterComCtx` and `encResumeAfterComCtx` from
-- `UnlinkabilityPolyTime.SimLoops` to check word-level equality against the former tuple encoding.
import all CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.SimLoops

/-!
# Encoding word-preservation tests for `UnlinkabilityPolyTime.SimLoops`

Checks by `rfl` that the private `enc_structure` encoding `encResumeAfterComCtx` (for
`ResumeAfterComCtx`) produces identical bitstrings to the former right-nested `encProd` tuple
encoding.
-/

namespace CslibFrontierTests.Crypto.Protocols.AnonymousToken.UnlinkabilitySimLoopsEnc

open Cslib.Crypto.AnonymousToken.Unlinkability
open Turing.MultiTapeTM

example (n : ℕ) (hs : WordUnlinkHidingState) (cStar : List Bool) :
    encResumeAfterComCtx ⟨n, hs, cStar⟩ =
      encProd encUnary (encProd encWordUnlinkHidingState encBits) (n, hs, cStar) := rfl

end CslibFrontierTests.Crypto.Protocols.AnonymousToken.UnlinkabilitySimLoopsEnc
