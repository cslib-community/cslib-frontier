/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `Cascade.ChildReduction` `ChallengeCall` `enc_structure` migration without exposing private
-- declarations.
import all CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade.ChildReduction

/-!
# Encoding-word regression test for private `ChallengeCall`

Checks by `rfl` that `encChallengeCall` (declared via `private enc_structure`) agrees bit-for-bit
with the former right-nested `encProd` tuple encoding.
-/

namespace CslibFrontierTests.Crypto.CascadeChallengeCall

open Cslib.Crypto Turing.MultiTapeTM

-- `encChallengeCall` agrees bit-for-bit with the former right-nested tuple encoding.
example (c : ChallengeCall) :
    encChallengeCall c =
      encProd encChallengeParameters (encProd encCascadeChildRequest encChallengeState)
        (c.params, c.request, c.state) := rfl

end CslibFrontierTests.Crypto.CascadeChallengeCall
