/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- `import all`: reads private `TokenSpecData` and `encTokenSpecData` from
-- `Garbling.OutputSimulatable` to check its private right-nested `enc_structure` layout by `rfl`.
import all CslibFrontier.Crypto.Primitives.Garbling.OutputSimulatable

/-!
# Encoding layout tests for `Garbling.OutputSimulatable`

Checks by `rfl` that the private helper `enc_structure` encoding `encTokenSpecData` (for
`TokenSpecData`) expands to the documented right-nested `encProd` tuple encoding (no public
encoded words change).
-/

namespace CslibFrontierTests.Crypto.Primitives.Garbling.OutputSimulatableEnc

open Cslib.Crypto.Garbling.PointPermute
open Turing.MultiTapeTM

example (k n m : ℕ) (gates : List (ℕ × ℕ × List Bool)) (coins : List Bool) :
    encTokenSpecData ⟨k, n, m, gates, coins⟩ =
      encProd encUnary (encProd encUnary (encProd encUnary
        (encProd (encList (encProd encNat (encProd encNat encBits))) encBits)))
        (k, n, m, gates, coins) := rfl

end CslibFrontierTests.Crypto.Primitives.Garbling.OutputSimulatableEnc
