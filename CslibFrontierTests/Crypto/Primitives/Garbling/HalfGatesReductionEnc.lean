/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- `import all`: reads private `PrvSimGuessIn` and `encPrvSimGuessIn` from `HalfGates.Reduction`
-- to check its private right-nested `enc_structure` layout by `rfl`.
import all CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Reduction

/-!
# Encoding layout tests for `HalfGates.Reduction`

Checks by `rfl` that the private helper `enc_structure` encoding `encPrvSimGuessIn` (for
`PrvSimGuessIn`) expands to the documented right-nested `encProd` tuple encoding (no public
encoded words change).
-/

namespace CslibFrontierTests.Crypto.Primitives.Garbling.HalfGatesReductionEnc

open Cslib.Crypto.Garbling
open Cslib.Crypto.Garbling.HalfGates
open Turing.MultiTapeTM

example (σ : Type) (encσ : σ ↪ List Bool) (k : ℕ) (q : Query XorAndCircuit) (st : σ)
    (coins : List Bool) :
    encPrvSimGuessIn σ encσ ⟨k, q, st, coins⟩ =
      encProd encUnary (encProd (encQuery XorAndCircuit encXorAndCircuit) (encProd encσ encBits))
        (k, q, st, coins) := rfl

end CslibFrontierTests.Crypto.Primitives.Garbling.HalfGatesReductionEnc
