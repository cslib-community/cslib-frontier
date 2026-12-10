/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- `import all`: reads private `PrvSimGuessIn` and `encPrvSimGuessIn` from `GateGadget.Reduction`
-- to check its private right-nested `enc_structure` layout by `rfl`.
import all CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Reduction
import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Conventional

/-!
# Encoding layout tests for `GateGadget.Reduction`

Checks by `rfl` that the `enc_structure` encodings `encRedGateIn` and the migrated private helper
`encPrvSimGuessIn` (formerly in `HalfGates.Reduction`) expand to the documented right-nested
`encProd` tuple encodings (encoded words unchanged).
-/

namespace CslibFrontierTests.Crypto.Primitives.Garbling.HalfGatesReductionEnc

open Cslib.Crypto.Garbling
open Cslib.Crypto.Garbling.GateGadget
open Turing.MultiTapeTM

example (σ : Type) (encσ : σ ↪ List Bool) (k : ℕ) (q : Query XorAndCircuit) (st : σ)
    (coins : List Bool) :
    encPrvSimGuessIn XorAndCircuit σ encXorAndCircuit encσ ⟨k, q, st, coins⟩ =
      encProd encUnary (encProd (encQuery XorAndCircuit encXorAndCircuit) (encProd encσ encBits))
        (k, q, st, coins) := rfl

example (k g : ℕ) (l r : List Bool) (lv rv ov : Bool) (tt coin : List Bool) :
    encRedGateIn ⟨k, g, l, r, lv, rv, ov, tt, coin⟩ =
      encProd encUnary (encProd encUnary (encProd encBits (encProd encBits
        (encProd encBool (encProd encBool (encProd encBool (encProd encBits encBits)))))))
        (k, g, l, r, lv, rv, ov, tt, coin) := rfl

end CslibFrontierTests.Crypto.Primitives.Garbling.HalfGatesReductionEnc
