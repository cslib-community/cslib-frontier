/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encSimQuery`, `encSimViewInput`, and `encSimRowInput` (on private structures `SimQuery`,
-- `SimViewInput`, and `SimRowInput`) in `Garbling.PointPermute.Simulator` match their former
-- nested `encProd` layouts bit-for-bit.
import all CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Simulator

/-!
# Encoding word-preservation tests for `Garbling.PointPermute.Simulator`

Checks that the private `enc_structure` encodings `encSimQuery`, `encSimViewInput`, and
`encSimRowInput` (for `SimQuery`, `SimViewInput`, and `SimRowInput`) produce bit-for-bit identical
words to their former nested `encProd` tuple encodings.
-/

namespace Cslib.Crypto.Garbling.PointPermute

open Turing.MultiTapeTM

example (k : ℕ) (output : List Bool) (topo : ValidTopo) :
    encSimQuery ⟨k, output, topo⟩ =
      encProd encUnary (encProd encBits encValidTopo) (k, (output, topo)) := rfl

example (k : ℕ) (output : List Bool) (topo : ValidTopo) (coins : List Bool) :
    encSimViewInput ⟨⟨k, output, topo⟩, coins⟩ =
      encProd (encProd encUnary (encProd encBits encValidTopo)) encBits
        ((k, (output, topo)), coins) := rfl

example (k : ℕ) (output : List Bool) (topo : ValidTopo) (coins : List Bool)
    (g a b i : ℕ) :
    encSimRowInput ⟨⟨⟨k, output, topo⟩, coins⟩, g, a, b, i⟩ =
      encProd (encProd (encProd encUnary (encProd encBits encValidTopo)) encBits)
        (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))
        (((k, (output, topo)), coins), (g, (a, (b, i)))) := rfl

end Cslib.Crypto.Garbling.PointPermute
