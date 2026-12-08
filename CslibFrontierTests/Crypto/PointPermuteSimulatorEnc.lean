/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private `enc_structure` word-preservation tests require access to private definitions.
import all CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Simulator

/-!
# Encoding word-preservation tests for `Garbling.PointPermute.Simulator`

Checks that the `enc_structure` encodings introduced for the point-and-permute simulator query,
view input, and gate-table row coordinate records produce bit-for-bit identical words to their
former nested `encProd` tuple encodings.
-/

namespace Cslib.Crypto.Garbling.PointPermute

open Turing.MultiTapeTM

example (output : List Bool) (topo : ValidTopo) :
    encSimTarget ⟨output, topo⟩ = encProd encBits encValidTopo (output, topo) := rfl

example (k : ℕ) (output : List Bool) (topo : ValidTopo) :
    encSimQuery ⟨k, ⟨output, topo⟩⟩ =
      encProd encUnary (encProd encBits encValidTopo) (k, (output, topo)) := rfl

example (k : ℕ) (output : List Bool) (topo : ValidTopo) (coins : List Bool) :
    encSimViewInput ⟨⟨k, ⟨output, topo⟩⟩, coins⟩ =
      encProd (encProd encUnary (encProd encBits encValidTopo)) encBits
        ((k, (output, topo)), coins) := rfl

example (b i : ℕ) :
    encSimRowTail ⟨b, i⟩ = encProd encUnary encUnary (b, i) := rfl

example (a b i : ℕ) :
    encSimRowWires ⟨a, ⟨b, i⟩⟩ =
      encProd encUnary (encProd encUnary encUnary) (a, (b, i)) := rfl

example (g a b i : ℕ) :
    encSimRowCoord ⟨g, ⟨a, ⟨b, i⟩⟩⟩ =
      encProd encUnary (encProd encUnary (encProd encUnary encUnary))
        (g, (a, (b, i))) := rfl

example (k : ℕ) (output : List Bool) (topo : ValidTopo) (coins : List Bool)
    (g a b i : ℕ) :
    encSimRowInput ⟨⟨⟨k, ⟨output, topo⟩⟩, coins⟩, ⟨g, ⟨a, ⟨b, i⟩⟩⟩⟩ =
      encProd (encProd (encProd encUnary (encProd encBits encValidTopo)) encBits)
        (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))
        (((k, (output, topo)), coins), (g, (a, (b, i)))) := rfl

end Cslib.Crypto.Garbling.PointPermute
