/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layouts of private `enc_structure` encodings
-- `encRawCircuit`, `encCVRaw`, `encAltCV`, and `encRewriteRaw` (on private structures
-- `RawCircuit`, `CVRaw`, `AltCVRaw`, and `RewriteRaw`) in
-- `Computability.Complexity.Classes.Space.PolyLogSeparation`.
import all CslibFrontier.Computability.Complexity.Classes.Space.PolyLogSeparation

/-!
# Encoding layout tests for `Computability.Complexity.Classes.Space.PolyLogSeparation`

Checked equalities verifying that `encRawCircuit` (`RawCircuit`), `encCVRaw` (`CVRaw`), and
`encRewriteRaw` (`RewriteRaw`) match their former nested `encProd` layouts bit-for-bit, and
verifying the purely private flat layout of `encAltCV` (`AltCVRaw`).
-/

namespace Cslib.Complexity

open Cslib.Circuits.Boolean Turing.MultiTapeTM

example (n : ℕ) (gs : List (Op × List ℕ)) (outs : List ℕ) :
    encRawCircuit ⟨n, gs, outs⟩ = encProd encUnary encCode (n, (gs, outs)) := rfl

example (n : ℕ) (gs : List (Op × List ℕ)) (outs : List ℕ) (bits : List Bool) :
    encCVRaw ⟨⟨n, gs, outs⟩, bits⟩ =
      encProd (encProd encUnary encCode) encBits ((n, (gs, outs)), bits) := rfl

example (ns : List ℕ) (n : ℕ) (gs : List (Op × List ℕ)) (outs : List ℕ) (u : List Bool) :
    encAltCV ⟨ns, ⟨n, gs, outs⟩, u⟩ =
      encProd (encList encUnary) (encProd (encProd encUnary encCode) encBits)
        (ns, ((n, (gs, outs)), u)) := rfl

example (n : ℕ) (r : List Bool) (gs : List (Op × List ℕ)) :
    encRewriteRaw ⟨n, r, gs⟩ =
      encProd encUnary (encProd encBits (encList encGate)) (n, (r, gs)) := rfl

end Cslib.Complexity
