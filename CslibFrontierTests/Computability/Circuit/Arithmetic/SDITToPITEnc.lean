/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the framed right-nested `encProd` layouts of the purely
-- private `enc_structure` encodings `encBirdStepIn`, `encBirdEntryIn`, and
-- `SymbolicLinearMatrix.encGraphTermIn` (on private structures `BirdStepIn`, `BirdEntryIn`, and
-- `SymbolicLinearMatrix.GraphTermIn`) in `Circuit.Arithmetic.SDITToPIT`.
import all CslibFrontier.Computability.Circuit.Arithmetic.SDITToPIT

/-!
# Encoding layout tests for `Circuit.Arithmetic.SDITToPIT`

Checked equalities verifying the framed right-nested `encProd` layouts of the purely private
`enc_structure` encodings `encBirdStepIn`, `encBirdEntryIn`, and
`SymbolicLinearMatrix.encGraphTermIn` (for `BirdStepIn`, `BirdEntryIn`, and
`SymbolicLinearMatrix.GraphTermIn`), flattened from left-nested private helper tuples without
changing any public encoded words.
-/

namespace Cslib.Circuits.Arithmetic

open Cslib.Complexity Turing.MultiTapeTM

example (n t p r : ℕ) :
    encBirdStepIn ⟨n, t, p, r⟩ =
      encProd encUnary (encProd encUnary (encProd encUnary encUnary)) (n, (t, (p, r))) := rfl

example (n t p : ℕ) :
    encBirdEntryIn ⟨n, t, p⟩ =
      encProd encUnary (encProd encUnary encUnary) (n, (t, p)) := rfl

example (G : Graph) (u v : ℕ) :
    SymbolicLinearMatrix.encGraphTermIn ⟨G, u, v⟩ =
      encProd encGraph (encProd encUnary encUnary) (G, (u, v)) := rfl

end Cslib.Circuits.Arithmetic
