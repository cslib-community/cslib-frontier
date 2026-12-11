/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the framed right-nested `encProd` layouts of the purely
-- private `enc_structure` encodings `encEvalArgs` and `encNextEntryIn` (on private structures
-- `PyramidEvalArgs` and `PyramidNextEntryIn`) in `Circuit.Monotone.PolyTimeDepthHierarchy`.
import all CslibFrontier.Computability.Circuit.Monotone.PolyTimeDepthHierarchy

/-!
# Encoding layout tests for `Circuit.Monotone.PolyTimeDepthHierarchy`

Checked equalities verifying the framed right-nested `encProd` layouts of the purely private
`enc_structure` encodings `encEvalArgs` and `encNextEntryIn` (for `PyramidEvalArgs` and
`PyramidNextEntryIn`), flattened from left-nested private helper tuples without changing any
public encoded words.
-/

namespace Cslib.Circuits.Monotone

open Turing.MultiTapeTM

example (h m : ℕ) (w : List Bool) :
    encEvalArgs ⟨h, m, w⟩ =
      encProd encUnary (encProd encUnary encBits) (h, (m, w)) := rfl

example (a : PyramidEvalArgs) (k : ℕ) (cur : List Bool) (p q : ℕ) :
    encNextEntryIn ⟨a, k, cur, p, q⟩ =
      encProd encEvalArgs (encProd encUnary (encProd encBits (encProd encUnary encUnary)))
        (a, (k, (cur, (p, q)))) := rfl

end Cslib.Circuits.Monotone
