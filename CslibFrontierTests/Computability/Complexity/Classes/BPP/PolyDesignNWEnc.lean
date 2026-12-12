/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encPolyEvalState` (`PolyEvalState`) in `Computability.Complexity.Classes.BPP.PolyDesignNW`.
import all CslibFrontier.Computability.Complexity.Classes.BPP.PolyDesignNW

/-!
# Encoding Layout Tests for `PolyDesignNW`

Checked `rfl` equality verifying the wire layout of the purely private flattened `enc_structure`
definition `encPolyEvalState` (`PolyEvalState`) in
`CslibFrontier.Computability.Complexity.Classes.BPP.PolyDesignNW`.
-/

namespace Cslib.Complexity.PolyDesignNW

open Turing.MultiTapeTM

example (x : PolyEvalState) :
    encPolyEvalState x =
      encProd encUnary (encProd encUnary encUnary) (x.acc, x.pow, x.rem) := rfl

end Cslib.Complexity.PolyDesignNW
