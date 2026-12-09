/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layouts of private `enc_structure` encodings
-- `encPolyEvalState` (`PolyEvalState`) and `encPolyEvalStepIn` (`PolyEvalStepIn`) in
-- `Computability.Complexity.Classes.BPP.PolyDesignNW`.
import all CslibFrontier.Computability.Complexity.Classes.BPP.PolyDesignNW

/-!
# Encoding Layout Tests for `PolyDesignNW`

Checked `rfl` equalities verifying the wire layouts of the purely private flattened `enc_structure`
definitions `encPolyEvalState` (`PolyEvalState`) and `encPolyEvalStepIn` (`PolyEvalStepIn`) in
`CslibFrontier.Computability.Complexity.Classes.BPP.PolyDesignNW`.
-/

namespace Cslib.Complexity.PolyDesignNW

open Turing.MultiTapeTM

example (x : PolyEvalState) :
    encPolyEvalState x =
      encProd encUnary (encProd encUnary encUnary) (x.acc, x.pow, x.rem) := rfl

example (x : PolyEvalStepIn) :
    encPolyEvalStepIn x =
      encProd (encProd encUnary encUnary) (encProd encPolyEvalState encUnary)
        (x.params, x.state, x.stepIdx) := rfl

end Cslib.Complexity.PolyDesignNW
