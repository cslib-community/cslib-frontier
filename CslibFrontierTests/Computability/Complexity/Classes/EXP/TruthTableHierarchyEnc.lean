/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify the `rfl` right-nested `enc_structure` layouts of
-- private `BTTInitIn` / `encBTTInitIn` and `TuringDiagAnswerIn` / `encTuringDiagAnswerIn` in
-- `EXP.TruthTableHierarchy` without exposing private declarations.
import all CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy

/-!
# Encoding-word regression test for `EXP.TruthTableHierarchy`

Checks by `rfl` that the private flattened right-nested `enc_structure` encodings `encBTTInitIn`
(on `BTTInitIn`) and `encTuringDiagAnswerIn` (on `TuringDiagAnswerIn`) match their expected
nested `encProd` layouts.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.EXP.TruthTableHierarchyEnc

open Cslib.Complexity Turing.MultiTapeTM

example (x : BTTInitIn) :
    encBTTInitIn x =
      encProd encBits (encProd encUnary encUnary) (x.word, x.budget, x.idx) := rfl

example (x : TuringDiagAnswerIn) :
    encTuringDiagAnswerIn x =
      encProd encBits (encProd encUnary (encProd (encList encBits) encBits))
        (x.word, x.budget, x.batch, x.query) := rfl

end CslibFrontierTests.Computability.Complexity.Classes.EXP.TruthTableHierarchyEnc
