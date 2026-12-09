/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private encoding symbols read: `ProtoNode`, `encProtoNode`, `StepPar`, `encStepPar`,
-- `EvalProtoIn`, `encEvalProtoIn`, `encProtoTable`.
import all CslibFrontier.Computability.Complexity.Problems.MinCC.NP

/-!
# MinCC NP Private Encoding Layout Tests

Checks the `enc_structure` wire layouts of the private encoding helpers in
`CslibFrontier.Computability.Complexity.Problems.MinCC.NP`:
`ProtoNode` (`encProtoNode`, purely private flattened right-nested witness node encoding),
`StepPar` (`encStepPar`, purely private parameter bundle for `stepNode` iteration), and
`EvalProtoIn` (`encEvalProtoIn`, purely private flattened right-nested input bundle for
`computableInPolyTime_evalProto`); no public encodings change.
-/

namespace CslibFrontierTests.Computability.Complexity.Problems.MinCC.NPEnc

open Cslib.Complexity.MinCC Turing.MultiTapeTM

example (isLeaf flag : Bool) (leftIdx rightIdx : ℕ) (sendBits : List Bool) :
    encProtoNode ⟨isLeaf, flag, leftIdx, rightIdx, sendBits⟩ =
      encProd encBool (encProd encBool (encProd encUnary (encProd encUnary encBits)))
        (isLeaf, (flag, (leftIdx, (rightIdx, sendBits)))) :=
  rfl

example (nodes : List ProtoNode) (row col : ℕ) :
    encStepPar ⟨nodes, row, col⟩ =
      encProd encProtoTable (encProd encUnary encUnary) (nodes, (row, col)) :=
  rfl

example (nodes : List ProtoNode) (fuel row col : ℕ) :
    encEvalProtoIn ⟨nodes, fuel, row, col⟩ =
      encProd encProtoTable (encProd encUnary (encProd encUnary encUnary))
        (nodes, (fuel, (row, col))) :=
  rfl

end CslibFrontierTests.Computability.Complexity.Problems.MinCC.NPEnc
