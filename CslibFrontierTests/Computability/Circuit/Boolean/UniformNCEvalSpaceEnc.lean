/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- `import all`: reads private `EvalInput`, `encEvalInput`, `WireStepArg`, `encWireStepArg`,
-- `WalkState`, `encWalkState`, `EvalFrame`, and `encEvalFrame` from `UniformNC.EvalSpace` to
-- check word-level equality against the former tuple encodings.
import all CslibFrontier.Computability.Circuit.Boolean.UniformNC.EvalSpace

/-!
# Encoding word-preservation tests for `UniformNC.EvalSpace`

Checks by `rfl` that the private `enc_structure` encodings `encEvalInput` (for `EvalInput`),
`encWireStepArg` (for `WireStepArg`), and `encWalkState` (for `WalkState`) produce identical
bitstrings to the former `encProd` tuple encodings.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.UniformNCEvalSpaceEnc

open Cslib.Circuits
open Cslib.Circuits.Boolean
open Turing.MultiTapeTM

example (bits : List Bool) (circ : Σ n, Circuit signature n 1) :
    encEvalInput ⟨bits, circ⟩ = encProd encBits (encCircuit 1) (bits, circ) := rfl

example (w : ℕ) (f : EvalFrame) :
    encWireStepArg ⟨w, f⟩ = encProd encNat encEvalFrame (w, f) := rfl

example (frames : List EvalFrame) (w : ℕ) :
    encWalkState ⟨frames, w⟩ = encProd (encList encEvalFrame) encNat (frames, w) := rfl

end CslibFrontierTests.Computability.Circuit.Boolean.UniformNCEvalSpaceEnc
