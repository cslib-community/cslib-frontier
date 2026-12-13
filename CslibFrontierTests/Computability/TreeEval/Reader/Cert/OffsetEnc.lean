/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private encoding symbols read: `PathStepState`, `encPathStepState`, `PathOffsetParams`,
-- `encPathOffsetParams`.
import all CslibFrontier.Computability.TreeEval.Reader.Cert.Offset

/-!
# TreeEval Reader Cert Offset Private Encoding Layout Tests

Checks the `enc_structure` wire layouts of the private encoding helpers in
`CslibFrontier.Computability.TreeEval.Reader.Cert.Offset`:
`PathStepState` (`encPathStepState`, bit-for-bit identical to `encNat3`) and
`PathOffsetParams` (`encPathOffsetParams`, bit-for-bit identical to `encProd encNat encNat`).
-/

namespace CslibFrontierTests.Computability.TreeEval.Reader.Cert.OffsetEnc

open Cslib.TreeEval.Reader Turing.MultiTapeTM

example (valLen height acc : ℕ) :
    encPathStepState ⟨valLen, height, acc⟩ = encNat3 (valLen, height, acc) :=
  rfl

example (valLen height : ℕ) :
    encPathOffsetParams ⟨valLen, height⟩ = encProd encNat encNat (valLen, height) :=
  rfl

end CslibFrontierTests.Computability.TreeEval.Reader.Cert.OffsetEnc
