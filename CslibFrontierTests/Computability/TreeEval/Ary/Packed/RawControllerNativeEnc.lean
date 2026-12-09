/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layouts of private `enc_structure` encodings
-- `encRawParams` (`RawParams`), `encRawFrame` (`RawFrame`), and `encRawState` (`RawState`) in
-- `Computability.TreeEval.Ary.Packed.RawControllerNative`.
import all CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerNative

/-!
# Encoding Layout Tests for `RawControllerNative`

Checked `rfl` equalities verifying that the private `enc_structure` definitions `encRawParams`
(`RawParams`), `encRawFrame` (`RawFrame`), and `encRawState` (`RawState`) in
`CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerNative` match their former nested
`encProd` wire layouts bit-for-bit.
-/

namespace Cslib.TreeEval.Ary.Packed.RawController

open Turing.MultiTapeTM

example (x : RawParams) :
    encRawParams x = encParams (x.p, x.d, x.r) := rfl

example (x : RawFrame) :
    encRawFrame x = encFrame (x.round, x.child, x.undo, x.coeff, x.target) := rfl

example (x : RawState) :
    encRawState x =
      encProd (encList encNat)
        (encProd (encList encRawFrame) (encSilentOption (encProd encNat encNat)))
        (x.bank, x.stack, x.mode) := rfl

end Cslib.TreeEval.Ary.Packed.RawController
