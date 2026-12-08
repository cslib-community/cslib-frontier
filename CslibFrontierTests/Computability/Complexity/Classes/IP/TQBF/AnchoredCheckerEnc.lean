/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `AnchoredChecker` `ChkArgs` and `ChkIn` `enc_structure` migrations without exposing private
-- declarations.
import all CslibFrontier.Computability.Complexity.Classes.IP.TQBF.AnchoredChecker

/-!
# Encoding-word regression tests for private `ChkArgs` and `ChkIn`

Checks by `rfl` that `encChkArgs` and `encChkIn` (declared via `private enc_structure`) agree
bit-for-bit with their former right-nested `encProd` tuple encodings.
-/

namespace CslibFrontierTests.IPTQBFAnchoredCheckerEnc

open Cslib.Complexity.QBFProtocol Turing.MultiTapeTM

-- `encChkArgs` agrees bit-for-bit with the former right-nested triple encoding.
example (x : ChkArgs) :
    encChkArgs x = encProd encBits (encProd encBits encBits) (x.word, x.code, x.coins) := rfl

-- `encChkIn` agrees bit-for-bit with the former pair encoding.
example (p : ChkIn) :
    encChkIn p = encProd encChkArgs encAnchoredUnary (p.args, p.inst) := rfl

end CslibFrontierTests.IPTQBFAnchoredCheckerEnc
