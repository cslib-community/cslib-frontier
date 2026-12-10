/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Uses `import all` solely to verify bit-for-bit encoding layouts of the private `enc_structure`
-- definitions (`encMuxArityPar`, `encMuxStepIn`, `encXorKrwStepIn`) and helper structures
-- (`MuxArityPar`, `MuxStepIn`, `XorKrwStepIn`) in
-- `CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW`.
import all CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW

/-!
# Encoding layout tests for `MultiplexorHalfDuplexXORKRW`

Checks that the private `enc_structure` definitions (`encMuxArityPar`, `encMuxStepIn`,
`encXorKrwStepIn`) over the private parameter records (`MuxArityPar`, `MuxStepIn`, `XorKrwStepIn`)
match their right-nested `encProd` encodings bit-for-bit by `rfl`.
-/

namespace CslibFrontierTests.Computability.Communication.MultiplexorHalfDuplexXORKRWEnc

open Cslib.Communication Turing.MultiTapeTM

example (p : MuxArityPar) :
    encMuxArityPar p =
      encProd encUnary (encProd encUnary encUnary) (p.blockSize, p.tableSize, p.cap) :=
  rfl

example (p : MuxStepIn) :
    encMuxStepIn p =
      encProd encUnary (encProd encUnary encBits) (p.blockSize, p.tableSize, p.bits) :=
  rfl

example (p : XorKrwStepIn) :
    encXorKrwStepIn p =
      encProd encUnary (encProd encUnary (encProd encBits encBits))
        (p.blockSize, p.tableSize, p.tables, p.data) :=
  rfl

end CslibFrontierTests.Computability.Communication.MultiplexorHalfDuplexXORKRWEnc
