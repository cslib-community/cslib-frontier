/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Uses `import all` solely to verify bit-for-bit encoding layouts of the private `enc_structure`
-- definitions (`encKernelPar`, `encHenselPar`) and helper structures (`KernelPar`, `HenselPar`)
-- in `CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding`.
import all CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding

/-!
# Encoding layout tests for `BinaryFieldDecoding`

Checks that the private `enc_structure` definitions (`encKernelPar`, `encHenselPar`) over the
private parameter records (`KernelPar`, `HenselPar`) match their right-nested `encProd` encodings
bit-for-bit by `rfl`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.BinaryFieldDecodingEnc

open Cslib.BinaryField Cslib.Complexity Turing.MultiTapeTM

example (p : KernelPar) :
    encKernelPar p =
      encProd encTable (encProd encUnary encUnary) (p.tab, p.width, p.dim) :=
  rfl

example (p : HenselPar) :
    encHenselPar p =
      encProd encTable (encProd encUnary (encProd encMonomialList
        (encProd (encList encBits) (encProd encBits (encProd encBits
          (encProd (encList encBits) encUnary))))))
        (p.tab, p.width, p.mons, p.coeffs, p.tau, p.lamInv, p.pts, p.fieldSize) :=
  rfl

end CslibFrontierTests.Computability.Complexity.Classes.BPP.BinaryFieldDecodingEnc
