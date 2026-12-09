/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encoding
-- `encNepEvalInput` (on private structure `NepEvalInput`) in `Classes.TimeSpace.Nepomnjascii`
-- matches its former nested `encProd` layout bit-for-bit.
import all CslibFrontier.Computability.Complexity.Classes.TimeSpace.Nepomnjascii

/-!
# Encoding word-preservation tests for `Classes.TimeSpace.Nepomnjascii`

Checked equality verifying that the private `enc_structure` encoding `encNepEvalInput` (for
`NepEvalInput`) produces bit-for-bit identical words to its former right-nested `encProd` tuple
encoding.
-/

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM

example (clk input lo hi : List Bool) (blockLen : ℕ) (witness : List Bool) :
    encNepEvalInput ⟨clk, input, lo, hi, blockLen, witness⟩ =
      encProd encBits (encProd encBits (encProd encBits (encProd encBits
        (encProd encUnary encBits))))
        (clk, (input, (lo, (hi, (blockLen, witness))))) := rfl

end Cslib.Complexity
