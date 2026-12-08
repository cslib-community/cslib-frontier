/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encoding
-- `encZeroGuessInput` (on private structure `ZeroGuessInput`) in
-- `FuzzyExtractor.Reusable.Concrete` matches its former nested `encProd` layout bit-for-bit.
import all CslibFrontier.Crypto.Computational.FuzzyExtractor.Reusable.Concrete

/-!
# Encoding word-preservation tests for `FuzzyExtractor.Reusable.Concrete`

Checked equality verifying that the private `enc_structure` encoding `encZeroGuessInput` (for
`ZeroGuessInput`) produces bit-for-bit identical words to its former nested `encProd` tuple
encoding.
-/

namespace Cslib.Crypto.FuzzyExtractor

open Turing.MultiTapeTM

example (κ : ℕ) (state keyWord : List Bool) :
    encZeroGuessInput ⟨κ, state, keyWord⟩ =
      encProd encUnary (encProd encBits encBits) (κ, (state, keyWord)) := rfl

end Cslib.Crypto.FuzzyExtractor
