/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encZeroGuessInput` and `encZeroGuessRow` (on private structures `ZeroGuessInput` and
-- `ZeroGuessRow`) in `FuzzyExtractor.Reusable.Concrete` match their former nested `encProd`
-- layouts bit-for-bit.
import all CslibFrontier.Crypto.Computational.FuzzyExtractor.Reusable.Concrete

/-!
# Encoding word-preservation tests for `FuzzyExtractor.Reusable.Concrete`

Checked equalities verifying that the private `enc_structure` encodings `encZeroGuessInput` and
`encZeroGuessRow` (for `ZeroGuessInput` and `ZeroGuessRow`) produce bit-for-bit identical words
to their former nested `encProd` tuple encodings.
-/

namespace Cslib.Crypto.FuzzyExtractor

open Turing.MultiTapeTM

example (κ : ℕ) (state keyWord : List Bool) :
    encZeroGuessInput ⟨κ, state, keyWord⟩ =
      encProd encUnary (encProd encBits encBits) (κ, (state, keyWord)) := rfl

example (κ : ℕ) (state keyWord : List Bool) (row : ℕ) :
    encZeroGuessRow ⟨⟨κ, state, keyWord⟩, row⟩ =
      encProd (encProd encUnary (encProd encBits encBits)) encUnary
        ((κ, (state, keyWord)), row) := rfl

end Cslib.Crypto.FuzzyExtractor
