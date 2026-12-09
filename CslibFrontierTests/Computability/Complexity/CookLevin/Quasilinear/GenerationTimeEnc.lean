/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encPassState` and `encStretchInput` (on private structures `PassState` and `StretchInput`)
-- in `CookLevin.Quasilinear.GenerationTime` match their former nested `encProd` layouts
-- bit-for-bit.
import all CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.GenerationTime

/-!
# Encoding word-preservation tests for `CookLevin.Quasilinear.GenerationTime`

Checked equalities verifying that the private `enc_structure` encodings `encPassState` and
`encStretchInput` (for `PassState` and `StretchInput`) produce bit-for-bit identical words to
their former nested `encProd` tuple encodings.
-/

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing.MultiTapeTM

example (kappa clauseIdx : ℕ) :
    encPassState ⟨kappa, clauseIdx⟩ = encProd encUnary encNat (kappa, clauseIdx) := rfl

example (kappa clauseIdx : ℕ) (word : List Bool) :
    encStretchInput ⟨⟨kappa, clauseIdx⟩, word⟩ =
      encProd (encProd encUnary encNat) (encList encBool) ((kappa, clauseIdx), word) := rfl

end Cslib.Complexity.CookLevin.Quasilinear
