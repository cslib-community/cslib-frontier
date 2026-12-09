/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layouts of private `enc_structure` encodings
-- `encKilianStage0` (`KilianStage0`) and `encKilianStage1` (`KilianStage1`) in
-- `Crypto.Computational.Kilian.Extraction`.
import all CslibFrontier.Crypto.Computational.Kilian.Extraction

/-!
# Encoding Layout Tests for `Kilian.Extraction`

Checked `rfl` equalities verifying that the private `enc_structure` definitions `encKilianStage0`
(`KilianStage0`) and `encKilianStage1` (`KilianStage1`) in
`CslibFrontier.Crypto.Computational.Kilian.Extraction` match their flat right-nested `encProd`
wire layouts.
-/

namespace Cslib.Crypto

open Turing.MultiTapeTM

example {α : Type} (enc : α ↪ List Bool) (x : KilianStage0 α) :
    encKilianStage0 enc x =
      encProd encUnary (encProd encBits (encKilianCommitment enc))
        (x.secParam, x.key, x.cm) := rfl

example {α : Type} (enc : α ↪ List Bool) (x : KilianStage1 α) :
    encKilianStage1 enc x =
      encProd encUnary (encProd encBits (encProd (encKilianCommitment enc) encBits))
        (x.secParam, x.key, x.cm, x.coin) := rfl

end Cslib.Crypto
