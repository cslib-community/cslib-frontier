/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encCoverSeeds`, `encCoverTarget`, and `encCoverWitness` (on private structures `CoverSeeds`,
-- `CoverTarget`, and `CoverWitness`) in `MCSP.AntiChecker.Oracle.PolyTime` match their former
-- nested `encProd` layouts bit-for-bit.
import all CslibFrontier.Computability.MCSP.AntiChecker.Oracle.PolyTime

/-!
# Encoding word-preservation tests for `MCSP.AntiChecker.Oracle.PolyTime`

Checked equalities verifying that the private `enc_structure` encodings `encCoverSeeds`,
`encCoverTarget`, and `encCoverWitness` (for `CoverSeeds`, `CoverTarget`, and `CoverWitness`) in
`CslibFrontier.Computability.MCSP.AntiChecker.Oracle.PolyTime` produce the exact same encoded
words as the former nested `encProd` tuple encodings.
-/

namespace Cslib.MCSP.AntiChecker

open Turing.MultiTapeTM

example (q : Query) (σ : List Bool) :
    encCoverSeeds ⟨q, σ⟩ = encProd encQuery encBits (q, σ) := rfl

example (q : Query) (σ z : List Bool) :
    encCoverTarget ⟨⟨q, σ⟩, z⟩ = encProd (encProd encQuery encBits) encBits ((q, σ), z) := rfl

example (q : Query) (σ z x : List Bool) :
    encCoverWitness ⟨⟨⟨q, σ⟩, z⟩, x⟩ =
      encProd (encProd (encProd encQuery encBits) encBits) encBits (((q, σ), z), x) := rfl

end Cslib.MCSP.AntiChecker
