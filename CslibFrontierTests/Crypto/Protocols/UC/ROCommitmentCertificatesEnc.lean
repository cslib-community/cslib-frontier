/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encoding `encCtx`
-- (on private structure `SimCtx`) in `ROCommitment.Certificates` matches its former `encProd`
-- tuple encoding bit-for-bit.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Certificates

/-!
# Encoding word-preservation tests for `ROCommitment.Certificates`

Checked equality verifying that the private `enc_structure` encoding `encCtx` (for `SimCtx`)
produces bit-for-bit identical words to its former `encProd encP encS` tuple encoding.
-/

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

example (p : PPTParam 2) (s : ROCommitSimState) :
    encCtx ⟨p, s⟩ = encProd encP encS (p, s) := rfl

end Cslib.Crypto.Protocols.UC
