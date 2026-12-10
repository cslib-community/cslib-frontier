/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the right-nested `encProd` layout of the purely private
-- `encCoverWitness` encoding in `MCSP.AntiChecker.Oracle.PolyTime`.
import all CslibFrontier.Computability.MCSP.AntiChecker.Oracle.PolyTime

/-!
# Encoding layout tests for `MCSP.AntiChecker.Oracle.PolyTime`

Checked equality verifying the right-nested `encProd` layout of the purely private `enc_structure`
encoding `encCoverWitness` in `CslibFrontier.Computability.MCSP.AntiChecker.Oracle.PolyTime`.
-/

namespace Cslib.MCSP.AntiChecker

open Turing.MultiTapeTM

example (q : Query) (σ z x : List Bool) :
    encCoverWitness ⟨q, σ, z, x⟩ =
      encProd encQuery (encProd encBits (encProd encBits encBits)) (q, σ, z, x) :=
  rfl

end Cslib.MCSP.AntiChecker
