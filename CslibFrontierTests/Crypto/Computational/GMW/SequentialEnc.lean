/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encSessionInput` (`SessionInput`) in `Crypto.Computational.GMW.Sequential`.
import all CslibFrontier.Crypto.Computational.GMW.Sequential

/-!
# Encoding Layout Tests for `GMW.Sequential`

Checked `rfl` equality verifying that the private `enc_structure` definition `encSessionInput`
(`SessionInput`) in `CslibFrontier.Crypto.Computational.GMW.Sequential` matches
`encProd encUnary encBudgetedConfig` bit-for-bit.
-/

namespace Cslib.Crypto.GMW

open Turing.MultiTapeTM

example {k : ℕ} {Control : Type} [Finite Control] (a : SessionInput k Control) :
    encSessionInput a =
      encProd encUnary encBudgetedConfig (a.limit, a.rem, a.queries, a.cfg) := rfl

end Cslib.Crypto.GMW
