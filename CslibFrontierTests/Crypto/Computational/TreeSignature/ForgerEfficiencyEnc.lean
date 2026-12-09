/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encForgerCaller` (`ForgerCaller`) in `Crypto.Computational.TreeSignature.ForgerEfficiency`.
import all CslibFrontier.Crypto.Computational.TreeSignature.ForgerEfficiency

/-!
# Encoding Layout Tests for `TreeSignature.ForgerEfficiency`

Checked `rfl` equality verifying that the flattened private `enc_structure` definition
`encForgerCaller` (`ForgerCaller`) in
`CslibFrontier.Crypto.Computational.TreeSignature.ForgerEfficiency` matches its flat right-nested
`encProd` wire layout.
-/

namespace Cslib.Crypto.TreeSignature

open Turing.MultiTapeTM

example (c : ForgerCaller) :
    encForgerCaller c =
      encProd encUnary (encProd encUnary encKeys) (c.parameter, c.target, c.keys) := rfl

end Cslib.Crypto.TreeSignature
