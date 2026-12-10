/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encGuardedCaller` (`GuardedCaller`) in
-- `Crypto.Computational.PseudorandomFunction.RandomizedPrefixFree`.
import all CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomizedPrefixFree

/-!
# Encoding Layout Tests for `PseudorandomFunction.RandomizedPrefixFree`

Checked `rfl` equality verifying that the private `enc_structure` definition `encGuardedCaller`
(`GuardedCaller`) in `CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomizedPrefixFree`
matches its flat right-nested `encProd` wire layout.
-/

namespace Cslib.Crypto.PRF

open Turing.MultiTapeTM

example (x : GuardedCaller) :
    encGuardedCaller x =
      encProd encUnary (encProd encBits encBits) (x.secParam, x.aux, x.key) := rfl

end Cslib.Crypto.PRF
