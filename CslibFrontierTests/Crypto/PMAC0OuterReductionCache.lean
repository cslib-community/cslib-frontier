/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (test suite)

-- These fixtures seed pmac0OuterHandler's private cache.
import all CslibFrontier.Crypto.Primitives.PRF.PMAC0.OuterReduction

set_option linter.privateModule false

/-!
# Tests for the PMAC0 outer handler's cache

The outer handler reuses a cached tagged block and caps the outer reply. A malformed
message leaves the cache intact and issues no challenger query.
-/

namespace Cslib.Crypto.PRF.Tests

open Cslib.Probability

private def cachedFirstBlock : List (List Bool × List Bool) :=
  [([false, false, true, false, false], [true])]

example :
    (pmac0OuterHandler 5 2 3 1 1 ((), [true, false, false])).run cachedFirstBlock =
      (fun reply => (reply.take 1, cachedFirstBlock)) <$> ProbOracleComp.query ((), [true]) := by
  rfl

example :
    (pmac0OuterHandler 5 2 3 1 1 ((), [true])).run cachedFirstBlock =
      pure ([], cachedFirstBlock) := by
  rfl

end Cslib.Crypto.PRF.Tests
