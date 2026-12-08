/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Primitives.PRF.PMAC0.Message

set_option linter.privateModule false

/-!
# Tests for the PMAC0 message domain and digest

Check the empty message and a full two-block message modulo five. A partial block,
an out-of-range block and a message exceeding the cap are rejected. For two blocks,
the digest XORs distinct replies from the two positions.
-/

namespace Cslib.Crypto.PRF.Tests

open Cslib.Probability

example : pmac0MessageWordValid 5 2 3 [] = true := by decide

example : pmac0MessageWordValid 5 2 3 [true, false, false, false, false, true] = true := by decide

example : pmac0MessageWordValid 5 2 3 [true, false, false, false] = false := by decide

example : pmac0MessageWordValid 5 2 3 [true, false, false, true, false, true] = false := by decide

example : pmac0MessageWordValid 5 1 3 [true, false, false, false, false, true] = false := by decide

-- The first bit of the padded unary tag is false at position zero and true at position one.
example :
    (pmac0DigestQueries 2 3 1 [true, false, false, false, false, true]).run
      (fun query => pure [query.2.headD false]) = pure [true] := by
  rfl

end Cslib.Crypto.PRF.Tests
