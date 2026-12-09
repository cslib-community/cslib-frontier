/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.BitString.List.RankCode
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree

/-!
# Tests for RankCode
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.BitString.Tests

example : rankEncode 0 = [] := rfl
example : rankEncode 1 = [false] := rfl
example : rankEncode 2 = [true] := rfl
example : rankEncode 3 = [false, false] := rfl

example : rankDecode [] = 0 := rfl
example : rankDecode [false] = 1 := rfl
example : rankDecode [true] = 2 := rfl

example (r : ℕ) : rankDecode (rankEncode r) = r := rankDecode_rankEncode r

example {r K : ℕ} (hr : r < 2 ^ K) : (rankEncode r).length ≤ K := length_rankEncode_le hr

example : (rankEquiv 5).length = 2 := by
  change (rankEncode 5).length = 2
  rfl

end Cslib.BitString.Tests
