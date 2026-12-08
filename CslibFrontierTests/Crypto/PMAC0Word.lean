/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Primitives.PRF.PMAC0.Word

set_option linter.privateModule false

/-!
# Tests for word evaluation of the PMAC0 mask

The second block is masked by twice the key. The resulting residue wraps modulo five.
A malformed prefix with the same count aliases the canonical prefix in the raw evaluator.
-/

namespace Cslib.Crypto.PRF.Tests

-- The query has unary position [true, false] and binary residue [true, false, false].
-- Masking adds 2 * 2 to 4, giving 3 modulo 5.
example :
    pmac0MaskedWord ⟨5, 2, 3, 2, UHF.xorHashTaggedWord 2 [true, false, false] 1⟩ =
      [false, true, true] := by decide

-- Reversing the prefix leaves the count and suffix unchanged.
example :
    pmac0MaskedWord ⟨5, 2, 3, 2, [false, true, true, false, false]⟩ =
      pmac0MaskedWord ⟨5, 2, 3, 2, UHF.xorHashTaggedWord 2 [true, false, false] 1⟩ := by decide

end Cslib.Crypto.PRF.Tests
