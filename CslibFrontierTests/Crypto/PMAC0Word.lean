/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Primitives.PRF.PMAC0.TaggedDomain

set_option linter.privateModule false

/-!
# Tests for word evaluation of the PMAC0 mask

The second block is masked by twice the key. The resulting residue wraps modulo five.
The fair-bit sampler uses five bits at modulus five and security parameter two. The domain test distinguishes a valid tag from malformed
positions, out-of-range residues and short words.
-/

namespace Cslib.Crypto.PRF.Tests

open Cslib.Probability
open scoped ENNReal

-- The query has unary position [true, false] and binary residue [true, false, false].
-- Masking adds 2 * 2 to 4, giving 3 modulo 5.
example :
    pmac0MaskedWord ⟨5, 2, 3, 2, UHF.xorHashTaggedWord 2 [true, false, false] 1⟩ =
      [false, true, true] := by decide

example :
    CloseTo (PMF.uniformOfFintype (ZMod 5))
      ((ProbComp.eval (BitString.sampleList 5)).map
        fun key => (BitString.binaryValue key : ZMod 5))
      (1 / (2 : ℝ≥0∞) ^ 2) := by
  simpa only [show pmac0MaskKeyWidth 5 2 = 5 by decide] using closeTo_uniform_pmac0MaskKey 5 2

example : pmac0TaggedWordValid 5 2 3 [true, false, true, false, false] = true := by decide

-- The prefix [false, true] has the right number of true bits but is out of order.
example : pmac0TaggedWordValid 5 2 3 [false, true, true, false, false] = false := by decide

example : pmac0TaggedWordValid 5 2 3 [true, false, true, false, true] = false := by decide

example : pmac0TaggedWordValid 5 2 3 [true, false, true, false] = false := by decide

end Cslib.Crypto.PRF.Tests
