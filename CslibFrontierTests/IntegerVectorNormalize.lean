/-
Copyright (c) 2026 Sam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.IntegerVector.Normalize
meta import CslibFrontier.Algorithms.IntegerVector.Normalize

/-!
# Clients of rational integer-vector normalization

Check the common-denominator representation on empty, zero, signed, nonsquare-norm,
and zero-scale inputs.
-/

open Cslib.Algorithms.IntegerVector

set_option linter.hashCommand false

#guard normalize 128 [] = ⟨[], 1⟩
#guard normalize 128 [0, 0] = ⟨[0, 0], 1⟩
#guard normalize 128 [-3, 4] = ⟨[-384, 512], 641⟩
#guard normalize 128 [1, 1] = ⟨[128, 128], 182⟩
#guard normalize 0 [-3, 4] = ⟨[0, 0], 1⟩
