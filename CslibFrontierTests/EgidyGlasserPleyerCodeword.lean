/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.Codeword

/-! Witnesses for the codewords of Egidy, Glaßer and Pleyer: the smallest stage at least `n` at its
boundary values, and the lengths of small codewords. -/

namespace CslibFrontierTests.EgidyGlasserPleyerCodeword

open Cslib.Complexity.EgidyGlasserPleyer

/-- The smallest stage at least `n` at the boundaries `0`, `1`, `s_0 = 2`, `s_0 + 1` and
`s_2 + 1`. -/
example : stageCeil 0 = 2 ∧ stageCeil 1 = 2 ∧ stageCeil 2 = 2 ∧ stageCeil 3 = 4 ∧
    stageCeil 17 = 256 := by
  decide

/-- `code(1, ε)` has length `s_2 = 16`, and `code(1, 11111)` the next stage `s_3 = 256`, so
codewords of one machine can have different lengths. -/
example : (code 1 []).length = 16 ∧ (code 1 (List.replicate 5 true)).length = 256 := by
  decide +kernel

end CslibFrontierTests.EgidyGlasserPleyerCodeword
