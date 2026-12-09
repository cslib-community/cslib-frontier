/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the framed right-nested `encProd` layout of the purely
-- private `enc_structure` encoding `encCompactCircuitIn` (on private structure `CompactCircuitIn`)
-- in `Complexity.Classes.RangeAvoidance.HardTruthTable`.
import all CslibFrontier.Computability.Complexity.Classes.RangeAvoidance.HardTruthTable

/-!
# Encoding layout tests for `Complexity.Classes.RangeAvoidance.HardTruthTable`

Checked equality verifying the framed right-nested `encProd` layout of the purely private
`enc_structure` encoding `encCompactCircuitIn` (for `CompactCircuitIn`), flattened from a
left-nested private helper tuple without changing any public encoded words.
-/

namespace Cslib.Complexity

open Turing.MultiTapeTM

example (n s : ℕ) (w : List Bool) :
    encCompactCircuitIn ⟨n, s, w⟩ =
      encProd encUnary (encProd encUnary encBits) (n, (s, w)) := rfl

end Cslib.Complexity
