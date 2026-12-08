/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Primitives.PRF.PMAC0.Evaluation

set_option linter.privateModule false

/-!
# Tests for the deterministic PMAC0 evaluator

The valid example checks both positions of a two-block message, zero-padding of
short inner replies and the outer reply cap. The invalid example rejects a partial block.
-/

namespace Cslib.Crypto.PRF.Tests

-- Two zero blocks and mask one give 001 and 010. The inner function drops the leading
-- zero, and padding the replies on the right gives 010 XOR 100 = 110.
example :
    pmac0WordEval (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 3) (fun _ => 3)
      (fun _ word => word.drop 1) (fun _ digest => digest ++ [true])
      ⟨0, [true], [], [], [false, false, false, false, false, false]⟩ =
      [true, true, false] := by decide

example :
    pmac0WordEval (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 1) (fun _ => 1)
      (fun _ _ => [true]) (fun _ digest => digest)
      ⟨0, [true], [], [], [true]⟩ = [] := by decide

end Cslib.Crypto.PRF.Tests
